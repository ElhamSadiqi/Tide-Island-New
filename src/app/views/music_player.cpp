#include "app/views/music_player.hpp"
#include "backend/wayland.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <format>
#include <functional>
#include <numbers>
#include <optional>
#include <string>
#include <vector>

#include "app/API.hpp"
#include "app/island.hpp"
#include "app/views/widgets.hpp"
#include "backend/timer.hpp"
#include "backend/sysinfo/spectrum.hpp"
#include "graphics/renderer.hpp"
#include "graphics/text.hpp"
#include "graphics/texture.hpp"
#include "music/media.hpp"
#include "music/spotify_bridge.hpp"
#include "utils/log.hpp"
#include "utils/page_allocator.hpp"

using namespace std;
using namespace std::chrono;
using Object::Handle;

namespace {

const Color k_default_tint{0.f, 0.f, 0.f, 0.f};
const Color k_default_accent{Color::k_white};
const Color k_secondary{"#8e8e93"};
const Color k_track{"#333333"};
const Color k_bar_playing{"#b56cff"};
const Color k_bar_paused{"#5f4b72"};

constexpr float k_pad_x{20.f};
constexpr float k_pad_y{14.f};
constexpr float k_expanded_w{410.f};
constexpr float k_expanded_h{165.f};
constexpr float k_content_w{k_expanded_w - 2 * k_pad_x};
constexpr float k_left_zone_w{238.f}; // solid faded left area for title, cava, and buttons
constexpr float k_art_w{240.f};
constexpr float k_art_h{k_expanded_h};
constexpr float k_bar_w{3.f};
constexpr float k_bar_min_h{5.f};
constexpr float k_bar_max_h{18.f};
constexpr float k_button_w{42.f};
constexpr float k_controls_h{36.f};
constexpr float k_thumb_size{11.f};
constexpr float k_track_h{4.f};
constexpr float k_dim_opacity{0.45f};
constexpr float k_pressed_tone{0.7f};  // icon brightness while held
constexpr float k_pressed_size{0.86f}; // icon scale while held

constexpr int k_bar_count{5};

constexpr float k_icon_scale{1.08f}; // clean, balanced transport glyph scale
constexpr float k_heart_size{22.f * k_icon_scale};

constexpr auto k_tick{milliseconds{33}};

constexpr Timing k_reveal_fade{260.f, Ease::OutCubic};
constexpr Timing k_color_fade{320.f, Ease::OutCubic};
constexpr float  k_reveal_delay{70.f};

// Press feedback: quick, critically damped squeeze; release springs back with a
// slight overshoot (damping ratio ~0.6), like iOS buttons.
constexpr Spring k_press_spring{.stiffness_ = 520.f, .damping_ = 46.f, .mass_ = 1.f};
constexpr Spring k_release_spring{.stiffness_ = 320.f, .damping_ = 22.f, .mass_ = 1.f};

struct AdaptivePalette {
	Color bg_{k_default_tint};
	Color accent_{k_default_accent};
	Color subtext_{k_secondary};
	Color track_{k_track};
	Color bar_playing_{k_bar_playing};
	Color bar_paused_{k_bar_paused};
};

struct Nodes {
	Handle                     tint_{};
	Handle                     art_{};
	Handle                     title_{}, artist_{};
	array<Handle, k_bar_count> bars_{};
	Handle                     time_l_{},     time_r_{};
	Handle                     time_l_box_{}, time_r_box_{};
	Handle                     prev_{},       play_{},      next_{};
	Handle                     prev_icon_{},  play_icon_{}, next_icon_{};
	Handle                     pause_icon_{};
	Handle                     fav_{}, heart_box_{}, heart_outline_{}, heart_fill_{};
	Handle                     bar_wrap_{},   track_{},      fill_{},      fill_rest_{}, thumb_{};
};

Nodes              n{};
Handle             bg{};
Handle             content{};
bool               is_running{};
bool               is_playing{};
bool               is_holding_spectrum{};
Timer::EventHandle ticker{};
AdaptivePalette    palette{};
bool               is_scrubbing{};
float              scrub_fraction{};

string     shown_title{}, shown_artist{}, shown_time_l{}, shown_time_r{};
string     shown_time_shape; // e.g. "0:00" / "00:00" / "0:00:00", sizes the time boxes
FontHandle time_font{};

// Natural (unscaled) size of each glyph node, for press / pop scaling.
struct IconBase {
	Handle h_{};
	float  w_{}, hgt_{};
};

array<IconBase, 6> icon_base{};
size_t             icon_count{};
bool               is_shown_pause{};

// Optimistic play/pause: the UI flips on click and holds that until the player
// confirms (Spotify reports "Paused" ~265 ms after the command) or the timeout
// gives up and shows the real state again.
constexpr auto     k_predict_timeout{milliseconds{1500}};
optional<bool>     predicted_playing{};
milliseconds       predicted_position{}; // frozen progress while predicting a pause
Timer::EventHandle predict_timer{};

// Favorite heart, as last displayed.
string shown_fav_uri{};
bool   is_shown_liked{};

Object::Context* context{};

// ---- Adaptive Palette Extraction & Animation --------------------------------

struct Hsl {
	float h_{};
	float s_{};
	float l_{};
};

[[nodiscard]] Hsl rgb_to_hsl(float r, float g, float b) {
	const float max_c{max({r, g, b})};
	const float min_c{min({r, g, b})};
	const float l{(max_c + min_c) * 0.5f};
	const float d{max_c - min_c};
	if(d < 1e-5f)
		return {0.f, 0.f, l};

	const float s{l > 0.5f ? d / (2.f - max_c - min_c) : d / (max_c + min_c)};
	float       h{0.f};
	if(max_c == r)
		h = (g - b) / d + (g < b ? 6.f : 0.f);
	else if(max_c == g)
		h = (b - r) / d + 2.f;
	else
		h = (r - g) / d + 4.f;
	h /= 6.f;
	return {h, s, l};
}

[[nodiscard]] Color hsl_to_rgb(float h, float s, float l, float a = 1.f) {
	h = h - floor(h);
	s = clamp(s, 0.f, 1.f);
	l = clamp(l, 0.f, 1.f);
	if(s < 1e-5f)
		return {l, l, l, a};

	const auto hue_to_rgb = [](float p, float q, float t) {
		if(t < 0.f)
			t += 1.f;
		if(t > 1.f)
			t -= 1.f;
		if(t < 1.f / 6.f)
			return p + (q - p) * 6.f * t;
		if(t < 0.5f)
			return q;
		if(t < 2.f / 3.f)
			return p + (q - p) * (2.f / 3.f - t) * 6.f;
		return p;
	};

	const float q{l < 0.5f ? l * (1.f + s) : l + s - l * s};
	const float p{2.f * l - q};
	return {
		clamp(hue_to_rgb(p, q, h + 1.f / 3.f), 0.f, 1.f),
		clamp(hue_to_rgb(p, q, h), 0.f, 1.f),
		clamp(hue_to_rgb(p, q, h - 1.f / 3.f), 0.f, 1.f),
		clamp(a, 0.f, 1.f),
	};
}

[[nodiscard]] AdaptivePalette extract_palette(const Image::Pixels& p) {
	const int w{p.width_};
	const int h{p.height_};
	if(w <= 0 || h <= 0 || p.rgba_.size() < static_cast<size_t>(w) * static_cast<size_t>(h) * 4)
		return {};

	const int step{max(1, min(w, h) / 48)};
	double    sum_r{0.0}, sum_g{0.0}, sum_b{0.0}, total_w{0.0};
	float     best_score{-1.f};
	Hsl       best_hsl{0.f, 0.f, 0.8f};

	for(int y{0}; y < h; y += step) {
		const float ny{static_cast<float>(y) / static_cast<float>(h)};
		for(int x{0}; x < w; x += step) {
			const float  nx{static_cast<float>(x) / static_cast<float>(w)};
			const size_t idx{(static_cast<size_t>(y) * static_cast<size_t>(w) + static_cast<size_t>(x)) * 4};
			const float  a{static_cast<float>(p.rgba_[idx + 3]) / 255.f};
			if(a < 0.25f)
				continue;

			const float r{static_cast<float>(p.rgba_[idx]) / 255.f};
			const float g{static_cast<float>(p.rgba_[idx + 1]) / 255.f};
			const float b{static_cast<float>(p.rgba_[idx + 2]) / 255.f};
			const Hsl   hsl{rgb_to_hsl(r, g, b)};

			// Border/outer pixels define the card backdrop; center pixels often contain faces/subjects
			const bool   is_border{nx < 0.22f || nx > 0.78f || ny < 0.22f};
			const double edge_boost{is_border ? 3.2 : 0.6};
			const double chroma_boost{1.0 + static_cast<double>(hsl.s_) * 2.2};
			const double weight{static_cast<double>(a) * edge_boost * chroma_boost};

			sum_r += static_cast<double>(r) * weight;
			sum_g += static_cast<double>(g) * weight;
			sum_b += static_cast<double>(b) * weight;
			total_w += weight;

			// Score vibrant mid-to-bright pixels for the button/progress accent
			if(hsl.l_ > 0.16f && hsl.l_ < 0.92f) {
				const float lum_bell{1.f - abs(hsl.l_ - 0.58f) * 1.3f};
				const float score{hsl.s_ * 2.2f + max(0.f, lum_bell) * 0.45f};
				if(score > best_score) {
					best_score = score;
					best_hsl   = hsl;
				}
			}
		}
	}

	if(total_w <= 0.0)
		return {};

	const float avg_r{static_cast<float>(sum_r / total_w)};
	const float avg_g{static_cast<float>(sum_g / total_w)};
	const float avg_b{static_cast<float>(sum_b / total_w)};
	Hsl         bg_hsl{rgb_to_hsl(avg_r, avg_g, avg_b)};

	// Rich saturated backdrop matching Android Spotify's MediaStyle palette
	
	const float bg_sat{bg_hsl.s_ > 0.06f ? clamp(bg_hsl.s_ * 1.45f, 0.45f, 0.85f) : 0.04f};
	const float bg_lum{clamp(bg_hsl.l_ * 0.72f, 0.22f, 0.36f)};
	const Color bg_col{hsl_to_rgb(bg_hsl.h_, bg_sat, bg_lum, 0.96f)};

	// Soft creamy/pastel accent for icons, active progress bar, and live visualizer
	const bool  is_chromatic{best_hsl.s_ > 0.10f};
	const float acc_hue{is_chromatic ? best_hsl.h_ : bg_hsl.h_};
	const float acc_sat{is_chromatic ? clamp(best_hsl.s_ * 0.85f, 0.42f, 0.82f) : 0.04f};
	const float acc_lum{is_chromatic ? 0.84f : 0.92f};
	const Color accent_col{hsl_to_rgb(acc_hue, acc_sat, acc_lum, 1.f)};

	const Color subtext_col{hsl_to_rgb(acc_hue, acc_sat * 0.25f, 0.84f, 0.90f)};
	const Color track_col{hsl_to_rgb(acc_hue, acc_sat * 0.35f, 0.72f, 0.28f)};
	const Color bar_paused_col{hsl_to_rgb(acc_hue, acc_sat * 0.40f, 0.62f, 0.50f)};

	return AdaptivePalette{
		.bg_          = bg_col,
		.accent_      = accent_col,
		.subtext_     = subtext_col,
		.track_       = track_col,
		.bar_playing_ = accent_col,
		.bar_paused_  = bar_paused_col,
	};
}

void animate_rgba(Handle h, const Color& c, const Timing& t) {
	if(!h)
		return;
	context->animate(Object::TAnimDesc{.h_ = h, .to_ = c[0], .t_ = t, .delay_ = 0.f, .p_ = Prop::ColorR});
	context->animate(Object::TAnimDesc{.h_ = h, .to_ = c[1], .t_ = t, .delay_ = 0.f, .p_ = Prop::ColorG});
	context->animate(Object::TAnimDesc{.h_ = h, .to_ = c[2], .t_ = t, .delay_ = 0.f, .p_ = Prop::ColorB});
	context->animate(Object::TAnimDesc{.h_ = h, .to_ = c[3], .t_ = t, .delay_ = 0.f, .p_ = Prop::ColorA});
}

void apply_palette(const AdaptivePalette& next, bool animated) {
	palette = next;
	if(!animated) {
		context->rect(n.tint_).set_color(palette.bg_);
		context->rect(n.track_).set_color(palette.track_);
		context->rect(n.fill_).set_color(palette.accent_);
		context->rect(n.thumb_).set_color(palette.accent_);
		context->text(n.artist_).set_color(palette.subtext_);
		context->text(n.time_l_).set_color(palette.subtext_);
		context->text(n.time_r_).set_color(palette.subtext_);
		for(const Handle icon :
			{n.prev_icon_, n.play_icon_, n.pause_icon_, n.next_icon_, n.heart_outline_, n.heart_fill_})
			if(icon)
				context->text(icon).set_color(palette.accent_);
		return;
	}

	animate_rgba(n.tint_, palette.bg_, k_color_fade);
	animate_rgba(n.track_, palette.track_, k_color_fade);
	animate_rgba(n.fill_, palette.accent_, k_color_fade);
	animate_rgba(n.thumb_, palette.accent_, k_color_fade);
	animate_rgba(n.artist_, palette.subtext_, k_color_fade);
	animate_rgba(n.time_l_, palette.subtext_, k_color_fade);
	animate_rgba(n.time_r_, palette.subtext_, k_color_fade);
	for(const Handle icon :
		{n.prev_icon_, n.play_icon_, n.pause_icon_, n.next_icon_, n.heart_outline_, n.heart_fill_})
		animate_rgba(icon, palette.accent_, k_color_fade);
}

void set_text_cached(Handle h, string& cache, const string& s) {
	if(cache == s)
		return;
	cache = s;
	context->text(h).set_text(s);
}

[[nodiscard]] string format_time(milliseconds t) {
	const auto total{max<long long>(0, duration_cast<seconds>(t).count())};
	const auto h{total / 3600};
	const auto m{total / 60 % 60};
	const auto s{total % 60};
	return h > 0 ? format("{}:{:02}:{:02}", h, m, s) : format("{}:{:02}", m, s);
}

[[nodiscard]] float paused_level(int i) {
	constexpr array<float, k_bar_count> k_levels{0.34f, 0.58f, 0.82f, 0.58f, 0.34f};
	return k_levels[static_cast<size_t>(i)];
}

static_assert(k_bar_count <= SysInfo::Spectrum::k_bands, "one spectrum band per bar");

void set_bars(bool should_use_playing) {
	const auto levels{SysInfo::Spectrum::get_levels()};
	for(int i{0}; i < k_bar_count; ++i) {
		const Handle bar{n.bars_[static_cast<size_t>(i)]};
		const float  level{should_use_playing ? levels[static_cast<size_t>(i)] : paused_level(i)};
		context->set_size(bar, k_bar_w, k_bar_min_h + (k_bar_max_h - k_bar_min_h) * level);
		context->rect(bar).set_color(should_use_playing ? palette.bar_playing_ : palette.bar_paused_);
	}
}

void fit_time_boxes(const string& longest) {
	string shape{longest};
	for(char& ch : shape)
		if(ch >= '0' && ch <= '9')
			ch = '0';
	if(shape == shown_time_shape)
		return;
	shown_time_shape = shape;

	float w{0.f};
	for(char d{'0'}; d <= '9'; ++d) {
		string sample{shape};
		for(char& ch : sample)
			if(ch == '0')
				ch = d;
		const Text::Bitmap b{Text::draw(sample, time_font, 1.f)};
		w = max({w, static_cast<float>(b.width_), b.advance_x_});
	}
	w = ceil(w) + 1.f;

	context->set_size(n.time_l_box_, w, context->get_frame(n.time_l_box_).height_);
	context->set_size(n.time_r_box_, w, context->get_frame(n.time_r_box_).height_);
}

void update_progress() {
	const auto*  s{Media::get_state()};
	milliseconds pos{}, len{};
	if(s && s->has_player_) {
		pos = predicted_playing == false ? predicted_position : Media::get_position();
		len = s->duration_.value_or(milliseconds{});
	}

	const float live_fraction{
		len.count() > 0 ? clamp(static_cast<float>(pos.count()) / static_cast<float>(len.count()), 0.f, 1.f) : 0.f};
	const float fraction{is_scrubbing ? scrub_fraction : live_fraction};
	const auto  shown_pos{is_scrubbing ? milliseconds{llround(static_cast<double>(len.count()) * fraction)} : pos};

	const string total{format_time(len)};
	fit_time_boxes(format_time(max(shown_pos, len)));
	set_text_cached(n.time_l_, shown_time_l, format_time(shown_pos));
	set_text_cached(n.time_r_, shown_time_r, total);

	context->set_grow(n.fill_, Object::Axis::Horizontal, {.weight_ = fraction});
	context->set_grow(n.fill_rest_, Object::Axis::Horizontal, {.weight_ = 1.f - fraction});

	const float track_w{k_content_w};
	const float thumb_x{clamp(track_w * fraction - k_thumb_size * 0.5f, 0.f, track_w - k_thumb_size)};
	context->set_pos(n.thumb_, thumb_x, 3.f);
}

void schedule_tick();

void on_tick() {
	ticker = {};
	if(!is_running || !is_playing) {
		Widgets::hold_spectrum(is_holding_spectrum, false);
		return;
	}

	set_bars(true);
	update_progress();

	Island::request_redraw(true);
	schedule_tick();
}

void schedule_tick() {
	const bool should_tick{is_running && is_playing};
	Widgets::hold_spectrum(is_holding_spectrum, should_tick);
	if(!should_tick || Timer::is_pending(ticker))
		return;
	ticker = Api::push_event(duration_cast<microseconds>(k_tick), on_tick, 0);
}

void set_enabled(Handle button, bool is_enabled) {
	context->set_opacity(button, is_enabled ? 1.f : k_dim_opacity);
}

// ---- Favorite (Spotify Liked Songs) ------------------------------------------

[[nodiscard]] string get_current_spotify_uri() {
	const auto* s{Media::get_state()};
	if(!s || !s->has_player_)
		return {};
	return SpotifyBridge::track_uri_from_mpris(s->service_, s->track_id_, s->media_url_);
}

[[nodiscard]] bool is_spotify_player() {
	const auto* s{Media::get_state()};
	return s && s->has_player_ && SpotifyBridge::is_spotify_service(s->service_);
}

void set_heart_scale(Handle h, float scale) {
	const float sz{k_heart_size * scale};
	const float off{(k_heart_size - sz) * 0.5f};
	for(const Prop p : {Prop::X, Prop::Y, Prop::W, Prop::H})
		context->cancel_animation(h, p);
	context->set_pos(h, off, off);
	context->set_size(h, sz, sz);
}

void animate_heart_scale(Handle h, float scale, float ms, float delay, AnimCallback done = {}) {
	const float  sz{k_heart_size * scale};
	const float  off{(k_heart_size - sz) * 0.5f};
	const Timing t{ms, Ease::InOutQuad};
	context->animate(Object::TAnimDesc{.h_ = h, .to_ = off, .t_ = t, .delay_ = delay, .p_ = Prop::X});
	context->animate(Object::TAnimDesc{.h_ = h, .to_ = off, .t_ = t, .delay_ = delay, .p_ = Prop::Y});
	context->animate(Object::TAnimDesc{.h_ = h, .to_ = sz, .t_ = t, .delay_ = delay, .p_ = Prop::W});
	context->animate(
		Object::TAnimDesc{.h_ = h, .to_ = sz, .t_ = t, .delay_ = delay, .p_ = Prop::H, .on_done_ = std::move(done)});
}

void settle_heart(bool is_liked) {
	for(const Handle h : {n.heart_outline_, n.heart_fill_}) {
		context->cancel_animation(h, Prop::Opacity);
		set_heart_scale(h, 1.f);
	}
	context->set_opacity(n.heart_outline_, is_liked ? 0.f : 1.f);
	context->set_opacity(n.heart_fill_, is_liked ? 1.f : 0.f);
}

// Same choreography as the original FavoriteHeart.qml: the outline pulses
// 100% -> 90% -> 100% while the fill grows in from 50% (or shrinks out).
void play_heart(bool is_liked) {
	settle_heart(!is_liked);
	context->set_opacity(n.heart_outline_, 1.f);
	animate_heart_scale(n.heart_outline_,
		0.9f,
		167.f,
		0.f,
		[] {
			if(is_running)
				animate_heart_scale(n.heart_outline_, 1.f, 166.f, 0.f);
		});

	const auto done = [is_liked] {
		if(is_running)
			settle_heart(is_liked);
	};
	if(is_liked) {
		set_heart_scale(n.heart_fill_, 0.5f);
		context->set_opacity(n.heart_fill_, 0.f);
		animate_heart_scale(n.heart_fill_, 1.f, 267.f, 66.f, done);
		context->animate(Object::TAnimDesc{.h_ = n.heart_fill_,
			.to_                               = 1.f,
			.t_                                = {167.f, Ease::Linear},
			.delay_                            = 66.f,
			.p_                                = Prop::Opacity});
	} else {
		context->set_opacity(n.heart_fill_, 1.f);
		animate_heart_scale(n.heart_fill_, 0.5f, 267.f, 0.f);
		context->animate(Object::TAnimDesc{.h_ = n.heart_fill_,
			.to_                               = 0.f,
			.t_                                = {167.f, Ease::Linear},
			.delay_                            = 100.f,
			.p_                                = Prop::Opacity,
			.on_done_                          = done});
	}
}

void refresh_favorite() {
	const bool is_visible{is_spotify_player()};
	context->set_visible(n.fav_, is_visible);
	if(!is_visible) {
		shown_fav_uri.clear();
		return;
	}

	const string uri{get_current_spotify_uri()};
	const auto&  b{SpotifyBridge::get_state()};
	const bool   is_available{b.is_connected_ && b.is_known_ && !uri.empty() && b.track_uri_ == uri};
	const bool   is_liked{is_available && b.is_liked_};
	set_enabled(n.fav_, is_available && !b.is_busy_);

	if(uri != shown_fav_uri) {
		// new track: show its state without animating
		settle_heart(is_liked);
	} else if(is_liked != is_shown_liked) {
		if(is_available)
			play_heart(is_liked);
		else
			settle_heart(is_liked);
	}
	shown_fav_uri  = uri;
	is_shown_liked = is_liked;
}

void on_bridge() {
	if(!is_running)
		return;
	refresh_favorite();
	Island::request_redraw(true);
}

void toggle_favorite() {
	const string uri{get_current_spotify_uri()};
	const auto&  b{SpotifyBridge::get_state()};
	if(b.is_connected_ && b.is_known_ && !b.is_busy_ && b.track_uri_ == uri)
		SpotifyBridge::set_favorite(uri, !b.is_liked_);
}

void pop_in(Handle icon);

void refresh();

void clear_prediction() {
	predicted_playing.reset();
	Api::cancel_event(predict_timer);
	predict_timer = {};
}

void on_predict_timeout() {
	predict_timer = {};
	if(!is_running || !predicted_playing)
		return;
	predicted_playing.reset(); // never confirmed: show what the player says
	refresh();
	Island::request_redraw(true);
}

void toggle_play() {
	const auto* s{Media::get_state()};
	if(!s || !s->has_player_)
		return;
	const bool  is_from{predicted_playing.value_or(s->playback_ == LyricsMpris::Playback::Playing)};
	const auto& caps{s->capabilities_};
	if(!caps.can_control_ || !(is_from ? caps.can_pause_ : caps.can_play_))
		return; // the player would refuse; don't fake a state change
	Media::play_pause();
	predicted_playing  = !is_from;
	predicted_position = Media::get_position();
	Api::cancel_event(predict_timer);
	predict_timer = Api::push_event(duration_cast<microseconds>(k_predict_timeout), on_predict_timeout, 0);
	refresh();
}

void refresh() {
	const auto* s{Media::get_state()};
	const bool  has_player{s && s->has_player_};
	const bool  is_actual{has_player && s->playback_ == LyricsMpris::Playback::Playing};
	if(predicted_playing && (*predicted_playing == is_actual || !has_player))
		clear_prediction(); // confirmed (or the player went away)
	const bool is_now_playing{predicted_playing.value_or(is_actual)};

	string artists;
	if(has_player) {
		for(const auto& a : s->artists_) {
			if(!artists.empty())
				artists += ", ";
			artists += a;
		}
	}
	set_text_cached(n.title_, shown_title, has_player && !s->title_.empty() ? s->title_ : string{"Not Playing"});
	set_text_cached(n.artist_, shown_artist, artists);

	const LyricsMpris::Capabilities caps{has_player ? s->capabilities_ : LyricsMpris::Capabilities{}};
	set_enabled(n.prev_, caps.can_control_ && caps.can_previous_);
	set_enabled(n.play_, caps.can_control_ && (caps.can_play_ || caps.can_pause_));
	set_enabled(n.next_, caps.can_control_ && caps.can_next_);

	if(is_now_playing != is_shown_pause) {
		is_shown_pause = is_now_playing;
		const Handle in{is_now_playing ? n.pause_icon_ : n.play_icon_};
		const Handle out{is_now_playing ? n.play_icon_ : n.pause_icon_};
		context->set_visible(out, false);
		context->set_visible(in, true);
		pop_in(in);
	}

	update_progress();
	refresh_favorite();

	if(is_now_playing != is_playing) {
		is_playing = is_now_playing;
		if(!is_playing)
			set_bars(false);
	}
	schedule_tick();
}

void refresh_artwork(bool animated = true) {
	const Image::Pixels* const p{Media::get_artwork()};
	context->set_visible(n.art_, p != nullptr);
	if(!p || p->width_ <= 0 || p->height_ <= 0) {
		apply_palette(AdaptivePalette{}, animated);
		set_bars(is_playing);
		return;
	}

	apply_palette(extract_palette(*p), animated);
	set_bars(is_playing);

	// Pure center-crop UV (no extra zoom so portraits keep natural headroom)
	const float src_aspect{static_cast<float>(p->width_) / static_cast<float>(p->height_)};
	const float dst_aspect{k_art_w / k_art_h};
	UvRect      uv{};
	if(src_aspect > dst_aspect) {
		const float keep{dst_aspect / src_aspect};
		uv.u0_ = (1.f - keep) * 0.5f;
		uv.u1_ = 1.f - uv.u0_;
	} else {
		const float keep{src_aspect / dst_aspect};
		uv.v0_ = (1.f - keep) * 0.22f;
		uv.v1_ = uv.v0_ + keep;
	}

	// Bake a smooth horizontal alpha fade across the visible UV span (0% on left -> 85% on right)
	const size_t w{static_cast<size_t>(p->width_)};
	const size_t h{static_cast<size_t>(p->height_)};
	vector<uint8_t> faded(p->rgba_.begin(), p->rgba_.end());
	const float     u_span{max(0.001f, uv.u1_ - uv.u0_)};

	for(size_t x{0}; x < w; ++x) {
		const float u{(static_cast<float>(x) + 0.5f) / static_cast<float>(w)};
		const float rel{clamp((u - uv.u0_) / u_span, 0.f, 1.f)};
		// Fade in over the left 68% of the cover art, holding 85% opacity on the far right
		const float t{clamp(rel / 0.68f, 0.f, 1.f)};
		const float fade{(t * t * (3.f - 2.f * t)) * 0.85f};
		const auto  a_scale{static_cast<uint32_t>(fade * 256.f)};
		for(size_t y{0}; y < h; ++y) {
			uint8_t& a{faded[(y * w + x) * 4 + 3]};
			a = static_cast<uint8_t>((static_cast<uint32_t>(a) * a_scale) >> 8);
		}
	}

	context->image(n.art_)
		.set_uv(uv)
		.set_pixels(p->width_, p->height_, Texture::Format::RGBA8, faded);
}

void on_media(Media::Update u) {
	if(!is_running)
		return;
	bool is_shown{false}; // lyrics-only updates are not displayed here: no frame for them
	if(Media::has_flag(u, Media::Update::State)) {
		refresh();
		is_shown = true;
	}
	if(Media::has_flag(u, Media::Update::Artwork)) {
		refresh_artwork();
		is_shown = true;
	}
	if(is_shown)
		Island::request_redraw(true);
}

// ---- Buttons ----------------------------------------------------------------

void animate_tone(Handle icon, float tone, const Timing& t) {
	const array<Prop, 3> props{Prop::ColorR, Prop::ColorG, Prop::ColorB};
	for(size_t i{0}; i < 3; ++i)
		context->animate(
			Object::TAnimDesc{.h_ = icon, .to_ = palette.accent_[i] * tone, .t_ = t, .delay_ = 0, .p_ = props[i]});
}

[[nodiscard]] const IconBase* base_of(Handle h) {
	for(size_t i{0}; i < icon_count; ++i)
		if(icon_base[i].h_ == h)
			return &icon_base[i];
	return nullptr;
}

// Scales a glyph about its center. Layout-placed icons only change size (their
// row re-centers them); the hearts sit in a fixed box, so they move too.
void spring_icon_scale(Handle icon, float s, const Spring& sp) {
	if(icon == n.heart_outline_ || icon == n.heart_fill_) {
		const float sz{k_heart_size * s}, off{(k_heart_size - sz) * 0.5f};
		context->animate(Object::SAnimDesc{.h_ = icon, .to_ = off, .s_ = sp, .delay_ = 0, .p_ = Prop::X});
		context->animate(Object::SAnimDesc{.h_ = icon, .to_ = off, .s_ = sp, .delay_ = 0, .p_ = Prop::Y});
		context->animate(Object::SAnimDesc{.h_ = icon, .to_ = sz, .s_ = sp, .delay_ = 0, .p_ = Prop::W});
		context->animate(Object::SAnimDesc{.h_ = icon, .to_ = sz, .s_ = sp, .delay_ = 0, .p_ = Prop::H});
		return;
	}
	if(const IconBase* b{base_of(icon)}) {
		context->animate(Object::SAnimDesc{.h_ = icon, .to_ = b->w_ * s, .s_ = sp, .delay_ = 0, .p_ = Prop::W});
		context->animate(Object::SAnimDesc{.h_ = icon, .to_ = b->hgt_ * s, .s_ = sp, .delay_ = 0, .p_ = Prop::H});
	}
}

// Play <-> pause swap: the incoming glyph pops in from 70% and fades up.
void pop_in(Handle icon) {
	if(const IconBase* b{base_of(icon)}) {
		context->cancel_animation(icon, Prop::W);
		context->cancel_animation(icon, Prop::H);
		context->set_size(icon, b->w_ * 0.7f, b->hgt_ * 0.7f);
	}
	context->set_opacity(icon, 0.f);
	context->animate(
		Object::TAnimDesc{.h_ = icon, .to_ = 1.f, .t_ = {160.f, Ease::OutCubic}, .delay_ = 0, .p_ = Prop::Opacity});
	spring_icon_scale(icon, 1.f, k_release_spring);
}

void set_pressed(Handle button, bool is_pressed) {
	array<Handle, 2> icons{};
	if(button == n.prev_)
		icons = {n.prev_icon_, {}};
	else if(button == n.next_)
		icons = {n.next_icon_, {}};
	else if(button == n.play_)
		icons = {n.play_icon_, n.pause_icon_};
	else if(button == n.fav_)
		icons = {n.heart_outline_, n.heart_fill_};
	else
		return;

	const Timing tone{is_pressed ? 90.f : 300.f, Ease::OutCubic};
	for(const Handle icon : icons) {
		if(!icon)
			continue;
		animate_tone(icon, is_pressed ? k_pressed_tone : 1.f, tone);
		spring_icon_scale(icon, is_pressed ? k_pressed_size : 1.f, is_pressed ? k_press_spring : k_release_spring);
	}
}

[[nodiscard]] float pointer_to_fraction(float surface_x) {
	const Frame f{context->get_absolute_frame(n.bar_wrap_)};
	const float w{max(1.f, f.width_)};
	return clamp((surface_x - f.x_) / w, 0.f, 1.f);
}

void commit_scrub() {
	if(!is_scrubbing)
		return;
	is_scrubbing = false;
	const auto* s{Media::get_state()};
	if(!s || !s->has_player_ || !s->duration_ || s->duration_->count() <= 0 || !s->capabilities_.can_control_)
		return;

	const auto target{milliseconds{llround(static_cast<double>(s->duration_->count()) * scrub_fraction)}};
	if(predicted_playing == false)
		predicted_position = target;
	Media::set_position(target);
	update_progress();
	Island::request_redraw(true);
}

void on_progress(const Object::Event& e) {
	switch(e.type_) {
		case Object::EventType::HoverEnter:
			Wayland::set_pointer_hand(true);
			break;
		case Object::EventType::HoverLeave:
			if(!is_scrubbing)
				Wayland::set_pointer_hand(false);
			break;
		case Object::EventType::Press:
			if(e.button_ != Object::Button::Left)
				break;
			is_scrubbing   = true;
			scrub_fraction = pointer_to_fraction(e.x_);
			update_progress();
			Island::request_redraw(true);
			break;
		case Object::EventType::DragStart:
		case Object::EventType::Drag:
			if(!is_scrubbing)
				break;
			scrub_fraction = pointer_to_fraction(e.x_);
			update_progress();
			Island::request_redraw(true);
			break;
		case Object::EventType::Release:
		case Object::EventType::DragEnd:
			commit_scrub();
			Wayland::set_pointer_hand(context->get_hovered() == n.bar_wrap_);
			break;
		default:
			break;
	}
}

void on_button(const Object::Event& e) {
	switch(e.type_) {
		case Object::EventType::Press:
			set_pressed(e.target_, true);
			break;
		case Object::EventType::Release:
			set_pressed(e.target_, false);
			break;
		case Object::EventType::Click:
			if(e.button_ != Object::Button::Left)
				break;
			if(e.target_ == n.prev_)
				Media::previous();
			else if(e.target_ == n.play_)
				toggle_play();
			else if(e.target_ == n.next_)
				Media::next();
			else if(e.target_ == n.fav_)
				toggle_favorite();
			break;
		case Object::EventType::HoverEnter:
			Wayland::set_pointer_hand(true);
			break;
		case Object::EventType::HoverLeave:
			Wayland::set_pointer_hand(false);
			break;
		default:
			break;
	}
}

// ---- Icons ------------------------------------------------------------------

struct V2 {
	float x_{};
	float y_{};
};

[[nodiscard]] V2 operator-(V2 a, V2 b) {
	return {a.x_ - b.x_, a.y_ - b.y_};
}

[[nodiscard]] V2 operator+(V2 a, V2 b) {
	return {a.x_ + b.x_, a.y_ + b.y_};
}

[[nodiscard]] V2 operator*(V2 a, float k) {
	return {a.x_ * k, a.y_ * k};
}

[[nodiscard]] float dot(V2 a, V2 b) {
	return a.x_ * b.x_ + a.y_ * b.y_;
}

[[nodiscard]] float cross(V2 a, V2 b) {
	return a.x_ * b.y_ - a.y_ * b.x_;
}

[[nodiscard]] float len(V2 a) {
	return sqrt(dot(a, a));
}

// Exact signed distance to a triangle (negative inside).
[[nodiscard]] float sd_triangle(V2 p, V2 a, V2 b, V2 c) {
	const V2    e0{b - a}, e1{c - b}, e2{a - c};
	const V2    v0{p - a}, v1{p - b}, v2{p - c};
	const V2    q0{v0 - e0 * clamp(dot(v0, e0) / dot(e0, e0), 0.f, 1.f)};
	const V2    q1{v1 - e1 * clamp(dot(v1, e1) / dot(e1, e1), 0.f, 1.f)};
	const V2    q2{v2 - e2 * clamp(dot(v2, e2) / dot(e2, e2), 0.f, 1.f)};
	const float s{cross(e0, e2) > 0.f ? 1.f : -1.f};
	const float d{min({dot(q0, q0), dot(q1, q1), dot(q2, q2)})};
	const float w{min({s * cross(v0, e0), s * cross(v1, e1), s * cross(v2, e2)})};
	return -sqrt(d) * (w > 0.f ? 1.f : -1.f);
}

// Triangle with corner radius r whose outer silhouette still spans a, b, c.
[[nodiscard]] float sd_round_triangle(V2 p, V2 a, V2 b, V2 c, float r) {
	const float la{len(c - b)}, lb{len(a - c)}, lc{len(b - a)};
	const float per{la + lb + lc};
	const V2    in{(a * la + b * lb + c * lc) * (1.f / per)};
	const float in_r{abs(cross(b - a, c - a)) / per};
	const float k{max(in_r - r, 0.f) / in_r};
	const auto  shrink = [&](V2 v) { return in + (v - in) * k; };
	return sd_triangle(p, shrink(a), shrink(b), shrink(c)) - r;
}

[[nodiscard]] float sd_round_rect(V2 p, V2 origin, V2 size, float r) {
	const V2 half{size * 0.5f};
	const V2 d{p - (origin + half)};
	const V2 q{abs(d.x_) - half.x_ + r, abs(d.y_) - half.y_ + r};
	return len({max(q.x_, 0.f), max(q.y_, 0.f)}) + min(max(q.x_, q.y_), 0.f) - r;
}

// Coverage mask (R8) of `sdf` over a w x h logical box, at the output scale.
[[nodiscard]] Texture
rasterize(float scale, float sub_x, float sub_y, float w, float h, const function<float(V2)>& sdf) {
	scale = max(scale, 1.f);
	const int pw{static_cast<int>(ceil(w * scale + sub_x))};
	const int ph{static_cast<int>(ceil(h * scale + sub_y))};

	PageVector<uint8_t> px(static_cast<size_t>(pw) * static_cast<size_t>(ph));
	for(int y{0}; y < ph; ++y)
		for(int x{0}; x < pw; ++x) {
			const V2 p{(static_cast<float>(x) + 0.5f - sub_x) / scale, (static_cast<float>(y) + 0.5f - sub_y) / scale};
			const float d{sdf(p) * scale}; // in physical pixels
			const float coverage{clamp(0.5f - d, 0.f, 1.f)};
			px[static_cast<size_t>(y) * static_cast<size_t>(pw) + static_cast<size_t>(x)] =
				static_cast<uint8_t>(lround(coverage * 255.f));
		}

	Texture tex{};
	tex.upload(pw, ph, Texture::Format::R8, px);
	tex.set_scale(scale);
	return tex;
}

constexpr float k_aa{1.f};

enum class Glyph : uint8_t {
	Play,
	Pause,
	Forward,
	Backward,
	Heart,
	HeartFilled,
	MusicNote,
};

// Heart in unit space: tip at the origin, lobes up to y ~= 1.1, |x| <= ~0.6 (Inigo Quilez).
[[nodiscard]] float sd_heart(V2 p) {
	p.x_ = abs(p.x_);
	if(p.y_ + p.x_ > 1.f)
		return len(p - V2{0.25f, 0.75f}) - numbers::sqrt2_v<float> / 4.f;
	const float t{0.5f * max(p.x_ + p.y_, 0.f)};
	const V2    a{p - V2{0.f, 1.f}};
	const V2    b{p - V2{t, t}};
	return sqrt(min(dot(a, a), dot(b, b))) * (p.x_ - p.y_ > 0.f ? 1.f : -1.f);
}

[[nodiscard]] float sd_segment(V2 p, V2 a, V2 b) {
	const V2    pa{p - a}, ba{b - a};
	const float h{clamp(dot(pa, ba) / dot(ba, ba), 0.f, 1.f)};
	return len(pa - ba * h);
}

[[nodiscard]] Texture make_glyph(Glyph g, float scale, float sub_x, float sub_y) {
	switch(g) {
		case Glyph::Play: {
			constexpr float k_height{22.f * k_icon_scale};
			constexpr float k_width{k_height * 0.88f};
			constexpr float k_radius{2.6f * k_icon_scale};
			constexpr float k_nudge{2.f * k_icon_scale};
			constexpr float k_x0{k_aa + k_nudge};
			return rasterize(scale,
				sub_x,
				sub_y,
				k_width + k_nudge + 2 * k_aa,
				k_height + 2 * k_aa,
				[=](V2 p) {
					return sd_round_triangle(p,
						{k_x0, k_aa},
						{k_x0, k_aa + k_height},
						{k_x0 + k_width, k_aa + k_height * 0.5f},
						k_radius);
				});
		}
		case Glyph::Pause: {
			constexpr float k_height{21.f * k_icon_scale};
			constexpr float k_bar{6.f * k_icon_scale};
			constexpr float k_gap{6.f * k_icon_scale};
			constexpr float k_radius{1.8f * k_icon_scale};
			return rasterize(scale,
				sub_x,
				sub_y,
				2 * k_bar + k_gap + 2 * k_aa,
				k_height + 2 * k_aa,
				[=](V2 p) {
					return min(sd_round_rect(p, {k_aa, k_aa}, {k_bar, k_height}, k_radius),
						sd_round_rect(p, {k_aa + k_bar + k_gap, k_aa}, {k_bar, k_height}, k_radius));
				});
		}
		case Glyph::Forward:
		case Glyph::Backward: {
			constexpr float k_height{16.f * k_icon_scale};
			constexpr float k_width{15.f * k_icon_scale};
			constexpr float k_step{k_width - 2.5f * k_icon_scale};
			constexpr float k_radius{2.f * k_icon_scale};
			constexpr float k_total{k_step + k_width};
			const bool      is_flipped{g == Glyph::Backward};
			return rasterize(scale,
				sub_x,
				sub_y,
				k_total + 2 * k_aa,
				k_height + 2 * k_aa,
				[=](V2 p) {
					if(is_flipped)
						p.x_ = k_total + 2 * k_aa - p.x_;
					float d{1e9f};
					for(const float x_pos : {k_aa, k_aa + k_step})
						d = min(d,
							sd_round_triangle(p,
								{x_pos, k_aa},
								{x_pos, k_aa + k_height},
								{x_pos + k_width, k_aa + k_height * 0.5f},
								k_radius));
					return d;
				});
		}
		case Glyph::Heart:
		case Glyph::HeartFilled: {
			// 20 x ~18.3 heart centered in the 24 box, tip slightly rounded; the
			// outline is a 2px stroke inside the filled silhouette so both match.
			constexpr float k_width{20.f * k_icon_scale};
			constexpr float k_radius{1.f * k_icon_scale};
			constexpr float k_stroke{2.f * k_icon_scale};
			constexpr float k_factor{(k_width - 2 * k_radius) / 1.2071f};
			constexpr float k_height{1.1036f * k_factor + 2 * k_radius};
			constexpr float k_bottom{(k_heart_size + k_height) * 0.5f - k_radius};
			const bool      is_filled{g == Glyph::HeartFilled};
			return rasterize(scale,
				sub_x,
				sub_y,
				k_heart_size,
				k_heart_size,
				[=](V2 p) {
					const float d{
						sd_heart({(p.x_ - k_heart_size * 0.5f) / k_factor, (k_bottom - p.y_) / k_factor}) * k_factor -
						k_radius};
					return is_filled ? d : abs(d + k_stroke * 0.5f) - k_stroke * 0.5f;
				});
		}
		case Glyph::MusicNote: {
			constexpr float k_size{26.f};
			return rasterize(scale,
				sub_x,
				sub_y,
				k_size + 2 * k_aa,
				k_size + 2 * k_aa,
				[=](V2 p) {
					const V2 o{k_aa, k_aa};
					// Two tilted note heads
					const V2    d1{p - (o + V2{5.5f, 20.5f})};
					const V2    d2{p - (o + V2{18.5f, 18.0f})};
					const float h1{len({d1.x_ * 0.85f, d1.y_ * 1.15f}) - 3.6f};
					const float h2{len({d2.x_ * 0.85f, d2.y_ * 1.15f}) - 3.6f};
					// Vertical stems
					const float s1{sd_segment(p, o + V2{8.6f, 20.0f}, o + V2{8.6f, 5.5f}) - 1.35f};
					const float s2{sd_segment(p, o + V2{21.6f, 17.5f}, o + V2{21.6f, 3.0f}) - 1.35f};
					// Slanted top beam
					const float beam{sd_segment(p, o + V2{8.6f, 5.5f}, o + V2{21.6f, 3.0f}) - 2.1f};
					return min({h1, h2, s1, s2, beam});
				});
		}
	}
	return {};
}

// ---- Construction -----------------------------------------------------------

Object::LayoutData row(float spacing,
	Object::Alignment        align   = Object::Alignment::Center,
	Object::Justify          justify = Object::Justify::Start) {
	Object::LayoutData l{};
	l.dir_     = Object::Direction::Row;
	l.spacing_ = spacing;
	l.align_   = align;
	l.justify_ = justify;
	return l;
}

Handle make_button(Handle parent) {
	const Handle b{context->create_group(parent,
		Frame{
			.x_      = 0.f,
			.y_      = 0.f,
			.width_  = k_button_w,
			.height_ = k_controls_h,
		})};
	context->set_size_mode(b, Object::Axis::Horizontal, Object::SizeMode::Fixed);
	context->set_size_mode(b, Object::Axis::Vertical, Object::SizeMode::Fixed);
	context->set_layout(b, row(0.f, Object::Alignment::Center, Object::Justify::Center));
	context->on(b,
		Object::EventType::Press | Object::EventType::Release | Object::EventType::Click |
			Object::EventType::HoverEnter | Object::EventType::HoverLeave,
		on_button);
	return b;
}

Handle make_icon(Handle parent, Glyph glyph) {
	const Handle t{context->create_text(parent, {})};
	// Redrawn by the scene when the output scale changes, so edges stay crisp.
	context->text(t)
		.set_color(palette.accent_)

		.set_raster(
			[](float scale, float sub_x, float sub_y, uintptr_t g) {
				return make_glyph(static_cast<Glyph>(g), scale, sub_x, sub_y);
			},
			static_cast<uintptr_t>(glyph));
	// Fixed at the glyph's natural size so press / pop animations can scale it.
	const float w{context->text(t).get_texture_width()}, h{context->text(t).get_texture_height()};
	context->set_size_mode(t, Object::Axis::Horizontal, Object::SizeMode::Fixed);
	context->set_size_mode(t, Object::Axis::Vertical, Object::SizeMode::Fixed);
	context->set_size(t, w, h);
	if(icon_count < icon_base.size())
		icon_base[icon_count++] = {t, w, h};
	return t;
}

void build(const MusicPlayerView::Fonts& f) {
	icon_count     = 0;
	is_shown_pause = false;
	palette        = {};

	context->set_clip(bg, true);

	// Full-bleed adaptive backdrop tint (blends seamlessly with the fading album art)
	n.tint_ = context->create_rect(bg,
		Object::RectDesc{
			.frame_  = {.x_ = 0.f, .y_ = 0.f, .width_ = k_expanded_w, .height_ = k_expanded_h},
			.color_  = palette.bg_,
			.radius_ = 32.f,
		});
	context->set_size_mode(n.tint_, Object::Axis::Horizontal, Object::SizeMode::Fixed);
	context->set_size_mode(n.tint_, Object::Axis::Vertical, Object::SizeMode::Fixed);

	// Full-height cover art on the right edge (clipped to the island's rounded corners)
	n.art_ = context->create_image(bg,

		Object::ImageDesc{
			.frame_   = {.x_ = k_expanded_w - k_art_w, .y_ = 0.f, .width_ = k_art_w, .height_ = k_art_h},
			.texture_ = {},
			.radius_  = 32.f,
		});
	context->set_size_mode(n.art_, Object::Axis::Horizontal, Object::SizeMode::Fixed);
	context->set_size_mode(n.art_, Object::Axis::Vertical, Object::SizeMode::Fixed);
	context->set_visible(n.art_, false);

		content = context->create_group(bg, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = k_expanded_w, .height_ = k_expanded_h});

	Object::LayoutData column{};
	column.dir_     = Object::Direction::Column;
	column.padding_ = Object::Insets::xy(k_pad_x, k_pad_y);
	column.spacing_ = 6.f;
	context->set_layout(content, column);

	// 1. Header (left zone only): title + artist
	const Handle header{
		context->create_group(content, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = k_left_zone_w, .height_ = 48.f})};
	context->set_size_mode(header, Object::Axis::Horizontal, Object::SizeMode::Fixed);
	context->set_layout(header, row(0.f));

	const Handle info{context->create_group(header, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = 48.f})};
	context->set_size_mode(info, Object::Axis::Horizontal, Object::SizeMode::Grow);
	context->set_clip(info, true);
	{
		Object::LayoutData l{};
		l.dir_     = Object::Direction::Column;
		l.spacing_ = 0.f;
		l.justify_ = Object::Justify::Center;
		context->set_layout(info, l);
	}
	n.title_  = context->create_text(info, {});
	n.artist_ = context->create_text(info, {});
	context->text(n.title_).set_font(f.title_).set_color(Color::k_white);
	context->text(n.artist_).set_font(f.artist_).set_color(palette.subtext_);

	// 2. Transport Controls + Heart (left-aligned above the progress bar, Spotify style)
	const Handle controls{
		context->create_group(content, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = k_left_zone_w, .height_ = k_controls_h})};
	context->set_size_mode(controls, Object::Axis::Horizontal, Object::SizeMode::Fixed);
	context->set_layout(controls, row(4.f, Object::Alignment::Center, Object::Justify::Start));

	n.fav_       = make_button(controls);
	n.heart_box_ =
		context->create_group(n.fav_, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = k_heart_size, .height_ = k_heart_size});
	for(Handle* h : {&n.heart_outline_, &n.heart_fill_}) {
		*h = make_icon(n.heart_box_, h == &n.heart_outline_ ? Glyph::Heart : Glyph::HeartFilled);
		context->set_size_mode(*h, Object::Axis::Horizontal, Object::SizeMode::Fixed);
		context->set_size_mode(*h, Object::Axis::Vertical, Object::SizeMode::Fixed);
		context->set_size(*h, k_heart_size, k_heart_size);
	}
	shown_fav_uri.clear();
	is_shown_liked = false;
	settle_heart(false);

	n.prev_       = make_button(controls);
	n.play_       = make_button(controls);
	n.next_       = make_button(controls);
	n.prev_icon_  = make_icon(n.prev_, Glyph::Backward);
	n.play_icon_  = make_icon(n.play_, Glyph::Play);
	n.pause_icon_ = make_icon(n.play_, Glyph::Pause);
	n.next_icon_  = make_icon(n.next_, Glyph::Forward);
	{
		const auto* s{Media::get_state()};
		is_shown_pause = s && s->has_player_ && s->playback_ == LyricsMpris::Playback::Playing;
		context->set_visible(n.play_icon_, !is_shown_pause);
		context->set_visible(n.pause_icon_, is_shown_pause);
	}

	// (right after setting up n.play_icon_ and n.pause_icon_ inside controls)
	const Handle viz{
		context->create_group(controls, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 36.f, .height_ = k_bar_max_h})};
	context->set_size_mode(viz, Object::Axis::Horizontal, Object::SizeMode::Fixed);
	context->set_layout(viz, row(3.f, Object::Alignment::Center, Object::Justify::End));
	for(int i{0}; i < k_bar_count; ++i) {
		const float h{k_bar_min_h + (k_bar_max_h - k_bar_min_h) * paused_level(i)};
		n.bars_[static_cast<size_t>(i)] = context->create_rect(viz,
			Object::RectDesc{
				.frame_  = {0, 0, k_bar_w, h},
				.color_  = palette.bar_paused_,
				.radius_ = 2.f,
			});
	}

	// Push the progress bar slightly closer to the bottom edge
	const Handle bottom_spacer{
		context->create_group(content, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = 0.f})};
	context->set_size_mode(bottom_spacer, Object::Axis::Vertical, Object::SizeMode::Grow);

	// 3. Progress Section at Bottom: Bar with Circular Thumb on Top + Timestamps Below
	const Handle progress_col{
		context->create_group(content, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = 30.f})};
	context->set_size_mode(progress_col, Object::Axis::Horizontal, Object::SizeMode::Grow);
	{
		Object::LayoutData l{};
		l.dir_     = Object::Direction::Column;
		l.spacing_ = 3.f;
		context->set_layout(progress_col, l);
	}

		n.bar_wrap_ =
		context->create_group(progress_col, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = k_thumb_size + 6.f});
	context->set_size_mode(n.bar_wrap_, Object::Axis::Horizontal, Object::SizeMode::Grow);
	context->on(n.bar_wrap_,
		Object::EventType::Press | Object::EventType::Release | Object::EventType::DragStart |
			Object::EventType::Drag | Object::EventType::DragEnd | Object::EventType::HoverEnter |
			Object::EventType::HoverLeave,
		on_progress);


	n.track_ = context->create_rect(n.bar_wrap_,
		Object::RectDesc{
			.frame_  = {0.f, 3.f + (k_thumb_size - k_track_h) * 0.5f, k_content_w, k_track_h},
			.color_  = palette.track_,
			.radius_ = k_track_h * 0.5f,
		});
	context->set_layout(n.track_, row(0.f));
	n.fill_      = context->create_rect(n.track_,
		Object::RectDesc{.frame_ = {0, 0, 0, k_track_h}, .color_ = palette.accent_, .radius_ = k_track_h * 0.5f});
	n.fill_rest_ = context->create_group(n.track_, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = k_track_h});

	n.thumb_ = context->create_rect(n.bar_wrap_,
		Object::RectDesc{
			.frame_  = {0.f, 3.f, k_thumb_size, k_thumb_size},
			.color_  = palette.accent_,
			.radius_ = k_thumb_size * 0.5f,
		});

	const Handle time_row{
		context->create_group(progress_col, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = 14.f})};
	context->set_size_mode(time_row, Object::Axis::Horizontal, Object::SizeMode::Grow);
	context->set_layout(time_row, row(0.f));

	n.time_l_box_ = context->create_group(time_row, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = 14.f});
	const Handle time_spacer{
		context->create_group(time_row, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = 14.f})};
	context->set_size_mode(time_spacer, Object::Axis::Horizontal, Object::SizeMode::Grow);
	n.time_r_box_ = context->create_group(time_row, Frame{.x_ = 0.f, .y_ = 0.f, .width_ = 0.f, .height_ = 14.f});

	context->set_layout(n.time_l_box_, row(0.f, Object::Alignment::Center, Object::Justify::Start));
	context->set_layout(n.time_r_box_, row(0.f, Object::Alignment::Center, Object::Justify::End));
	n.time_l_ = context->create_text(n.time_l_box_, {});
	n.time_r_ = context->create_text(n.time_r_box_, {});
	time_font = f.time_;
	context->text(n.time_l_).set_font(f.time_).set_color(palette.subtext_);
	context->text(n.time_r_).set_font(f.time_).set_color(palette.subtext_);
}

}

namespace MusicPlayerView {
void start(Object::Context& arg_ctx, Handle arg_bg, const Fonts& fonts) {
	if(!arg_bg) {
		Log::logger(Log::LogLevel::Error, "MusicPlayerView: invalid background");
		return;
	}

	stop();
	context = &arg_ctx;
	bg      = arg_bg;
	SpotifyBridge::reload(); // one stat; picks up a setup run after launch
	build(fonts);

	is_running = true;
	is_playing = false;
	shown_title.clear();
	shown_artist.clear();
	shown_time_l.clear();
	shown_time_r.clear();
	shown_time_shape.clear();

	context->layout();
	refresh();
	refresh_artwork(false);

	context->set_opacity(content, 0.f);
	context->animate(Object::TAnimDesc{.h_ = content,
		.to_                               = 1.f,
		.t_                                = k_reveal_fade,
		.delay_                            = k_reveal_delay,
		.p_                                = Prop::Opacity});
	Media::set_listener(on_media);
	SpotifyBridge::set_listener(on_bridge);
	Media::resync_position(); // the local estimate may have drifted while hidden
}

void stop() {
	if(!is_running)
		return;
	is_running = false;
	is_playing = false;
	Wayland::set_pointer_hand(false);
	Media::set_listener(nullptr);
	SpotifyBridge::set_listener(nullptr);
	clear_prediction();
	Api::cancel_event(ticker);
	ticker = {};
	Widgets::hold_spectrum(is_holding_spectrum, false);

	vector<Handle> kids{};
	for(const Handle h : context->children(bg))
		kids.push_back(h);
	for(const Handle h : kids)
		context->destroy(h);
	context->clear_layout(bg);
	context->set_clip(bg, false);

	n       = {};
	content = {};
	bg      = {};
	palette = {};
}

}
