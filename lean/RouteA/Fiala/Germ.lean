import Mathlib
import RouteA.Fiala.GBTri

/-!
# Route A, item 8, M6 brick (d0a): germs of `τ` at transversal corners


The last term of the brick (c) formula (`two_pi_chiN_front`) is `Σ_y ∫ τ(y, θ) dθ` over the
fixed points `y` on the level set `{f = u}`. This file computes these germs for the
transversal configurations. It is planar and does not use the surface.

A set `S` is *smooth at `y`* with outward normal `o` (`SmoothAt S y o`) if
`⟨o, z − y⟩ ≤ 0` on `S` and `y + t w ∈ S` for small `t > 0` whenever `⟨o, w⟩ < 0`. Closed
half-planes and discs are smooth at their boundary points (`smoothAt_half`, `smoothAt_disc`).

* `top_one` : at a smooth point, `y` is a top only in the normal direction.
* `top_two_iff` : for two smooth sets with `κ = o₁ × o₂ > 0`, `y` is a top of `S₁ ∩ S₂` in
  direction `e` iff `o₁ × e ≥ 0` and `e × o₂ ≥ 0` (the arc of directions between the normals).
* `vol_top_arc` : that arc has measure `γ = arccos(⟨o₁, o₂⟩ / (|o₁||o₂|))`, the angle between
  the normals.
* `integral_top_inter` : **edge germ** `∫ [y top of S₁ ∩ S₂] = γ`.
* `integral_tau_cross` : **corner germ** `∫ τ_{(S₁, S₂)}(y) = −γ` (union of two crossing sets).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory Real

/-- Cross product of plane vectors. -/
def crs (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem hgt_eq_dotp (θ : ℝ) (z : ℂ) : hgt θ z = dotp (dir θ) z := by
  simp only [hgt, dotp, dir_re, dir_im]; ring

theorem nsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem nsq_pos {a b : ℂ} (h : crs a b ≠ 0) :
    0 < a.re ^ 2 + a.im ^ 2 ∧ 0 < b.re ^ 2 + b.im ^ 2 := by
  constructor
  · by_contra hn
    have h0 : a.re ^ 2 + a.im ^ 2 = 0 := le_antisymm (not_lt.mp hn) (by positivity)
    have hr : a.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg a.im])
    have hi : a.im = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg a.re])
    exact h (by simp [crs, hr, hi])
  · by_contra hn
    have h0 : b.re ^ 2 + b.im ^ 2 = 0 := le_antisymm (not_lt.mp hn) (by positivity)
    have hr : b.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg b.im])
    have hi : b.im = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg b.re])
    exact h (by simp [crs, hr, hi])

/-- `S` is smooth at `y` with outward normal `o`. -/
def SmoothAt (S : Set ℂ) (y o : ℂ) : Prop :=
  (∀ z ∈ S, dotp o (z - y) ≤ 0) ∧
    ∀ w : ℂ, dotp o w < 0 → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → y + t * w ∈ S

theorem dotp_add_mul (o y w : ℂ) (t : ℝ) : dotp o (y + t * w) = dotp o y + t * dotp o w := by
  simp only [dotp, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem smoothAt_half {n : ℂ} {c : ℝ} {y : ℂ} (hy : dotp n y = c) :
    SmoothAt {z | dotp n z ≤ c} y n := by
  refine ⟨fun z hz => ?_, fun w hw => ⟨1, one_pos, fun t ht _ => ?_⟩⟩
  · have : dotp n (z - y) = dotp n z - dotp n y := by
      simp only [dotp, Complex.sub_re, Complex.sub_im]; ring
    simp only [mem_setOf_eq] at hz
    linarith
  · show dotp n (y + t * w) ≤ c
    rw [dotp_add_mul]
    nlinarith

theorem smoothAt_disc {s y : ℂ} {r : ℝ} (hy : ‖y - s‖ = r) :
    SmoothAt (Metric.closedBall s r) y (y - s) := by
  have hr : 0 ≤ r := hy ▸ norm_nonneg _
  have e1 := nsq (y - s)
  rw [hy] at e1
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h2 : ‖z - s‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [nsq] at h2
    simp only [dotp, Complex.sub_re, Complex.sub_im] at e1 h2 ⊢
    nlinarith [sq_nonneg (z.re - y.re), sq_nonneg (z.im - y.im)]
  · have hw0 : 0 < w.re ^ 2 + w.im ^ 2 := by
      by_contra hn
      have h0 : w.re ^ 2 + w.im ^ 2 = 0 := le_antisymm (not_lt.mp hn) (by positivity)
      have hre : w.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg w.im])
      have him : w.im = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg w.re])
      simp [dotp, hre, him] at hw
    refine ⟨-2 * dotp (y - s) w / (w.re ^ 2 + w.im ^ 2), by
      apply div_pos (by linarith) hw0, fun t ht htt => ?_⟩
    rw [le_div_iff₀ hw0] at htt
    rw [Metric.mem_closedBall, dist_eq_norm]
    have key : ‖y + t * w - s‖ ^ 2 ≤ r ^ 2 := by
      rw [nsq]
      simp only [dotp, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at e1 htt ⊢
      nlinarith
    nlinarith [norm_nonneg (y + t * w - s)]

/-- An explicit small perturbation. -/
theorem small_pos {κ μ d d' : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) :
    ∃ ε : ℝ, 0 < ε ∧ ε * d < κ ∧ ε * d' < μ := by
  set ε := min (κ / (|d| + 1)) (μ / (|d'| + 1))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have h1 : ε ≤ κ / (|d| + 1) := min_le_left _ _
  have h2 : ε ≤ μ / (|d'| + 1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h1 h2
  refine ⟨ε, hε, ?_, ?_⟩
  · nlinarith [le_abs_self d, mul_le_mul_of_nonneg_left (le_abs_self d) hε.le]
  · nlinarith [le_abs_self d', mul_le_mul_of_nonneg_left (le_abs_self d') hε.le]

theorem not_top_one {S : Set ℂ} {y o w : ℂ} (h : SmoothAt S y o) (hw : dotp o w < 0) {θ : ℝ}
    (he : 0 < dotp (dir θ) w) : ¬ IsTop S θ y := by
  intro ht
  obtain ⟨t₀, ht₀, k⟩ := h.2 w hw
  have hz := ht.2 _ (k t₀ ht₀ le_rfl)
  rw [hgt_add, hgt_real_mul, hgt_eq_dotp θ w] at hz
  nlinarith [mul_pos ht₀ he]

theorem not_top_two {S₁ S₂ : Set ℂ} {y o₁ o₂ w : ℂ} (h₁ : SmoothAt S₁ y o₁)
    (h₂ : SmoothAt S₂ y o₂) (hw₁ : dotp o₁ w < 0) (hw₂ : dotp o₂ w < 0) {θ : ℝ}
    (he : 0 < dotp (dir θ) w) : ¬ IsTop (S₁ ∩ S₂) θ y := by
  intro ht
  obtain ⟨t₁, ht₁, k₁⟩ := h₁.2 w hw₁
  obtain ⟨t₂, ht₂, k₂⟩ := h₂.2 w hw₂
  have htp : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  have hz := ht.2 _ ⟨k₁ _ htp (min_le_left _ _), k₂ _ htp (min_le_right _ _)⟩
  rw [hgt_add, hgt_real_mul, hgt_eq_dotp θ w] at hz
  nlinarith [mul_pos htp he]

/-- At a smooth point, `y` is a top only in the normal direction. -/
theorem top_one {S : Set ℂ} {y o : ℂ} (h : SmoothAt S y o) {θ : ℝ} (ht : IsTop S θ y) :
    crs o (dir θ) = 0 := by
  by_contra hc
  have ho := (nsq_pos hc).1
  set e := dir θ
  rcases lt_or_gt_of_ne hc with hc | hc
  · obtain ⟨ε, hε, -, h2⟩ := small_pos (d := 0) (d' := dotp e o) one_pos (neg_pos.mpr hc)
    refine not_top_one h (w := ⟨o.im - ε * o.re, -o.re - ε * o.im⟩) ?_ ?_ ht
    · simp only [dotp]; nlinarith
    · simp only [dotp, crs] at h2 hc ⊢; nlinarith
  · obtain ⟨ε, hε, -, h2⟩ := small_pos (d := 0) (d' := dotp e o) one_pos hc
    refine not_top_one h (w := ⟨-o.im - ε * o.re, o.re - ε * o.im⟩) ?_ ?_ ht
    · simp only [dotp]; nlinarith
    · simp only [dotp, crs] at h2 hc ⊢; nlinarith

/-- **Tops of two smooth sets.** If `o₁ × o₂ > 0`, then `y` is a top of `S₁ ∩ S₂` in direction
`e` iff `e` lies on the arc from `o₁` to `o₂`. -/
theorem top_two_iff {S₁ S₂ : Set ℂ} {y o₁ o₂ : ℂ} (h₁ : SmoothAt S₁ y o₁)
    (h₂ : SmoothAt S₂ y o₂) (hy : y ∈ S₁ ∩ S₂) (hκ : 0 < crs o₁ o₂) (θ : ℝ) :
    IsTop (S₁ ∩ S₂) θ y ↔ 0 ≤ crs o₁ (dir θ) ∧ 0 ≤ crs (dir θ) o₂ := by
  set e := dir θ
  constructor
  · intro ht
    have ho := nsq_pos hκ.ne'
    by_contra hc
    rw [not_and_or] at hc
    rcases hc with hc | hc
    · push Not at hc
      obtain ⟨ε, hε, h1, h2⟩ := small_pos (d := -dotp o₂ o₁) (d' := dotp e o₁) hκ
        (neg_pos.mpr hc)
      refine not_top_two h₁ h₂ (w := ⟨o₁.im - ε * o₁.re, -o₁.re - ε * o₁.im⟩) ?_ ?_ ?_ ht
      · simp only [dotp]; nlinarith
      · simp only [dotp, crs] at h1 hκ ⊢; nlinarith
      · simp only [dotp, crs] at h2 hc ⊢; nlinarith
    · push Not at hc
      obtain ⟨ε, hε, h1, h2⟩ := small_pos (d := -dotp o₁ o₂) (d' := dotp e o₂) hκ
        (neg_pos.mpr hc)
      refine not_top_two h₁ h₂ (w := ⟨-o₂.im - ε * o₂.re, o₂.re - ε * o₂.im⟩) ?_ ?_ ?_ ht
      · simp only [dotp, crs] at h1 hκ ⊢; nlinarith
      · simp only [dotp]; nlinarith
      · simp only [dotp, crs] at h2 hc ⊢; nlinarith
  · rintro ⟨c1, c2⟩
    refine ⟨hy, fun z hz => ?_⟩
    have p1 := h₁.1 z hz.1
    have p2 := h₂.1 z hz.2
    have key : crs o₁ o₂ * dotp e (z - y) =
        crs e o₂ * dotp o₁ (z - y) + crs o₁ e * dotp o₂ (z - y) := by
      simp only [crs, dotp, Complex.sub_re, Complex.sub_im]; ring
    have hneg : crs o₁ o₂ * dotp e (z - y) ≤ 0 := by
      rw [key]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos c2 p1, mul_nonpos_of_nonneg_of_nonpos c1 p2]
    have : dotp e (z - y) ≤ 0 := by
      by_contra hp; push Not at hp; nlinarith [mul_pos hκ hp]
    rw [hgt_eq_dotp, hgt_eq_dotp]
    simp only [dotp, Complex.sub_re, Complex.sub_im] at this ⊢
    linarith

/-- **The arc between two normals** has measure `arccos(⟨o₁, o₂⟩ / (|o₁||o₂|))`. -/
theorem vol_top_arc {o₁ o₂ : ℂ} (hκ : 0 < crs o₁ o₂) :
    volume.real ({θ | 0 ≤ crs o₁ (dir θ) ∧ 0 ≤ crs (dir θ) o₂} ∩ Ioc 0 (2 * π)) =
      arccos (dotp o₁ o₂ / (‖o₁‖ * ‖o₂‖)) := by
  obtain ⟨q1, q2⟩ := nsq_pos hκ.ne'
  have n1 : o₁ ≠ 0 := fun h => by simp [h] at q1
  have n2 : o₂ ≠ 0 := fun h => by simp [h] at q2
  have r1 : 0 < ‖o₁‖ := norm_pos_iff.mpr n1
  have r2 : 0 < ‖o₂‖ := norm_pos_iff.mpr n2
  have e1 := nsq o₁
  have e2 := nsq o₂
  set β := Complex.arg o₁
  have cb : cos β = o₁.re / ‖o₁‖ := Complex.cos_arg n1
  have sb : sin β = o₁.im / ‖o₁‖ := Complex.sin_arg o₁
  set c := dotp o₁ o₂ / (‖o₁‖ * ‖o₂‖)
  set sv := crs o₁ o₂ / (‖o₁‖ * ‖o₂‖)
  have hsv : 0 < sv := div_pos hκ (mul_pos r1 r2)
  have hcs : c ^ 2 + sv ^ 2 = 1 := by
    simp only [c, sv, div_pow, mul_pow]
    rw [← add_div, div_eq_one_iff_eq (by positivity), e1, e2]
    simp only [dotp, crs]; ring
  have hc1 : -1 < c := by nlinarith
  have hc2 : c < 1 := by nlinarith
  set γ := arccos c
  have cg : cos γ = c := cos_arccos hc1.le hc2.le
  have sg : sin γ = sv := by
    rw [sin_arccos, show 1 - c ^ 2 = sv ^ 2 by linarith, sqrt_sq hsv.le]
  have g0 : 0 < γ := arccos_pos.mpr hc2
  have gπ : γ < π := arccos_lt_pi.mpr hc1
  have co2 : cos (β + γ) = o₂.re / ‖o₂‖ := by
    rw [cos_add, cb, sb, cg, sg]
    simp only [c, sv, dotp, crs]
    field_simp
    rw [e1]; ring
  have so2 : sin (β + γ) = o₂.im / ‖o₂‖ := by
    rw [sin_add, cb, sb, cg, sg]
    simp only [c, sv, dotp, crs]
    field_simp
    rw [e1]; ring
  have E1 : ∀ θ, crs o₁ (dir θ) = ‖o₁‖ * sin (θ - β) := by
    intro θ
    rw [sin_sub, cb, sb]
    simp only [crs, dir_re, dir_im]
    field_simp
  have E2 : ∀ θ, crs (dir θ) o₂ = ‖o₂‖ * sin (β + γ - θ) := by
    intro θ
    rw [sin_sub, co2, so2]
    simp only [crs, dir_re, dir_im]
    field_simp
  have hset : {θ | 0 ≤ crs o₁ (dir θ) ∧ 0 ≤ crs (dir θ) o₂} =
      wedge (β + γ + π / 2) (π - γ) := by
    ext θ
    simp only [mem_setOf_eq, wedge, E1, E2]
    rw [show θ - (β + γ + π / 2) - (π - γ) = (θ - β - π / 2) - π by ring, cos_sub_pi,
      cos_sub_pi_div_two, show θ - (β + γ + π / 2) = (θ - β - γ) - π / 2 by ring,
      cos_sub_pi_div_two, show θ - β - γ = -(β + γ - θ) by ring, sin_neg]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith [(mul_nonneg_iff_of_pos_left r2).mp h2],
        by nlinarith [(mul_nonneg_iff_of_pos_left r1).mp h1]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_nonneg r1.le (by linarith), mul_nonneg r2.le (by linarith)⟩
  rw [hset, wedge_vol _ (by linarith) (by linarith)]
  ring

open Classical in
/-- At a smooth point, `y` is a top only on a null set of directions. -/
theorem integral_top_one {S : Set ℂ} {y o : ℂ} (h : SmoothAt S y o) (ho : o ≠ 0) :
    ∫ θ in Ioc 0 (2 * π), ((if IsTop S θ y then 1 else 0 : ℤ) : ℝ) = 0 := by
  have hIo : Complex.I * o ≠ 0 := mul_ne_zero Complex.I_ne_zero ho
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), ¬ IsTop S θ y := by
    refine ae_of_finite_bad ((finite_hgt_eq_zero hIo).subset ?_)
    rintro θ ⟨hθ, ht⟩
    push Not at ht
    refine ⟨hθ, ?_⟩
    have := top_one h ht
    simp only [crs, dir_re, dir_im] at this
    simp only [hgt, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linarith
  rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
  · simp
  · filter_upwards [hae] with θ hθ
    simp [hθ]

theorem isClosed_arc (o₁ o₂ : ℂ) :
    IsClosed {θ | 0 ≤ crs o₁ (dir θ) ∧ 0 ≤ crs (dir θ) o₂} := by
  have h1 : Continuous fun θ => crs o₁ (dir θ) := by
    simp only [crs, dir_re, dir_im]; fun_prop
  have h2 : Continuous fun θ => crs (dir θ) o₂ := by
    simp only [crs, dir_re, dir_im]; fun_prop
  exact (isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2)

theorem crs_swap (a b : ℂ) : crs b a = -crs a b := by simp only [crs]; ring

theorem dotp_comm (a b : ℂ) : dotp a b = dotp b a := by simp only [dotp]; ring

open Classical in
/-- **Edge germ.** If `o₁ × o₂ ≠ 0`, then `∫ [y top of S₁ ∩ S₂] = γ`, the angle between the
normals. -/
theorem integral_top_inter {S₁ S₂ : Set ℂ} {y o₁ o₂ : ℂ} (h₁ : SmoothAt S₁ y o₁)
    (h₂ : SmoothAt S₂ y o₂) (hy : y ∈ S₁ ∩ S₂) (hκ : crs o₁ o₂ ≠ 0) :
    ∫ θ in Ioc 0 (2 * π), ((if IsTop (S₁ ∩ S₂) θ y then 1 else 0 : ℤ) : ℝ) =
      arccos (dotp o₁ o₂ / (‖o₁‖ * ‖o₂‖)) := by
  wlog hp : 0 < crs o₁ o₂ generalizing S₁ S₂ o₁ o₂
  · have hp' : 0 < crs o₂ o₁ := by
      rw [crs_swap]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hκ)
    have := this h₂ h₁ ⟨hy.2, hy.1⟩ hp'.ne' hp'
    rw [inter_comm S₂ S₁, dotp_comm, mul_comm ‖o₂‖] at this
    exact this
  have hm := (isClosed_arc o₁ o₂).measurableSet
  have e : (fun θ => ((if IsTop (S₁ ∩ S₂) θ y then 1 else 0 : ℤ) : ℝ)) =
      {θ | 0 ≤ crs o₁ (dir θ) ∧ 0 ≤ crs (dir θ) o₂}.indicator 1 := by
    funext θ
    simp only [Set.indicator_apply, mem_setOf_eq, Pi.one_apply, top_two_iff h₁ h₂ hy hp θ]
    split_ifs <;> simp
  rw [e, integral_indicator_one hm, measureReal_restrict_apply hm, vol_top_arc hp]

open Classical in
theorem tau_pair (A B : Set ℂ) (θ : ℝ) (y : ℂ) :
    tau ![A, B] θ y = (if IsTop A θ y then 1 else 0) + (if IsTop B θ y then 1 else 0) -
      (if IsTop (A ∩ B) θ y then 1 else 0) := by
  have e : (Finset.univ : Finset (Finset (Fin 2))).filter Finset.Nonempty =
      {{0}, {1}, {0, 1}} := by decide
  unfold tau
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have i0 : interJ ![A, B] {0} = A := by ext z; simp [interJ]
  have i1 : interJ ![A, B] {1} = B := by ext z; simp [interJ]
  have i01 : interJ ![A, B] {0, 1} = A ∩ B := by ext z; simp [interJ]
  rw [i0, i1, i01]
  simp only [Finset.card_singleton, Finset.card_pair (by decide : (0 : Fin 2) ≠ 1)]
  ring

open Classical in
/-- **Corner germ.** For two sets smooth at `y` with transversal normals,
`∫ τ_{(S₁, S₂)}(y, θ) dθ = −γ`, minus the angle between the normals. -/
theorem integral_tau_cross {S₁ S₂ : Set ℂ} {y o₁ o₂ : ℂ} (h₁ : SmoothAt S₁ y o₁)
    (h₂ : SmoothAt S₂ y o₂) (hy : y ∈ S₁ ∩ S₂) (hκ : crs o₁ o₂ ≠ 0) :
    ∫ θ in Ioc 0 (2 * π), (tau ![S₁, S₂] θ y : ℝ) =
      -arccos (dotp o₁ o₂ / (‖o₁‖ * ‖o₂‖)) := by
  obtain ⟨q1, q2⟩ := nsq_pos hκ
  have n1 : o₁ ≠ 0 := fun h => by simp [h] at q1
  have n2 : o₂ ≠ 0 := fun h => by simp [h] at q2
  have z1 := integral_top_one h₁ n1
  have z2 := integral_top_one h₂ n2
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))),
      (tau ![S₁, S₂] θ y : ℝ) =
        -((if IsTop (S₁ ∩ S₂) θ y then 1 else 0 : ℤ) : ℝ) := by
    have a1 : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), ¬ IsTop S₁ θ y := by
      refine ae_of_finite_bad ((finite_hgt_eq_zero (mul_ne_zero Complex.I_ne_zero n1)).subset ?_)
      rintro θ ⟨hθ, ht⟩
      push Not at ht
      refine ⟨hθ, ?_⟩
      have := top_one h₁ ht
      simp only [crs, dir_re, dir_im] at this
      simp only [hgt, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      linarith
    have a2 : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), ¬ IsTop S₂ θ y := by
      refine ae_of_finite_bad ((finite_hgt_eq_zero (mul_ne_zero Complex.I_ne_zero n2)).subset ?_)
      rintro θ ⟨hθ, ht⟩
      push Not at ht
      refine ⟨hθ, ?_⟩
      have := top_one h₂ ht
      simp only [crs, dir_re, dir_im] at this
      simp only [hgt, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      linarith
    filter_upwards [a1, a2] with θ t1 t2
    rw [tau_pair, if_neg t1, if_neg t2]
    push_cast
    ring
  rw [integral_congr_ae hae, integral_neg, integral_top_inter h₁ h₂ hy hκ]

theorem iUnion_pair (A B : Set ℂ) : (⋃ i, ![A, B] i) = A ∪ B := by
  ext z; simp [Fin.exists_fin_two]

/-- **Corner germ, local form.** If the union of a family of compact convex sets agrees near `y`
with `S₁ ∪ S₂` (compact, convex, smooth at `y`, transversal), its germ is `−γ`. -/
theorem integral_tau_cross_local {ι : Type*} [Fintype ι] (K : ι → Set ℂ)
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i)) {S₁ S₂ : Set ℂ}
    (hc₁ : IsCompact S₁) (hv₁ : Convex ℝ S₁) (hc₂ : IsCompact S₂) (hv₂ : Convex ℝ S₂)
    {y o₁ o₂ : ℂ} (h₁ : SmoothAt S₁ y o₁) (h₂ : SmoothAt S₂ y o₂) (hy : y ∈ S₁ ∩ S₂)
    (hκ : crs o₁ o₂ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hU : (⋃ i, K i) ∩ Metric.closedBall y ε = (S₁ ∪ S₂) ∩ Metric.closedBall y ε) :
    ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) = -arccos (dotp o₁ o₂ / (‖o₁‖ * ‖o₂‖)) := by
  have e : (fun θ => (tau K θ y : ℝ)) = fun θ => (tau ![S₁, S₂] θ y : ℝ) := by
    funext θ
    rw [tau_local K ![S₁, S₂] hc hv (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> assumption) hε (by rw [hU, iUnion_pair]) θ]
  rw [e, integral_tau_cross h₁ h₂ hy hκ]

/-- **Edge germ, local form.** If the union agrees near `y` with the single set `S₁ ∩ S₂`, its
germ is `γ`. -/
theorem integral_tau_edge_local {ι : Type*} [Fintype ι] (K : ι → Set ℂ)
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i)) {S₁ S₂ : Set ℂ}
    (hC : IsCompact (S₁ ∩ S₂)) (hCv : Convex ℝ (S₁ ∩ S₂))
    {y o₁ o₂ : ℂ} (h₁ : SmoothAt S₁ y o₁) (h₂ : SmoothAt S₂ y o₂) (hy : y ∈ S₁ ∩ S₂)
    (hκ : crs o₁ o₂ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hU : (⋃ i, K i) ∩ Metric.closedBall y ε = (S₁ ∩ S₂) ∩ Metric.closedBall y ε) :
    ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) = arccos (dotp o₁ o₂ / (‖o₁‖ * ‖o₂‖)) := by
  classical
  have e : (fun θ => (tau K θ y : ℝ)) =
      fun θ => ((if IsTop (S₁ ∩ S₂) θ y then 1 else 0 : ℤ) : ℝ) := by
    funext θ
    rw [tau_single K hc hv hC hCv hε hU θ]
  rw [e]
  convert integral_top_inter h₁ h₂ hy hκ

end RouteAGL
end RSZ
