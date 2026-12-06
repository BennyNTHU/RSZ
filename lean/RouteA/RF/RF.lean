import Mathlib

/-!
# Route A, Lemma R_F: the sweep contradiction (missing item 9, analytic and arithmetic core)

Lemma R_F (integer charge rigidity) argues by contradiction with two sweeps of the lattice
cone metric `g_L`, in units `K τ₁ = 1`:

* **inner sweep** (`Q ≥ 1`): the length of the level curves of `d_L(·, F)` satisfies
  `ℓ(t) ≤ ℓ(0⁺) + (5π/3) t + Err` (Fiala), so by the coarea formula the swept area is at most
  `ℓ(0⁺) T + (5π/6) T² + Err·T`, but it contains a round disc and has area at least
  `e^{−2η}(π T'² − area F − bad area)`;
* **outer sweep** (`Q ≤ −1`): `ℓ(t) ≤ ℓ(0) − (7π/3) t + Err`, area at most
  `ℓ(0) T − (7π/6) T² + Err·T`, but at least `e^{−2η}(π(ℓ² − (ℓ − T')²) − bad area)`.

This file formalizes, for every `η ∈ [0, 0.011]` (the box distortion `0.01` of
`RouteABox.box_distortion`, plus `0.001` from the radial projection in
`RouteAGL.good_step`; `η = 0.011` is the constant of `RouteAHull.dist_hull`),
`ℓ_U ∈ [20, 21]`, `K ≥ 2` and the fixed sweep time `T = 17`:

1. `sweep_area_upper` : the coarea step `∫₀^T ℓ ≤ L₀T + κT²/2 + Err·T` from a pointwise
   linear bound.
2. `err_bound` : the partial-swallowing error `1.1·Kτ_R·(π/3)·6K ≤ 0.99` with `τ_R = τ₁/(7K)`.
3. `inner_arith`, `outer_arith` : the two numerical inequalities (margins ≥ 16.9 and ≥ 56
   with the crude bounds `e^{-η} ≥ 0.989`, `e^η ≤ 1.0112`, `e^{-2η} ≥ 0.978`).
4. `rf_inner`, `rf_outer` : the contradictions, from the length bound (Fiala), the coarea
   identity and the area lower bound as hypotheses.

`T = 17` is admissible because the sweep stays in `U` up to
`T_max = e^{−η}(0.98 ℓ_U − 1.17) − 0.01 ℓ_U − 0.05 ≥ 17.97` (`Tmax_ge`).

The geometric inputs (Fiala's inequality on the flat cone surface, the coarea formula, the
distance comparison, the bad-triangle budgets from (c)) are hypotheses.
-/

open Real MeasureTheory intervalIntegral

namespace RSZ
namespace RouteARF

/-! ## Exponential and π bounds, for `0 ≤ η ≤ 0.011` -/

theorem exp_neg_eta_ge {η : ℝ} (hη : η ≤ 0.011) : (0.989 : ℝ) ≤ exp (-η) := by
  have := add_one_le_exp (-η); linarith

theorem exp_neg_eta_le {η : ℝ} (hη : 0 ≤ η) : exp (-η) ≤ 1 := exp_le_one_iff.mpr (by linarith)

theorem exp_eta_le {η : ℝ} (hη : η ≤ 0.011) : exp η ≤ 1.0112 := by
  have h := exp_neg_eta_ge hη
  have hmul : exp η * exp (-η) = 1 := by rw [← exp_add]; norm_num
  have hpos := exp_pos η
  nlinarith

theorem exp_neg_two_eta_ge {η : ℝ} (hη : η ≤ 0.011) : (0.978 : ℝ) ≤ exp (-(2 * η)) := by
  have h : exp (-(2 * η)) = exp (-η) * exp (-η) := by rw [← exp_add]; ring_nf
  rw [h]; have := exp_neg_eta_ge hη; nlinarith

/-! ## 1. Coarea step -/

theorem sweep_area_upper {len : ℝ → ℝ} {T L₀ κ Err : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable len volume 0 T)
    (hlen : ∀ t ∈ Set.Icc 0 T, len t ≤ L₀ + κ * t + Err) :
    ∫ t in (0:ℝ)..T, len t ≤ L₀ * T + κ * T ^ 2 / 2 + Err * T := by
  have hc : Continuous (fun t : ℝ => L₀ + κ * t + Err) := by fun_prop
  have hmono := intervalIntegral.integral_mono_on hT hint (hc.intervalIntegrable 0 T) hlen
  have h1 : IntervalIntegrable (fun t : ℝ => L₀ + κ * t) volume 0 T :=
    (by fun_prop : Continuous (fun t : ℝ => L₀ + κ * t)).intervalIntegrable 0 T
  have h2 : IntervalIntegrable (fun _ : ℝ => Err) volume 0 T := intervalIntegrable_const
  have h3 : IntervalIntegrable (fun _ : ℝ => L₀) volume 0 T := intervalIntegrable_const
  have h4 : IntervalIntegrable (fun t : ℝ => κ * t) volume 0 T :=
    (by fun_prop : Continuous (fun t : ℝ => κ * t)).intervalIntegrable 0 T
  have hval : ∫ t in (0:ℝ)..T, (L₀ + κ * t + Err) = L₀ * T + κ * T ^ 2 / 2 + Err * T := by
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_add h3 h4,
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul, sub_zero]
    ring
  linarith

/-! ## 2. Swallowing error -/

theorem err_bound {K : ℝ} (hK : 0 < K) : 1.1 * (1 / (7 * K)) * (π / 3) * (6 * K) ≤ 0.99 := by
  have h : 1.1 * (1 / (7 * K)) * (π / 3) * (6 * K) = 1.1 * 2 * π / 7 := by
    field_simp; ring
  rw [h]; have := pi_lt_d2; linarith

/-- The sweep time `T = 17` is admissible: `T_max ≥ 17`. -/
theorem Tmax_ge {η ℓ : ℝ} (hη : η ≤ 0.011) (hℓ : 20 ≤ ℓ) :
    17 ≤ exp (-η) * (0.98 * ℓ - 1.17) - 0.01 * ℓ - 0.05 := by
  have h := exp_neg_eta_ge hη
  have h1 : 0.989 * (0.98 * ℓ - 1.17) ≤ exp (-η) * (0.98 * ℓ - 1.17) :=
    mul_le_mul_of_nonneg_right h (by linarith)
  linarith

/-! ## 3. Numerical inequalities -/

/-- Inner sweep: lower area bound exceeds the Fiala upper bound (margin ≥ 16.9 for
`η ≤ 0.011`). -/
theorem inner_arith {η ℓ k : ℝ} (hη : 0 ≤ η ∧ η ≤ 0.011) (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21)
    (hk : 0 ≤ k ∧ k ≤ 1.05) :
    (exp η * (2 + k) + 0.01 * ℓ) * 17 + 5 * π / 3 * 17 ^ 2 / 2 + 0.99 * 17
      < exp (-(2 * η)) * (π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 - 0.86) := by
  have hu := exp_neg_eta_ge hη.2
  have hv := exp_eta_le hη.2
  have hw := exp_neg_two_eta_ge hη.2
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  -- lower side
  have hs : 16.79 ≤ 17 - 0.01 * ℓ := by linarith
  have hus : 0.989 * 16.79 ≤ exp (-η) * (17 - 0.01 * ℓ) :=
    mul_le_mul hu hs (by norm_num) (by linarith)
  have hsq : (0.989 * 16.79) ^ 2 ≤ (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hus 2
  have hpi : 3.141592 * (0.989 * 16.79) ^ 2 ≤ π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 :=
    mul_le_mul hp1.le hsq (by norm_num) (by linarith)
  have hlow : 0.978 * (3.141592 * (0.989 * 16.79) ^ 2 - 0.86)
      ≤ exp (-(2 * η)) * (π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 - 0.86) :=
    mul_le_mul hw (by linarith) (by norm_num) (exp_pos _).le
  -- upper side
  have hvk : exp η * (2 + k) ≤ 1.0112 * 3.05 :=
    mul_le_mul hv (by linarith) (by linarith) (by norm_num)
  nlinarith

/-- Outer sweep: lower area bound exceeds the Fiala upper bound (margin ≥ 56 for
`η ≤ 0.011`). -/
theorem outer_arith {η ℓ : ℝ} (hη : 0 ≤ η ∧ η ≤ 0.011) (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21) :
    (exp η * (2 * π * ℓ) + 0.01 * ℓ) * 17 - 7 * π / 3 * 17 ^ 2 / 2 + 0.99 * 17
      < exp (-(2 * η)) * (π * (ℓ ^ 2 - (ℓ - exp (-η) * (17 - 0.01 * ℓ)) ^ 2) - 0.05) := by
  have hu := exp_neg_eta_ge hη.2
  have hu1 := exp_neg_eta_le hη.1
  have hv := exp_eta_le hη.2
  have hw := exp_neg_two_eta_ge hη.2
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  set T' := exp (-η) * (17 - 0.01 * ℓ) with hT'
  have hT'lo : 0.989 * 16.79 ≤ T' := mul_le_mul hu (by linarith) (by norm_num) (by linarith)
  have hT'hi : T' ≤ 16.8 := by
    have := mul_le_mul hu1 (show 17 - 0.01 * ℓ ≤ 16.8 by linarith) (by linarith) (by norm_num)
    linarith
  -- ℓ² − (ℓ − T')² = T'(2ℓ − T') ≥ 16.6053 · (2ℓ − 16.8)
  have hring : ℓ ^ 2 - (ℓ - T') ^ 2 = T' * (2 * ℓ - T') := by ring
  have hann : 16.6053 * (2 * ℓ - 16.8) ≤ ℓ ^ 2 - (ℓ - T') ^ 2 := by
    rw [hring]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hpi : 3.141592 * (16.6053 * (2 * ℓ - 16.8)) ≤ π * (ℓ ^ 2 - (ℓ - T') ^ 2) :=
    mul_le_mul hp1.le hann (by nlinarith) (by linarith)
  have hlow : 0.978 * (3.141592 * (16.6053 * (2 * ℓ - 16.8)) - 0.05)
      ≤ exp (-(2 * η)) * (π * (ℓ ^ 2 - (ℓ - T') ^ 2) - 0.05) :=
    mul_le_mul hw (by linarith) (by nlinarith) (exp_pos _).le
  have hvp : exp η * (2 * π * ℓ) ≤ 1.0112 * (2 * 3.141593 * ℓ) :=
    mul_le_mul hv (by nlinarith) (by nlinarith) (by norm_num)
  nlinarith

/-! ## 4. The contradictions -/

/-- **Inner sweep contradiction.** -/
theorem rf_inner {η ℓ K : ℝ} (hη : 0 ≤ η ∧ η ≤ 0.011) (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21) (hK : 2 ≤ K)
    {len : ℝ → ℝ} (hint : IntervalIntegrable len volume 0 17) {L₀ Err A : ℝ}
    (hL₀ : L₀ ≤ exp η * (2 + 2.1 / K) + 0.01 * ℓ) (hErr : Err ≤ 0.99)
    (hlen : ∀ t ∈ Set.Icc (0:ℝ) 17, len t ≤ L₀ + 5 * π / 3 * t + Err)
    (hA : A = ∫ t in (0:ℝ)..17, len t)
    (hAlow : exp (-(2 * η)) * (π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 - 0.86) ≤ A) : False := by
  have hup := sweep_area_upper (by norm_num) hint hlen
  have hk : 0 ≤ 2.1 / K ∧ 2.1 / K ≤ 1.05 := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by linarith)]; linarith
  have harith := inner_arith hη hℓ hk
  rw [← hA] at hup
  nlinarith

/-- **Inner sweep contradiction, point sources.** The source set is the group `W'` itself
(polyhedral Fiala, `routeA.tex` §5): the initial length is replaced by
`2π ∫ (#components − 1) ≤ π e^η + 0.07`, independently of `K`. -/
theorem rf_inner_pts {η ℓ : ℝ} (hη : 0 ≤ η ∧ η ≤ 0.011) (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21)
    {len : ℝ → ℝ} (hint : IntervalIntegrable len volume 0 17) {L₀ Err A : ℝ}
    (hL₀ : L₀ ≤ π * exp η + 0.07) (hErr : Err ≤ 0.99)
    (hlen : ∀ t ∈ Set.Icc (0:ℝ) 17, len t ≤ L₀ + 5 * π / 3 * t + Err)
    (hA : A = ∫ t in (0:ℝ)..17, len t)
    (hAlow : exp (-(2 * η)) * (π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 - 0.86) ≤ A) : False := by
  have hup := sweep_area_upper (by norm_num) hint hlen
  have harith := inner_arith hη hℓ (k := 1.05) ⟨by norm_num, le_refl _⟩
  have hv := exp_eta_le hη.2
  have hv1 : 1 ≤ exp η := one_le_exp hη.1
  have hp2 := pi_lt_d6
  have hL : L₀ ≤ exp η * (2 + 1.05) + 0.01 * ℓ := by nlinarith
  rw [← hA] at hup
  nlinarith

/-- **Outer sweep contradiction.** -/
theorem rf_outer {η ℓ : ℝ} (hη : 0 ≤ η ∧ η ≤ 0.011) (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21)
    {len : ℝ → ℝ} (hint : IntervalIntegrable len volume 0 17) {L₀ Err A : ℝ}
    (hL₀ : L₀ ≤ exp η * (2 * π * ℓ) + 0.01 * ℓ) (hErr : Err ≤ 0.99)
    (hlen : ∀ t ∈ Set.Icc (0:ℝ) 17, len t ≤ L₀ + (-(7 * π / 3)) * t + Err)
    (hA : A = ∫ t in (0:ℝ)..17, len t)
    (hAlow : exp (-(2 * η)) * (π * (ℓ ^ 2 - (ℓ - exp (-η) * (17 - 0.01 * ℓ)) ^ 2) - 0.05) ≤ A) :
    False := by
  have hup := sweep_area_upper (by norm_num) hint hlen
  have harith := outer_arith hη hℓ
  rw [← hA] at hup
  nlinarith

end RouteARF
end RSZ
