import Mathlib
import problem
import RouteA.Skeleton.Rate
import RouteA.Skeleton.Cov

/-!
# Route A, item 5: potential theory on `S²` for Lemma Cov-weak

We avoid the Laplace–Beltrami operator. Fix a unit vector `y` and an orthonormal basis
`b` of `ℝ³` with `b 0 = y`. A point at height `h = ⟪z, y⟫` and angle `φ` is
`z(h, φ) = h y + √(1 − h²)(cos φ b₁ + sin φ b₂)`.

* **Circle mean** (`circleMean_log`): for a unit `x` with `a = ⟪x, y⟫ < 1` and
  `h ∈ (−1, 1)`, the mean over `φ` of `log 1/|z(h, φ) − x|` is
  `−½ log (1 − h a + |h − a|)`. This is Mathlib's
  `circleAverage_log_norm_sub_const_eq_log_radius_add_posLog` after writing
  `|z − x| = |R e^{iφ} − c|` with `R² = (1 + h)(1 − a)`, `|c|² = (1 − h)(1 + a)`.
* **Height integral** (`integral_log_kerArg`): `∫_{−1}^{1} log (1 − h a + |h − a|) dh = 4 log 2 − 2`
  for every `a ∈ [−1, 1)`; hence the sphere average of `log 1/|· − x|` is `½ − log 2 = κ`.
* **Cap estimate** (`cap_bound`): if `X` is a global minimiser and `|y − x_j| ≥ r` for all `j`
  (`0 < r ≤ 1`), then `N r⁴/64 ≤ N κ − 2 V(X)/(N − 1)`.
* **Cov-weak** (`cov_weak`): with a lower bound `V* ≥ A_N − C`, every point of `S²` is within
  `(1 + ε) ρ_N` of a minimiser, eventually.
-/

open Real Filter Finset MeasureTheory intervalIntegral Set

namespace RSZ
namespace RouteASphere

/-! ## 1. The height integral -/

/-- The argument of the circle-mean kernel. -/
noncomputable def kerArg (a h : ℝ) : ℝ := 1 - h * a + |h - a|

theorem kerArg_of_le {a h : ℝ} (hha : h ≤ a) : kerArg a h = (1 - h) * (1 + a) := by
  unfold kerArg; rw [abs_of_nonpos (by linarith)]; ring

theorem kerArg_of_ge {a h : ℝ} (hha : a ≤ h) : kerArg a h = (1 + h) * (1 - a) := by
  unfold kerArg; rw [abs_of_nonneg (by linarith)]; ring

theorem log_kerArg_left {a h : ℝ} (ha1 : a < 1) (hh : h ∈ Ioc (-1) a) :
    log (kerArg a h) = log (1 - h) + log (1 + a) := by
  rw [kerArg_of_le hh.2, log_mul (by linarith [hh.2] : (0:ℝ) < 1 - h).ne'
    (by linarith [hh.1, hh.2] : (0:ℝ) < 1 + a).ne']

theorem log_kerArg_right {a h : ℝ} (ha1 : a < 1) (hh : h ∈ Ioc a 1) (ha0 : -1 ≤ a) :
    log (kerArg a h) = log (1 + h) + log (1 - a) := by
  rw [kerArg_of_ge hh.1.le, log_mul (by linarith [hh.1] : (0:ℝ) < 1 + h).ne'
    (by linarith : (0:ℝ) < 1 - a).ne']

theorem ii_log_one_sub (a : ℝ) : IntervalIntegrable (fun h => log (1 - h)) volume (-1) a := by
  have := (intervalIntegrable_log' (a := 2) (b := 1 - a)).comp_sub_left 1
  have e1 : (1 : ℝ) - 2 = -1 := by norm_num
  have e2 : (1 : ℝ) - (1 - a) = a := by ring
  rw [e1, e2] at this
  exact this

theorem ii_log_one_add (a : ℝ) : IntervalIntegrable (fun h => log (1 + h)) volume a 1 := by
  have := (intervalIntegrable_log' (a := 1 + a) (b := 2)).comp_add_left 1
  have e1 : (1 + a) - 1 = a := by ring
  have e2 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [e1, e2] at this
  exact this

theorem integral_left {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a < 1) :
    ∫ h in (-1)..a, log (kerArg a h)
      = 2 * log 2 - (1 - a) * log (1 - a) - 2 + (1 - a) + (a + 1) * log (1 + a) := by
  have hcongr : ∫ h in (-1)..a, log (kerArg a h) = ∫ h in (-1)..a, (log (1 - h) + log (1 + a)) := by
    refine integral_congr_ae (Eventually.of_forall fun h hh => ?_)
    rw [uIoc_of_le ha0] at hh
    exact log_kerArg_left ha1 hh
  rw [hcongr, integral_add (ii_log_one_sub a) intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left (fun x => log x) 1, integral_log, smul_eq_mul]
  have e : (1 : ℝ) - -1 = 2 := by norm_num
  rw [e]
  ring

theorem integral_right {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a < 1) :
    ∫ h in a..1, log (kerArg a h)
      = 2 * log 2 - (1 + a) * log (1 + a) - 2 + (1 + a) + (1 - a) * log (1 - a) := by
  have hcongr : ∫ h in a..1, log (kerArg a h) = ∫ h in a..1, (log (1 + h) + log (1 - a)) := by
    refine integral_congr_ae (Eventually.of_forall fun h hh => ?_)
    rw [uIoc_of_le ha1.le] at hh
    exact log_kerArg_right ha1 hh ha0
  rw [hcongr, integral_add (ii_log_one_add a) intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_add_left (fun x => log x) 1, integral_log, smul_eq_mul]
  have e : (1 : ℝ) + 1 = 2 := by norm_num
  rw [e]

theorem ii_kerArg_left {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a < 1) :
    IntervalIntegrable (fun h => log (kerArg a h)) volume (-1) a := by
  refine ((ii_log_one_sub a).add (intervalIntegrable_const (c := log (1 + a)))).congr ?_
  intro h hh
  rw [uIoc_of_le ha0] at hh
  exact (log_kerArg_left (a := a) ha1 hh).symm

theorem ii_kerArg_right {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a < 1) :
    IntervalIntegrable (fun h => log (kerArg a h)) volume a 1 := by
  refine ((ii_log_one_add a).add (intervalIntegrable_const (c := log (1 - a)))).congr ?_
  intro h hh
  rw [uIoc_of_le ha1.le] at hh
  exact (log_kerArg_right ha1 hh ha0).symm

theorem ii_kerArg {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a < 1) :
    IntervalIntegrable (fun h => log (kerArg a h)) volume (-1) 1 :=
  (ii_kerArg_left ha0 ha1).trans (ii_kerArg_right ha0 ha1)

/-- **Height integral.** -/
theorem integral_log_kerArg {a : ℝ} (ha0 : -1 ≤ a) (ha1 : a < 1) :
    ∫ h in (-1)..1, log (kerArg a h) = 4 * log 2 - 2 := by
  rw [← integral_add_adjacent_intervals (ii_kerArg_left ha0 ha1) (ii_kerArg_right ha0 ha1),
    integral_left ha0 ha1, integral_right ha0 ha1]
  ring


/-! ## 2. The circle mean -/

theorem circleAverage_log_eq_log_max {c : ℂ} {R : ℝ} (hR : 0 < R) :
    circleAverage (fun w => log ‖w - c‖) 0 R = log (max R ‖c‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne', zero_sub, norm_neg]
  rcases le_total ‖c‖ R with hc | hc
  · have h1 : |R⁻¹ * ‖c‖| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_mul_le_one_of_le₀ hc hR.le
    rw [max_eq_left hc, (posLog_eq_zero_iff _).mpr h1, add_zero]
  · have hc0 : 0 < ‖c‖ := lt_of_lt_of_le hR hc
    have h1 : 1 ≤ |R⁻¹ * ‖c‖| := by
      rw [abs_of_nonneg (by positivity), le_inv_mul_iff₀ hR]
      simpa using hc
    rw [max_eq_right hc, posLog_eq_log h1, ← log_mul hR.ne' (by positivity),
      mul_inv_cancel_left₀ hR.ne']

open scoped RealInnerProductSpace

variable (b : OrthonormalBasis (Fin 3) ℝ R3)

/-- The point at height `h` and angle `φ` in the frame `b`. -/
noncomputable def zpt (h φ : ℝ) : R3 :=
  h • b 0 + (√(1 - h ^ 2) * cos φ) • b 1 + (√(1 - h ^ 2) * sin φ) • b 2

theorem inner_zpt0 (h φ : ℝ) : ⟪b 0, zpt b h φ⟫ = h := by
  simp [zpt, inner_add_right, inner_smul_right, b.inner_eq_ite]

theorem inner_zpt1 (h φ : ℝ) : ⟪b 1, zpt b h φ⟫ = √(1 - h ^ 2) * cos φ := by
  simp [zpt, inner_add_right, inner_smul_right, b.inner_eq_ite]

theorem inner_zpt2 (h φ : ℝ) : ⟪b 2, zpt b h φ⟫ = √(1 - h ^ 2) * sin φ := by
  simp [zpt, inner_add_right, inner_smul_right, b.inner_eq_ite]

theorem norm_sq_eq (v : R3) : ‖v‖ ^ 2 = ⟪b 0, v⟫ ^ 2 + ⟪b 1, v⟫ ^ 2 + ⟪b 2, v⟫ ^ 2 := by
  rw [← b.sum_sq_inner_right v, Fin.sum_univ_three]

theorem norm_zpt {h : ℝ} (hh : h ^ 2 ≤ 1) (φ : ℝ) : ‖zpt b h φ‖ = 1 := by
  have hs : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := sq_sqrt (by linarith)
  have hcs := sin_sq_add_cos_sq φ
  have h2 : ‖zpt b h φ‖ ^ 2 = 1 := by
    rw [norm_sq_eq b, inner_zpt0, inner_zpt1, inner_zpt2]
    linear_combination (√(1 - h ^ 2)) ^ 2 * hcs + hs
  have := norm_nonneg (zpt b h φ)
  nlinarith

theorem norm_zpt_sub_sq {x : R3} (hx : ‖x‖ = 1) {h : ℝ} (hh : h ^ 2 ≤ 1) (φ : ℝ) :
    ‖zpt b h φ - x‖ ^ 2
      = 2 - 2 * h * ⟪b 0, x⟫ - 2 * √(1 - h ^ 2) * (⟪b 1, x⟫ * cos φ + ⟪b 2, x⟫ * sin φ) := by
  have hx2 := norm_sq_eq b x
  rw [hx] at hx2
  rw [norm_sq_eq b, inner_sub_right, inner_sub_right, inner_sub_right, inner_zpt0, inner_zpt1,
    inner_zpt2]
  have hs : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := sq_sqrt (by linarith)
  have hcs := sin_sq_add_cos_sq φ
  linear_combination (√(1 - h ^ 2)) ^ 2 * hcs + hs - hx2

/-- Radius of the comparison circle. -/
noncomputable def Rad (a h : ℝ) : ℝ := √((1 + h) * (1 - a))

/-- Centre of the comparison circle. -/
noncomputable def ctr (x : R3) (h : ℝ) : ℂ :=
  ⟨√(1 - h ^ 2) * ⟪b 1, x⟫ / Rad ⟪b 0, x⟫ h, √(1 - h ^ 2) * ⟪b 2, x⟫ / Rad ⟪b 0, x⟫ h⟩

theorem Rad_pos {a h : ℝ} (ha : a < 1) (hh : -1 < h) : 0 < Rad a h :=
  sqrt_pos.mpr (mul_pos (by linarith) (by linarith))

theorem Rad_sq {a h : ℝ} (ha : a < 1) (hh : -1 < h) : Rad a h ^ 2 = (1 + h) * (1 - a) :=
  sq_sqrt (mul_pos (by linarith) (by linarith)).le

theorem norm_ctr_sq {x : R3} (hx : ‖x‖ = 1) {h : ℝ} (hh : h ∈ Set.Ioo (-1 : ℝ) 1) (ha : ⟪b 0, x⟫ < 1) :
    ‖ctr b x h‖ ^ 2 = (1 - h) * (1 + ⟪b 0, x⟫) := by
  have hx2 := norm_sq_eq b x
  rw [hx] at hx2
  have hR := Rad_pos ha hh.1
  have hR2 := Rad_sq ha hh.1
  have hs : √(1 - h ^ 2) ^ 2 = 1 - h ^ 2 := sq_sqrt (by nlinarith [hh.1, hh.2])
  rw [Complex.sq_norm, Complex.normSq_mk]
  simp only [ctr]
  field_simp
  linear_combination (⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2) * hs - (1 - h ^ 2) * hx2
    - (1 - h) * (1 + ⟪b 0, x⟫) * hR2

theorem norm_circle_sub_sq {x : R3} (hx : ‖x‖ = 1) {h : ℝ} (hh : h ∈ Set.Ioo (-1 : ℝ) 1)
    (ha : ⟪b 0, x⟫ < 1) (φ : ℝ) :
    ‖circleMap 0 (Rad ⟪b 0, x⟫ h) φ - ctr b x h‖ ^ 2 = ‖zpt b h φ - x‖ ^ 2 := by
  have hR := Rad_pos ha hh.1
  have hR2 := Rad_sq ha hh.1
  have huv := norm_ctr_sq b hx hh ha
  rw [Complex.sq_norm, Complex.normSq_apply] at huv
  dsimp only [ctr] at huv
  rw [norm_zpt_sub_sq b hx (by nlinarith [hh.1, hh.2]), Complex.sq_norm, Complex.normSq_apply]
  have hre : (circleMap 0 (Rad ⟪b 0, x⟫ h) φ - ctr b x h).re
      = Rad ⟪b 0, x⟫ h * cos φ - √(1 - h ^ 2) * ⟪b 1, x⟫ / Rad ⟪b 0, x⟫ h := by
    simp [circleMap, ctr, Complex.exp_re, Complex.mul_re]
  have him : (circleMap 0 (Rad ⟪b 0, x⟫ h) φ - ctr b x h).im
      = Rad ⟪b 0, x⟫ h * sin φ - √(1 - h ^ 2) * ⟪b 2, x⟫ / Rad ⟪b 0, x⟫ h := by
    simp [circleMap, ctr, Complex.exp_im, Complex.mul_im]
  rw [hre, him]
  have hRu : Rad ⟪b 0, x⟫ h * (√(1 - h ^ 2) * ⟪b 1, x⟫ / Rad ⟪b 0, x⟫ h)
      = √(1 - h ^ 2) * ⟪b 1, x⟫ := by field_simp
  have hRv : Rad ⟪b 0, x⟫ h * (√(1 - h ^ 2) * ⟪b 2, x⟫ / Rad ⟪b 0, x⟫ h)
      = √(1 - h ^ 2) * ⟪b 2, x⟫ := by field_simp
  have hcs := sin_sq_add_cos_sq φ
  linear_combination (Rad ⟪b 0, x⟫ h) ^ 2 * hcs + hR2 - 2 * cos φ * hRu - 2 * sin φ * hRv + huv

theorem norm_circle_sub {x : R3} (hx : ‖x‖ = 1) {h : ℝ} (hh : h ∈ Set.Ioo (-1 : ℝ) 1)
    (ha : ⟪b 0, x⟫ < 1) (φ : ℝ) :
    ‖circleMap 0 (Rad ⟪b 0, x⟫ h) φ - ctr b x h‖ = ‖zpt b h φ - x‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (norm_circle_sub_sq b hx hh ha φ)

theorem log_max_eq {x : R3} (hx : ‖x‖ = 1) {h : ℝ} (hh : h ∈ Set.Ioo (-1 : ℝ) 1) (ha : ⟪b 0, x⟫ < 1) :
    log (max (Rad ⟪b 0, x⟫ h) ‖ctr b x h‖) = (1 / 2) * log (kerArg ⟪b 0, x⟫ h) := by
  have hR := Rad_pos ha hh.1
  have hR2 := Rad_sq ha hh.1
  have hc2 := norm_ctr_sq b hx hh ha
  rcases le_total ⟪b 0, x⟫ h with hah | hah
  · have hle : ‖ctr b x h‖ ≤ Rad ⟪b 0, x⟫ h := by
      apply le_of_pow_le_pow_left₀ two_ne_zero hR.le
      rw [hc2, hR2]; nlinarith
    rw [max_eq_left hle, kerArg_of_ge hah, ← hR2, log_pow]
    push_cast; ring
  · have hle : Rad ⟪b 0, x⟫ h ≤ ‖ctr b x h‖ := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      rw [hc2, hR2]; nlinarith
    rw [max_eq_right hle, kerArg_of_le hah, ← hc2, log_pow]
    push_cast; ring

/-- **Circle mean** of `log 1/|· − x|` at height `h`. -/
theorem circle_log {x : R3} (hx : ‖x‖ = 1) {h : ℝ} (hh : h ∈ Set.Ioo (-1 : ℝ) 1) (ha : ⟪b 0, x⟫ < 1) :
    IntervalIntegrable (fun φ => log (1 / ‖zpt b h φ - x‖)) volume 0 (2 * π) ∧
    ∫ φ in (0)..(2 * π), log (1 / ‖zpt b h φ - x‖)
      = 2 * π * (-(1 / 2) * log (kerArg ⟪b 0, x⟫ h)) := by
  have hR := Rad_pos ha hh.1
  have heq : ∀ φ, log (1 / ‖zpt b h φ - x‖)
      = -log ‖circleMap 0 (Rad ⟪b 0, x⟫ h) φ - ctr b x h‖ := fun φ => by
    rw [norm_circle_sub b hx hh ha, one_div, log_inv]
  have hci : CircleIntegrable (fun w => log ‖w - ctr b x h‖) 0 (Rad ⟪b 0, x⟫ h) :=
    circleIntegrable_log_norm_sub_const _
  have hfun : (fun φ => log (1 / ‖zpt b h φ - x‖))
      = fun φ => -log ‖circleMap 0 (Rad ⟪b 0, x⟫ h) φ - ctr b x h‖ := funext heq
  refine ⟨by rw [hfun]; exact hci.neg, ?_⟩
  rw [hfun, intervalIntegral.integral_neg]
  have hav := circleAverage_log_eq_log_max (c := ctr b x h) hR
  rw [circleAverage_def, smul_eq_mul, log_max_eq b hx hh ha] at hav
  have h2pi : (2 * π) ≠ 0 := by positivity
  have : ∫ θ in (0)..(2 * π), log ‖circleMap 0 (Rad ⟪b 0, x⟫ h) θ - ctr b x h‖
      = 2 * π * ((1 / 2) * log (kerArg ⟪b 0, x⟫ h)) := by
    rw [← hav]; field_simp
  rw [this]; ring

/-! ## 3. The cap estimate -/

/-- Height profile: the circle mean of `U = Σ_j log 1/|· − x_j|` at height `h`. -/
noncomputable def gfun {N : ℕ} (X : Config N) (h : ℝ) : ℝ :=
  ∑ j, -(1 / 2) * log (kerArg ⟪b 0, X j⟫ h)

theorem norm_b0 : ‖b 0‖ = 1 := b.orthonormal.1 0

theorem inner_b0_bounds {x : R3} (hx : ‖x‖ = 1) : -1 ≤ ⟪b 0, x⟫ ∧ ⟪b 0, x⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm (b 0) x
  rw [norm_b0 b, hx, mul_one] at h
  exact abs_le.mp h

theorem norm_b0_sub_sq {x : R3} (hx : ‖x‖ = 1) : ‖b 0 - x‖ ^ 2 = 2 - 2 * ⟪b 0, x⟫ := by
  rw [norm_sub_sq_real, norm_b0 b, hx]; ring

theorem potential_ge {N : ℕ} (hN : 2 ≤ N) {X : Config N} (hX : Adm N X)
    (hmin : ∀ Y, Adm N Y → V N X ≤ V N Y) {y : R3} (hy : ‖y‖ = 1) (hyX : ∀ j, y ≠ X j) :
    2 * V N X / ((N : ℝ) - 1) ≤ ∑ j, log (1 / ‖y - X j‖) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_le_iff₀ (by linarith)]
  have := RouteACov.two_V_le_potential hX hmin hy hyX
  rwa [mul_comm ((N : ℝ) - 1)] at this

/-- On every circle avoiding the points, the circle mean of `U` is at least `2V/(N−1)`. -/
theorem g_ge {N : ℕ} (hN : 2 ≤ N) {X : Config N} (hX : Adm N X)
    (hmin : ∀ Y, Adm N Y → V N X ≤ V N Y) (hlt : ∀ j, ⟪b 0, X j⟫ < 1)
    {h : ℝ} (hh : h ∈ Set.Ioo (-1 : ℝ) 1) (hne : ∀ j, h ≠ ⟪b 0, X j⟫) :
    2 * V N X / ((N : ℝ) - 1) ≤ gfun b X h := by
  have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
  have hpt : ∀ φ, 2 * V N X / ((N : ℝ) - 1) ≤ ∑ j, log (1 / ‖zpt b h φ - X j‖) := fun φ =>
    potential_ge hN hX hmin (norm_zpt b hh2 φ) fun j hj => hne j (by rw [← hj, inner_zpt0])
  have hci := fun j => circle_log b (hX.1 j) hh (hlt j)
  have hint : IntervalIntegrable (fun φ => ∑ j, log (1 / ‖zpt b h φ - X j‖)) volume 0 (2 * π) := by
    have h2 : (fun φ => ∑ j, log (1 / ‖zpt b h φ - X j‖))
        = ∑ j : Fin N, fun φ => log (1 / ‖zpt b h φ - X j‖) := by
      ext φ; simp [Finset.sum_apply]
    rw [h2]
    exact IntervalIntegrable.sum (μ := volume) (a := 0) (b := 2 * π) Finset.univ
      (fun j _ => (hci j).1)
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * π)
    intervalIntegrable_const hint (fun φ _ => hpt φ)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_finsetSum (fun j _ => (hci j).1),
    Finset.sum_congr rfl (fun j _ => (hci j).2), ← Finset.mul_sum, smul_eq_mul, sub_zero] at hmono
  exact le_of_mul_le_mul_left hmono (by positivity)

/-- **Cap estimate.** If the cap of chordal radius `r ≤ 1` around `b 0` contains no point of a
global minimiser, then `N r⁴/64 ≤ N κ − 2V/(N − 1)`. -/
theorem cap_bound {N : ℕ} (hN : 2 ≤ N) {X : Config N} (hX : Adm N X)
    (hmin : ∀ Y, Adm N Y → V N X ≤ V N Y) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hfar : ∀ j, r ≤ ‖b 0 - X j‖) :
    (N : ℝ) * r ^ 4 / 64 ≤ N * kappa - 2 * V N X / ((N : ℝ) - 1) := by
  set m := 2 * V N X / ((N : ℝ) - 1) with hm
  set h₀ := 1 - r ^ 2 / 2 with hh₀
  have hr2 : 0 < r ^ 2 := by positivity
  have hr21 : r ^ 2 ≤ 1 := by nlinarith
  have hh₀1 : 1 / 2 ≤ h₀ := by rw [hh₀]; linarith
  have hh₀2 : h₀ < 1 := by rw [hh₀]; linarith
  have ha : ∀ j, -1 ≤ ⟪b 0, X j⟫ ∧ ⟪b 0, X j⟫ ≤ h₀ := fun j => by
    refine ⟨(inner_b0_bounds b (hX.1 j)).1, ?_⟩
    have h1 := norm_b0_sub_sq b (hX.1 j)
    have h2 : r ^ 2 ≤ ‖b 0 - X j‖ ^ 2 := pow_le_pow_left₀ hr0.le (hfar j) 2
    rw [hh₀]; linarith
  have hlt : ∀ j, ⟪b 0, X j⟫ < 1 := fun j => lt_of_le_of_lt (ha j).2 hh₀2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- integrability and integral of the profile
  have hgi : IntervalIntegrable (gfun b X) volume (-1) 1 := by
    have h2 : gfun b X = ∑ j : Fin N, fun h => -(1 / 2) * log (kerArg ⟪b 0, X j⟫ h) := by
      ext h; simp [gfun, Finset.sum_apply]
    rw [h2]
    exact IntervalIntegrable.sum (μ := volume) (a := -1) (b := 1) Finset.univ
      (fun j _ => ((ii_kerArg (ha j).1 (hlt j)).const_mul (-(1 / 2))))
  have hgint : ∫ h in (-1)..1, gfun b X h = N * (1 - 2 * log 2) := by
    unfold gfun
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => (ii_kerArg (ha j).1 (hlt j)).const_mul _)]
    have hj : ∀ j ∈ Finset.univ, ∫ h in (-1)..1, -(1 / 2) * log (kerArg ⟪b 0, X j⟫ h)
        = -(1 / 2) * (4 * log 2 - 2) := fun j _ => by
      rw [intervalIntegral.integral_const_mul, integral_log_kerArg (ha j).1 (hlt j)]
    rw [Finset.sum_congr rfl hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  -- the profile on `[h₀, 1]`
  have hgval : ∀ h ∈ Set.Icc h₀ 1,
      gfun b X h = gfun b X 1 - (N / 2) * log ((1 + h) / 2) := by
    intro h hh
    unfold gfun
    have hj : ∀ j ∈ Finset.univ, -(1 / 2) * log (kerArg ⟪b 0, X j⟫ h)
        = -(1 / 2) * log (kerArg ⟪b 0, X j⟫ 1) - (1 / 2) * log ((1 + h) / 2) := by
      intro j _
      have hj1 := hlt j
      have hj2 := (ha j).2
      rw [kerArg_of_ge (by linarith [hh.1]), kerArg_of_ge (by linarith),
        log_mul (by linarith [hh.1] : (0:ℝ) < 1 + h).ne' (by linarith : (0:ℝ) < 1 - _).ne',
        log_mul (by norm_num : (1:ℝ) + 1 ≠ 0) (by linarith : (0:ℝ) < 1 - _).ne',
        log_div (by linarith [hh.1] : (0:ℝ) < 1 + h).ne' (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
      ring
    rw [Finset.sum_congr rfl hj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  -- the centre value
  have hg1 : m ≤ gfun b X 1 := by
    have hne : ∀ j, b 0 ≠ X j := fun j hj => by
      have h1 := hlt j
      rw [← hj, real_inner_self_eq_norm_sq, norm_b0 b] at h1
      norm_num at h1
    have := potential_ge hN hX hmin (norm_b0 b) hne
    convert this using 1
    unfold gfun
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : kerArg ⟪b 0, X j⟫ 1 = ‖b 0 - X j‖ ^ 2 := by
      rw [kerArg_of_ge (hlt j).le, norm_b0_sub_sq b (hX.1 j)]; ring
    rw [hk, log_pow, show log (1 / ‖b 0 - X j‖) = -log ‖b 0 - X j‖ by rw [one_div, log_inv]]
    push_cast
    ring
  -- pointwise lower bound on `[h₀, 1]`
  have hpw : ∀ h ∈ Set.Icc h₀ 1, (N : ℝ) / 4 * (1 - h) ≤ gfun b X h - m := by
    intro h hh
    rw [hgval h hh]
    have hl := log_le_sub_one_of_pos (by linarith [hh.1] : (0:ℝ) < (1 + h) / 2)
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ N / 2)
    nlinarith
  -- nonnegativity on `[-1, h₀]` away from finitely many heights
  have hE : (({-1, 1} : Set ℝ) ∪ Set.range (fun j => ⟪b 0, X j⟫)).Finite :=
    ((Set.finite_singleton 1).insert (-1)).union (Set.finite_range _)
  have hae : ∀ᵐ h ∂(volume : Measure ℝ), h ∉ ({-1, 1} : Set ℝ) ∪ Set.range (fun j => ⟪b 0, X j⟫) :=
    measure_eq_zero_iff_ae_notMem.mp (hE.measure_zero volume)
  have hI1 : IntervalIntegrable (fun h => gfun b X h - m) volume (-1) h₀ :=
    (hgi.sub intervalIntegrable_const).mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hh₀2.le⟩)))
  have hI2 : IntervalIntegrable (fun h => gfun b X h - m) volume h₀ 1 :=
    (hgi.sub intervalIntegrable_const).mono_set
      (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hh₀2.le⟩)) Set.right_mem_uIcc)
  have hnn : 0 ≤ ∫ h in (-1)..h₀, (gfun b X h - m) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict (by linarith)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae] with h hEh hI
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      not_or, not_exists] at hEh
    obtain ⟨⟨h1, h2⟩, h3⟩ := hEh
    have hIoo : h ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hI.1 (Ne.symm h1), lt_of_le_of_ne (hI.2.trans hh₀2.le) h2⟩
    have := g_ge b hN hX hmin hlt hIoo (fun j hj => h3 j hj.symm)
    simp only [Pi.zero_apply]
    linarith
  -- assemble
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have htot : ∫ h in (-1)..1, (gfun b X h - m) = N * (1 - 2 * log 2) - 2 * m := by
    rw [intervalIntegral.integral_sub hgi intervalIntegrable_const, hgint,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono : ∫ h in h₀..1, (N : ℝ) / 4 * (1 - h) ≤ ∫ h in h₀..1, (gfun b X h - m) :=
    intervalIntegral.integral_mono_on hh₀2.le
      ((by fun_prop : Continuous fun h : ℝ => (N : ℝ) / 4 * (1 - h)).intervalIntegrable _ _) hI2 hpw
  have hlin : ∫ h in h₀..1, (N : ℝ) / 4 * (1 - h) = (N : ℝ) / 4 * ((1 - h₀) ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (a := h₀) (b := 1) 1
    rw [this, integral_id]
    ring
  have hsq : (1 - h₀) ^ 2 = r ^ 4 / 4 := by rw [hh₀]; ring
  unfold kappa
  rw [hlin, hsq] at hmono
  rw [htot] at hsplit
  nlinarith

/-! ## 4. Lemma Cov-weak -/

/-- Every unit vector is the first vector of an orthonormal basis of `ℝ³`. -/
theorem exists_basis {y : R3} (hy : ‖y‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 0 = y := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).restrict (fun _ : Fin 3 => y)) := by
    constructor
    · intro i; simpa using hy
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

theorem rhoN_pow_four {N : ℕ} (hN : 2 ≤ N) : RouteA.rhoN N ^ 4 = 32 * Real.log N / N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have harg : 0 < 32 * Real.log N / N := by
    have : 0 < Real.log N := Real.log_pos (by linarith)
    positivity
  unfold RouteA.rhoN
  rw [← Real.rpow_natCast, ← Real.rpow_mul harg.le]
  norm_num

theorem rhoN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < RouteA.rhoN N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : 0 < Real.log N := Real.log_pos (by linarith)
  unfold RouteA.rhoN
  positivity

/-- `(1 + ε) ρ_N < 1` eventually. -/
theorem rho_small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, (1 + ε) * RouteA.rhoN N < 1 := by
  have ht : Tendsto (fun N : ℕ => Real.log N / N) atTop (nhds 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    exact this.congr fun N => by simp
  have hδ : (0 : ℝ) < 1 / (32 * (1 + ε) ^ 4) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hδ), eventually_ge_atTop 2] with N hN hN2
  have h4 := rhoN_pow_four hN2
  have hρ := rhoN_pos hN2
  have hlt : ((1 + ε) * RouteA.rhoN N) ^ 4 < 1 ^ 4 := by
    rw [mul_pow, h4, one_pow]
    have h1 : 32 * Real.log N / N < 32 * (1 / (32 * (1 + ε) ^ 4)) := by
      rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hN (by norm_num)
    have h2 : 32 * (1 / (32 * (1 + ε) ^ 4)) * (1 + ε) ^ 4 = 1 := by field_simp
    have h3 : (1 + ε) ^ 4 * (32 * Real.log N / N) < (1 + ε) ^ 4 * (32 * (1 / (32 * (1 + ε) ^ 4))) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    linarith
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hlt

/-- Uniform version of `RouteACov.cov_tail`. -/
theorem tail_unif (c : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℝ, 0 ≤ r →
      (N : ℝ) * r ^ 4 / 64 ≤ Real.log N / 2 + c → r ≤ (1 + ε) * RouteA.rhoN N := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 (|c| / (2 * ε))), eventually_ge_atTop 2]
    with N hL hN2 r hr hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLc : |c| / (2 * ε) ≤ Real.log N := le_trans (le_max_right _ _) hL
  have hcε : c ≤ 2 * ε * Real.log N := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * ε)).mp hLc
    linarith [le_abs_self c]
  have harg : 0 < 32 * Real.log N / N := by
    have : 0 < Real.log N := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hL)
    positivity
  have hρ4 := rhoN_pow_four hN2
  have hρ0 := (rhoN_pos hN2).le
  have h1ε : 1 + 4 * ε ≤ (1 + ε) ^ 4 := by nlinarith [sq_nonneg ε, pow_pos hε 3, pow_pos hε 4]
  have hr4 : r ^ 4 ≤ ((1 + ε) * RouteA.rhoN N) ^ 4 := by
    rw [mul_pow, hρ4]
    have hb : r ^ 4 ≤ 64 * (Real.log N / 2 + c) / N := by
      rw [le_div_iff₀ hNpos]; linarith
    calc r ^ 4 ≤ 64 * (Real.log N / 2 + c) / N := hb
      _ ≤ (1 + 4 * ε) * (32 * Real.log N / N) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hNpos]; nlinarith
      _ ≤ (1 + ε) ^ 4 * (32 * Real.log N / N) :=
          mul_le_mul_of_nonneg_right h1ε harg.le
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hr4

/-- From `V ≥ A_N − C`: `N κ − 2V/(N − 1) ≤ ½ log N + c'`. -/
theorem gap_bound {N : ℕ} (hN : 2 ≤ N) {C v : ℝ} (hv : -C ≤ v - AN N) :
    N * kappa - 2 * v / ((N : ℝ) - 1)
      ≤ Real.log N / 2 + 2 * (|kappa| + |CBHS| + |2 * C| + 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hN1 : (0 : ℝ) < N - 1 := by linarith
  have hlog : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  set c' := 2 * (|kappa| + |CBHS| + |2 * C| + 1) with hc'
  have hc0 : 0 ≤ c' := by positivity
  unfold AN at hv
  have h1 : -|kappa| * N ≤ kappa * N :=
    mul_le_mul_of_nonneg_right (neg_abs_le _) hN0
  have h2 : -|CBHS| * N ≤ CBHS * N := mul_le_mul_of_nonneg_right (neg_abs_le _) hN0
  have h3 : 2 * C ≤ |2 * C| * N := (le_abs_self _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  have h4 : 0 ≤ c' * (N - 2) := mul_nonneg hc0 (by linarith)
  have key : (N * kappa - (Real.log N / 2 + c')) * ((N : ℝ) - 1) ≤ 2 * v := by
    nlinarith
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  rwa [le_div_iff₀ hN1]

/-- **Lemma Cov-weak.** If `V*_N ≥ A_N − C` eventually, then for every `ε > 0`, eventually every
point of `S²` lies within `(1 + ε) ρ_N` of every global minimiser. -/
theorem cov_weak (C : ℝ) (hlow : ∀ᶠ N : ℕ in atTop, -C ≤ Vstar N - AN N) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X : Config N, Adm N X → (∀ Y, Adm N Y → V N X ≤ V N Y) →
      ∀ y : R3, ‖y‖ = 1 → ∃ j, ‖y - X j‖ ≤ (1 + ε) * RouteA.rhoN N := by
  filter_upwards [hlow, tail_unif (2 * (|kappa| + |CBHS| + |2 * C| + 1)) (ε / 2)
    (by positivity), rho_small ε hε, eventually_ge_atTop 2] with N hlowN htail hsmall hN
  intro X hX hmin y hy
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := exists_basis hy
  have hρ := rhoN_pos hN
  have hr0 : 0 < (1 + ε) * RouteA.rhoN N := by positivity
  have hcap := cap_bound b hN hX hmin hr0 hsmall.le (fun j => by rw [hb]; exact (hcon j).le)
  rw [RouteACov.V_eq_Vstar hX hmin] at hcap
  have hg := gap_bound hN hlowN
  have := htail _ hr0.le (hcap.trans hg)
  nlinarith

/-- **Cov-weak from Proposition A1** (Chandler's formulation): A1 gives `V* ≥ A_N − C`. -/
theorem cov_weak_of_A1 {Nbox : ℕ → ℝ} (hNbox : ∀ N, 0 ≤ Nbox N)
    (hA : ChandlerSpec.A1Statement Nbox) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ X : Config N, Adm N X → (∀ Y, Adm N Y → V N X ≤ V N Y) →
      ∀ y : R3, ‖y‖ = 1 → ∃ j, ‖y - X j‖ ≤ (1 + ε) * RouteA.rhoN N := by
  refine cov_weak 2409000 ?_ ε hε
  filter_upwards [ChandlerSpec.hA1_of_A1Statement hA] with N hN
  have h1 := hNbox N
  have h2 := ChandlerSpec.eta1_pos
  have h3 : ChandlerSpec.eta1 ≤ 1 := by unfold ChandlerSpec.eta1; norm_num
  nlinarith

end RouteASphere
end RSZ
