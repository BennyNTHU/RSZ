import Mathlib
import RouteA.Fiala.FialaIn
import RouteA.Fiala.AreaGlob
import RouteA.RF.RF

/-!
# Route A, item 8, milestone M8, brick (m1): the inner sweep on the Fiala surface

Lemma R_F, inner sweep (`Q ≥ 1`), in the language of the Fiala pipeline: the sources are the
vertices `Z_a`, `a ∈ W` (the group `W′`), with zero offsets, so `f = d_L(W′, ·)`. The unit is
`λ > 0` (`λ = Kτ₁` in `routeA.tex`), the sweep time is `T = 17λ`.

Inputs, as hypotheses (discharged by later bricks of M8):
* `hhemi` : `Ω̄_T = {f ≤ T}` lies in an open hemisphere (from `rf_contain_v`, `Ω_T ⊂ U`);
* `hdom` : `2π c(u) − ω(u) ≤ 5π/3 + d(u)` on `(0, T)`, with `d ≥ 0` and
  `∫_0^T d ≤ (π e^η + 0.07 + 0.99) λ`. Here `d` collects the connectedness term
  `2π (c − 1)_+` (initial term `L₀`) and the swallowing error `Err`, and `5π/3 = 2π − π/3`
  uses `ω ≥ π/3 Q − Err` with `Q ≥ 1`;
* `harea` : the area lower bound `λ² e^{−2η}(π T′² − 0.86) ≤ Σ_T area(T° ∩ Ω_T)` (round disc
  of radius `λT′` inside `Ω_T`, `rf_disc_v`).

Results:
* `lam_le_small` : `Λ(x) ≤ C x` for `x ≥ 0` (point sources: `Λ(0⁺) = 0`);
* `lam_inner_bound` : `Λ(t) ≤ 5π/3 t + ∫_0^T d` for `0 < t ≤ T` (Fiala, `fiala_inner`, `x ↓ 0`);
* `area_inner_upper` : `Σ_T area(T° ∩ Ω_T) ≤ D T + 5π/6 T²` (M7, `area_le_lam`);
* `inner_sweep` : **the contradiction** (`RouteARF.rf_inner_pts`, rescaled by `λ`).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec intervalIntegral
open scoped ENNReal RealInnerProductSpace

section Small

variable {N : ℕ} (Z : Fin N → Space) (s : ℝ) (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty)
  (oW : Fin Sr.M → NNReal)

/-- **Point sources: `Λ(x) ≤ C x`.** Every candidate level is `≥ 0` and every alive angle set
has measure `≤ 2π`. -/
theorem lam_le_small (R : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Lam Z s Sr W hW oW R x ≤
      2 * π * ((surfTri Z).card * (LP s Sr.k R ×ˢ Dv Z s Sr W hW oW).card) * x := by
  have hterm : ∀ T ∈ surfTri Z, LamT Z s Sr W hW oW R T x ≤
      (LP s Sr.k R ×ˢ Dv Z s Sr W hW oW).card * (2 * π * x) := by
    intro T _
    unfold LamT
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun g hg => ?_
    have hg2 : 0 ≤ g.2 := by
      obtain ⟨-, h2⟩ := Finset.mem_product.mp hg
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h2
      rw [← hj]
      exact fW_nonneg Sr W hW oW _
    have h1 : max (x - g.2) 0 ≤ x := max_le (by linarith) hx
    have h2 : volume.real (frontP Z s Sr W hW oW T x (g.1, x - g.2) ∩ Ioc 0 (2 * π)) ≤ 2 * π := by
      refine (measureReal_mono inter_subset_right measure_Ioc_lt_top.ne).trans ?_
      rw [Real.volume_real_Ioc_of_le (by positivity)]
      simp
    calc max (x - g.2) 0 * volume.real (frontP Z s Sr W hW oW T x (g.1, x - g.2) ∩ Ioc 0 (2 * π))
        ≤ x * (2 * π) := mul_le_mul h1 h2 measureReal_nonneg hx
      _ = 2 * π * x := by ring
  unfold Lam
  rw [← nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
  rw [nsmul_eq_mul]
  ring

end Small

/-- `∫_0^b (A + κu) du = A b + κ b²/2`. -/
theorem integral_lin (A κ b : ℝ) : ∫ u in (0:ℝ)..b, (A + κ * u) = A * b + κ * b ^ 2 / 2 := by
  rw [integral_add intervalIntegrable_const ((continuous_const_mul κ).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]
  ring

section Inner

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty}
  {oW : Fin Sr.M → NNReal}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)

include hZ hinj hpos hN hs

omit hZ hinj hpos hN hs in
/-- The Fiala integrand `2π c − ω` is integrable once all sources are active. -/
theorem integrand_integrable {x t : ℝ} (hxt : x ≤ t) (hact : ∀ a ∈ W, (oW a : ℝ) ≤ x) :
    IntervalIntegrable (fun u => 2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u)
      volume x t := by
  refine IntervalIntegrable.sub ?_ (omega_integrable x t)
  refine IntervalIntegrable.const_mul ?_ _
  refine AntitoneOn.intervalIntegrable fun u hu v hv huv => ?_
  rw [uIcc_of_le hxt] at hu hv
  exact_mod_cast cls_antiOn Z s Sr W oW hact hu.1 hv.1 huv

/-- **Inner Fiala with `x ↓ 0`.** Zero offsets, `Ω̄_T` in an open hemisphere, and
`2π c − ω ≤ 5π/3 + d` with `d ≥ 0` on `(0, T)`. Then `Λ(t) ≤ 5π/3 t + ∫_0^T d` for
`0 < t ≤ T`. -/
theorem lam_inner_bound {T R : ℝ} (hR : T + 2 ≤ R) (hact : ∀ a ∈ W, (oW a : ℝ) = 0)
    {n : Space} (hn : ‖n‖ = 1)
    (hhemi : ∀ y : Space, ‖y‖ = 1 → fW Z s Sr W hW oW y ≤ T → 0 < ⟪n, y⟫)
    {d : ℝ → ℝ} (hdi : IntervalIntegrable d volume 0 T) (hd0 : ∀ u ∈ Icc 0 T, 0 ≤ d u)
    (hdom : ∀ u ∈ Ioo 0 T,
      2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u ≤ 5 * π / 3 + d u)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    Lam Z s Sr W hW oW R t ≤ 5 * π / 3 * t + ∫ u in (0:ℝ)..T, d u := by
  set C := 2 * π * ((surfTri Z).card * (LP s Sr.k R ×ˢ Dv Z s Sr W hW oW).card) with hC
  have hC0 : 0 ≤ C := by positivity
  set B := 5 * π / 3 * t + ∫ u in (0:ℝ)..T, d u with hB
  have key : ∀ x ∈ Ioo 0 t, Lam Z s Sr W hW oW R t ≤ C * x + B := by
    intro x hx
    have hact' : ∀ a ∈ W, (oW a : ℝ) ≤ x := fun a ha => by rw [hact a ha]; exact hx.1.le
    have hF := fiala_inner hZ hinj hpos hN hs hx.2 (by linarith : t + 2 ≤ R) hact' hn
      (fun y hy hyt => hhemi y hy (hyt.trans htT))
    have hsmall := lam_le_small Z s Sr W hW oW R hx.1.le
    have hdi' : IntervalIntegrable d volume x t :=
      hdi.mono_set (by
        rw [uIcc_of_le hx.2.le, uIcc_of_le (ht0.le.trans htT)]
        exact Icc_subset_Icc hx.1.le htT)
    have hmono : ∫ u in x..t, (2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u) ≤
        ∫ u in x..t, (5 * π / 3 + d u) :=
      integral_mono_on_of_le_Ioo hx.2.le
        (integrand_integrable hx.2.le hact')
        (intervalIntegrable_const.add hdi')
        fun u hu => hdom u ⟨hx.1.trans hu.1, hu.2.trans_le htT⟩
    have hsplit : ∫ u in x..t, (5 * π / 3 + d u) = 5 * π / 3 * (t - x) + ∫ u in x..t, d u := by
      rw [integral_add intervalIntegrable_const hdi', intervalIntegral.integral_const,
        smul_eq_mul, mul_comm]
    have hd : ∫ u in x..t, d u ≤ ∫ u in (0:ℝ)..T, d u :=
      integral_mono_interval hx.1.le hx.2.le htT
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu =>
          hd0 u ⟨hu.1.le, hu.2⟩)) hdi
    have : 0 ≤ 5 * π / 3 * x := by have := hx.1; positivity
    rw [hB]
    linarith
  by_contra hlt
  push Not at hlt
  set x := min (t / 2) ((Lam Z s Sr W hW oW R t - B) / (2 * (C + 1))) with hxd
  have hgap : 0 < Lam Z s Sr W hW oW R t - B := by linarith
  have hx0 : 0 < x := lt_min (by linarith) (by positivity)
  have hxt : x < t := (min_le_left _ _).trans_lt (by linarith)
  have hxle : x ≤ (Lam Z s Sr W hW oW R t - B) / (2 * (C + 1)) := min_le_right _ _
  have h1 := key x ⟨hx0, hxt⟩
  have h2 : C * x ≤ (C + 1) * x := by nlinarith
  have h3 : (C + 1) * x ≤ (Lam Z s Sr W hW oW R t - B) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    rw [le_div_iff₀ (by positivity)] at hxle
    nlinarith
  linarith

/-- **Upper area bound of the inner sweep.** Under the hypotheses of `lam_inner_bound`, with
`D = ∫_0^T d`: `Σ_T area(T° ∩ Ω_T) ≤ D T + 5π/6 T²`. -/
theorem area_inner_upper {T R : ℝ} (hT : 0 < T) (hR : T + 2 ≤ R)
    (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {n : Space} (hn : ‖n‖ = 1)
    (hhemi : ∀ y : Space, ‖y‖ = 1 → fW Z s Sr W hW oW y ≤ T → 0 < ⟪n, y⟫)
    {d : ℝ → ℝ} (hdi : IntervalIntegrable d volume 0 T) (hd0 : ∀ u ∈ Icc 0 T, 0 ≤ d u)
    (hdom : ∀ u ∈ Ioo 0 T,
      2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u ≤ 5 * π / 3 + d u) :
    ∑ T' ∈ surfTri Z, volume {z | z ∈ Topen s ∧ Ftri Z s Sr W hW oW T' z < T} ≤
      ENNReal.ofReal ((∫ u in (0:ℝ)..T, d u) * T + 5 * π / 6 * T ^ 2) := by
  set D := ∫ u in (0:ℝ)..T, d u with hDd
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hT.le fun u hu => hd0 u hu
  set b : ℝ → ℝ := fun u => D + 5 * π / 3 * u with hbd
  have hbc : Continuous b := by fun_prop
  refine (area_le_lam hZ hinj hpos hN hs (by linarith : T ≤ R)).trans ?_
  refine (setLIntegral_mono (ENNReal.measurable_ofReal.comp hbc.measurable)
    fun u hu => ENNReal.ofReal_le_ofReal
      ((lam_inner_bound hZ hinj hpos hN hs hR hact hn hhemi hdi hd0 hdom hu.1 hu.2.le).trans
        (le_of_eq (add_comm _ _)))).trans (le_of_eq ?_)
  show ∫⁻ u in Ioo 0 T, ENNReal.ofReal (b u) = _
  have hint : IntegrableOn b (Ioo 0 T) volume :=
    (hbc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu => by
      have := hu.1; simp only [hbd]; positivity)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  congr 1
  simp only [hbd]
  rw [integral_lin]
  ring

/-- **Brick (m1): the inner sweep contradiction on the Fiala surface.** Unit `λ > 0`, sweep
time `T = 17λ`, `η ∈ [0, 0.011]`, `ℓ ∈ [20, 21]`. With zero offsets, `Ω̄_T` in an open
hemisphere, `2π c − ω ≤ 5π/3 + d` on `(0, T)` with `d ≥ 0` and
`∫_0^T d ≤ (π e^η + 0.07 + 0.99) λ`, the area of `Ω_T` cannot reach
`λ² e^{−2η}(π (e^{−η}(17 − 0.01ℓ))² − 0.86)`. -/
theorem inner_sweep {η ℓ lam R : ℝ} (hη : 0 ≤ η ∧ η ≤ 0.011) (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21)
    (hlam : 0 < lam) (hR : 17 * lam + 2 ≤ R) (hact : ∀ a ∈ W, (oW a : ℝ) = 0)
    {n : Space} (hn : ‖n‖ = 1)
    (hhemi : ∀ y : Space, ‖y‖ = 1 → fW Z s Sr W hW oW y ≤ 17 * lam → 0 < ⟪n, y⟫)
    {d : ℝ → ℝ} (hdi : IntervalIntegrable d volume 0 (17 * lam))
    (hd0 : ∀ u ∈ Icc 0 (17 * lam), 0 ≤ d u)
    (hdint : ∫ u in (0:ℝ)..17 * lam, d u ≤ (π * exp η + 0.07 + 0.99) * lam)
    (hdom : ∀ u ∈ Ioo 0 (17 * lam),
      2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u ≤ 5 * π / 3 + d u)
    (harea : ENNReal.ofReal (lam ^ 2 * (exp (-(2 * η)) *
        (π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 - 0.86))) ≤
      ∑ T' ∈ surfTri Z, volume {z | z ∈ Topen s ∧ Ftri Z s Sr W hW oW T' z < 17 * lam}) :
    False := by
  have hT : 0 < 17 * lam := by linarith
  have hup := (harea.trans (area_inner_upper hZ hinj hpos hN hs hT hR hact hn hhemi hdi hd0
    hdom))
  set D := ∫ u in (0:ℝ)..17 * lam, d u with hDd
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hT.le fun u hu => hd0 u hu
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hup
  -- rescale by `λ`: the unit-length sweep of `rf_inner_pts`
  set D₁ := D / lam with hD₁
  have hDD : D = D₁ * lam := by rw [hD₁]; field_simp
  have hD₁le : D₁ ≤ π * exp η + 0.07 + 0.99 := by
    rw [hD₁, div_le_iff₀ hlam]; linarith
  have hlow : exp (-(2 * η)) * (π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 - 0.86) ≤
      D₁ * 17 + 5 * π / 6 * 17 ^ 2 := by
    have hl2 : 0 < lam ^ 2 := by positivity
    have : lam ^ 2 * (exp (-(2 * η)) * (π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 - 0.86)) ≤
        lam ^ 2 * (D₁ * 17 + 5 * π / 6 * 17 ^ 2) := by
      rw [hDD] at hup; nlinarith
    exact le_of_mul_le_mul_left this hl2
  refine RouteARF.rf_inner_pts hη hℓ
    (len := fun t => (π * exp η + 0.07 + 0.99) + 5 * π / 3 * t)
    ((continuous_const.add (continuous_const_mul _)).intervalIntegrable _ _) le_rfl le_rfl
    (fun t _ => le_of_eq (by ring)) rfl ?_
  have hval : ∫ t in (0:ℝ)..17, ((π * exp η + 0.07 + 0.99) + 5 * π / 3 * t) =
      (π * exp η + 0.07 + 0.99) * 17 + 5 * π / 6 * 17 ^ 2 := by
    rw [integral_lin]
    ring
  rw [hval]
  nlinarith

end Inner

end RouteAGL
end RSZ
