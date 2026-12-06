/-
Route A, items 4 and 6 (`hcov`): consequences of box-goodness in Chandler's chart, proved
against his Lean development `spherical-log-energy`, and compiled in this project together
with it (`Chandler/`).

No hypotheses beyond separation (and `N ≥ 13`, resp. `N ≥ 60000`). Main results:

* `arc_sector_bound` : an arc of half-width `δ` free of facet directions of positive width
  forces `2δ ≤` (clip-circle part of the arc).
* `sites_far` (A1) : if all facets of positive width have `‖a‖ ≥ 1.0744`, so do all sites.
* `covering` (CL) : for a box-good cell every direction `u` has a facet of positive width with
  `⟪u,a⟫ ≥ 0.8645‖a‖`.
* `nearest_chart`, `exposed_physical` (A3) : for a *core-good* cell `i` (box-good with all
  physical neighbours box-good) every strictly exposed partner is a physical neighbour.
* `delaunayDeg_eq_six` : a core-good cell has strict Delaunay degree `6`.
* `triangle_good` (Claim B) : for `N ≥ 60000` every strict Delaunay triangle `(i,j,k)` at a
  core-good cell `i` is `0.01`-good: the linear part `L` of the affine map from the
  equilateral triangle of side `a_N` satisfies `e^{-0.02}|v|² ≤ |Lv|² ≤ e^{0.02}|v|²`.
-/
import SphericalFacetCount
import SphericalSectorSummation
import SphericalExposedFacets
import SectorCover

noncomputable section
open Set Finset Real MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalLogEnergy
namespace RouteAExt
namespace Hcov

/-! ## Arc indicator -/

/-- Indicator of the unit directions within angle `δ` of `u₀`. -/
def arcF (u₀ : ℂ) (δ : ℝ) : ℂ → ℝ := {v : ℂ | cos δ < ⟪v, u₀⟫}.indicator fun _ => 1

theorem arcF_nonneg (u₀ : ℂ) (δ : ℝ) (v : ℂ) : 0 ≤ arcF u₀ δ v := by
  unfold arcF; exact indicator_nonneg (fun _ _ => zero_le_one) v

theorem arcF_le_one (u₀ : ℂ) (δ : ℝ) (v : ℂ) : arcF u₀ δ v ≤ 1 := by
  unfold arcF; exact indicator_le_self' (fun _ _ => zero_le_one) v

theorem inner_meridian (θ φ : ℝ) : ⟪meridianUnit θ, meridianUnit φ⟫ = cos (θ - φ) := by
  rw [cos_sub]
  simp [meridianUnit, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

theorem measurable_arc_comp (u₀ : ℂ) (δ : ℝ) :
    Measurable fun θ : ℝ => arcF u₀ δ (meridianUnit θ) := by
  have hm : Continuous meridianUnit := by unfold meridianUnit; fun_prop
  have hopen : IsOpen {v : ℂ | cos δ < ⟪v, u₀⟫} :=
    isOpen_lt continuous_const (by fun_prop)
  exact (measurable_one.indicator hopen.measurableSet).comp hm.measurable

theorem arc_periodic (u₀ : ℂ) (δ : ℝ) :
    Function.Periodic (fun θ : ℝ => arcF u₀ δ (meridianUnit θ)) (2 * π) := by
  intro θ; simp only [meridianUnit, cos_add_two_pi, sin_add_two_pi]

theorem arc_integrable (u₀ : ℂ) (δ : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => arcF u₀ δ (meridianUnit θ)) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (measurable_arc_comp u₀ δ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun θ => ?_
  simp only [Real.norm_eq_abs, abs_one]
  rw [abs_of_nonneg (arcF_nonneg _ _ _)]
  exact arcF_le_one _ _ _

/-- The arc of half-width `δ ≤ π` has angular measure `≥ 2δ`. -/
theorem arc_integral_ge {u₀ : ℂ} (hu : ‖u₀‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) :
    2 * δ ≤ ∫ θ in (-π)..π, arcF u₀ δ (meridianUnit θ) := by
  set φ := Complex.arg u₀
  have hu0 : u₀ = meridianUnit φ := by
    have h := Complex.norm_mul_exp_arg_mul_I u₀
    rw [hu, Complex.ofReal_one, one_mul] at h
    rw [← h, meridianUnit, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  set g := fun θ : ℝ => arcF u₀ δ (meridianUnit θ)
  have hper := arc_periodic u₀ δ
  have hshift : (∫ θ in (-π)..π, g θ) = ∫ θ in (φ - π)..(φ + π), g θ := by
    have h := hper.intervalIntegral_add_eq (-π) (φ - π)
    simpa [show -π + 2 * π = π by ring, show φ - π + 2 * π = φ + π by ring] using h
  rw [hshift]
  have hg1 : ∀ θ ∈ Ioo (φ - δ) (φ + δ), g θ = 1 := by
    intro θ hθ
    have hmem : meridianUnit θ ∈ {v : ℂ | cos δ < ⟪v, u₀⟫} := by
      show cos δ < ⟪meridianUnit θ, u₀⟫
      rw [hu0, inner_meridian, ← cos_abs (θ - φ)]
      apply cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδπ
      rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
    simp only [g, arcF]
    exact indicator_of_mem hmem _
  have h2 : ∫ θ in (φ - δ)..(φ + δ), g θ = 2 * δ := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hg1]
    simp only [integral_const, MeasureTheory.measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  rw [← h2]
  apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
  · exact Filter.Eventually.of_forall fun θ => arcF_nonneg _ _ _
  · exact arc_integrable u₀ δ _ _

theorem clip_pos' : 0 < clipRadius := by unfold clipRadius radiusSq; positivity

theorem measurable_arcF (u₀ : ℂ) (δ : ℝ) : Measurable (arcF u₀ δ) := by
  have hopen : IsOpen {v : ℂ | cos δ < ⟪v, u₀⟫} :=
    isOpen_lt continuous_const (by fun_prop)
  exact measurable_one.indicator hopen.measurableSet

theorem ind_integrable {A : Set ℂ} (hA : MeasurableSet A) {F : ℂ → ℝ} (hF : Measurable F)
    (hb : ∀ v, 0 ≤ F v ∧ F v ≤ 1) (a b : ℝ) :
    IntervalIntegrable (fun θ => A.indicator F (meridianUnit θ)) volume a b := by
  have hm : Continuous meridianUnit := by unfold meridianUnit; fun_prop
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    ((hF.indicator hA).comp hm.measurable).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun θ => ?_
  simp only [Real.norm_eq_abs, abs_one]
  by_cases h : meridianUnit θ ∈ A
  · rw [indicator_of_mem h, abs_of_nonneg (hb _).1]; exact (hb _).2
  · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one

theorem facetWidth_nonneg (S : Finset ℂ) (a : ℂ) : 0 ≤ facetWidth (↑S) clipRadius a := by
  rcases Set.eq_empty_or_nonempty (facetParameters (↑S) clipRadius a) with he|hne
  · simp [facetWidth,facetLower,facetUpper,he]
  · refine div_nonneg (sub_nonneg.mpr ?_) (by norm_num)
    exact Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
      (csInf_le_csSup hne (facetParameters_compact ..).bddBelow
        (facetParameters_compact ..).bddAbove) (by norm_num))

/-- **Arc lemma.** If no direction within angle `δ` of `u₀` exits through a facet of positive
width, the arc lies in the clip-circle directions up to measure zero. -/
theorem arc_sector_bound {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) {u₀ : ℂ} (hu : ‖u₀‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π)
    (hfree : ∀ a ∈ S, 0 < facetWidth (↑S) clipRadius a →
      ∀ v ∈ facetDirections S clipRadius a, ¬ (cos δ < ⟪v, u₀⟫)) :
    2 * δ ≤ ∫ θ in (-π)..π, (circleDirections S clipRadius).indicator (arcF u₀ δ) (meridianUnit θ) := by
  have hb : ∀ v, 0 ≤ arcF u₀ δ v ∧ arcF u₀ δ v ≤ 1 := fun v => ⟨arcF_nonneg .., arcF_le_one ..⟩
  have hi : IntegrableOn (fun θ => arcF u₀ δ (meridianUnit θ)) (Ioo (-π) π) :=
    (arc_integrable u₀ δ (-π) π).1.mono_set Ioo_subset_Ioc_self
  have h := integral_over_cell_sectors hn (arcF u₀ δ) hi
  rw [Fintype.sum_option] at h
  have hl := arc_integral_ge hu hδ hδπ
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo, h] at hl
  have hterm : ∀ a : (↑S : Type), (∫ θ in (-π)..π,
      (sectorDirections S clipRadius (some a)).indicator (arcF u₀ δ) (meridianUnit θ)) ≤ 0 := by
    intro a
    change (∫ θ in (-π)..π, (facetDirections S clipRadius a).indicator (arcF u₀ δ) (meridianUnit θ)) ≤ 0
    have hmeas : MeasurableSet (facetDirections S clipRadius a) :=
      (facetDirections_compact S clip_pos' a).isClosed.measurableSet
    by_cases hw : 0 < facetWidth (↑S) clipRadius a
    · have hz : ∀ θ, (facetDirections S clipRadius a).indicator (arcF u₀ δ) (meridianUnit θ) = 0 := by
        intro θ
        by_cases hθ : meridianUnit θ ∈ facetDirections S clipRadius a
        · rw [indicator_of_mem hθ]
          have hn' : meridianUnit θ ∉ {v : ℂ | cos δ < ⟪v, u₀⟫} := hfree a a.property hw _ hθ
          show {v : ℂ | cos δ < ⟪v, u₀⟫}.indicator (fun _ : ℂ => (1:ℝ)) (meridianUnit θ) = 0
          exact indicator_of_notMem hn' _
        · exact indicator_of_notMem hθ _
      simp [hz]
    · have hw0 : facetWidth (↑S) clipRadius a = 0 :=
        le_antisymm (not_lt.mp hw) (facetWidth_nonneg S a)
      have hle : (∫ θ in (-π)..π, (facetDirections S clipRadius a).indicator (arcF u₀ δ) (meridianUnit θ))
          ≤ ∫ θ in (-π)..π, (facetDirections S clipRadius a).indicator (fun _ => (1:ℝ)) (meridianUnit θ) := by
        apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
          (ind_integrable hmeas (measurable_arcF u₀ δ) hb _ _)
          (ind_integrable hmeas measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩) _ _)
        intro θ _
        by_cases hθ : meridianUnit θ ∈ facetDirections S clipRadius a
        · rw [indicator_of_mem hθ, indicator_of_mem hθ]; exact arcF_le_one ..
        · rw [indicator_of_notMem hθ, indicator_of_notMem hθ]
      by_cases hne : (facetParameters (↑S) clipRadius a).Nonempty
      · rw [straight_sector_angle hn clip_pos' a.property hne, hw0] at hle
        linarith
      · have he := facetDirections_eq_empty_of_no_parameters hn a.property hne
        simp [he]
  have hsum := Finset.sum_nonpos fun a (_ : a ∈ (univ : Finset (↑S : Type))) => hterm a
  change 2 * δ ≤ (∫ θ in (-π)..π, (circleDirections S clipRadius).indicator (arcF u₀ δ) (meridianUnit θ)) + _ at hl
  linarith

/-! ## Part 2: planar consequences of the box bounds -/

theorem R_bounds : 0.6204 < clipRadius ∧ clipRadius < 0.62041 := by
  have h := radiusSq_bounds
  unfold clipRadius
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [h.1]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [h.2]

theorem cellExit_le_R (S : Finset ℂ) (v : ℂ) : cellExit S clipRadius v ≤ clipRadius := by
  have h := clip_weight_le S clipRadius v
  unfold cellExit
  rw [inv_le_comm₀ (radialGauge_pos S clip_pos' v) clip_pos', ← one_div]
  exact h

/-- On a facet direction of `a`: `‖a‖² ≤ 2R⟪v,a⟫` and `‖a‖ ≤ 2·cellExit`. -/
theorem facet_dir_props {S : Finset ℂ} {a v : ℂ} (ha0 : a ≠ 0)
    (hv : v ∈ facetDirections S clipRadius a) :
    ‖a‖ ^ 2 ≤ 2 * clipRadius * ⟪v, a⟫ ∧ ‖a‖ ≤ 2 * cellExit S clipRadius v := by
  obtain ⟨hv1, hva⟩ := hv
  rw [real_inner_smul_left] at hva
  have he := cellExit_pos S clip_pos' v
  have heR := cellExit_le_R S v
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hin : ⟪v, a⟫ ≤ ‖a‖ := by
    have := real_inner_le_norm v a; rw [hv1, one_mul] at this; exact this
  have hin0 : 0 < ⟪v, a⟫ := by
    by_contra h
    rw [not_lt] at h
    nlinarith [sq_pos_of_pos hpos, mul_nonpos_of_nonneg_of_nonpos he.le h]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right heR hin0.le]
  · by_contra h
    rw [not_le] at h
    nlinarith [mul_le_mul_of_nonneg_left hin he.le, mul_lt_mul_of_pos_left h hpos]

theorem measurable_circle (S : Finset ℂ) : MeasurableSet (circleDirections S clipRadius) :=
  (circleDirections_compact S clip_pos').isClosed.measurableSet

theorem circle_part_le (u₀ : ℂ) (δ : ℝ) (S : Finset ℂ) :
    (∫ θ in (-π)..π, (circleDirections S clipRadius).indicator (arcF u₀ δ) (meridianUnit θ))
      ≤ circularAngle S := by
  unfold circularAngle
  apply intervalIntegral.integral_mono_on (by linarith [pi_pos])
    (ind_integrable (measurable_circle S) (measurable_arcF u₀ δ)
      (fun v => ⟨arcF_nonneg .., arcF_le_one ..⟩) _ _)
    (ind_integrable (measurable_circle S) measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩) _ _)
  intro θ _
  by_cases hθ : meridianUnit θ ∈ circleDirections S clipRadius
  · rw [indicator_of_mem hθ, indicator_of_mem hθ]; exact arcF_le_one ..
  · rw [indicator_of_notMem hθ, indicator_of_notMem hθ]

/-- **A1.** If every facet of positive width has `‖a‖ ≥ 1.0744`, so does every site. -/
theorem sites_far {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0)
    (hphys : ∀ a ∈ S, 0 < facetWidth (↑S) clipRadius a → 1.0744 ≤ ‖a‖) {b : ℂ} (hb : b ∈ S) :
    1.0744 ≤ ‖b‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hb0 : 0 < ‖b‖ := norm_pos_iff.mpr (hn b hb)
  set κ := ‖b‖ / 1.0744 with hκdef
  have hκ1 : κ < 1 := by rw [hκdef, div_lt_one (by norm_num)]; exact hlt
  have hκ0 : 0 < κ := by positivity
  set δ := Real.arccos κ
  have hδ : 0 < δ := Real.arccos_pos.mpr hκ1
  have hδπ : δ ≤ π := Real.arccos_le_pi κ
  have hcos : cos δ = κ := Real.cos_arccos (by linarith) hκ1.le
  set u₀ : ℂ := ‖b‖⁻¹ • b
  have hu : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0.ne']
  have hexit : ∀ v : ℂ, cos δ < ⟪v, u₀⟫ → cellExit S clipRadius v < 0.5372 := by
    intro v hv
    rw [hcos, real_inner_smul_right] at hv
    have hm := mul_lt_mul_of_pos_left hv hb0
    rw [← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul] at hm
    have hw := bisector_weight_le hb clipRadius v
    unfold bisectorWeight at hw
    have hb2 : 0 < ‖b‖ ^ 2 := by positivity
    have hg : 2 / 1.0744 < radialGauge S clipRadius v := by
      have h1 : 2 / 1.0744 < 2 * ⟪v, b⟫ / ‖b‖ ^ 2 := by
        rw [lt_div_iff₀ hb2]
        have : ‖b‖ * κ = ‖b‖ ^ 2 / 1.0744 := by rw [hκdef]; ring
        rw [this] at hm
        have h2 : 2 / 1.0744 * ‖b‖ ^ 2 = 2 * (‖b‖ ^ 2 / 1.0744) := by ring
        linarith
      linarith
    unfold cellExit
    calc (radialGauge S clipRadius v)⁻¹ < (2 / 1.0744)⁻¹ := inv_strictAnti₀ (by norm_num) hg
      _ = 0.5372 := by norm_num
  have hfree : ∀ a ∈ S, 0 < facetWidth (↑S) clipRadius a →
      ∀ v ∈ facetDirections S clipRadius a, ¬ (cos δ < ⟪v, u₀⟫) := by
    intro a ha hw v hv hlt'
    have h1 := hexit v hlt'
    have h2 := (facet_dir_props (hn a ha) hv).2
    have h3 := hphys a ha hw
    linarith
  have h2 := arc_sector_bound hn hu hδ hδπ hfree
  have hz : ∀ θ, (circleDirections S clipRadius).indicator (arcF u₀ δ) (meridianUnit θ) = 0 := by
    intro θ
    by_cases hc : meridianUnit θ ∈ circleDirections S clipRadius
    · rw [indicator_of_mem hc]
      have hn' : meridianUnit θ ∉ {v : ℂ | cos δ < ⟪v, u₀⟫} := by
        intro hin
        have h1 := hexit _ hin
        have h2 := hc.2
        linarith [R_bounds.1]
      show {v : ℂ | cos δ < ⟪v, u₀⟫}.indicator (fun _ : ℂ => (1:ℝ)) (meridianUnit θ) = 0
      exact indicator_of_notMem hn' _
    · exact indicator_of_notMem hc _
  simp only [hz, intervalIntegral.integral_zero] at h2
  linarith

theorem norm_le_of_sq_le {x c : ℝ} (_hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2) : x ≤ c := by
  nlinarith

theorem unit_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E} (ha : a ≠ 0) :
    ‖(‖a‖⁻¹ • a)‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

/-- **Covering (CL).** If all facets of positive width have `‖a‖ ≥ 1.0744` and the clip-circle
angle is `≤ 0.004786`, every direction is within the cone `⟪u,a⟫ ≥ 0.8645‖a‖` of a facet. -/
theorem covering {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0)
    (hphys : ∀ a ∈ S, 0 < facetWidth (↑S) clipRadius a → 1.0744 ≤ ‖a‖)
    (hcirc : circularAngle S ≤ 0.004786) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ a ∈ S, 0 < facetWidth (↑S) clipRadius a ∧ 0.8645 * ‖a‖ ≤ ⟪u, a⟫ := by
  by_contra hno
  have hno' : ∀ a ∈ S, 0 < facetWidth (↑S) clipRadius a → ⟪u, a⟫ < 0.8645 * ‖a‖ := by
    intro a ha hw
    by_contra h
    exact hno ⟨a, ha, hw, not_lt.mp h⟩
  have hfree : ∀ a ∈ S, 0 < facetWidth (↑S) clipRadius a →
      ∀ v ∈ facetDirections S clipRadius a, ¬ (cos 0.0024 < ⟪v, u⟫) := by
    intro a ha hw v hv hvu
    have hv1 : ‖v‖ = 1 := hv.1
    have hA := hphys a ha hw
    have ha0 := hn a ha
    have hApos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have h1 := (facet_dir_props ha0 hv).1
    have hua := hno' a ha hw
    have hcos : 1 - (0.0024:ℝ) ^ 2 / 2 ≤ cos 0.0024 := Real.one_sub_sq_div_two_le_cos
    set e : ℂ := ‖a‖⁻¹ • a
    have he1 : ‖e‖ = 1 := unit_smul ha0
    have hve : 0.8658 ≤ ⟪v, e⟫ := by
      rw [real_inner_smul_right]
      have hR := R_bounds.2
      rw [le_inv_mul_iff₀ hApos]
      nlinarith [mul_le_mul_of_nonneg_left hR.le (show 0 ≤ ⟪v, a⟫ by nlinarith [clip_pos'])]
    have hue : ⟪u, e⟫ < 0.8645 := by
      rw [real_inner_smul_right, inv_mul_lt_iff₀ hApos]; linarith
    have huv : ‖u - v‖ < 0.0024 := by
      have hsq : ‖u - v‖ ^ 2 < 0.0024 ^ 2 := by
        rw [norm_sub_sq_real, hu, hv1, real_inner_comm]; nlinarith
      nlinarith [norm_nonneg (u - v)]
    have hvE : ‖v - e‖ ≤ 0.51808 := by
      apply norm_le_of_sq_le (norm_nonneg _) (by norm_num)
      rw [norm_sub_sq_real, hv1, he1]; nlinarith
    have huE : 0.52057 < ‖u - e‖ := by
      have hsq : 0.52057 ^ 2 < ‖u - e‖ ^ 2 := by
        rw [norm_sub_sq_real, hu, he1]; nlinarith
      nlinarith [norm_nonneg (u - e)]
    have htri := norm_sub_le_norm_sub_add_norm_sub u v e
    linarith
  have h2 := arc_sector_bound hn hu (by norm_num : (0:ℝ) < 0.0024)
    (by linarith [pi_gt_three]) hfree
  have h3 := circle_part_le u 0.0024 S
  linarith

/-- Six facets of width `≥ 0.5232` leave a clip-circle angle `≤ 0.004786`. -/
theorem circ_small {S P : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0) (hP : P ⊆ S) (h6 : P.card = 6)
    (hw : ∀ a ∈ P, 0.5232 ≤ facetWidth (↑S) clipRadius a) : circularAngle S ≤ 0.004786 := by
  have ha := cell_angle_partition hn
  have hsumP : (P.card : ℝ) * (2 * 0.5232) ≤ ∑ a ∈ P, 2 * facetWidth (↑S) clipRadius a := by
    have := Finset.card_nsmul_le_sum P (fun a => 2 * facetWidth (↑S) clipRadius a) (2 * 0.5232)
      (fun a h => by linarith [hw a h])
    rwa [nsmul_eq_mul] at this
  have hsumS : ∑ a ∈ P, 2 * facetWidth (↑S) clipRadius a ≤ ∑ a ∈ S, 2 * facetWidth (↑S) clipRadius a :=
    Finset.sum_le_sum_of_subset_of_nonneg hP fun a _ _ => by linarith [facetWidth_nonneg S a]
  rw [h6] at hsumP
  have := pi_lt_d6
  push_cast at hsumP
  linarith

/-- **Exposed site ⇒ physical (planar core).** Let `q` lie on the bisector of the site `b` and
weakly inside every bisector. Then `b` has positive width, or a facet `a ≠ b` of
positive width is within `‖b − a‖² ≤ 0.4`. Also `‖q‖ ≤ 0.62164`. -/
theorem exposed_core {S : Finset ℂ} (hn : ∀ a ∈ S, a ≠ 0)
    (hbox : ∀ a ∈ S, 0 < facetWidth (↑S) clipRadius a → 1.0744 ≤ ‖a‖ ∧ ‖a‖ ≤ 1.0748)
    (hcirc : circularAngle S ≤ 0.004786)
    {q b : ℂ} (hb : b ∈ S) (hqb : 2 * ⟪q, b⟫ = ‖b‖ ^ 2)
    (hq : ∀ a ∈ S, 2 * ⟪q, a⟫ ≤ ‖a‖ ^ 2) :
    ‖q‖ ≤ 0.62164 ∧ (0 < facetWidth (↑S) clipRadius b ∨
      ∃ a ∈ S, a ≠ b ∧ 0 < facetWidth (↑S) clipRadius a ∧ ‖b - a‖ ^ 2 ≤ 0.4) := by
  have hphys : ∀ a ∈ S, 0 < facetWidth (↑S) clipRadius a → 1.0744 ≤ ‖a‖ :=
    fun a ha hw => (hbox a ha hw).1
  have hb0 : b ≠ 0 := hn b hb
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [inner_zero_left, mul_zero] at hqb
    exact (pow_pos hbpos 2).ne' hqb.symm
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  -- the norm of `q`
  have hqn : ‖q‖ ≤ 0.62164 := by
    obtain ⟨a, ha, haw, hca⟩ := covering hn hphys hcirc (unit_smul hq0)
    rw [real_inner_smul_left] at hca
    have hA := hbox a ha haw
    have hApos : 0 < ‖a‖ := by linarith [hA.1]
    have hqa : 0.8645 * ‖a‖ * ‖q‖ ≤ ⟪q, a⟫ := by
      have := mul_le_mul_of_nonneg_left hca hqpos.le
      rw [mul_inv_cancel_left₀ hqpos.ne'] at this
      linarith
    have hle : 2 * ⟪q, a⟫ ≤ ‖a‖ ^ 2 := hq a ha
    by_contra h
    rw [not_le] at h
    nlinarith [mul_lt_mul_of_pos_left h hApos]
  refine ⟨hqn, ?_⟩
  by_cases hbw : 0 < facetWidth (↑S) clipRadius b
  · exact Or.inl hbw
  right
  have hbfar := sites_far hn hphys hb
  have hbn : ‖b‖ ≤ 1.24328 := by
    have h1 : ‖b‖ ^ 2 ≤ 2 * ‖q‖ * ‖b‖ := by
      rw [← hqb, mul_assoc]; exact mul_le_mul_of_nonneg_left (real_inner_le_norm q b) (by norm_num)
    nlinarith
  obtain ⟨a, ha, haw, hca⟩ := covering hn hphys hcirc (unit_smul hb0)
  have hab : a ≠ b := by rintro rfl; exact hbw haw
  refine ⟨a, ha, hab, haw, ?_⟩
  rw [real_inner_smul_left] at hca
  have hA := hbox a ha haw
  have hba : 0.8645 * ‖a‖ * ‖b‖ ≤ ⟪b, a⟫ := by
    have := mul_le_mul_of_nonneg_left hca hbpos.le
    rw [mul_inv_cancel_left₀ hbpos.ne'] at this
    linarith
  rw [norm_sub_sq_real]
  nlinarith [mul_nonneg (sub_nonneg.mpr hbfar) (sub_nonneg.mpr hbn),
    mul_nonneg (sub_nonneg.mpr hA.1) (sub_nonneg.mpr hA.2),
    mul_nonneg (sub_nonneg.mpr hbfar) (sub_nonneg.mpr hA.1),
    mul_nonneg (sub_nonneg.mpr hbn) (sub_nonneg.mpr hA.2),
    mul_nonneg (sub_nonneg.mpr hbfar) (sub_nonneg.mpr hA.2),
    mul_nonneg (sub_nonneg.mpr hbn) (sub_nonneg.mpr hA.1)]

/-! ## Part 3: exposed pairs of core-good cells -/

open Sector in
/-- Box-good: exactly six physical facets, all with parameters in `localBox`
(the complement of Chandler's `notGood`, see `RouteAA1.lean`). -/
def boxGood {N : ℕ} (X : Configuration N) (i : Fin N) : Prop :=
  (physicalFacets X i).card = 6 ∧ ∀ a ∈ physicalFacets X i,
    localBox.Contains (‖a‖ / 2) |facetMid (↑(siteSet X i (densityScale N))) clipRadius a|
      (facetWidth (↑(siteSet X i (densityScale N))) clipRadius a)

open scoped Classical in
/-- Owners of the physical facets of cell `i` (as in `RouteAGapV.lean`). -/
def physNbr {N : ℕ} (X : Configuration N) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter fun j => j ≠ i ∧ ∃ w : ℂ, chartPoint (-(X i)) w = X j ∧
    effectiveSite (densityScale N) w ∈ physicalFacets X i

/-- Core-good: box-good, and all physical neighbours box-good. -/
def coreGood {N : ℕ} (X : Configuration N) (i : Fin N) : Prop :=
  boxGood X i ∧ ∀ j ∈ physNbr X i, boxGood X j

theorem coe_siteSet {N : ℕ} (X : Configuration N) (i : Fin N) (ρ : ℝ) :
    (↑(siteSet X i ρ) : Set ℂ) = effectiveSites X i ρ := Set.Finite.coe_toFinset _

theorem siteSet_ne {N : ℕ} (hN : 0 < N) {X : Configuration N} (hs : Separated X (2 / √N))
    (i : Fin N) : ∀ a ∈ siteSet X i (densityScale N), a ≠ 0 := by
  intro a ha h0
  have hg := effectiveSites_separated_from_origin hN hs i a
    ((effectiveSites_finite ..).mem_toFinset.mp ha)
  rw [h0, norm_zero] at hg
  have : 0 < 1 / √π := by positivity
  linarith

theorem boxGood_props {N : ℕ} {X : Configuration N} {i : Fin N}
    (hn : ∀ a ∈ siteSet X i (densityScale N), a ≠ 0) (h : boxGood X i) :
    (∀ a ∈ siteSet X i (densityScale N),
      0 < facetWidth (↑(siteSet X i (densityScale N))) clipRadius a →
        1.0744 ≤ ‖a‖ ∧ ‖a‖ ≤ 1.0748) ∧
      circularAngle (siteSet X i (densityScale N)) ≤ 0.004786 := by
  obtain ⟨h6, hbox⟩ := h
  have hmem : ∀ a ∈ siteSet X i (densityScale N),
      0 < facetWidth (↑(siteSet X i (densityScale N))) clipRadius a → a ∈ physicalFacets X i := by
    intro a ha hw
    unfold physicalFacets
    rw [Finset.mem_filter]
    exact ⟨ha, by rwa [coe_siteSet] at hw⟩
  constructor
  · intro a ha hw
    obtain ⟨h1, h2, -, -, -, -⟩ := hbox a (hmem a ha hw)
    norm_num [Sector.localBox] at h1 h2
    constructor <;> linarith
  · apply circ_small hn (by unfold physicalFacets; exact Finset.filter_subset _ _) h6
    intro a ha
    obtain ⟨-, -, -, -, hw, -⟩ := hbox a ha
    norm_num [Sector.localBox] at hw
    linarith

theorem rho_ge_one {N : ℕ} (hN : 13 ≤ N) : 1 ≤ densityScale N := by
  unfold densityScale
  rw [Real.le_sqrt (by norm_num) (by positivity), one_pow, le_div_iff₀ (by positivity)]
  have : (13 : ℝ) ≤ N := by exact_mod_cast hN
  have := pi_lt_d2
  linarith

theorem sphere_dist_sq (y x : Point) : dist y x ^ 2 = 2 - 2 * ⟪(y : Space), (x : Space)⟫ := by
  change dist (y : Space) (x : Space) ^ 2 = _
  rw [dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere x]
  ring

theorem chart_D (p : Point) (z w : ℂ) :
    dist (chartPoint p z) (chartPoint p w) ^ 2 - dist (chartPoint p z) (chartPoint p 0) ^ 2 =
      4 * (‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) - 2 * ⟪z, w⟫) / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  rw [chord_dist_sq, chord_dist_sq, sub_zero, norm_zero, norm_sub_sq_real]
  have h1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  field_simp
  ring

theorem q_identity (ρ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℂ) :
    2 * ⟪(2 * ρ / (1 - ‖z‖ ^ 2)) • z, effectiveSite ρ w⟫ - ‖effectiveSite ρ w‖ ^ 2 =
      -(4 * ρ ^ 2 / (1 - ‖z‖ ^ 2)) * (‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) - 2 * ⟪z, w⟫) := by
  have hz' : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  simp only [effectiveSite, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  field_simp
  ring

theorem chartPoint_ne_pole (p : Point) (w : ℂ) : chartPoint p w ≠ p := by
  intro h
  have h1 := chartPoint_dist_pole p w
  rw [h, dist_self] at h1
  have := chartScale_pos w
  have : 0 < 2 / chartScale w := by positivity
  linarith

theorem dist_antipode (x : Point) : dist x (-x) = 2 := by
  have h := chartPoint_dist_pole (-x) 0
  rw [chartPoint_zero, neg_neg, chartScale_zero, div_one] at h
  exact h

theorem site_dist_ge (p : Point) {ρ : ℝ} (hρ : 0 < ρ) (w w' : ℂ) :
    ρ * dist (chartPoint p w) (chartPoint p w') ≤ ‖effectiveSite ρ w - effectiveSite ρ w'‖ := by
  rw [chartPoint_dist, effectiveSite, effectiveSite, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hs := mul_le_mul (one_le_chartScale w) (one_le_chartScale w') zero_le_one
    (chartScale_pos w).le
  have hsp : 0 < chartScale w * chartScale w' := mul_pos (chartScale_pos w) (chartScale_pos w')
  have h2 : 2 / (chartScale w * chartScale w') ≤ 2 := by
    rw [div_le_iff₀ hsp]; nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (w - w'))
  have h4 := mul_le_mul_of_nonneg_left h3 hρ.le
  linarith

theorem far_of_boxGood {N : ℕ} (hN : 13 ≤ N) {X : Configuration N} (hs : Separated X (2 / √N))
    {j k : Fin N} (hj : boxGood X j) (hkj : k ≠ j) :
    0.8 ≤ densityScale N ^ 2 * dist (X j) (X k) ^ 2 := by
  have hρ1 := rho_ge_one hN
  have hzero : chartPoint (-(X j)) 0 = X j := by rw [chartPoint_zero, neg_neg]
  by_cases hp : X k = -(X j)
  · rw [hp, dist_antipode]; nlinarith
  · obtain ⟨w, hw⟩ := exists_chartPoint (-(X j)) (X k) hp
    have hmem : effectiveSite (densityScale N) w ∈ siteSet X j (densityScale N) :=
      (effectiveSites_finite ..).mem_toFinset.mpr ⟨w, ⟨k, hkj, hw⟩, rfl⟩
    have hn := siteSet_ne (by omega) hs j
    have hfar := sites_far hn (fun a ha hw' => ((boxGood_props hn hj).1 a ha hw').1) hmem
    rw [← hzero, ← hw, chord_dist_sq, zero_sub, norm_neg, norm_zero]
    simp only [effectiveSite, norm_smul, Real.norm_eq_abs] at hfar
    rw [abs_of_pos (by positivity)] at hfar
    have hx : 1.0744 ^ 2 ≤ 4 * densityScale N ^ 2 * ‖w‖ ^ 2 := by nlinarith
    have hw2 : 0 < 1 + ‖w‖ ^ 2 := by positivity
    rw [show (0:ℝ) ^ 2 = 0 by norm_num, add_zero, one_mul, mul_div_assoc', le_div_iff₀ hw2]
    nlinarith [sq_nonneg ‖w‖, mul_le_mul_of_nonneg_right (one_le_pow₀ hρ1 : (1:ℝ) ≤ densityScale N ^ 2)
      (sq_nonneg ‖w‖)]

theorem mem_physNbr {N : ℕ} {X : Configuration N} {i j : Fin N} {w : ℂ} (hji : j ≠ i)
    (hw : chartPoint (-(X i)) w = X j)
    (hS : effectiveSite (densityScale N) w ∈ siteSet X i (densityScale N))
    (hpos : 0 < facetWidth (↑(siteSet X i (densityScale N))) clipRadius
      (effectiveSite (densityScale N) w)) : j ∈ physNbr X i := by
  classical
  unfold physNbr
  refine Finset.mem_filter.mpr ⟨mem_univ _, hji, w, hw, ?_⟩
  unfold physicalFacets
  exact Finset.mem_filter.mpr ⟨hS, by rwa [coe_siteSet] at hpos⟩

/-- **Nearest-point lemma in the chart.** Let `y ≠ ±x_i` be a point of the sphere at which
`x_i` is a nearest point of `X`, with `i` core-good. Then there is `q` with `‖q‖ ≤ 0.62164`
such that every other nearest point `x_k` is a physical neighbour of `i` whose site lies on
the bisector through `q`. -/
theorem nearest_chart {N : ℕ} (hN : 13 ≤ N) {X : Configuration N}
    (hs : Separated X (2 / √N)) {i : Fin N} (hi : coreGood X i) {y : Point}
    (hyi : y ≠ X i) (hyp : y ≠ -(X i)) (hy_le : ∀ m, dist y (X i) ^ 2 ≤ dist y (X m) ^ 2) :
    ∃ q : ℂ, ‖q‖ ≤ 0.62164 ∧ ∀ k, k ≠ i → dist y (X i) ^ 2 = dist y (X k) ^ 2 →
      ∃ w : ℂ, chartPoint (-(X i)) w = X k ∧
        2 * ⟪q, effectiveSite (densityScale N) w⟫ = ‖effectiveSite (densityScale N) w‖ ^ 2 ∧
        effectiveSite (densityScale N) w ∈ physicalFacets X i := by
  set ρ := densityScale N with hρdef
  have hρ1 : 1 ≤ ρ := rho_ge_one hN
  have hρ : 0 < ρ := by linarith
  have hn : ∀ a ∈ siteSet X i ρ, a ≠ 0 := siteSet_ne (by omega) hs i
  obtain ⟨hbox, hcirc⟩ := boxGood_props hn hi.1
  have hphys : ∀ a ∈ siteSet X i ρ, 0 < facetWidth (↑(siteSet X i ρ)) clipRadius a →
      1.0744 ≤ ‖a‖ := fun a ha hw => (hbox a ha hw).1
  set p : Point := -(X i) with hpdef
  have hzero : chartPoint p 0 = X i := by rw [hpdef, chartPoint_zero, neg_neg]
  obtain ⟨z, hz⟩ := exists_chartPoint p y hyp
  have hz0 : z ≠ 0 := by rintro rfl; exact hyi (hz.symm.trans hzero)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hD : ∀ (m : Fin N) (w : ℂ), chartPoint p w = X m →
      dist y (X m) ^ 2 - dist y (X i) ^ 2 =
        4 * (‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) - 2 * ⟪z, w⟫) / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    intro m w hw
    rw [← hw, ← hz, ← hzero]
    exact chart_D p z w
  have hden : ∀ w : ℂ, 0 < (1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2) := fun w => by positivity
  have hDnn : ∀ (m : Fin N) (w : ℂ), chartPoint p w = X m →
      0 ≤ ‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) - 2 * ⟪z, w⟫ := by
    intro m w hw
    have h1 := hD m w hw
    have h2 := hy_le m
    have h3 : 0 ≤ 4 * (‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) - 2 * ⟪z, w⟫) /
        ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by rw [← h1]; linarith
    have h4 := mul_nonneg h3 (hden w).le
    rw [div_mul_cancel₀ _ (hden w).ne'] at h4
    linarith
  have hD0 : ∀ (k : Fin N) (w : ℂ), chartPoint p w = X k →
      dist y (X i) ^ 2 = dist y (X k) ^ 2 → ‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) - 2 * ⟪z, w⟫ = 0 := by
    intro k w hw he
    have h1 := hD k w hw
    rw [← he, sub_self] at h1
    have h2 := (div_eq_zero_iff.mp h1.symm).resolve_right (hden w).ne'
    linarith
  by_cases hz1 : 1 ≤ ‖z‖
  · -- the covering facet would be strictly nearer to `y` than `x_i`
    exfalso
    obtain ⟨a, ha, -, hca⟩ := covering hn hphys hcirc (unit_smul hz0)
    have ha0 := hn a ha
    obtain ⟨w, ⟨j, -, hwj⟩, rfl⟩ := (effectiveSites_finite ..).mem_toFinset.mp ha
    have hDj := hDnn j w hwj
    rw [real_inner_smul_left] at hca
    simp only [effectiveSite, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * ρ)] at hca
    have hw0 : w ≠ 0 := by rintro rfl; simp [effectiveSite] at ha0
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hzw : 0 < ⟪z, w⟫ := by
      by_contra h
      rw [not_lt] at h
      have h1 : ‖z‖⁻¹ * (2 * ρ * ⟪z, w⟫) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hzpos).le
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      have h2 : 0 < 0.8645 * (2 * ρ * ‖w‖) := by positivity
      linarith
    have h1 : ‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)
    linarith
  rw [not_le] at hz1
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set q : ℂ := (2 * ρ / (1 - ‖z‖ ^ 2)) • z with hqdef
  have hq0 : q ≠ 0 := smul_ne_zero (by positivity) hz0
  have hq : ∀ a ∈ siteSet X i ρ, 2 * ⟪q, a⟫ ≤ ‖a‖ ^ 2 := by
    intro a ha
    obtain ⟨w, ⟨m, -, hwm⟩, rfl⟩ := (effectiveSites_finite ..).mem_toFinset.mp ha
    have h1 := hDnn m w hwm
    have h3 := q_identity ρ hz1 w
    have h5 : 0 < 4 * ρ ^ 2 / (1 - ‖z‖ ^ 2) := by positivity
    nlinarith [mul_nonneg h5.le h1]
  -- the bound on `‖q‖` from any physical facet
  have hqn : ‖q‖ ≤ 0.62164 := by
    have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    obtain ⟨a, ha, haw, hca⟩ := covering hn hphys hcirc (unit_smul hq0)
    rw [real_inner_smul_left] at hca
    have hA := hbox a ha haw
    have hApos : 0 < ‖a‖ := by linarith [hA.1]
    have hqa : 0.8645 * ‖a‖ * ‖q‖ ≤ ⟪q, a⟫ := by
      have := mul_le_mul_of_nonneg_left hca hqpos.le
      rw [mul_inv_cancel_left₀ hqpos.ne'] at this
      linarith
    have hle := hq a ha
    by_contra h
    rw [not_le] at h
    nlinarith [mul_lt_mul_of_pos_left h hApos]
  refine ⟨q, hqn, ?_⟩
  intro k hki hy_eq
  have hkp : X k ≠ p := by
    intro hkp
    have h1 := hy_eq
    rw [← hz, ← hzero, hkp, chord_dist_sq, chartPoint_dist_pole, div_pow, chartScale_sq,
      sub_zero, norm_zero] at h1
    field_simp at h1
    nlinarith
  obtain ⟨wk, hwk⟩ := exists_chartPoint p (X k) hkp
  have hb : effectiveSite ρ wk ∈ siteSet X i ρ :=
    (effectiveSites_finite ..).mem_toFinset.mpr ⟨wk, ⟨k, hki, hwk⟩, rfl⟩
  have hqb : 2 * ⟪q, effectiveSite ρ wk⟫ = ‖effectiveSite ρ wk‖ ^ 2 := by
    have h3 := q_identity ρ hz1 wk
    rw [hD0 k wk hwk hy_eq, mul_zero] at h3
    linarith
  refine ⟨wk, hwk, hqb, ?_⟩
  obtain ⟨-, hcase⟩ := exposed_core hn hbox hcirc hb hqb hq
  rcases hcase with hbw | ⟨a, ha, hab, haw, hdist⟩
  · unfold physicalFacets
    exact Finset.mem_filter.mpr ⟨hb, by rwa [coe_siteSet] at hbw⟩
  · exfalso
    obtain ⟨w, ⟨j, hji, hwj⟩, rfl⟩ := (effectiveSites_finite ..).mem_toFinset.mp ha
    have hjn : j ∈ physNbr X i := mem_physNbr hji hwj ha haw
    have hjk : k ≠ j := by
      rintro rfl
      exact hab (by rw [chartPoint_injective p (hwj.trans hwk.symm)])
    have hfar := far_of_boxGood hN hs (hi.2 j hjn) hjk
    have hsep := site_dist_ge p hρ wk w
    rw [hwk, hwj, dist_comm] at hsep
    have h0 : 0 ≤ ρ * dist (X j) (X k) := by positivity
    have h2 : (ρ * dist (X j) (X k)) ^ 2 ≤ ‖effectiveSite ρ wk - effectiveSite ρ w‖ ^ 2 :=
      pow_le_pow_left₀ h0 hsep 2
    rw [mul_pow] at h2
    linarith

/-- Points where `x_i` and `x_k` are nearest, from an exposing functional `u`. -/
theorem exposing_point {N : ℕ} {X : Configuration N} {i : Fin N} {u : Space} (hu0 : u ≠ 0)
    (m₀ : Fin N) (hm₀ : ⟪u, (X m₀ : Space)⟫ < ⟪u, (X i : Space)⟫)
    (hle : ∀ m, ⟪u, (X m : Space)⟫ ≤ ⟪u, (X i : Space)⟫) :
    ∃ y : Point, y ≠ -(X i) ∧ (∀ m, dist y (X i) ^ 2 ≤ dist y (X m) ^ 2) ∧
      ∀ m, ⟪u, (X m : Space)⟫ = ⟪u, (X i : Space)⟫ → dist y (X i) ^ 2 = dist y (X m) ^ 2 := by
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let y : Point := ⟨‖u‖⁻¹ • u, by rw [mem_sphere_zero_iff_norm]; exact unit_smul hu0⟩
  have hyc : (y : Space) = ‖u‖⁻¹ • u := rfl
  have hd : ∀ m, dist y (X m) ^ 2 = 2 - 2 * (‖u‖⁻¹ * ⟪u, (X m : Space)⟫) := by
    intro m; rw [sphere_dist_sq, hyc, real_inner_smul_left]
  refine ⟨y, ?_, ?_, ?_⟩
  · intro h
    have h2 : dist y (X i) = 2 := by rw [h, dist_comm, dist_antipode]
    have h3 : dist y (X m₀) ^ 2 ≤ 4 := by
      rw [sphere_dist_sq]
      have := abs_real_inner_le_norm (y : Space) (X m₀ : Space)
      rw [norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere (X m₀), one_mul] at this
      linarith [neg_abs_le ⟪(y : Space), (X m₀ : Space)⟫]
    have h4 : dist y (X i) ^ 2 < dist y (X m₀) ^ 2 := by
      rw [hd, hd]; nlinarith [mul_lt_mul_of_pos_left hm₀ (inv_pos.mpr hupos)]
    rw [h2] at h4
    linarith
  · intro m
    rw [hd, hd]; nlinarith [mul_le_mul_of_nonneg_left (hle m) (inv_pos.mpr hupos).le]
  · intro m he
    rw [hd, hd, he]

theorem exists_third {N : ℕ} (hN : 3 ≤ N) (i k : Fin N) : ∃ m : Fin N, m ≠ i ∧ m ≠ k := by
  by_contra hne
  have hsub : (univ : Finset (Fin N)) ⊆ {i, k} := by
    intro m _
    by_cases hmi : m = i
    · simp [hmi]
    · have : m = k := by by_contra hmk; exact hne ⟨m, hmi, hmk⟩
      simp [this]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ({i, k} : Finset (Fin N)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

theorem ne_of_dist_eq {N : ℕ} {X : Configuration N} {y : Point} {i k : Fin N}
    (hXik : (X i : Space) ≠ (X k : Space)) (he : dist y (X i) ^ 2 = dist y (X k) ^ 2) :
    y ≠ X i := by
  rintro rfl
  rw [dist_self] at he
  have h0 : dist (X i) (X k) = 0 := by nlinarith [dist_nonneg (x := X i) (y := X k)]
  exact hXik (congrArg Subtype.val (dist_eq_zero.mp h0))

/-- **A3.** A strictly exposed partner of a core-good cell is a physical neighbour. -/
theorem exposed_physical {N : ℕ} (hN : 13 ≤ N) {X : Configuration N}
    (hs : Separated X (2 / √N)) {i k : Fin N} (hi : coreGood X i)
    (hik : strictExposedPair (fun m => (X m : Space)) i k) : k ∈ physNbr X i := by
  classical
  obtain ⟨hik', hXik, u, hu_eq, hu_lt⟩ := hik
  obtain ⟨m₀, hm₀i, hm₀k⟩ := exists_third (by omega) i k
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hu_lt m₀ hm₀i hm₀k
    simp at this
  have hle : ∀ m, ⟪u, (X m : Space)⟫ ≤ ⟪u, (X i : Space)⟫ := by
    intro m
    by_cases hmi : m = i
    · rw [hmi]
    by_cases hmk : m = k
    · rw [hmk, hu_eq]
    exact (hu_lt m hmi hmk).le
  obtain ⟨y, hyp, hy_le, hy_eq⟩ := exposing_point hu0 m₀ (hu_lt m₀ hm₀i hm₀k) hle
  have hek := hy_eq k hu_eq.symm
  obtain ⟨q, -, hq⟩ := nearest_chart hN hs hi (ne_of_dist_eq hXik hek) hyp hy_le
  obtain ⟨w, hw, -, hmem⟩ := hq k hik'.symm hek
  unfold physNbr
  exact Finset.mem_filter.mpr ⟨mem_univ _, hik'.symm, w, hw, hmem⟩

theorem rho_pos {N : ℕ} (hN : 0 < N) : 0 < densityScale N := by
  unfold densityScale
  exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hN) (by positivity))

theorem effectiveSite_inj {ρ : ℝ} (hρ : 0 < ρ) {w w' : ℂ}
    (h : effectiveSite ρ w = effectiveSite ρ w') : w = w' :=
  smul_right_injective ℂ (show (2 * ρ : ℝ) ≠ 0 by positivity) h

open scoped Classical in
/-- Strict Delaunay degree (Chandler's exposed pairs), as `ChandlerSpec.delaunayDeg`. -/
def delaunayDeg {N : ℕ} (Z : Fin N → Space) (i : Fin N) : ℕ :=
  (univ.filter fun j => strictExposedPair Z i j).card

/-- For a core-good cell the strictly exposed partners are exactly the physical neighbours. -/
theorem exposed_eq_physNbr {N : ℕ} (hN : 13 ≤ N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2 / √N)) {i : Fin N} (hi : coreGood X i) :
    ∀ k, strictExposedPair (fun m => (X m : Space)) i k ↔ k ∈ physNbr X i := by
  classical
  intro k
  constructor
  · exact exposed_physical hN hs hi
  · intro hk
    obtain ⟨hki, w, hw, ha⟩ := (Finset.mem_filter.mp hk).2
    have hρ : 0 < densityScale N := rho_pos (by omega)
    have hpf := Finset.mem_filter.mp ha
    have ha' : effectiveSite (densityScale N) w ∈ effectiveSites X i (densityScale N) :=
      (effectiveSites_finite ..).mem_toFinset.mp hpf.1
    obtain ⟨j, -, w', hw', he, y, hy1, hy2⟩ :=
      physical_facet_strictly_exposed (by omega) hx hs i ha' hpf.2
    have hww : w' = w := effectiveSite_inj hρ he
    have hjk : j = k := hx (by rw [← hw', ← hw, hww])
    subst hjk
    refine ⟨hki.symm, fun h => hki.symm (hx (Subtype.ext h)), (y : Space), hy1, hy2⟩

theorem card_physNbr {N : ℕ} {X : Configuration N} (hx : Function.Injective X) (i : Fin N) :
    (physNbr X i).card = (physicalFacets X i).card := by
  classical
  have hρ : 0 < densityScale N := rho_pos (Fin.pos i)
  have hmem : ∀ j ∈ physNbr X i, ∃ w : ℂ, chartPoint (-(X i)) w = X j ∧
      effectiveSite (densityScale N) w ∈ physicalFacets X i := fun j hj =>
    (Finset.mem_filter.mp hj).2.2
  refine Finset.card_bij (fun j hj => effectiveSite (densityScale N) (hmem j hj).choose)
    (fun j hj => (hmem j hj).choose_spec.2) ?_ ?_
  · intro j₁ h₁ j₂ h₂ he
    have hw := effectiveSite_inj hρ he
    exact hx ((hmem j₁ h₁).choose_spec.1.symm.trans (hw ▸ (hmem j₂ h₂).choose_spec.1))
  · intro a ha
    have hpf := Finset.mem_filter.mp ha
    obtain ⟨w, ⟨j, hji, hwj⟩, rfl⟩ := (effectiveSites_finite ..).mem_toFinset.mp hpf.1
    have hj : j ∈ physNbr X i :=
      mem_physNbr hji hwj hpf.1 (by rw [coe_siteSet]; exact hpf.2)
    refine ⟨j, hj, ?_⟩
    have := chartPoint_injective _ ((hmem j hj).choose_spec.1.trans hwj.symm)
    rw [this]

/-- **Item 6, degree part.** A core-good cell has strict Delaunay degree `6`. -/
theorem delaunayDeg_eq_six {N : ℕ} (hN : 13 ≤ N) {X : Configuration N}
    (hx : Function.Injective X) (hs : Separated X (2 / √N)) {i : Fin N} (hi : coreGood X i) :
    delaunayDeg (fun m => (X m : Space)) i = 6 := by
  classical
  have h := exposed_eq_physNbr hN hx hs hi
  have he : (univ.filter fun j => strictExposedPair (fun m => (X m : Space)) i j) = physNbr X i := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h k
  unfold delaunayDeg
  rw [he, card_physNbr hx i]
  exact hi.1.1

/-! ## Part 4: Claim B, strict Delaunay triangles at core-good cells are `0.01`-good -/

/-- Strictly exposed triple (a strict Delaunay triangle). -/
def strictExposedTriple {ι : Type*} (Z : ι → Space) (i j k : ι) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ∃ u : Space, ⟪u, Z i⟫ = ⟪u, Z j⟫ ∧ ⟪u, Z i⟫ = ⟪u, Z k⟫ ∧
    ∀ m, m ≠ i → m ≠ j → m ≠ k → ⟪u, Z m⟫ < ⟪u, Z i⟫

/-- `|L(x,y)|²` for the linear part `L` of the affine map from the equilateral triangle of
side `s` with vertices `(0,0), (s,0), (s/2, s√3/2)` onto the triangle `xi, xj, xk`. -/
def triForm (s : ℝ) (xi xj xk : Space) (x y : ℝ) : ℝ :=
  ‖((x - y / √3) / s) • (xj - xi) + ((2 * y / √3) / s) • (xk - xi)‖ ^ 2

/-- `η`-good with `η = 0.01`: the singular values of `L` lie in `[e^{-0.01}, e^{0.01}]`. -/
def triGood (s : ℝ) (xi xj xk : Space) : Prop :=
  ∀ x y : ℝ, exp (-0.02) * (x ^ 2 + y ^ 2) ≤ triForm s xi xj xk x y ∧
    triForm s xi xj xk x y ≤ exp 0.02 * (x ^ 2 + y ^ 2)

theorem inner_re_im (a b : ℂ) : ⟪a, b⟫ = a.re * b.re + a.im * b.im := by
  simp [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

theorem sq_norm_re_im (a : ℂ) : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem chord_alg (q1 q2 x1 x2 y1 y2 : ℝ) (hj : 2 * (q1 * x1 + q2 * x2) = x1 ^ 2 + x2 ^ 2)
    (hk : 2 * (q1 * y1 + q2 * y2) = y1 ^ 2 + y2 ^ 2) :
    (q1 ^ 2 + q2 ^ 2) * ((x1 - y1) ^ 2 + (x2 - y2) ^ 2) ≤
      2 * ((x1 ^ 2 + x2 ^ 2) + (y1 ^ 2 + y2 ^ 2)) * (q1 ^ 2 + q2 ^ 2)
        - ((x1 ^ 2 + x2 ^ 2) + (y1 ^ 2 + y2 ^ 2)) ^ 2 / 4 := by
  have e : 2 * ((x1 ^ 2 + x2 ^ 2) + (y1 ^ 2 + y2 ^ 2)) * (q1 ^ 2 + q2 ^ 2)
        - ((x1 ^ 2 + x2 ^ 2) + (y1 ^ 2 + y2 ^ 2)) ^ 2 / 4
        - (q1 ^ 2 + q2 ^ 2) * ((x1 - y1) ^ 2 + (x2 - y2) ^ 2)
      = (q1 * x2 - q2 * x1 + (q1 * y2 - q2 * y1)) ^ 2 := by
    have ha : q1 * x1 + q2 * x2 = (x1 ^ 2 + x2 ^ 2) / 2 := by linarith
    have hb : q1 * y1 + q2 * y2 = (y1 ^ 2 + y2 ^ 2) / 2 := by linarith
    linear_combination ((q1 * x1 + q2 * x2) + (q1 * y1 + q2 * y2)
      + ((x1 ^ 2 + x2 ^ 2) + (y1 ^ 2 + y2 ^ 2)) / 2) * (ha + hb)
  nlinarith [sq_nonneg (q1 * x2 - q2 * x1 + (q1 * y2 - q2 * y1))]

/-- Two sites on bisectors through `q` with `‖q‖ ≤ 0.62164` are at distance `≤ √1.1693`. -/
theorem chord_bound {q bj bk : ℂ} (hq : ‖q‖ ≤ 0.62164) (hj : 2 * ⟪q, bj⟫ = ‖bj‖ ^ 2)
    (hk : 2 * ⟪q, bk⟫ = ‖bk‖ ^ 2) (hB : 1.0744 ≤ ‖bj‖ ∧ ‖bj‖ ≤ 1.0748)
    (hC : 1.0744 ≤ ‖bk‖ ∧ ‖bk‖ ≤ 1.0748) : ‖bj - bk‖ ^ 2 ≤ 1.1693 := by
  have hr2 : ‖q‖ ^ 2 ≤ 0.3864363 := by nlinarith [norm_nonneg q]
  have hB2 : 1.15433 ≤ ‖bj‖ ^ 2 ∧ ‖bj‖ ^ 2 ≤ 1.15521 :=
    ⟨by nlinarith [hB.1], by nlinarith [hB.2, norm_nonneg bj]⟩
  have hC2 : 1.15433 ≤ ‖bk‖ ^ 2 ∧ ‖bk‖ ^ 2 ≤ 1.15521 :=
    ⟨by nlinarith [hC.1], by nlinarith [hC.2, norm_nonneg bk]⟩
  have key : ‖q‖ ^ 2 * ‖bj - bk‖ ^ 2 ≤
      2 * (‖bj‖ ^ 2 + ‖bk‖ ^ 2) * ‖q‖ ^ 2 - (‖bj‖ ^ 2 + ‖bk‖ ^ 2) ^ 2 / 4 := by
    rw [inner_re_im, sq_norm_re_im] at hj hk
    rw [sq_norm_re_im, sq_norm_re_im, sq_norm_re_im, sq_norm_re_im, Complex.sub_re,
      Complex.sub_im]
    exact chord_alg _ _ _ _ _ _ hj hk
  set T := ‖bj‖ ^ 2 + ‖bk‖ ^ 2 with hT
  set D := ‖bj - bk‖ ^ 2
  set r := ‖q‖ ^ 2
  have hT0 : 2.30866 ≤ T := by linarith [hB2.1, hC2.1]
  have hr0 : 0 ≤ r := sq_nonneg _
  have h2T : 0 < 2 * T - D := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr h)]
  have h3 : T ^ 2 / 4 ≤ 0.3864363 * (2 * T - D) := by
    nlinarith [mul_le_mul_of_nonneg_right hr2 h2T.le]
  nlinarith [mul_nonneg (sub_nonneg.mpr hT0) (show (0:ℝ) ≤ T + 2.30866 - 3.0914904 by linarith)]

theorem dist_sq_chart0 (p : Point) (w : ℂ) :
    dist (chartPoint p 0) (chartPoint p w) ^ 2 = 4 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
  rw [chord_dist_sq]; simp

/-- Edge from the chart centre to a site with norm in `[1.0744, 1.0748]`. -/
theorem edge_chart {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : 4000 ≤ ρ ^ 2) (p : Point) {w : ℂ}
    (hb : 1.0744 ≤ ‖effectiveSite ρ w‖ ∧ ‖effectiveSite ρ w‖ ≤ 1.0748) :
    1.15423 ≤ ρ ^ 2 * dist (chartPoint p 0) (chartPoint p w) ^ 2 ∧
      ρ ^ 2 * dist (chartPoint p 0) (chartPoint p w) ^ 2 ≤ 1.15521 := by
  rw [dist_sq_chart0]
  simp only [effectiveSite, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * ρ)] at hb
  have hx0 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have hX1 : 1.0744 ^ 2 ≤ 4 * ρ ^ 2 * ‖w‖ ^ 2 := by nlinarith [hb.1]
  have hX2 : 4 * ρ ^ 2 * ‖w‖ ^ 2 ≤ 1.0748 ^ 2 := by nlinarith [hb.2, norm_nonneg w]
  have hxs : ‖w‖ ^ 2 ≤ 0.0000723 := by nlinarith [mul_le_mul_of_nonneg_right hρ2 hx0]
  have hd : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [mul_div_assoc']
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_iff₀ hd]; nlinarith

/-- Sharp separation from a box-good cell. -/
theorem far_sharp {N : ℕ} (hN : 13 ≤ N) (hρ2 : 4000 ≤ densityScale N ^ 2) {X : Configuration N}
    (hs : Separated X (2 / √N)) {j k : Fin N} (hj : boxGood X j) (hkj : k ≠ j) :
    1.15423 ≤ densityScale N ^ 2 * dist (X j) (X k) ^ 2 := by
  have hρ := rho_pos (N := N) (by omega)
  have hzero : chartPoint (-(X j)) 0 = X j := by rw [chartPoint_zero, neg_neg]
  by_cases hp : X k = -(X j)
  · rw [hp, dist_antipode]; nlinarith
  · obtain ⟨w, hw⟩ := exists_chartPoint (-(X j)) (X k) hp
    have hmem : effectiveSite (densityScale N) w ∈ siteSet X j (densityScale N) :=
      (effectiveSites_finite ..).mem_toFinset.mpr ⟨w, ⟨k, hkj, hw⟩, rfl⟩
    have hn := siteSet_ne (by omega) hs j
    have hfar := sites_far hn (fun a ha hw' => ((boxGood_props hn hj).1 a ha hw').1) hmem
    rw [← hzero, ← hw, dist_sq_chart0]
    simp only [effectiveSite, norm_smul, Real.norm_eq_abs] at hfar
    rw [abs_of_pos (by positivity)] at hfar
    have hx : 1.0744 ^ 2 ≤ 4 * densityScale N ^ 2 * ‖w‖ ^ 2 := by nlinarith
    have hw2 : 0 < 1 + ‖w‖ ^ 2 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hw2]
    nlinarith [mul_le_mul_of_nonneg_right hρ2 (sq_nonneg ‖w‖)]

theorem quad_nonneg {p q r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hq : q ^ 2 ≤ p * r) (x y : ℝ) :
    0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  rcases eq_or_lt_of_le hp with h0 | hp'
  · subst h0
    have : q = 0 := by nlinarith [sq_nonneg q]
    subst this; nlinarith [sq_nonneg y]
  · have h : 0 ≤ p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) := by
      nlinarith [sq_nonneg (p * x + q * y), sq_nonneg y,
        mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg y)]
    by_contra hc
    rw [not_le] at hc
    have := mul_neg_of_pos_of_neg hp' hc
    linarith

theorem quad_bounds' {G11 G12 G22 : ℝ} (h11 : 0.9995 ≤ G11 ∧ G11 ≤ 1.0005)
    (h22 : 0.9990 ≤ G22 ∧ G22 ≤ 1.0090) (h12 : G12 ^ 2 ≤ 0.00006) (x y : ℝ) :
    0.981 * (x ^ 2 + y ^ 2) ≤ G11 * x ^ 2 + 2 * G12 * x * y + G22 * y ^ 2 ∧
      G11 * x ^ 2 + 2 * G12 * x * y + G22 * y ^ 2 ≤ 1.02 * (x ^ 2 + y ^ 2) := by
  obtain ⟨h11a, h11b⟩ := h11
  obtain ⟨h22a, h22b⟩ := h22
  constructor
  · have hdet : G12 ^ 2 ≤ (G11 - 0.981) * (G22 - 0.981) := by
      have := mul_le_mul (show (0.0185 : ℝ) ≤ G11 - 0.981 by linarith)
        (show (0.018 : ℝ) ≤ G22 - 0.981 by linarith) (by norm_num) (by linarith)
      linarith
    have hq := quad_nonneg (p := G11 - 0.981) (q := G12) (r := G22 - 0.981)
      (by linarith) (by linarith) hdet x y
    linarith
  · have hdet : (-G12) ^ 2 ≤ (1.02 - G11) * (1.02 - G22) := by
      have := mul_le_mul (show (0.0195 : ℝ) ≤ 1.02 - G11 by linarith)
        (show (0.011 : ℝ) ≤ 1.02 - G22 by linarith) (by norm_num) (by linarith)
      rw [neg_sq]; linarith
    have hq := quad_nonneg (p := 1.02 - G11) (q := -G12) (r := 1.02 - G22)
      (by linarith) (by linarith) hdet x y
    linarith

theorem triForm_eq {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hsρ : s ^ 2 * ρ ^ 2 = 2 / √3)
    (xi xj xk : Space) (x y : ℝ) :
    triForm s xi xj xk x y =
      (√3 / 2 * (ρ ^ 2 * ‖xj - xi‖ ^ 2)) * x ^ 2
        + 2 * ((ρ ^ 2 * ‖xk - xi‖ ^ 2 - ρ ^ 2 * ‖xj - xk‖ ^ 2) / 2) * x * y
        + (√3 / 6 * (2 * (ρ ^ 2 * ‖xk - xi‖ ^ 2) + 2 * (ρ ^ 2 * ‖xj - xk‖ ^ 2)
            - ρ ^ 2 * ‖xj - xi‖ ^ 2)) * y ^ 2 := by
  have hC : ⟪xj - xi, xk - xi⟫ = (‖xj - xi‖ ^ 2 + ‖xk - xi‖ ^ 2 - ‖xj - xk‖ ^ 2) / 2 := by
    have : xj - xk = (xj - xi) - (xk - xi) := by abel
    rw [this, norm_sub_sq_real (xj - xi) (xk - xi)]; ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have h' : s ^ 2 * ρ ^ 2 * √3 = 2 := by rw [hsρ]; field_simp
  have hs2 : 1 / s ^ 2 = √3 * ρ ^ 2 / 2 := by
    field_simp
    linarith [h', show s ^ 2 * √3 * ρ ^ 2 = s ^ 2 * ρ ^ 2 * √3 by ring]
  unfold triForm
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hC]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  have e1 : ((x - y / √3) / s) ^ 2 = (x - y / √3) ^ 2 * (1 / s ^ 2) := by ring
  have e2 : (2 * y / √3 / s) ^ 2 = (2 * y / √3) ^ 2 * (1 / s ^ 2) := by ring
  have e3 : (x - y / √3) / s * (2 * y / √3 / s) = (x - y / √3) * (2 * y / √3) * (1 / s ^ 2) := by
    ring
  rw [e1, e2, show 2 * ((x - y / √3) / s * (2 * y / √3 / s *
      ((‖xj - xi‖ ^ 2 + ‖xk - xi‖ ^ 2 - ‖xj - xk‖ ^ 2) / 2))) =
      2 * ((x - y / √3) / s * (2 * y / √3 / s)) *
      ((‖xj - xi‖ ^ 2 + ‖xk - xi‖ ^ 2 - ‖xj - xk‖ ^ 2) / 2) by ring, e3, hs2]
  field_simp
  ring_nf
  rw [h3]
  ring_nf

theorem gram_ranges {t P Q D : ℝ} (ht : 1.7320508 ≤ t ∧ t ≤ 1.7320509)
    (hP : 1.15423 ≤ P ∧ P ≤ 1.15521) (hQ : 1.15423 ≤ Q ∧ Q ≤ 1.15521)
    (hD : 1.15423 ≤ D ∧ D ≤ 1.1693) :
    (0.9995 ≤ t / 2 * P ∧ t / 2 * P ≤ 1.0005) ∧
      (0.9990 ≤ t / 6 * (2 * Q + 2 * D - P) ∧ t / 6 * (2 * Q + 2 * D - P) ≤ 1.0090) ∧
      ((Q - D) / 2) ^ 2 ≤ 0.00006 := by
  have a1 := mul_le_mul ht.1 hP.1 (by norm_num) (by linarith)
  have a2 := mul_le_mul ht.2 hP.2 (by linarith) (by norm_num)
  have hW1 : 3.46171 ≤ 2 * Q + 2 * D - P := by linarith [hQ.1, hD.1, hP.2]
  have hW2 : 2 * Q + 2 * D - P ≤ 3.49479 := by linarith [hQ.2, hD.2, hP.1]
  have b1 := mul_le_mul ht.1 hW1 (by norm_num) (by linarith)
  have b2 := mul_le_mul ht.2 hW2 (by linarith) (by norm_num)
  have c1 : -0.0076 ≤ (Q - D) / 2 := by linarith [hQ.1, hD.2]
  have c2 : (Q - D) / 2 ≤ 0.0076 := by linarith [hQ.2, hD.1]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  nlinarith

theorem exp_bounds : exp (-0.02) ≤ 0.981 ∧ (1.02 : ℝ) ≤ exp 0.02 := by
  have h := add_one_le_exp (0.02 : ℝ)
  have hpos := exp_pos (-0.02 : ℝ)
  have hmul : exp (-0.02) * exp 0.02 = 1 := by rw [← exp_add]; norm_num
  constructor
  · nlinarith
  · linarith

/-- Edge bounds give `0.01`-goodness. -/
theorem triGood_of_edges {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hsρ : s ^ 2 * ρ ^ 2 = 2 / √3)
    {xi xj xk : Space}
    (hP : 1.15423 ≤ ρ ^ 2 * ‖xj - xi‖ ^ 2 ∧ ρ ^ 2 * ‖xj - xi‖ ^ 2 ≤ 1.15521)
    (hQ : 1.15423 ≤ ρ ^ 2 * ‖xk - xi‖ ^ 2 ∧ ρ ^ 2 * ‖xk - xi‖ ^ 2 ≤ 1.15521)
    (hD : 1.15423 ≤ ρ ^ 2 * ‖xk - xj‖ ^ 2 ∧ ρ ^ 2 * ‖xk - xj‖ ^ 2 ≤ 1.1693) :
    triGood s xi xj xk := by
  have hs3a : 1.7320508 ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs3b : √3 ≤ 1.7320509 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  obtain ⟨hG11, hG22, hG12⟩ := gram_ranges ⟨hs3a, hs3b⟩ hP hQ hD
  obtain ⟨he2, he1⟩ := exp_bounds
  have hD' : ‖xj - xk‖ = ‖xk - xj‖ := norm_sub_rev _ _
  intro x y
  rw [triForm_eq hs hρ hsρ, hD']
  obtain ⟨hlo, hhi⟩ := quad_bounds' hG11 hG22 hG12 x y
  have hxy : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_right he1 hxy
  have e2 := mul_le_mul_of_nonneg_right he2 hxy
  constructor <;> linarith

theorem exists_fourth {N : ℕ} (hN : 4 ≤ N) (i j k : Fin N) :
    ∃ m : Fin N, m ≠ i ∧ m ≠ j ∧ m ≠ k := by
  by_contra hne
  have hsub : (univ : Finset (Fin N)) ⊆ {i, j, k} := by
    intro m _
    by_cases hmi : m = i
    · simp [hmi]
    by_cases hmj : m = j
    · simp [hmj]
    have : m = k := by by_contra hmk; exact hne ⟨m, hmi, hmj, hmk⟩
    simp [this]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ({i, j, k} : Finset (Fin N)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le j ({k} : Finset (Fin N)); simp at this ⊢; omega)
  omega

theorem X_ne {N : ℕ} {X : Configuration N} (hs : Separated X (2 / √N)) {i j : Fin N}
    (hij : i ≠ j) : (X i : Space) ≠ (X j : Space) := by
  intro h
  have h1 := hs i j hij
  rw [Subtype.ext h, dist_self] at h1
  have : 0 < 2 / √(N : ℝ) := by
    have : 0 < (N : ℝ) := by
      have := i.pos; exact_mod_cast this
    positivity
  linarith

theorem dist_pt (a b : Point) : dist a b = ‖(b : Space) - (a : Space)‖ := by
  rw [norm_sub_rev]; rfl

theorem rho_sq_ge {N : ℕ} (hN : 60000 ≤ N) : 4000 ≤ densityScale N ^ 2 := by
  unfold densityScale
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  have : (60000 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [pi_lt_d2]

/-- **Claim B.** For `N ≥ 60000`, every strict Delaunay triangle at a core-good cell is
`0.01`-good with respect to the equilateral triangle of side `s`, `s²ρ² = 2/√3`
(`s = a_N`). -/
theorem triangle_good {N : ℕ} (hN : 60000 ≤ N) {X : Configuration N}
    (hs : Separated X (2 / √N)) {i j k : Fin N} (hi : coreGood X i)
    (ht : strictExposedTriple (fun m => (X m : Space)) i j k)
    {s : ℝ} (hspos : 0 < s) (hsρ : s ^ 2 * densityScale N ^ 2 = 2 / √3) :
    triGood s (X i) (X j) (X k) := by
  classical
  obtain ⟨hij, hjk, hik, u, h1, h2, hlt⟩ := ht
  set ρ := densityScale N with hρdef
  have hN13 : 13 ≤ N := by omega
  have hρ : 0 < ρ := rho_pos (by omega)
  have hρ2 : 4000 ≤ ρ ^ 2 := rho_sq_ge hN
  obtain ⟨m₀, hm₀i, hm₀j, hm₀k⟩ := exists_fourth (by omega) i j k
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hlt m₀ hm₀i hm₀j hm₀k
    simp at this
  have hle : ∀ m, ⟪u, (X m : Space)⟫ ≤ ⟪u, (X i : Space)⟫ := by
    intro m
    by_cases hmi : m = i
    · rw [hmi]
    by_cases hmj : m = j
    · rw [hmj, h1]
    by_cases hmk : m = k
    · rw [hmk, h2]
    exact (hlt m hmi hmj hmk).le
  obtain ⟨y, hyp, hy_le, hy_eq⟩ :=
    exposing_point hu0 m₀ (hlt m₀ hm₀i hm₀j hm₀k) hle
  have hej := hy_eq j h1.symm
  have hek := hy_eq k h2.symm
  obtain ⟨q, hqn, hq⟩ := nearest_chart hN13 hs hi (ne_of_dist_eq (X_ne hs hij) hej) hyp hy_le
  obtain ⟨wj, hwj, hqj, hmj⟩ := hq j hij.symm hej
  obtain ⟨wk, hwk, hqk, hmk⟩ := hq k hik.symm hek
  have hn := siteSet_ne (by omega) hs i
  obtain ⟨hbox, -⟩ := boxGood_props hn hi.1
  have hBj := hbox _ (Finset.mem_filter.mp hmj).1
    (by rw [coe_siteSet]; exact (Finset.mem_filter.mp hmj).2)
  have hBk := hbox _ (Finset.mem_filter.mp hmk).1
    (by rw [coe_siteSet]; exact (Finset.mem_filter.mp hmk).2)
  have hchord := chord_bound hqn hqj hqk hBj hBk
  set p : Point := -(X i) with hpdef
  have hzero : chartPoint p 0 = X i := by rw [hpdef, chartPoint_zero, neg_neg]
  have eP := edge_chart hρ hρ2 p hBj
  rw [hzero, hwj] at eP
  have eQ := edge_chart hρ hρ2 p hBk
  rw [hzero, hwk] at eQ
  have hjn : j ∈ physNbr X i := by
    unfold physNbr
    exact Finset.mem_filter.mpr ⟨mem_univ _, hij.symm, wj, hwj, hmj⟩
  have eD1 := far_sharp hN13 hρ2 hs (hi.2 j hjn) hjk.symm
  have eD2 : ρ ^ 2 * dist (X j) (X k) ^ 2 ≤ 1.1693 := by
    have hsep := site_dist_ge p hρ wj wk
    rw [hwj, hwk] at hsep
    have h0 : 0 ≤ ρ * dist (X j) (X k) := by positivity
    have := pow_le_pow_left₀ h0 hsep 2
    rw [mul_pow] at this
    linarith
  rw [dist_pt] at eP eQ eD1 eD2
  exact triGood_of_edges hspos hρ hsρ eP eQ ⟨eD1, eD2⟩

theorem triple_swap12 {ι : Type*} {Z : ι → Space} {i j k : ι}
    (h : strictExposedTriple Z i j k) : strictExposedTriple Z j i k := by
  obtain ⟨hij, hjk, hik, u, h1, h2, hlt⟩ := h
  exact ⟨hij.symm, hik, hjk, u, h1.symm, h1.symm.trans h2,
    fun m hmj hmi hmk => h1 ▸ hlt m hmi hmj hmk⟩

theorem triple_swap23 {ι : Type*} {Z : ι → Space} {i j k : ι}
    (h : strictExposedTriple Z i j k) : strictExposedTriple Z i k j := by
  obtain ⟨hij, hjk, hik, u, h1, h2, hlt⟩ := h
  exact ⟨hik, hjk.symm, hij, u, h2, h1, fun m hmi hmk hmj => hlt m hmi hmj hmk⟩

/-! ## Part 5: Gap S, weakly exposed triples at core-good cells are strict -/

/-- Weakly exposed triple: three distinct points on a supporting plane `⟪u,·⟫ = h > 0`. -/
def weakExposedTriple {ι : Type*} (Z : ι → Space) (i j k : ι) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ∃ u : Space, ⟪u, Z j⟫ = ⟪u, Z i⟫ ∧ ⟪u, Z k⟫ = ⟪u, Z i⟫ ∧
    0 < ⟪u, Z i⟫ ∧ ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z i⟫

theorem weak_swap12 {ι : Type*} {Z : ι → Space} {i j k : ι}
    (h : weakExposedTriple Z i j k) : weakExposedTriple Z j i k := by
  obtain ⟨hij, hjk, hik, u, h1, h2, h0, hle⟩ := h
  exact ⟨hij.symm, hik, hjk, u, h1.symm, h2.trans h1.symm, h1 ▸ h0, fun m => h1 ▸ hle m⟩

theorem weak_swap23 {ι : Type*} {Z : ι → Space} {i j k : ι}
    (h : weakExposedTriple Z i j k) : weakExposedTriple Z i k j := by
  obtain ⟨hij, hjk, hik, u, h1, h2, h0, hle⟩ := h
  exact ⟨hik, hjk.symm, hij, u, h2, h1, h0, hle⟩

/-- Three vectors of the plane have Gram determinant `0`. -/
theorem gram_det_zero (a b c : ℂ) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖c‖ ^ 2 + 2 * ⟪a, b⟫ * ⟪a, c⟫ * ⟪b, c⟫ - ‖a‖ ^ 2 * ⟪b, c⟫ ^ 2
      - ‖b‖ ^ 2 * ⟪a, c⟫ ^ 2 - ‖c‖ ^ 2 * ⟪a, b⟫ ^ 2 = 0 := by
  rw [inner_re_im, inner_re_im, inner_re_im, sq_norm_re_im, sq_norm_re_im, sq_norm_re_im]
  ring

/-- Bounds on a pair of physical sites on the circumcircle: the inner product lies in
`[0.56968, 0.5781]`. -/
theorem pair_inner {a b : ℂ} (ha : 1.15433 ≤ ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ 1.15521)
    (hb : 1.15433 ≤ ‖b‖ ^ 2 ∧ ‖b‖ ^ 2 ≤ 1.15521)
    (hlo : 1.15423 ≤ ‖a - b‖ ^ 2) (hhi : ‖a - b‖ ^ 2 ≤ 1.1693) :
    0.56968 ≤ ⟪a, b⟫ ∧ ⟪a, b⟫ ≤ 0.5781 := by
  rw [norm_sub_sq_real] at hlo hhi
  constructor <;> linarith

/-- **No three physical sites on one circle through the cell.**  Three distinct sites with
norms in `[1.0744, 1.0748]`, pairwise `‖·−·‖² ∈ [1.15423, 1.1693]`, have positive Gram
determinant, which is impossible in the plane. -/
theorem no_three_sites {a b c : ℂ} (ha : 1.0744 ≤ ‖a‖ ∧ ‖a‖ ≤ 1.0748)
    (hb : 1.0744 ≤ ‖b‖ ∧ ‖b‖ ≤ 1.0748) (hc : 1.0744 ≤ ‖c‖ ∧ ‖c‖ ≤ 1.0748)
    (hab : 1.15423 ≤ ‖a - b‖ ^ 2 ∧ ‖a - b‖ ^ 2 ≤ 1.1693)
    (hac : 1.15423 ≤ ‖a - c‖ ^ 2 ∧ ‖a - c‖ ^ 2 ≤ 1.1693)
    (hbc : 1.15423 ≤ ‖b - c‖ ^ 2 ∧ ‖b - c‖ ^ 2 ≤ 1.1693) : False := by
  have sq2 : ∀ x : ℂ, 1.0744 ≤ ‖x‖ ∧ ‖x‖ ≤ 1.0748 → 1.15433 ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 1.15521 :=
    fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2, norm_nonneg x]⟩
  have hA := sq2 a ha
  have hB := sq2 b hb
  have hC := sq2 c hc
  obtain ⟨x1, x2⟩ := pair_inner hA hB hab.1 hab.2
  obtain ⟨y1, y2⟩ := pair_inner hA hC hac.1 hac.2
  obtain ⟨z1, z2⟩ := pair_inner hB hC hbc.1 hbc.2
  have hdet := gram_det_zero a b c
  set A := ‖a‖ ^ 2
  set B := ‖b‖ ^ 2
  set C := ‖c‖ ^ 2
  set x := ⟪a, b⟫
  set y := ⟪a, c⟫
  set z := ⟪b, c⟫
  have hABC : 1.15433 * 1.15433 * 1.15433 ≤ A * B * C :=
    mul_le_mul (mul_le_mul hA.1 hB.1 (by norm_num) (by linarith)) hC.1 (by norm_num)
      (by nlinarith)
  have hxyz : 0.56968 * 0.56968 * 0.56968 ≤ x * y * z :=
    mul_le_mul (mul_le_mul x1 y1 (by norm_num) (by linarith)) z1 (by norm_num) (by nlinarith)
  have hsq : ∀ w : ℝ, 0.56968 ≤ w → w ≤ 0.5781 → w ^ 2 ≤ 0.5781 ^ 2 := fun w h1 h2 =>
    pow_le_pow_left₀ (by linarith) h2 2
  have hAz : A * z ^ 2 ≤ 1.15521 * 0.5781 ^ 2 :=
    mul_le_mul hA.2 (hsq z z1 z2) (sq_nonneg _) (by norm_num)
  have hBy : B * y ^ 2 ≤ 1.15521 * 0.5781 ^ 2 :=
    mul_le_mul hB.2 (hsq y y1 y2) (sq_nonneg _) (by norm_num)
  have hCx : C * x ^ 2 ≤ 1.15521 * 0.5781 ^ 2 :=
    mul_le_mul hC.2 (hsq x x1 x2) (sq_nonneg _) (by norm_num)
  have e : A * B * C + 2 * x * y * z - A * z ^ 2 - B * y ^ 2 - C * x ^ 2 = 0 := by
    linarith [hdet]
  nlinarith

/-- `exposing_point` without a fourth point: `h > 0` already excludes `y = −x_i`. -/
theorem exposing_point_pos {N : ℕ} {X : Configuration N} {i : Fin N} {u : Space} (hu0 : u ≠ 0)
    (hpos : 0 < ⟪u, (X i : Space)⟫)
    (hle : ∀ m, ⟪u, (X m : Space)⟫ ≤ ⟪u, (X i : Space)⟫) :
    ∃ y : Point, y ≠ -(X i) ∧ (∀ m, dist y (X i) ^ 2 ≤ dist y (X m) ^ 2) ∧
      ∀ m, ⟪u, (X m : Space)⟫ = ⟪u, (X i : Space)⟫ → dist y (X i) ^ 2 = dist y (X m) ^ 2 := by
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let y : Point := ⟨‖u‖⁻¹ • u, by rw [mem_sphere_zero_iff_norm]; exact unit_smul hu0⟩
  have hyc : (y : Space) = ‖u‖⁻¹ • u := rfl
  have hd : ∀ m, dist y (X m) ^ 2 = 2 - 2 * (‖u‖⁻¹ * ⟪u, (X m : Space)⟫) := by
    intro m; rw [sphere_dist_sq, hyc, real_inner_smul_left]
  refine ⟨y, ?_, ?_, ?_⟩
  · intro h
    have h2 : dist y (X i) = 2 := by rw [h, dist_comm, dist_antipode]
    have h3 := hd i
    rw [h2] at h3
    have : 0 < ‖u‖⁻¹ * ⟪u, (X i : Space)⟫ := mul_pos (inv_pos.mpr hupos) hpos
    linarith
  · intro m
    rw [hd, hd]; nlinarith [mul_le_mul_of_nonneg_left (hle m) (inv_pos.mpr hupos).le]
  · intro m he
    rw [hd, hd, he]

/-- **Gap S, strictness.**  For `N ≥ 60000`, a weakly exposed triple at a core-good cell is
strictly exposed: no fourth point lies on its supporting plane. -/
theorem weak_strict {N : ℕ} (hN : 60000 ≤ N) {X : Configuration N}
    (hs : Separated X (2 / √N)) {i j k : Fin N} (hi : coreGood X i)
    (ht : weakExposedTriple (fun m => (X m : Space)) i j k) :
    strictExposedTriple (fun m => (X m : Space)) i j k := by
  classical
  obtain ⟨hij, hjk, hik, u, h1, h2, h0, hle⟩ := ht
  refine ⟨hij, hjk, hik, u, h1.symm, h2.symm, fun m hmi hmj0 hmk0 => ?_⟩
  refine lt_of_le_of_ne (hle m) fun hm => ?_
  set ρ := densityScale N with hρdef
  have hN13 : 13 ≤ N := by omega
  have hρ : 0 < ρ := rho_pos (by omega)
  have hρ2 : 4000 ≤ ρ ^ 2 := rho_sq_ge hN
  have hu0 : u ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨y, hyp, hy_le, hy_eq⟩ := exposing_point_pos hu0 h0 hle
  have hej := hy_eq j h1
  have hek := hy_eq k h2
  have hem := hy_eq m hm
  obtain ⟨q, hqn, hq⟩ := nearest_chart hN13 hs hi (ne_of_dist_eq (X_ne hs hij) hej) hyp hy_le
  obtain ⟨wj, hwj, hqj, hmj⟩ := hq j hij.symm hej
  obtain ⟨wk, hwk, hqk, hmk⟩ := hq k hik.symm hek
  obtain ⟨wm, hwm, hqm, hmm⟩ := hq m hmi hem
  have hn := siteSet_ne (by omega) hs i
  obtain ⟨hbox, -⟩ := boxGood_props hn hi.1
  have hB : ∀ {w : ℂ}, effectiveSite ρ w ∈ physicalFacets X i →
      1.0744 ≤ ‖effectiveSite ρ w‖ ∧ ‖effectiveSite ρ w‖ ≤ 1.0748 := fun h =>
    hbox _ (Finset.mem_filter.mp h).1 (by rw [coe_siteSet]; exact (Finset.mem_filter.mp h).2)
  have hBj := hB hmj
  have hBk := hB hmk
  have hBm := hB hmm
  have hnbr : ∀ {l : Fin N} {w : ℂ}, l ≠ i → chartPoint (-(X i)) w = X l →
      effectiveSite ρ w ∈ physicalFacets X i → l ∈ physNbr X i := fun hl hw hmem => by
    unfold physNbr
    exact Finset.mem_filter.mpr ⟨mem_univ _, hl, _, hw, hmem⟩
  -- lower bound on the distance of two sites
  have hlow : ∀ {l l' : Fin N} {w w' : ℂ}, l ≠ i → l' ≠ l → chartPoint (-(X i)) w = X l →
      chartPoint (-(X i)) w' = X l' → effectiveSite ρ w ∈ physicalFacets X i →
      1.15423 ≤ ‖effectiveSite ρ w - effectiveSite ρ w'‖ ^ 2 := by
    intro l l' w w' hl hll hw hw' hmem
    have hfar := far_sharp hN13 hρ2 hs (hi.2 l (hnbr hl hw hmem)) hll
    have hsep := site_dist_ge (-(X i)) hρ w w'
    rw [hw, hw'] at hsep
    have h0' : 0 ≤ ρ * dist (X l) (X l') := by positivity
    have := pow_le_pow_left₀ h0' hsep 2
    rw [mul_pow] at this
    linarith
  have hjk' : k ≠ j := hjk.symm
  have hmj' : m ≠ j := hmj0
  have hmk' : m ≠ k := hmk0
  exact no_three_sites hBj hBk hBm
    ⟨hlow hij.symm hjk' hwj hwk hmj, chord_bound hqn hqj hqk hBj hBk⟩
    ⟨hlow hij.symm hmj' hwj hwm hmj, chord_bound hqn hqj hqm hBj hBm⟩
    ⟨hlow hik.symm hmk' hwk hwm hmk, chord_bound hqn hqk hqm hBk hBm⟩

/-- **Gap S, goodness.**  For `N ≥ 60000`, every weakly exposed triple at a core-good cell is
`0.01`-good. -/
theorem weak_triangle_good {N : ℕ} (hN : 60000 ≤ N) {X : Configuration N}
    (hs : Separated X (2 / √N)) {i j k : Fin N} (hi : coreGood X i)
    (ht : weakExposedTriple (fun m => (X m : Space)) i j k)
    {s : ℝ} (hspos : 0 < s) (hsρ : s ^ 2 * densityScale N ^ 2 = 2 / √3) :
    triGood s (X i) (X j) (X k) :=
  triangle_good hN hs hi (weak_strict hN hs hi ht) hspos hsρ

end Hcov
end RouteAExt
end SphericalLogEnergy
