/-
Route A, Proposition A1 (missing item 3), proved against Chandler's Lean development
`spherical-log-energy` (same Lean v4.32.0 / Mathlib 81a5d257).

It is compiled in this project together with Chandler's code in `Chandler/`.

The only hypothesis is Chandler's own numeric premise `OriginalNumericalCertificate`
(the same premise as his Theorems A–C).

Main results:
* `cell_sector_margin` : per-cell sector bound keeping the facet margins.
* `inbox_card_le_six` : a cell has at most six physical facets in `localBox`.
* `sector_sum_margin` : `Σ cellSectorAction ≥ N·latticeConstant − 0.587 + |γ|F + η₁ B_s`.
* `orderedEnergy_A1` : for `2/√N`-separated `X`,
    `baseline N − 4817906.771 + (η₁/2)(G^c(X) − 12) ≤ orderedEnergy X`.
* `minimumEnergy_A1` : the same for `minimumEnergy N` with `G^c` of a minimiser.
-/
import SphericalCalibratedLower
import PhysicalPartitionCore
import SharedPhysicalHessian
import Separation

noncomputable section
open Set Real Finset
open scoped Classical
namespace SphericalLogEnergy.RouteAExt
open SphericalLogEnergy SphericalLogEnergy.Sector SectorJet

/-- `η₁ = 10⁻¹⁰ − 1.9·10⁻¹³`. -/
def eta1 : ℝ := 1/10^10 - 19/10^14

theorem eta1_pos : 0 < eta1 := by unfold eta1; norm_num

/-- Local margin (unconditional) and numeric leaves (conditional on the certificate). -/
theorem margin_dichotomy (hnum : OriginalNumericalCertificate) {d m w : ℝ}
    (ha : Admissible d m w) :
    0 ≤ exactMargin d m w ∧ (¬ localBox.Contains d m w → eta1 ≤ exactMargin d m w) := by
  rcases Archive.cover ha with hl | ⟨line, box, hleaf, hbox⟩
  · refine ⟨le_trans (by positivity) (physical_local_quadratic_of_finite_bounds
      (fun p hp => (SharedHessian.four_local_leaves p hp).2) hl), fun h => (h hl).elim⟩
  · have hf : finiteBoxMargin box := claim_of_member hleaf hnum
    have h2 := exactMargin_lower_of_finite_lower ha (hf d m w hbox).le
    have h3 : eta1 ≤ exactMargin d m w := by unfold eta1; linarith
    exact ⟨le_trans eta1_pos.le h3, fun _ => h3⟩

private theorem facet_width_nonneg' (S : Finset ℂ) (a : ℂ) : 0≤facetWidth (↑S) clipRadius a := by
  rcases Set.eq_empty_or_nonempty (facetParameters (↑S) clipRadius a) with he|hne
  · simp [facetWidth,facetLower,facetUpper,he]
  · refine div_nonneg (sub_nonneg.mpr ?_) (by norm_num)
    exact Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
      (csInf_le_csSup hne (facetParameters_compact ..).bddBelow (facetParameters_compact ..).bddAbove) (by norm_num))

/-- Facets of cell `i` whose parameters `(d, |m|, w)` are outside `localBox`. -/
def offFacets {N : ℕ} (X : Configuration N) (i : Fin N) : Finset ℂ :=
  (physicalFacets X i).filter fun a =>
    ¬ localBox.Contains (‖a‖/2) |facetMid (↑(siteSet X i (densityScale N))) clipRadius a|
      (facetWidth (↑(siteSet X i (densityScale N))) clipRadius a)

/-- Cells that are not box-good: `k_i ≠ 6` or some physical facet outside `localBox`. -/
def notGood {N : ℕ} (X : Configuration N) : Finset (Fin N) :=
  univ.filter fun i => (physicalFacets X i).card ≠ 6 ∨ (offFacets X i).Nonempty

/-- Per-cell sector bound with the facet margins kept. -/
theorem cell_sector_margin (hnum : OriginalNumericalCertificate) {N : ℕ} (hN : 0<N)
    {X : Configuration N} (hs : Separated X (2/sqrt N)) (i : Fin N) :
    let S := siteSet X i (densityScale N)
    edgePressure*flatCellArea S+2*π*angleCoefficient+facetCoefficient*(physicalFacets X i).card
      + eta1*(offFacets X i).card ≤ cellSectorAction S := by
  let S := siteSet X i (densityScale N)
  let d (a : ℂ) := ‖a‖/2
  let m (a : ℂ) := facetMid (↑S) clipRadius a
  let w (a : ℂ) := facetWidth (↑S) clipRadius a
  have hco : (↑S : Set ℂ)=effectiveSites X i (densityScale N) := Set.Finite.coe_toFinset _
  have hn : ∀ a∈S, a≠0 := fun _ h => siteSet_nonzero hN hs i h
  let off (a : ℂ) : Prop := ¬ localBox.Contains (d a) |m a| (w a)
  have hsec (a : ℂ) (ha : a∈S) : edgePressure*flatArea (d a) (m a) (w a) + angleCoefficient*(2*w a) +
      (if 0<w a then facetCoefficient + (if off a then eta1 else 0) else 0)
        ≤ straightAction (d a) (m a) (w a) := by
    by_cases h : 0<w a
    · have had : Admissible (d a) |m a| (w a) := by
        have ha' := (effectiveSites_finite ..).mem_toFinset.mp ha
        unfold d m w
        rw [hco]
        apply physical_facet_admissible hN hs i ha'
        simpa only [←hco] using h
      obtain ⟨hm0, hmη⟩ := margin_dichotomy hnum had
      have hrefl : exactMargin (d a) |m a| (w a) = exactMargin (d a) (m a) (w a) := by
        by_cases hpos : 0≤m a
        · rw [abs_of_nonneg hpos]
        · rw [abs_of_neg (lt_of_not_ge hpos), exactMargin_reflect]
      have hm' : (if off a then eta1 else 0) ≤ exactMargin (d a) (m a) (w a) := by
        split_ifs with ho
        · rw [← hrefl]; exact hmη ho
        · rw [← hrefl]; exact hm0
      simp only [if_pos h]
      unfold exactMargin at hm'
      linarith only [hm']
    · have hzero : w a=0 := le_antisymm (not_lt.mp h) (facet_width_nonneg' S a)
      simp [hzero,straightAction,flatArea]
  have hc := circular_action (circularAngle S)
  have hh := Finset.sum_le_sum hsec
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  have he : S.filter (fun a => 0<w a)=physicalFacets X i := by
    unfold w physicalFacets
    rw [hco]
  have hcount : (∑ a∈S, if 0<w a then facetCoefficient + (if off a then eta1 else 0) else 0)
      = facetCoefficient*(physicalFacets X i).card + eta1*(offFacets X i).card := by
    rw [←Finset.sum_filter, he, Finset.sum_add_distrib, ←Finset.sum_filter]
    have ho : (physicalFacets X i).filter off = offFacets X i := rfl
    rw [ho]
    simp [mul_comm]
  rw [hcount] at hh
  have ha := cell_angle_partition hn
  have hA := cell_flat_area_partition hn
  change edgePressure*flatCellArea S+2*π*angleCoefficient+_+_ ≤ cellSectorAction S
  rw [cellSectorAction,hc,hA,←ha]
  dsimp only [m,w,d] at hh
  rw [←Finset.mul_sum]
  linarith only [hh]

theorem circularAngle_nonneg (S : Finset ℂ) : 0 ≤ circularAngle S :=
  intervalIntegral.integral_nonneg (by linarith [pi_pos])
    (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- At most six physical facets of a cell lie in `localBox` (their widths are `≥ 0.5232`
and the widths of all facets sum to at most `π`). -/
theorem inbox_card_le_six {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N))
    (i : Fin N) :
    (physicalFacets X i).card ≤ 6 + (offFacets X i).card := by
  let S := siteSet X i (densityScale N)
  have hn : ∀ a∈S, a≠0 := fun _ h => siteSet_nonzero hN hs i h
  have ha := cell_angle_partition hn
  have hc := circularAngle_nonneg S
  let In := (physicalFacets X i).filter fun a =>
    localBox.Contains (‖a‖/2) |facetMid (↑S) clipRadius a| (facetWidth (↑S) clipRadius a)
  have hsplit : In.card + (offFacets X i).card = (physicalFacets X i).card :=
    Finset.card_filter_add_card_filter_not _
  have hsub : In ⊆ S := fun a h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have hwidth : ∀ a ∈ In, (0.5232 : ℝ) ≤ facetWidth (↑S) clipRadius a := by
    intro a h
    obtain ⟨-, -, -, -, hw, -⟩ := (Finset.mem_filter.mp h).2
    norm_num [localBox] at hw
    linarith
  have hsumIn : (In.card : ℝ) * (2*0.5232) ≤ ∑ a∈In, 2*facetWidth (↑S) clipRadius a := by
    have := Finset.card_nsmul_le_sum In (fun a => 2*facetWidth (↑S) clipRadius a) (2*0.5232)
      (fun a h => by linarith [hwidth a h])
    rwa [nsmul_eq_mul] at this
  have hsumS : ∑ a∈In, 2*facetWidth (↑S) clipRadius a ≤ ∑ a∈S, 2*facetWidth (↑S) clipRadius a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => by
      linarith [facet_width_nonneg' S a]
  have hIn : In.card ≤ 6 := by
    by_contra hc7
    have h7 : (7:ℝ) ≤ In.card := by exact_mod_cast (show 7 ≤ In.card by omega)
    have := pi_lt_d2
    nlinarith
  omega

/-- Sum of the sector bounds with the facet slack `F` and the margin count `B_s` kept. -/
theorem sector_sum_margin (hnum : OriginalNumericalCertificate) {N : ℕ} (p : Point) (hN : 3≤N)
    {X : Configuration N} (hx : Function.Injective X) (hs : Separated X (2/sqrt N)) :
    N*latticeConstant-0.587 + (1/1000) * ((6*N-12:ℝ) - ∑ i, ((physicalFacets X i).card:ℝ))
      + eta1 * ∑ i, ((offFacets X i).card:ℝ)
      ≤ ∑ i, cellSectorAction (siteSet X i (densityScale N)) := by
  obtain ⟨hlo,hhi⟩ := physicalCalibrationEnclosures.alpha
  obtain ⟨_,hg⟩ := physicalCalibrationEnclosures.gamma
  norm_num [Archive.alphaBounds,Archive.sector_gammaBounds] at hlo hhi hg
  have hα : -0.05≤edgePressure := by linarith only [hlo]
  have hα' : edgePressure≤0 := by linarith only [hhi]
  have hγ : facetCoefficient ≤ -(1/1000) := by linarith only [hg]
  have hJ := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cell_sector_margin hnum (by omega : 0<N) hs i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hJ
  have hf : (∑ i, ((physicalFacets X i).card:ℝ))≤6*N-12 := by
    have hin : 12≤6*N := by omega
    exact_mod_cast physical_facet_count hN hx hs
  have harea := physical_flat_area_bound p hN hx hs
  have hcal := reference_calibration.trans Triangular.etaConstant_eq_latticeConstant
  have ha := mul_le_mul_of_nonpos_left harea hα'
  have hF : 0 ≤ (6*N-12:ℝ) - ∑ i, ((physicalFacets X i).card:ℝ) := by linarith
  have hγF := mul_le_mul_of_nonneg_right hγ hF
  rw [← hcal]
  nlinarith

/-- `G^c ≤ 12 + F + 2 B_s`. -/
theorem notGood_card_le {N : ℕ} (hN : 0<N) {X : Configuration N} (hs : Separated X (2/sqrt N)) :
    ((notGood X).card : ℝ) ≤ 2 * ∑ i, ((offFacets X i).card:ℝ)
      + ((6*N:ℝ) - ∑ i, ((physicalFacets X i).card:ℝ)) := by
  have hpt : ∀ i, (if i ∈ notGood X then (1:ℝ) else 0) ≤
      2*((offFacets X i).card:ℝ) + (6 - ((physicalFacets X i).card:ℝ)) := by
    intro i
    have hk := inbox_card_le_six hN hs i
    have hk' : ((physicalFacets X i).card:ℝ) ≤ 6 + (offFacets X i).card := by exact_mod_cast hk
    split_ifs with h
    · simp only [notGood, Finset.mem_filter, Finset.mem_univ, true_and] at h
      rcases Nat.eq_zero_or_pos (offFacets X i).card with h0 | h0
      · have hne : ¬ (offFacets X i).Nonempty := by
          rw [← Finset.card_pos]; omega
        have h6 : (physicalFacets X i).card ≠ 6 := by tauto
        have h5 : (physicalFacets X i).card ≤ 5 := by omega
        have : ((physicalFacets X i).card:ℝ) ≤ 5 := by exact_mod_cast h5
        rw [h0]; push_cast; linarith
      · have : (1:ℝ) ≤ (offFacets X i).card := by exact_mod_cast h0
        linarith
    · linarith [Nat.cast_nonneg (α := ℝ) (offFacets X i).card]
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin N))) fun i _ => hpt i
  rw [Finset.sum_boole] at hsum
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- **Proposition A1** for separated configurations. -/
theorem orderedEnergy_A1 (hnum : OriginalNumericalCertificate) {N : ℕ} (hN : 3≤N)
    {X : Configuration N} (hs : Separated X (2/sqrt N)) :
    baseline N - 4817906.771 + eta1/2 * (((notGood X).card:ℝ) - 12) ≤ orderedEnergy X := by
  have hN₀ : 0<N := by omega
  have hsep : 0<2/sqrt (N:ℝ) := by positivity
  have hx : Function.Injective X := by
    intro i j he
    by_contra hn
    have hh := hs i j hn
    rw [he,dist_self] at hh
    linarith
  let p := X ⟨0,hN₀⟩
  have hc := sector_sum_margin hnum p hN hx hs
  have he := configuration_geodesic_lower p hN₀ hx hs
  have hcost := all_ray_metric_cost hN₀
  have hbase := scaled_constant hN₀
  have hG := notGood_card_le hN₀ hs
  have hf : (∑ i, ((physicalFacets X i).card:ℝ))≤6*N-12 := by
    have hin : 12≤6*N := by omega
    exact_mod_cast physical_facet_count hN hx hs
  have hB : 0 ≤ ∑ i, ((offFacets X i).card:ℝ) := by positivity
  unfold baseline
  unfold eta1 at hc ⊢
  linarith only [hc,he,hcost,hbase,hG,hf,hB]

/-- **Proposition A1** for a minimiser (ordered-pair normalization). -/
theorem minimumEnergy_A1 (hnum : OriginalNumericalCertificate) {N : ℕ} (hN : 3≤N)
    {X : Configuration N} (hm : IsMinimizer X) :
    eta1/2 * (((notGood X).card:ℝ) - 12) - 4817906.771 ≤ minimumEnergy N - baseline N := by
  have hs : Separated X (2/sqrt N) := by
    intro i j hij
    apply le_trans _ (minimizer_separation hN hm i j hij)
    apply div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr ?_) (sqrt_le_sqrt (by linarith))
    have : (3:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [hm.minimumEnergy_eq]
  linarith [orderedEnergy_A1 hnum hN hs]

/-- `N_bad^box` of a chosen minimiser. -/
def NboxCh (N : ℕ) : ℝ := ((notGood (Classical.choose (exists_minimizer N))).card : ℝ)

/-- The statement consumed by `RSZ.ChandlerSpec.A1Statement`. -/
theorem A1_statement (hnum : OriginalNumericalCertificate) :
    ∀ N : ℕ, 3 ≤ N → eta1/2 * (NboxCh N - 12) - 4817906.771 ≤ minimumEnergy N - baseline N :=
  fun N hN => minimumEnergy_A1 hnum hN (Classical.choose_spec (exists_minimizer N))

end SphericalLogEnergy.RouteAExt
