import Mathlib
import RouteA.Fiala.AreaGlob
import RouteA.Fiala.Ibp
import RouteA.Surface.Edge

/-!
# Route A, item 8, milestone M8, brick (m5c): the initial front by averaging; local lower bounds

The outer sweep needs one level `u` at which the front `Λ(u)` is at most the `g_L`-perimeter of
the polygon `P` of (m5b), up to a small error. Instead of bounding `Λ` at a fixed level, (m5c)
bounds its average over a band of levels by the flat area of the band, so that (m5d) only has to
estimate an area (a one-sided collar of `P`).

* `vol_period_ge` : a measurable `2π`-periodic set has no more measure in `(0, 2π]` than in
  `(−π, π)`.
* `hyp_null` : two distinct cone candidates `d + |z − c|`, `d' + |z − c'|` agree on a null set
  (on each circle about `c` the equality is a second circle about `c'`).
* `vol_band_ge` : **reverse polar formula** for one candidate: the arcs of `(p, d)` integrated over
  the levels `u ∈ (a, b)` give at most the area of the part of `{a < F < b}` where `F` equals the
  candidate.
* `measurable_LamT` : `u ↦ Λ_T(u)` is measurable.
* `lintegral_LamT_le` : **reverse coarea on a triangle**, `∫⁻_{(a,b)} Λ_T ≤ area(T° ∩ {a < f < b})`
  (the candidates of `LP × Dv` are pairwise distinct, so their pieces overlap in null sets).
* `exists_lam_avg` : **averaging.** If `Σ_T area(T° ∩ {a < f < b}) < c`, then some level
  `u ∈ (a, b)`, off any prescribed null set, has `(b − a) Λ(u) ≤ c`.
* `fW_ge_chart`, `fW_ge_rhombus` : **local lower bound.** In a flat chart of radius `D` about `z`
  (for instance the rhombus chart of an edge, `rhombus_ext`), `f(z)` is at least `min(D, o_a +
  chart distance from z to the sources a in the chart)`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec
open scoped ENNReal RealInnerProductSpace ComplexConjugate

/-! ## 1. Planar facts -/

/-- **Periodic sets, reverse direction.** For a measurable `2π`-periodic set `A`, the part in
`(0, 2π]` has measure at most that of the part in `(−π, π)`. -/
theorem vol_period_ge {A : Set ℝ} (hAm : MeasurableSet A) (hA : ∀ θ, θ + 2 * π ∈ A ↔ θ ∈ A) :
    volume (A ∩ Ioc 0 (2 * π)) ≤ volume (A ∩ Ioo (-π) π) := by
  have hpi := Real.pi_pos
  have htr : A ∩ Ioc (-π) 0 = (fun θ => θ + 2 * π) ⁻¹' (A ∩ Ioc π (2 * π)) := by
    ext θ
    simp only [mem_inter_iff, mem_Ioc, mem_preimage, hA]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, by linarith, by linarith⟩
  have hdisj : Disjoint (A ∩ Ioc (-π) 0) (A ∩ Ioc 0 π) :=
    Set.disjoint_left.mpr fun θ h1 h2 => by linarith [h1.2.2, h2.2.1]
  calc volume (A ∩ Ioc 0 (2 * π))
      ≤ volume ((A ∩ Ioc 0 π) ∪ (A ∩ Ioc π (2 * π))) := by
        refine measure_mono fun θ ⟨h, h1, h2⟩ => ?_
        by_cases hθ : θ ≤ π
        · exact Or.inl ⟨h, h1, hθ⟩
        · exact Or.inr ⟨h, not_le.mp hθ, h2⟩
    _ ≤ volume (A ∩ Ioc 0 π) + volume (A ∩ Ioc π (2 * π)) := measure_union_le _ _
    _ = volume (A ∩ Ioc (-π) 0) + volume (A ∩ Ioc 0 π) := by
        rw [htr, measure_preimage_add_right, add_comm]
    _ = volume ((A ∩ Ioc (-π) 0) ∪ (A ∩ Ioc 0 π)) :=
        (measure_union hdisj (hAm.inter measurableSet_Ioc)).symm
    _ ≤ volume ((A ∩ Ioo (-π) π) ∪ {π}) := by
        refine measure_mono fun θ hθ => ?_
        rcases hθ with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
        · exact Or.inl ⟨h, h1, by linarith⟩
        · rcases lt_or_eq_of_le h2 with h3 | h3
          · exact Or.inl ⟨h, by linarith, h3⟩
          · exact Or.inr h3
    _ ≤ volume (A ∩ Ioo (-π) π) + volume ({π} : Set ℝ) := measure_union_le _ _
    _ = volume (A ∩ Ioo (-π) π) := by rw [Real.volume_singleton, add_zero]

/-- **Distinct cone candidates agree on a null set.** On the circle of radius `r` about `c` the
equality `d + |z − c| = d' + |z − c'|` says `|z − c'| = d + r − d'`, a second circle. -/
theorem hyp_null {c c' : ℂ} {d d' : ℝ} (hd : 0 ≤ d) (hne : (c, d) ≠ (c', d')) :
    volume {z : ℂ | d + ‖z - c‖ = d' + ‖z - c'‖} = 0 := by
  set F : ℂ → ℝ := fun z => d' + ‖z - c'‖ with hFd
  have hFm : Measurable F :=
    (continuous_const.add (continuous_norm.comp (continuous_id.sub continuous_const))).measurable
  have key : ∀ n : ℕ, volume {z : ℂ | z ∈ (univ : Set ℂ) ∧ F z = d + ‖z - c‖ ∧ F z < n} = 0 := by
    intro n
    refine le_antisymm ((area_piece_le MeasurableSet.univ hFm c hd n).trans ?_) bot_le
    refine (lintegral_mono fun u => le_of_eq ?_).trans (le_of_eq lintegral_zero)
    by_cases hu : u ≤ d
    · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
    · push Not at hu
      have h0 : volume (arcSet univ F c d u) = 0 := by
        refine measure_mono_null (fun θ hθ => ?_) (circ_null (w := u) (by linarith) hne)
        obtain ⟨-, -, h⟩ := hθ
        rw [circ_eq_dir] at h
        show ‖c + ((u - d : ℝ) : ℂ) * dir θ - c'‖ = u - d'
        simp only [hFd] at h
        linarith
      rw [h0, mul_zero]
  refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null key)
  obtain ⟨n, hn⟩ := exists_nat_gt (F z)
  exact mem_iUnion.mpr ⟨n, mem_univ _, hz.symm, hn⟩

variable {K : Set ℂ} {F : ℂ → ℝ}

/-- **Reverse polar formula for one candidate.** The arcs of the candidate `(p, d)`, integrated
over the levels `u ∈ (a, b)` with weight `u − d`, give at most the area of the part of
`K ∩ {a < F < b}` where `F` equals the candidate. -/
theorem vol_band_ge (hK : MeasurableSet K) (hF : Measurable F) (p : ℂ) (d a b : ℝ) :
    ∫⁻ u in Ioo a b, ENNReal.ofReal (u - d) * volume (arcSet K F p d u) ≤
      volume {z | z ∈ K ∧ F z = d + ‖z - p‖ ∧ a < F z ∧ F z < b} := by
  set E := {z | z ∈ K ∧ F z = d + ‖z - p‖ ∧ a < F z ∧ F z < b} with hEdef
  have hE : MeasurableSet E :=
    hK.inter ((measurableSet_eq_fun hF (measurable_const.add
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)).inter
      ((measurableSet_lt measurable_const hF).inter (measurableSet_lt hF measurable_const)))
  set φ : ℝ → ℝ≥0∞ := (Ioo a b).indicator
    (fun u => ENNReal.ofReal (u - d) * volume (arcSet K F p d u)) with hφ
  have hpol : ∀ q : ℝ × ℝ, Complex.polarCoord.symm q = circ 0 q.1 q.2 := by
    intro q; simp [circ]
  have hpc : ∀ r θ, p + circ 0 r θ = circ p (r + d - d) θ := by
    intro r θ; simp [circ]
  have hφd : ∀ u, φ u = (Ioi d).indicator φ u := by
    intro u
    by_cases hu : u ∈ Ioi d
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      simp only [hφ]
      by_cases hab : u ∈ Ioo a b
      · rw [indicator_of_mem hab, ENNReal.ofReal_of_nonpos (by simp at hu; linarith), zero_mul]
      · rw [indicator_of_notMem hab]
  have hinner : ∀ r ∈ Ioi (0 : ℝ), φ (r + d) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * E.indicator 1 (p + circ 0 r θ) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases hab : r + d ∈ Ioo a b
    · simp only [hφ, indicator_of_mem hab, add_sub_cancel_right]
      have harc : arcSet K F p d (r + d) ⊆ Ioo (-Real.pi) Real.pi := fun θ h => h.1
      calc ENNReal.ofReal r * volume (arcSet K F p d (r + d))
          = ENNReal.ofReal r *
              ∫⁻ θ in Ioo (-Real.pi) Real.pi, (arcSet K F p d (r + d)).indicator 1 θ := by
            rw [lintegral_indicator_one (measurableSet_arcSet hK hF p d _),
              Measure.restrict_apply (measurableSet_arcSet hK hF p d _),
              inter_eq_left.mpr harc]
        _ = ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r * (arcSet K F p d (r + d)).indicator 1 θ :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * E.indicator 1 (p + circ 0 r θ) := by
            refine lintegral_mono fun θ => ?_
            gcongr
            by_cases hθ : θ ∈ arcSet K F p d (r + d)
            · rw [indicator_of_mem hθ]
              obtain ⟨-, k1, k2⟩ := hθ
              rw [add_sub_cancel_right] at k1 k2
              have hz : p + circ 0 r θ ∈ E := by
                rw [hpc, add_sub_cancel_right]
                refine ⟨k1, ?_, ?_, ?_⟩
                · rw [k2, norm_circ_sub hr0.le]; ring
                · rw [k2]; exact hab.1
                · rw [k2]; exact hab.2
              rw [indicator_of_mem hz]
              exact le_rfl
            · rw [indicator_of_notMem hθ]; exact bot_le
    · simp only [hφ, indicator_of_notMem hab]
      exact bot_le
  calc ∫⁻ u in Ioo a b, ENNReal.ofReal (u - d) * volume (arcSet K F p d u)
      = ∫⁻ u, φ u := (lintegral_indicator measurableSet_Ioo _).symm
    _ = ∫⁻ u, (Ioi d).indicator φ u := lintegral_congr fun u => hφd u
    _ = ∫⁻ r, (Ioi d).indicator φ (r + d) := (lintegral_add_right_eq_self _ d).symm
    _ = ∫⁻ r, (Ioi 0).indicator (fun r => φ (r + d)) r := by
        refine lintegral_congr fun r => ?_
        by_cases hr : r ∈ Ioi (0 : ℝ)
        · have : r + d ∈ Ioi d := by simp at hr ⊢; linarith
          rw [indicator_of_mem this, indicator_of_mem hr]
        · have : r + d ∉ Ioi d := by simp at hr ⊢; linarith
          rw [indicator_of_notMem this, indicator_of_notMem hr]
    _ = ∫⁻ r in Ioi 0, φ (r + d) := lintegral_indicator measurableSet_Ioi _
    _ ≤ ∫⁻ r in Ioi 0, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * E.indicator 1 (p + circ 0 r θ) :=
        setLIntegral_mono' measurableSet_Ioi hinner
    _ = ∫⁻ q in polarCoord.target,
          ENNReal.ofReal q.1 • E.indicator 1 (p + Complex.polarCoord.symm q) := by
        simp only [hpol, smul_eq_mul]
        rw [polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
        refine ((ENNReal.measurable_ofReal.comp measurable_fst).mul ?_).aemeasurable
        refine (measurable_one.indicator hE).comp (measurable_const.add ?_)
        exact (show Continuous fun q : ℝ × ℝ => circ 0 q.1 q.2 by
          unfold circ; fun_prop).measurable
    _ = ∫⁻ w, E.indicator 1 (p + w) :=
        Complex.lintegral_comp_polarCoord_symm (fun w => E.indicator 1 (p + w))
    _ = ∫⁻ z, E.indicator 1 z := lintegral_add_left_eq_self _ p
    _ = volume E := lintegral_indicator_one hE

/-! ## 2. Reverse coarea on a triangle -/

section Tri

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
  {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}

include hZ hinj hpos hN hs

/-- One term of `Λ_T` is measurable in the level. -/
theorem measurable_lam_term {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (g : ℂ × ℝ) :
    Measurable fun u => max (u - g.2) 0 *
      volume.real (frontP Z s Sr W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π)) := by
  classical
  set Fm := Ftri Z s Sr W hW oW T with hFm
  have hF : Measurable Fm := measurable_Ftri hZ hinj hpos hN hs Sr W hW oW hT
  set m : ℝ × ℝ → ℂ := fun q => g.1 + ((q.1 - g.2 : ℝ) : ℂ) * dir q.2 with hm
  have hmc : Continuous m := by
    simp only [hm, dir]; fun_prop
  set E := {q : ℝ × ℝ | q.2 ∈ Ioc 0 (2 * π) ∧ m q ∈ Topen s ∧ Fm (m q) = q.1} with hE
  have hEm : MeasurableSet E :=
    (measurable_snd measurableSet_Ioc).inter ((hmc.measurable (measurableSet_Topen s)).inter
      (measurableSet_eq_fun (hF.comp hmc.measurable) measurable_fst))
  have hsl : ∀ u, Prod.mk u ⁻¹' E = frontP Z s Sr W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π) := by
    intro u
    ext θ
    simp only [hE, hm, mem_preimage, mem_setOf_eq, frontP, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h2, ?_⟩, h1⟩
      rw [hFm, Ftri, Set.piecewise_eq_of_mem _ _ _ h2] at h3
      exact h3
    · rintro ⟨⟨h2, h3⟩, h1⟩
      refine ⟨h1, h2, ?_⟩
      rw [hFm, Ftri, Set.piecewise_eq_of_mem _ _ _ h2]
      exact h3
  have hv : Measurable fun u => volume (Prod.mk u ⁻¹' E) :=
    measurable_measure_prodMk_left hEm
  simp_rw [← hsl]
  exact (continuous_id.sub continuous_const).max continuous_const |>.measurable.mul
    (ENNReal.measurable_toReal.comp hv)

/-- `u ↦ Λ_T(u)` is measurable. -/
theorem measurable_LamT {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (R : ℝ) :
    Measurable (LamT Z s Sr W hW oW R T) := by
  have e : LamT Z s Sr W hW oW R T = fun w => ∑ g ∈ LP s Sr.k R ×ˢ Dv Z s Sr W hW oW,
      max (w - g.2) 0 * volume.real (frontP Z s Sr W hW oW T w (g.1, w - g.2) ∩ Ioc 0 (2 * π)) :=
    rfl
  rw [e]
  exact Finset.measurable_sum _ fun g _ => measurable_lam_term hZ hinj hpos hN hs hT g

/-- **Reverse coarea on a triangle.** `∫⁻_{(a,b)} Λ_T ≤ area(T° ∩ {a < f < b})`. -/
theorem lintegral_LamT_le {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (R a b : ℝ) :
    ∫⁻ u in Ioo a b, ENNReal.ofReal (LamT Z s Sr W hW oW R T u) ≤
      volume {z | z ∈ Topen s ∧ a < Ftri Z s Sr W hW oW T z ∧ Ftri Z s Sr W hW oW T z < b} := by
  classical
  set G := LP s Sr.k R ×ˢ Dv Z s Sr W hW oW with hG
  set Fm := Ftri Z s Sr W hW oW T with hFm
  have hF : Measurable Fm := measurable_Ftri hZ hinj hpos hN hs Sr W hW oW hT
  set E : ℂ × ℝ → Set ℂ := fun g =>
    {z | z ∈ Topen s ∧ Fm z = g.2 + ‖z - g.1‖ ∧ a < Fm z ∧ Fm z < b} with hEd
  have hEm : ∀ g, MeasurableSet (E g) := fun g =>
    (measurableSet_Topen s).inter ((measurableSet_eq_fun hF (measurable_const.add
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)).inter
      ((measurableSet_lt measurable_const hF).inter (measurableSet_lt hF measurable_const)))
  have hG0 : ∀ g ∈ G, 0 ≤ g.2 := by
    intro g hg
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.mem_product.mp hg).2
    rw [← hj]
    exact fW_nonneg Sr W hW oW _
  -- one term
  have hterm : ∀ g : ℂ × ℝ, ∀ u, ENNReal.ofReal (max (u - g.2) 0 *
      volume.real (frontP Z s Sr W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π))) ≤
      ENNReal.ofReal (u - g.2) * volume (arcSet (Topen s) Fm g.1 g.2 u) := by
    intro g u
    by_cases hu : u ≤ g.2
    · rw [max_eq_right (by linarith), zero_mul, ENNReal.ofReal_zero]; exact bot_le
    · push Not at hu
      set A := frontP Z s Sr W hW oW T u (g.1, u - g.2) with hAd
      have hAm : MeasurableSet A := measurableSet_frontP hZ hinj hpos hN hs Sr W hW oW hT u _
      have hfin : volume (A ∩ Ioc 0 (2 * π)) ≠ ⊤ :=
        ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
      rw [max_eq_left (by linarith), ENNReal.ofReal_mul (by linarith), measureReal_def,
        ENNReal.ofReal_toReal hfin]
      refine mul_le_mul' le_rfl ((vol_period_ge hAm fun θ => ?_).trans (measure_mono ?_))
      · simp only [hAd, frontP, mem_setOf_eq, dir_add_two_pi]
      · rintro θ ⟨⟨hz, hf⟩, hθ⟩
        refine ⟨hθ, ?_, ?_⟩
        · rw [circ_eq_dir]; exact hz
        · rw [circ_eq_dir, hFm, Ftri, Set.piecewise_eq_of_mem _ _ _ hz]; exact hf
  -- the pieces overlap in null sets
  have hdisj : (G : Set (ℂ × ℝ)).Pairwise (Function.onFun (AEDisjoint volume) E) := by
    intro g hg g' _ hne
    refine measure_mono_null (fun z hz => ?_) (hyp_null (hG0 g hg) hne)
    obtain ⟨⟨-, h1, -⟩, ⟨-, h2, -⟩⟩ := hz
    show g.2 + ‖z - g.1‖ = g'.2 + ‖z - g'.1‖
    rw [← h1, ← h2]
  calc ∫⁻ u in Ioo a b, ENNReal.ofReal (LamT Z s Sr W hW oW R T u)
      = ∫⁻ u in Ioo a b, ∑ g ∈ G, ENNReal.ofReal (max (u - g.2) 0 *
          volume.real (frontP Z s Sr W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π))) := by
        refine lintegral_congr fun u => ?_
        rw [LamT, ENNReal.ofReal_sum_of_nonneg fun g _ =>
          mul_nonneg (le_max_right _ _) measureReal_nonneg]
    _ = ∑ g ∈ G, ∫⁻ u in Ioo a b, ENNReal.ofReal (max (u - g.2) 0 *
          volume.real (frontP Z s Sr W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π))) :=
        lintegral_finsetSum _ fun g _ =>
          ENNReal.measurable_ofReal.comp (measurable_lam_term hZ hinj hpos hN hs hT g)
    _ ≤ ∑ g ∈ G, volume (E g) := by
        refine Finset.sum_le_sum fun g _ => ?_
        exact (lintegral_mono fun u => hterm g u).trans
          (vol_band_ge (measurableSet_Topen s) hF g.1 g.2 a b)
    _ = volume (⋃ g ∈ G, E g) :=
        (measure_biUnion_finset₀ hdisj fun g _ => (hEm g).nullMeasurableSet).symm
    _ ≤ _ := by
        refine measure_mono fun z hz => ?_
        obtain ⟨g, -, h1, -, h3, h4⟩ := mem_iUnion₂.mp hz
        exact ⟨h1, h3, h4⟩

/-- **Averaging (brick (m5c)).** If the total flat area of the band `{a < f < b}` over the open
triangles of `𝒯` is less than `c`, then some level `u ∈ (a, b)` off a prescribed null set `N₀`
has `(b − a) Λ(u) ≤ c`. -/
theorem exists_lam_avg {a b R c : ℝ} (hab : a < b) {N₀ : Set ℝ} (hN₀ : volume N₀ = 0)
    (hc : ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ a < Ftri Z s Sr W hW oW T z ∧
      Ftri Z s Sr W hW oW T z < b} < ENNReal.ofReal c) :
    ∃ u ∈ Ioo a b, u ∉ N₀ ∧ (b - a) * Lam Z s Sr W hW oW R u ≤ c := by
  by_contra hne
  push Not at hne
  have hba : 0 < b - a := by linarith
  have hlow : ∀ᵐ u ∂(volume.restrict (Ioo a b)),
      ENNReal.ofReal (c / (b - a)) ≤ ENNReal.ofReal (Lam Z s Sr W hW oW R u) := by
    have hN : ∀ᵐ u ∂volume, u ∉ N₀ := measure_eq_zero_iff_ae_notMem.mp hN₀
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hN] with u hu huN
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hba]
    linarith [hne u hu huN]
  have hmeas : ∀ T ∈ surfTri Z,
      Measurable fun u => ENNReal.ofReal (LamT Z s Sr W hW oW R T u) := fun T hT =>
    ENNReal.measurable_ofReal.comp (measurable_LamT hZ hinj hpos hN hs hT R)
  have hup : ∫⁻ u in Ioo a b, ENNReal.ofReal (Lam Z s Sr W hW oW R u) ≤
      ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ a < Ftri Z s Sr W hW oW T z ∧
        Ftri Z s Sr W hW oW T z < b} := by
    calc ∫⁻ u in Ioo a b, ENNReal.ofReal (Lam Z s Sr W hW oW R u)
        = ∫⁻ u in Ioo a b, ∑ T ∈ surfTri Z, ENNReal.ofReal (LamT Z s Sr W hW oW R T u) := by
          refine lintegral_congr fun u => ?_
          rw [Lam, ENNReal.ofReal_sum_of_nonneg fun T _ => LamT_nonneg R T u]
      _ = ∑ T ∈ surfTri Z, ∫⁻ u in Ioo a b, ENNReal.ofReal (LamT Z s Sr W hW oW R T u) :=
          lintegral_finsetSum _ hmeas
      _ ≤ _ := Finset.sum_le_sum fun T hT => lintegral_LamT_le hZ hinj hpos hN hs hT R a b
  have hconst : ENNReal.ofReal c ≤ ∫⁻ u in Ioo a b, ENNReal.ofReal (Lam Z s Sr W hW oW R u) := by
    calc ENNReal.ofReal c = ∫⁻ _ in Ioo a b, ENNReal.ofReal (c / (b - a)) := by
          rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul' hba.le]
          congr 1
          field_simp
      _ ≤ _ := lintegral_mono_ae hlow
  exact absurd (hconst.trans hup) (not_le.mpr hc)

/-! ## 3. Local lower bound for `f` in a flat chart -/

/-- **Local lower bound from a chart.** Let `pos` be a flat chart about `z` of radius `D` (the
hypothesis of `chart_lower`). If `m ≤ D` and `m ≤ o_a + |pos(Y_a) − pos(z)|` for every active
source in the chart domain, then `m ≤ f(z)`. -/
theorem fW_ge_chart {Dom : Set Space} {pos : Space → ℂ} {D : ℝ} {z : Space}
    (hext : ∀ p ∈ Dom, ‖pos p - pos z‖ < D → ∀ t ∈ surfTri Z, ∀ a b, OnTri Z t p a b →
      ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧
        ∀ q a' b', OnTri Z t q a' b' → q ∈ Dom ∧ pos q = φ (flatPos s a' b'))
    (hz : z ∈ Dom) (hzu : ‖z‖ = 1) {m : ℝ} (hmD : m ≤ D)
    (hm : ∀ a ∈ W, Sr.Y a ∈ Dom → m ≤ (oW a : ℝ) + ‖pos (Sr.Y a) - pos z‖) :
    m ≤ fW Z s Sr W hW oW z := by
  refine (Finset.le_inf'_iff _ _).mpr fun a ha => ?_
  have hne := surf_chain_nonempty hZ hinj hpos hN hs (Sr.unit hZ a) hzu
  have hoa : (0 : ℝ) ≤ oW a := (oW a).2
  have : m - oW a ≤ dL Z (surfTri Z) s (Sr.Y a) z := by
    refine le_csInf (Set.range_nonempty_iff_nonempty.mpr hne) ?_
    rintro _ ⟨c, rfl⟩
    rcases chart_lower hext hz c.reverse with h | ⟨hdom, h⟩
    · rw [Chain.reverse_cost] at h
      linarith
    · rw [Chain.reverse_cost] at h
      linarith [hm a ha hdom]
  linarith

/-- **Local lower bound in the rhombus chart of an edge.** `t₁ = (i, j, k₁)`, `t₂ = (i, j, k₂)` are
the two triangles on the edge `ij`, `p₀` is the edge point `(a₀, 0)` and `D₀ = s (√3/2) min(a₀,
1 − a₀)`. For `z` in the rhombus, if `m + |pos z − pos p₀| ≤ D₀` and `m ≤ o_a + |pos(Y_a) − pos
z|` for every active source in the rhombus, then `m ≤ f(z)`. -/
theorem fW_ge_rhombus {i j k₁ k₂ : Fin N} (h1 : strictExposedTriple (genericRescale Z) i j k₁)
    (h2 : strictExposedTriple (genericRescale Z) i j k₂) (hk : k₁ ≠ k₂) {a₀ : ℝ} {p₀ : Space}
    (hp₀ : OnTri Z (i, j, k₁) p₀ a₀ 0) {z : Space}
    (hz : z ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂)) (hzu : ‖z‖ = 1) {m : ℝ}
    (hmD : m + ‖rhombusPos Z s (i, j, k₁) (i, j, k₂) z - rhombusPos Z s (i, j, k₁) (i, j, k₂) p₀‖ ≤
      s * (√3 / 2) * min a₀ (1 - a₀))
    (hm : ∀ a ∈ W, Sr.Y a ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂) →
      m ≤ (oW a : ℝ) + ‖rhombusPos Z s (i, j, k₁) (i, j, k₂) (Sr.Y a) -
        rhombusPos Z s (i, j, k₁) (i, j, k₂) z‖) :
    m ≤ fW Z s Sr W hW oW z := by
  set pos := rhombusPos Z s (i, j, k₁) (i, j, k₂)
  have hext0 := rhombus_ext hZ hinj hpos (has4_fin hN) h1 h2 hk s hs hp₀ (Tri := surfTri Z)
    (fun t ht => (mem_surfTri.mp ht).2.2)
  refine fW_ge_chart hZ hinj hpos hN hs (D := s * (√3 / 2) * min a₀ (1 - a₀) - ‖pos z - pos p₀‖)
    (fun p hp hpD => hext0 p hp ?_) hz hzu (by linarith) hm
  have := norm_sub_le_norm_sub_add_norm_sub (pos p) (pos z) (pos p₀)
  linarith

end Tri

end RouteAGL
end RSZ
