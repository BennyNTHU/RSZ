import Mathlib
import RouteA.Fiala.Dini

/-!
# Route A, item 8, milestone M7: area ≤ ∫Λ on the whole surface

M7a (`area_tri_le`) bounds the area of `{f < t}` in the open flat triangle of `T ∈ 𝒯` by
`Σ_{g ∈ candT} ∫_0^t (u − d_g) |arcSet_g(u)| du`, where `arcSet_g(u) ⊆ (−π, π)` is the set of
directions of the circle of radius `u − d_g` about `ĉ_g` that lie in the open triangle and on
the level `f = u`.

This file identifies that bound with `Λ` (`RouteADini.Lam`), which sums over all candidates of
the box `LP s Sr.k R × Dv` and measures the same directions in `(0, 2π]` (`frontP`):
* `candT_sub` : for `t ≤ R` the candidates below `t` lie in the box;
* `vol_period_le` : for a `2π`-periodic set, its measure in `(−π, π)` is at most that in
  `(0, 2π]`;
* `area_tri_le_lam` : `area(T ∩ {f < t}) ≤ ∫⁻_0^t Λ_T`;
* `area_le_lam` : **M7**, `Σ_T area(T ∩ {f < t}) ≤ ∫⁻_0^t Λ` (lower Lebesgue integral, so no
  integrability of `Λ` is needed);
* `area_band_le` : the band form `Σ_T area(T ∩ {x ≤ f < t}) ≤ ∫⁻_{[x,t)} Λ` for `0 < x`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec
open scoped ENNReal RealInnerProductSpace

/-- The lower integral of a finite sum dominates the sum of the lower integrals. -/
theorem lintegral_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (S : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ S, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ S, f i a ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- **Periodic sets.** If `A` is `2π`-periodic, its part in `(−π, π)` has measure at most that of
its part in `(0, 2π]`. -/
theorem vol_period_le {A : Set ℝ} (hA : ∀ θ, θ + 2 * π ∈ A ↔ θ ∈ A) :
    volume (A ∩ Ioo (-π) π) ≤ volume (A ∩ Ioc 0 (2 * π)) := by
  have hpi := Real.pi_pos
  have htr : A ∩ Ioc (-π) 0 = (fun θ => θ + 2 * π) ⁻¹' (A ∩ Ioc π (2 * π)) := by
    ext θ
    simp only [mem_inter_iff, mem_Ioc, mem_preimage, hA]
    constructor
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩
      exact ⟨h, by linarith, by linarith⟩
  have h1 : A ∩ Ioc 0 (2 * π) ∩ Ioc π (2 * π) = A ∩ Ioc π (2 * π) := by
    ext θ
    simp only [mem_inter_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨h, -, -⟩, h3, h4⟩
      exact ⟨h, h3, h4⟩
    · rintro ⟨h, h3, h4⟩
      exact ⟨⟨h, by linarith, h4⟩, h3, h4⟩
  have h2 : sdiff (A ∩ Ioc 0 (2 * π)) (Ioc π (2 * π)) = A ∩ Ioc 0 π := by
    ext θ
    simp only [mem_inter_iff, mem_sdiff, mem_Ioc, not_and, not_le]
    constructor
    · rintro ⟨⟨h, h3, h4⟩, h5⟩
      by_cases hθ : π < θ
      · have := h5 hθ
        linarith
      · exact ⟨h, h3, not_lt.mp hθ⟩
    · rintro ⟨h, h3, h4⟩
      exact ⟨⟨h, h3, by linarith⟩, fun h5 => absurd h4 (not_le.mpr h5)⟩
  calc volume (A ∩ Ioo (-π) π)
      ≤ volume ((A ∩ Ioc (-π) 0) ∪ (A ∩ Ioc 0 π)) := by
        refine measure_mono fun θ ⟨h, h1, h2⟩ => ?_
        by_cases hθ : θ ≤ 0
        · exact Or.inl ⟨h, h1, hθ⟩
        · exact Or.inr ⟨h, not_le.mp hθ, h2.le⟩
    _ ≤ volume (A ∩ Ioc (-π) 0) + volume (A ∩ Ioc 0 π) := measure_union_le _ _
    _ = volume (A ∩ Ioc 0 (2 * π) ∩ Ioc π (2 * π)) +
          volume (sdiff (A ∩ Ioc 0 (2 * π)) (Ioc π (2 * π))) := by
        rw [h1, h2, htr, measure_preimage_add_right]
    _ = volume (A ∩ Ioc 0 (2 * π)) := measure_inter_add_sdiff _ measurableSet_Ioc

theorem circ_eq_dir (p : ℂ) (r θ : ℝ) : circ p r θ = p + r * dir θ := by
  simp [circ, dir, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem dir_add_two_pi (θ : ℝ) : dir (θ + 2 * π) = dir θ := by
  unfold dir
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

section Glob

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
  {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}

include hs in
/-- For `t ≤ R` the candidates below `t` lie in the box `LP s Sr.k R × Dv`. -/
theorem candT_sub {t R : ℝ} (htR : t ≤ R) :
    candT Z s Sr W hW oW t ⊆ LP s Sr.k R ×ˢ Dv Z s Sr W hW oW := by
  classical
  intro g hg
  obtain ⟨⟨j, α, β⟩, hm, rfl⟩ := Finset.mem_image.mp hg
  simp only [Finset.mem_product, Finset.mem_univ, true_and] at hm
  have hsub := fbx_mono hs Sr.k (show t ≤ R + s by linarith)
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(α, β),
    Finset.mem_product.mpr ⟨hsub hm.1, hsub hm.2⟩, rfl⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem LamT_nonneg (R : ℝ) (T : Fin N × Fin N × Fin N) (w : ℝ) :
    0 ≤ LamT Z s Sr W hW oW R T w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_right _ _) measureReal_nonneg

/-- **One candidate term.** For `K` inside the open triangle, the M7a term of `g` at level `u` is
at most the corresponding term of `Λ_T`. -/
theorem arc_term_le {K : Set ℂ} (hK : K ⊆ Topen s) (T : Fin N × Fin N × Fin N) (g : ℂ × ℝ)
    (u : ℝ) :
    ENNReal.ofReal (u - g.2) * volume (arcSet K (Ftri Z s Sr W hW oW T) g.1 g.2 u) ≤
      ENNReal.ofReal (max (u - g.2) 0 *
        volume.real (frontP Z s Sr W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π))) := by
  classical
  set A := frontP Z s Sr W hW oW T u (g.1, u - g.2) with hAd
  have hfin : volume (A ∩ Ioc 0 (2 * π)) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  rw [ENNReal.ofReal_mul (le_max_right _ _), measureReal_def, ENNReal.ofReal_toReal hfin]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) ?_
  have harc : arcSet K (Ftri Z s Sr W hW oW T) g.1 g.2 u ⊆ A ∩ Ioo (-π) π := by
    rintro θ ⟨hθ, hz, hf⟩
    rw [circ_eq_dir] at hz hf
    have hz' := hK hz
    refine ⟨⟨hz', ?_⟩, hθ⟩
    rw [Ftri, Set.piecewise_eq_of_mem _ _ _ hz'] at hf
    exact hf
  refine (measure_mono harc).trans (vol_period_le fun θ => ?_)
  simp only [hAd, frontP, mem_setOf_eq, dir_add_two_pi]

theorem candT_nonneg (t : ℝ) : ∀ g ∈ candT Z s Sr W hW oW t, 0 ≤ g.2 := by
  intro g hg
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hg
  exact fW_nonneg Sr W hW oW _

include hZ hinj hpos hN hs

/-- **The band between two levels, on one triangle.** For `K = Topen ∩ {f ≥ x}` the M7a bound
only sees levels `u ≥ x`. -/
theorem area_band_tri {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {x t R : ℝ}
    (htR : t ≤ R) :
    volume {z | z ∈ Topen s ∧ x ≤ Ftri Z s Sr W hW oW T z ∧ Ftri Z s Sr W hW oW T z < t} ≤
      ∫⁻ u in Ioo 0 t, (Ici x).indicator
        (fun u => ENNReal.ofReal (LamT Z s Sr W hW oW R T u)) u := by
  classical
  set F := Ftri Z s Sr W hW oW T with hFd
  set K := {z | z ∈ Topen s ∧ x ≤ F z} with hKd
  have hFm : Measurable F := measurable_Ftri hZ hinj hpos hN hs Sr W hW oW hT
  have hKm : MeasurableSet K :=
    (measurableSet_Topen s).inter (measurableSet_le measurable_const hFm)
  have hKT : K ⊆ Topen s := fun z hz => hz.1
  have heq : {z | z ∈ Topen s ∧ x ≤ F z ∧ F z < t} = {z | z ∈ K ∧ F z < t} := by
    ext z
    simp only [hKd, mem_setOf_eq, and_assoc]
  rw [heq]
  refine (area_le_arcs hKm hFm (candT Z s Sr W hW oW t) (candT_nonneg t) t
    fun z hz hzt => cover_tri hZ hinj hpos hN hs Sr W hW oW hT t z hz.1 hzt).trans ?_
  refine (Finset.sum_le_sum_of_subset (candT_sub hs htR)).trans ?_
  refine (lintegral_sum_le _ _).trans (lintegral_mono fun u => ?_)
  by_cases hux : x ≤ u
  · rw [indicator_of_mem (show u ∈ Ici x from hux), LamT,
      ENNReal.ofReal_sum_of_nonneg fun g _ => mul_nonneg (le_max_right _ _) measureReal_nonneg]
    exact Finset.sum_le_sum fun g _ => arc_term_le hKT T g u
  · have h0 : ∀ g : ℂ × ℝ, arcSet K F g.1 g.2 u = ∅ := by
      intro g
      ext θ
      simp only [arcSet, hKd, mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, ⟨-, h1⟩, h2⟩
      rw [h2] at h1
      exact hux h1
    simp [h0]

/-- **M7, band form.** For `0 < x`, the total flat area of `{x ≤ f < t}` over the open
triangles of `𝒯` is at most `∫⁻_{[x, t)} Λ`. -/
theorem area_band_le {x t R : ℝ} (hx : 0 < x) (htR : t ≤ R) :
    ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ x ≤ Ftri Z s Sr W hW oW T z ∧
      Ftri Z s Sr W hW oW T z < t} ≤
      ∫⁻ u in Ico x t, ENNReal.ofReal (Lam Z s Sr W hW oW R u) := by
  refine (Finset.sum_le_sum fun T hT => area_band_tri hZ hinj hpos hN hs hT htR).trans ?_
  refine (lintegral_sum_le _ _).trans ?_
  have hset : Ici x ∩ Ioo 0 t = Ico x t := by
    ext u
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨h3, -, h2⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith, h2⟩
  rw [← hset, ← setLIntegral_indicator (μ := volume) measurableSet_Ici]
  refine lintegral_mono fun u => ?_
  by_cases hux : x ≤ u
  · simp only [indicator_of_mem (show u ∈ Ici x from hux)]
    rw [Lam, ENNReal.ofReal_sum_of_nonneg fun T _ => LamT_nonneg R T u]
  · simp [indicator_of_notMem (show u ∉ Ici x from hux)]

/-- **M7 on a triangle, with `Λ_T`.** -/
theorem area_tri_le_lam {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {t R : ℝ}
    (htR : t ≤ R) :
    volume {z | z ∈ Topen s ∧ Ftri Z s Sr W hW oW T z < t} ≤
      ∫⁻ u in Ioo 0 t, ENNReal.ofReal (LamT Z s Sr W hW oW R T u) := by
  classical
  refine (area_tri_le hZ hinj hpos hN hs Sr W hW oW hT t).trans ?_
  refine (Finset.sum_le_sum_of_subset (candT_sub hs htR)).trans ?_
  refine (lintegral_sum_le _ _).trans (lintegral_mono fun u => ?_)
  rw [LamT, ENNReal.ofReal_sum_of_nonneg fun g _ =>
    mul_nonneg (le_max_right _ _) measureReal_nonneg]
  exact Finset.sum_le_sum fun g _ => arc_term_le subset_rfl T g u

/-- **M7: area ≤ ∫Λ.** The total flat area of `{f < t}` over the open triangles of `𝒯` is at most
the lower integral of `Λ` over `(0, t)`. -/
theorem area_le_lam {t R : ℝ} (htR : t ≤ R) :
    ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ Ftri Z s Sr W hW oW T z < t} ≤
      ∫⁻ u in Ioo 0 t, ENNReal.ofReal (Lam Z s Sr W hW oW R u) := by
  refine (Finset.sum_le_sum fun T hT =>
    area_tri_le_lam hZ hinj hpos hN hs hT htR).trans ?_
  refine (lintegral_sum_le _ _).trans (lintegral_mono fun u => ?_)
  rw [Lam, ENNReal.ofReal_sum_of_nonneg fun T _ => LamT_nonneg R T u]

end Glob

end RouteAGL
end RSZ
