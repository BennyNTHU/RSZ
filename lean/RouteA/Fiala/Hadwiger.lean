import Mathlib
import RouteA.Fiala.Nerve

/-!
# Route A, item 8, milestone M6: Hadwiger invariance and additivity of `χN`


For finite families of compact convex sets, the nerve Euler characteristic `χN` is given by
a formula that is *linear in the indicator of the union*:

* on a line (`chiN_real_sum`): `χN I = Σ_{x ∈ E} ([x ∈ ⋃I] − [x + ε ∈ ⋃I])` for every finite
  `E` containing the endpoints of all nonempty intersections and every `ε` below the gaps of `E`;
* in the plane, by the slice formula, `χN K = Σ_{t ∈ E} (χN(K ∩ {Im = t}) − χN(K ∩ {Im = t+ε}))`.

Consequences:

* `chiN_real_congr`, `chiN_plane_congr` (**Hadwiger invariance**): `χN` depends only on the
  union, so `χ(A) := χN(any representation)` is well defined on polyconvex sets;
* `chiN_real_add`, `chiN_plane_add` (**additivity**):
  `χN(K ⊔ K') + χN(K ∩ K') = χN K + χN K'`, where `K ∩ K'` is the family of pairwise
  intersections. This is `χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B)`, used for gluing across the
  triangles of `𝒯`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set

section Grid

variable {ι X : Type*} [Fintype ι]

open Classical in
/-- Endpoints of the `h`-images of all nonempty intersections. -/
def grid (h : X → ℝ) (K : ι → Set X) : Finset ℝ :=
  ((Finset.univ : Finset (Finset ι)).filter (fun J => J.Nonempty ∧ (interJ K J).Nonempty)).image
      (fun J => sInf (h '' interJ K J)) ∪
    ((Finset.univ : Finset (Finset ι)).filter (fun J => J.Nonempty ∧ (interJ K J).Nonempty)).image
      (fun J => sSup (h '' interJ K J))

theorem grid_spec (h : X → ℝ) (K : ι → Set X) {J : Finset ι} (hJ : J.Nonempty)
    (hne : (interJ K J).Nonempty) :
    sInf (h '' interJ K J) ∈ grid h K ∧ sSup (h '' interJ K J) ∈ grid h K := by
  classical
  have hm : J ∈ (Finset.univ : Finset (Finset ι)).filter
      (fun J => J.Nonempty ∧ (interJ K J).Nonempty) := by simp [hJ, hne]
  exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)⟩

/-- The slice formula on any grid containing the endpoints, for families whose intersections
have interval images. -/
theorem chiN_slice_grid [TopologicalSpace X] [T2Space X] (h : X → ℝ) (hh : Continuous h)
    (K : ι → Set X) (hc : ∀ i, IsCompact (K i))
    (hv : ∀ J : Finset ι, J.Nonempty → Convex ℝ (h '' interJ K J))
    (E : Finset ℝ) (hE : grid h K ⊆ E) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → a + ε < b) :
    chiN K = ∑ t ∈ E, (chiN (fun i => K i ∩ h ⁻¹' {t}) -
      chiN (fun i => K i ∩ h ⁻¹' {t + ε})) := by
  refine chiN_slice K h E hgap hε fun J hJ hne => ?_
  obtain ⟨h1, h2⟩ := grid_spec h K hJ hne
  exact ⟨_, hE h1, _, hE h2, eq_Icc_of_compact_convex ((isCompact_interJ hc hJ).image hh)
    (hv J hJ) (hne.image h)⟩

end Grid

section Line

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

omit [Fintype ι] in
theorem convex_interJ {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ι → Set E}
    (hv : ∀ i, Convex ℝ (K i)) (J : Finset ι) : Convex ℝ (interJ K J) :=
  convex_iInter₂ fun i _ => hv i

open Classical in
/-- **`χN` on a line is linear in the indicator of the union.** -/
theorem chiN_real_sum (I : ι → Set ℝ) (hc : ∀ i, IsCompact (I i)) (hv : ∀ i, Convex ℝ (I i))
    (E : Finset ℝ) (hE : grid id I ⊆ E) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → a + ε < b) :
    chiN I = ∑ x ∈ E, ((if x ∈ ⋃ i, I i then 1 else 0) - (if x + ε ∈ ⋃ i, I i then 1 else 0)) := by
  rw [chiN_slice_grid id continuous_id I hc (fun J _ => by rw [image_id]; exact convex_interJ hv J)
    E hE hε hgap]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpt : ∀ y, chiN (fun i => I i ∩ id ⁻¹' {y}) = if y ∈ ⋃ i, I i then 1 else 0 := by
    intro y
    rw [chiN_point _ y (fun i x hx => hx.2)]
    simp only [inter_preimage_nonempty_iff, image_id, mem_iUnion]
  rw [hpt, hpt]

open Classical in
/-- **Hadwiger invariance on a line.** -/
theorem chiN_real_congr (I : ι → Set ℝ) (I' : ι' → Set ℝ) (hc : ∀ i, IsCompact (I i))
    (hv : ∀ i, Convex ℝ (I i)) (hc' : ∀ i, IsCompact (I' i)) (hv' : ∀ i, Convex ℝ (I' i))
    (h : ⋃ i, I i = ⋃ i, I' i) : chiN I = chiN I' := by
  obtain ⟨ε, hε, hgap⟩ := exists_gap (grid id I ∪ grid id I')
  rw [chiN_real_sum I hc hv _ Finset.subset_union_left hε hgap,
    chiN_real_sum I' hc' hv' _ Finset.subset_union_right hε hgap, h]

omit [Fintype ι] [Fintype ι'] in
theorem isCompact_pair {X : Type*} [TopologicalSpace X] [T2Space X] {K : ι → Set X}
    {K' : ι' → Set X} (hc : ∀ i, IsCompact (K i)) (hc' : ∀ i, IsCompact (K' i))
    (p : ι × ι') : IsCompact (K p.1 ∩ K' p.2) :=
  (hc p.1).inter_right (hc' p.2).isClosed

omit [Fintype ι] [Fintype ι'] in
theorem isCompact_sum {X : Type*} [TopologicalSpace X] {K : ι → Set X} {K' : ι' → Set X}
    (hc : ∀ i, IsCompact (K i)) (hc' : ∀ i, IsCompact (K' i)) (k : ι ⊕ ι') :
    IsCompact (Sum.elim K K' k) := by
  rcases k with i | i
  · exact hc i
  · exact hc' i

omit [Fintype ι] [Fintype ι'] in
theorem convex_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {K : ι → Set E} {K' : ι' → Set E}
    (hv : ∀ i, Convex ℝ (K i)) (hv' : ∀ i, Convex ℝ (K' i)) (k : ι ⊕ ι') :
    Convex ℝ (Sum.elim K K' k) := by
  rcases k with i | i
  · exact hv i
  · exact hv' i

open Classical in
/-- **Additivity on a line.** `χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B)`. -/
theorem chiN_real_add (I : ι → Set ℝ) (I' : ι' → Set ℝ) (hc : ∀ i, IsCompact (I i))
    (hv : ∀ i, Convex ℝ (I i)) (hc' : ∀ i, IsCompact (I' i)) (hv' : ∀ i, Convex ℝ (I' i)) :
    chiN (Sum.elim I I') + chiN (fun p : ι × ι' => I p.1 ∩ I' p.2) = chiN I + chiN I' := by
  set E := grid id (Sum.elim I I') ∪ grid id (fun p : ι × ι' => I p.1 ∩ I' p.2) ∪
    grid id I ∪ grid id I' with hEdef
  obtain ⟨ε, hε, hgap⟩ := exists_gap E
  have s1 : grid id (Sum.elim I I') ⊆ E := fun x hx => by simp [hEdef, hx]
  have s2 : grid id (fun p : ι × ι' => I p.1 ∩ I' p.2) ⊆ E := fun x hx => by simp [hEdef, hx]
  have s3 : grid id I ⊆ E := fun x hx => by simp [hEdef, hx]
  have s4 : grid id I' ⊆ E := fun x hx => by simp [hEdef, hx]
  rw [chiN_real_sum _ (isCompact_sum hc hc') (convex_sum hv hv') E s1 hε hgap,
    chiN_real_sum _ (isCompact_pair hc hc') (fun p => (hv p.1).inter (hv' p.2)) E s2 hε hgap,
    chiN_real_sum I hc hv E s3 hε hgap, chiN_real_sum I' hc' hv' E s4 hε hgap,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hU : ∀ y, (y ∈ ⋃ k, Sum.elim I I' k) ↔ (y ∈ ⋃ i, I i) ∨ (y ∈ ⋃ i, I' i) := by
    intro y; simp only [mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  have hI : ∀ y, (y ∈ ⋃ p : ι × ι', I p.1 ∩ I' p.2) ↔ (y ∈ ⋃ i, I i) ∧ (y ∈ ⋃ i, I' i) := by
    intro y; simp only [mem_iUnion, mem_inter_iff, Prod.exists]
    exact ⟨fun ⟨a, b, h1, h2⟩ => ⟨⟨a, h1⟩, ⟨b, h2⟩⟩, fun ⟨⟨a, h1⟩, ⟨b, h2⟩⟩ => ⟨a, b, h1, h2⟩⟩
  simp only [hU, hI]
  by_cases a1 : x ∈ ⋃ i, I i <;> by_cases a2 : x ∈ ⋃ i, I' i <;>
    by_cases a3 : x + ε ∈ ⋃ i, I i <;> by_cases a4 : x + ε ∈ ⋃ i, I' i <;>
    simp [a1, a2, a3, a4]

end Line

section Plane

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem re_injOn_line (t : ℝ) : InjOn Complex.re (Complex.im ⁻¹' {t}) := by
  intro z hz w hw h
  simp only [mem_preimage, mem_singleton_iff] at hz hw
  exact Complex.ext h (hz.trans hw.symm)

omit [Fintype ι] in
theorem isCompact_re_hslice {K : ι → Set ℂ} (hc : ∀ i, IsCompact (K i)) (t : ℝ) (i : ι) :
    IsCompact (Complex.re '' hslice K t i) :=
  ((hc i).inter_right (isClosed_singleton.preimage Complex.continuous_im)).image
    Complex.continuous_re

omit [Fintype ι] in
theorem convex_re_hslice {K : ι → Set ℂ} (hv : ∀ i, Convex ℝ (K i)) (t : ℝ) (i : ι) :
    Convex ℝ (Complex.re '' hslice K t i) := by
  have h1 : Convex ℝ (hslice K t i) := (hv i).inter (by
    have := (convex_singleton t).linear_preimage Complex.imLm
    rwa [Complex.imLm_coe] at this)
  have := h1.linear_image Complex.reLm
  rwa [Complex.reLm_coe] at this

theorem chiN_hslice_re (K : ι → Set ℂ) (t : ℝ) :
    chiN (hslice K t) = chiN (fun i => Complex.re '' hslice K t i) :=
  (chiN_image _ _ (re_injOn_line t) fun _ => inter_subset_right).symm

omit [Fintype ι] in
theorem iUnion_re_hslice (K : ι → Set ℂ) (t : ℝ) :
    ⋃ i, Complex.re '' hslice K t i = Complex.re '' ((⋃ i, K i) ∩ Complex.im ⁻¹' {t}) := by
  rw [iUnion_inter, image_iUnion]
  rfl

/-- The planar slice formula on a common grid. -/
theorem chiN_plane_sum (K : ι → Set ℂ) (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i))
    (E : Finset ℝ) (hE : grid Complex.im K ⊆ E) {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → a + ε < b) :
    chiN K = ∑ t ∈ E, (chiN (hslice K t) - chiN (hslice K (t + ε))) := by
  refine chiN_slice_grid Complex.im Complex.continuous_im K hc (fun J _ => ?_) E hE hε hgap
  have := (convex_interJ hv J).linear_image Complex.imLm
  rwa [Complex.imLm_coe] at this

/-- **Hadwiger invariance in the plane.** Two finite families of compact convex sets with the
same union have the same `χN`. -/
theorem chiN_plane_congr (K : ι → Set ℂ) (K' : ι' → Set ℂ) (hc : ∀ i, IsCompact (K i))
    (hv : ∀ i, Convex ℝ (K i)) (hc' : ∀ i, IsCompact (K' i)) (hv' : ∀ i, Convex ℝ (K' i))
    (h : ⋃ i, K i = ⋃ i, K' i) : chiN K = chiN K' := by
  obtain ⟨ε, hε, hgap⟩ := exists_gap (grid Complex.im K ∪ grid Complex.im K')
  rw [chiN_plane_sum K hc hv _ Finset.subset_union_left hε hgap,
    chiN_plane_sum K' hc' hv' _ Finset.subset_union_right hε hgap]
  have hs : ∀ t, chiN (hslice K t) = chiN (hslice K' t) := by
    intro t
    rw [chiN_hslice_re, chiN_hslice_re]
    refine chiN_real_congr _ _ (isCompact_re_hslice hc t) (convex_re_hslice hv t)
      (isCompact_re_hslice hc' t) (convex_re_hslice hv' t) ?_
    rw [iUnion_re_hslice, iUnion_re_hslice, h]
  simp only [hs]

/-- **Additivity in the plane.** `χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B)` for polyconvex `A, B`. -/
theorem chiN_plane_add (K : ι → Set ℂ) (K' : ι' → Set ℂ) (hc : ∀ i, IsCompact (K i))
    (hv : ∀ i, Convex ℝ (K i)) (hc' : ∀ i, IsCompact (K' i)) (hv' : ∀ i, Convex ℝ (K' i)) :
    chiN (Sum.elim K K') + chiN (fun p : ι × ι' => K p.1 ∩ K' p.2) = chiN K + chiN K' := by
  set E := grid Complex.im (Sum.elim K K') ∪ grid Complex.im (fun p : ι × ι' => K p.1 ∩ K' p.2) ∪
    grid Complex.im K ∪ grid Complex.im K' with hEdef
  obtain ⟨ε, hε, hgap⟩ := exists_gap E
  have s1 : grid Complex.im (Sum.elim K K') ⊆ E := fun x hx => by simp [hEdef, hx]
  have s2 : grid Complex.im (fun p : ι × ι' => K p.1 ∩ K' p.2) ⊆ E := fun x hx => by
    simp [hEdef, hx]
  have s3 : grid Complex.im K ⊆ E := fun x hx => by simp [hEdef, hx]
  have s4 : grid Complex.im K' ⊆ E := fun x hx => by simp [hEdef, hx]
  rw [chiN_plane_sum _ (isCompact_sum hc hc') (convex_sum hv hv') E s1 hε hgap,
    chiN_plane_sum _ (isCompact_pair hc hc') (fun p => (hv p.1).inter (hv' p.2)) E s2 hε hgap,
    chiN_plane_sum K hc hv E s3 hε hgap, chiN_plane_sum K' hc' hv' E s4 hε hgap,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  -- each slice is additive
  have hs : ∀ t, chiN (hslice (Sum.elim K K') t) +
      chiN (hslice (fun p : ι × ι' => K p.1 ∩ K' p.2) t) =
        chiN (hslice K t) + chiN (hslice K' t) := by
    intro t
    have e1 : (fun k => Complex.re '' hslice (Sum.elim K K') t k) =
        Sum.elim (fun i => Complex.re '' hslice K t i) (fun i => Complex.re '' hslice K' t i) := by
      funext k; rcases k with i | i <;> rfl
    have e2 : (fun p : ι × ι' => Complex.re '' hslice (fun p : ι × ι' => K p.1 ∩ K' p.2) t p) =
        fun p => Complex.re '' hslice K t p.1 ∩ Complex.re '' hslice K' t p.2 := by
      funext p
      have hsub1 : hslice K t p.1 ⊆ Complex.im ⁻¹' {t} := inter_subset_right
      have hsub2 : hslice K' t p.2 ⊆ Complex.im ⁻¹' {t} := inter_subset_right
      rw [← (re_injOn_line t).image_inter hsub1 hsub2]
      congr 1
      ext z
      simp only [hslice, mem_inter_iff]
      tauto
    rw [chiN_hslice_re, chiN_hslice_re, chiN_hslice_re K, chiN_hslice_re K', e1, e2]
    exact chiN_real_add _ _ (isCompact_re_hslice hc t) (convex_re_hslice hv t)
      (isCompact_re_hslice hc' t) (convex_re_hslice hv' t)
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 := hs t
  have h2 := hs (t + ε)
  linarith

end Plane

end RouteAGL
end RSZ
