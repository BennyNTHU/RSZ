import Mathlib
import RouteA.Surface.TriComb
import RouteA.Fiala.NerveSplit
import RouteA.Fiala.Edge1D
import RouteA.Fiala.Gnom

/-!
# Route A, item 8, brick (h2): `χ_glue ≤ χ_N` of the global family

`𝒦_u` is the family of all pieces of all triangles, placed on the sphere:
`Kg (T, i) = ptT_T '' piece_{T,i}`. Group the nerve sum by the set `S` of triangles used:

* `|S| = 1`: `χ_N(T)`;
* `S = {T₁, T₂}` an adjacent pair on the edge `jk`: the members are cut down to the arc `jk`,
  and in the edge parameter all three families have the union `{f ≤ u} ∩ jk`. So
  `Φ(S) = −χ_E`, and `2χ_E ≤ #(level points) + #(ends below)`, because every level point is
  solid on one side (local model and non-tangency, `edge_side`);
* `S` in the star of `j`, `|S| ≥ 2`, not adjacent: everything is cut down to `{Z j}`, and the
  total is `1 − #triangles + #adjacent pairs = 1` for `f(Z j) < u`, else `0`;
* every other `S` has empty intersections.

Adding up: `chiGlue ≤ χN(𝒦_u)` (`chiGlue_le_chiN`).
-/

namespace RSZ
namespace RouteAGL

open Set Filter Topology ChandlerSpec
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ### Corner charts and edge paths -/

section Corner

variable {N : ℕ}

/-- First chart coordinate of the vertex `v` of `T`. -/
noncomputable def cA (T : Fin N × Fin N × Fin N) (v : Fin N) : ℝ :=
  if v = T.1 then 0 else if v = T.2.1 then 1 else 0

/-- Second chart coordinate of the vertex `v` of `T`. -/
noncomputable def cB (T : Fin N × Fin N × Fin N) (v : Fin N) : ℝ :=
  if v = T.1 then 0 else if v = T.2.1 then 0 else 1

/-- The chart position of the vertex `v` of `T`. -/
noncomputable def cornerC (s : ℝ) (T : Fin N × Fin N × Fin N) (v : Fin N) : ℂ :=
  flatPos s (cA T v) (cB T v)

/-- The chart path along the edge `jk` of `T`. -/
noncomputable def zE (s : ℝ) (T : Fin N × Fin N × Fin N) (j k : Fin N) (l : ℝ) : ℂ :=
  (1 - l) • cornerC s T j + l • cornerC s T k

/-- The edge `jk` on the sphere. -/
noncomputable def phiE (Z : Fin N → Space) (j k : Fin N) (l : ℝ) : Space :=
  ‖(1 - l) • Z j + l • Z k‖⁻¹ • ((1 - l) • Z j + l • Z k)

theorem cAB_cases (T : Fin N × Fin N × Fin N) (v : Fin N) :
    (cA T v = 0 ∧ cB T v = 0) ∨ (cA T v = 1 ∧ cB T v = 0) ∨ (cA T v = 0 ∧ cB T v = 1) := by
  unfold cA cB
  split_ifs <;> simp

theorem cornerC_mem {s : ℝ} (hs : 0 < s) (T : Fin N × Fin N × Fin N) (v : Fin N) :
    cornerC s T v ∈ Tcl s := by
  rcases cAB_cases T v with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact flatPos_mem_Tcl hs (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h1, h2])

theorem cornerC_LP {s : ℝ} {k : ℕ} (hk : 0 < k) (R : ℝ) (T : Fin N × Fin N × Fin N) (v : Fin N) :
    cornerC s T v ∈ LP s k R := by
  unfold cornerC
  rcases cAB_cases T v with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact V00_mem s hk R
  · exact V10_mem s hk R
  · exact V01_mem s hk R

theorem coA_corner {s : ℝ} (hs : 0 < s) (T : Fin N × Fin N × Fin N) (v : Fin N) :
    coA s (cornerC s T v) = cA T v := coA_flatPos hs.ne' _ _

theorem coB_corner {s : ℝ} (hs : 0 < s) (T : Fin N × Fin N × Fin N) (v : Fin N) :
    coB s (cornerC s T v) = cB T v := coB_flatPos hs.ne' _ _

theorem bary_corner (Z : Fin N → Space) {T : Fin N × Fin N × Fin N}
    (hd : T.1 < T.2.1 ∧ T.2.1 < T.2.2) {v : Fin N} (hv : MemT v T) :
    Bary Z T (cA T v) (cB T v) = Z v := by
  obtain ⟨x, y, z⟩ := T
  simp only at hd
  have hyx := hd.1.ne'
  have hzy := hd.2.ne'
  have hzx := (hd.1.trans hd.2).ne'
  rcases hv with rfl | rfl | rfl <;> simp [cA, cB, Bary, bary, hyx, hzy, hzx]

theorem ptT_corner {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) {T : Fin N × Fin N × Fin N}
    (hd : T.1 < T.2.1 ∧ T.2.1 < T.2.2) {v : Fin N} (hv : MemT v T) :
    ptT Z T (cA T v) (cB T v) = Z v := by
  rw [ptT, bary_corner Z hd hv, hZ, inv_one, one_smul]

theorem ptT_zE {Z : Fin N → Space} {s : ℝ} (hs : 0 < s) {T : Fin N × Fin N × Fin N}
    (hd : T.1 < T.2.1 ∧ T.2.1 < T.2.2) {j k : Fin N} (hj : MemT j T) (hk : MemT k T) (l : ℝ) :
    ptT Z T (coA s (zE s T j k l)) (coB s (zE s T j k l)) = phiE Z j k l := by
  have hc := combo_bary Z T s (cornerC s T j) (cornerC s T k) (1 - l) l (by ring)
  simp only at hc
  rw [ptT, zE, hc, coA_corner hs, coB_corner hs, coA_corner hs, coB_corner hs,
    bary_corner Z hd hj, bary_corner Z hd hk]
  rfl

theorem zE_mem {s : ℝ} (hs : 0 < s) (T : Fin N × Fin N × Fin N) (j k : Fin N) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) : zE s T j k l ∈ Tcl s :=
  convex_Tcl s (cornerC_mem hs T j) (cornerC_mem hs T k) (by linarith [hl.2]) hl.1 (by ring)

theorem coA_zE {s : ℝ} (hs : 0 < s) (T : Fin N × Fin N × Fin N) (j k : Fin N) (l : ℝ) :
    coA s (zE s T j k l) = (1 - l) * cA T j + l * cA T k := by
  rw [zE, coA_combo, coA_corner hs, coA_corner hs]

theorem coB_zE {s : ℝ} (hs : 0 < s) (T : Fin N × Fin N × Fin N) (j k : Fin N) (l : ℝ) :
    coB s (zE s T j k l) = (1 - l) * cB T j + l * cB T k := by
  rw [zE, coB_combo, coB_corner hs, coB_corner hs]

theorem zE_sub {s : ℝ} (T : Fin N × Fin N × Fin N) (j k : Fin N) (l l' : ℝ) :
    zE s T j k l' = zE s T j k l + (l' - l) • (cornerC s T k - cornerC s T j) := by
  unfold zE; module

theorem continuous_zE (s : ℝ) (T : Fin N × Fin N × Fin N) (j k : Fin N) :
    Continuous (zE s T j k) := by
  unfold zE; fun_prop

/-- Positions of distinct vertices of a sorted triangle. -/
theorem cAB_ne {T : Fin N × Fin N × Fin N} (h1 : T.1 < T.2.1) (h2 : T.2.1 < T.2.2) {j k : Fin N}
    (hj : MemT j T) (hk : MemT k T) (hjk : j ≠ k) :
    ¬(cA T j = cA T k ∧ cB T j = cB T k) := by
  obtain ⟨x, y, z⟩ := T
  simp only at h1 h2
  have hxy := h1.ne
  have hyz := h2.ne
  have hxz := (h1.trans h2).ne
  rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
    simp_all [cA, cB, hxy.symm, hyz.symm, hxz.symm]

theorem cornerC_ne {s : ℝ} (hs : 0 < s) {T : Fin N × Fin N × Fin N} (h1 : T.1 < T.2.1)
    (h2 : T.2.1 < T.2.2) {j k : Fin N} (hj : MemT j T) (hk : MemT k T) (hjk : j ≠ k) :
    cornerC s T j ≠ cornerC s T k := by
  intro e
  exact cAB_ne h1 h2 hj hk hjk ⟨by rw [← coA_corner hs, e, coA_corner hs],
    by rw [← coB_corner hs, e, coB_corner hs]⟩

/-- The edge path lies on the boundary of the chart. -/
theorem zE_not_open {s : ℝ} (hs : 0 < s) {T : Fin N × Fin N × Fin N} (h1 : T.1 < T.2.1)
    (h2 : T.2.1 < T.2.2) {j k : Fin N} (hj : MemT j T) (hk : MemT k T) (hjk : j ≠ k)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : zE s T j k l ∉ Topen s := by
  rintro ⟨e1, e2, e3⟩
  simp only [coA_zE hs, coB_zE hs] at e1 e2 e3
  obtain ⟨x, y, z⟩ := T
  simp only at h1 h2
  have hxy := h1.ne
  have hyz := h2.ne
  have hxz := (h1.trans h2).ne
  obtain ⟨hl0, hl1⟩ := hl
  rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
    simp_all [cA, cB, hxy.symm, hyz.symm, hxz.symm]

theorem phiE_zero {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (j k : Fin N) :
    phiE Z j k 0 = Z j := by
  simp [phiE, hZ]

theorem phiE_one {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (j k : Fin N) :
    phiE Z j k 1 = Z k := by
  simp [phiE, hZ]

theorem phiE_swap (Z : Fin N → Space) (j k : Fin N) (l : ℝ) :
    phiE Z k j l = phiE Z j k (1 - l) := by
  have : (1 - l) • Z k + l • Z j = (1 - (1 - l)) • Z j + (1 - l) • Z k := by module
  rw [phiE, phiE, this]

theorem eq_phiE_of_onTri {Z : Fin N → Space} {p q o : Fin N} {x : Space} {l : ℝ}
    (h : OnTri Z (p, q, o) x l 0) : x = phiE Z p q l := by
  obtain ⟨-, -, -, rfl⟩ := h
  have : Bary Z (p, q, o) l 0 = (1 - l) • Z p + l • Z q := by
    simp only [Bary, bary, zero_smul, add_zero]; module
  rw [this]; rfl

theorem onTri_phiE {Z : Fin N → Space} {p q o : Fin N} {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    OnTri Z (p, q, o) (phiE Z p q l) l 0 := by
  refine ⟨hl.1, le_rfl, by linarith [hl.2], ?_⟩
  have : Bary Z (p, q, o) l 0 = (1 - l) • Z p + l • Z q := by
    simp only [Bary, bary, zero_smul, add_zero]; module
  rw [this]; rfl

end Corner

section Inj

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

/-- The chart of a triangle of `𝒯` is injective on the closed triangle. -/
theorem injOn_ptT {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) :
    InjOn (fun z => ptT Z T (coA s z) (coB s z)) (Tcl s) := by
  intro z hz z' hz' e
  have o1 := onTri_ptT (Z := Z) (T := T) hz.1 hz.2.1 hz.2.2
  have o2 := onTri_ptT (Z := Z) (T := T) hz'.1 hz'.2.1 hz'.2.2
  simp only at e
  rw [e] at o1
  obtain ⟨e1, e2⟩ := surfTri_uniq hZ hinj hpos hN hT o1 o2
  rw [← flatPos_co hs.ne' z, ← flatPos_co hs.ne' z', e1, e2]

theorem onTri_zE {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {j k : Fin N} (hj : MemT j T)
    (hk : MemT k T) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    OnTri Z T (phiE Z j k l) (coA s (zE s T j k l)) (coB s (zE s T j k l)) := by
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hT
  rw [← ptT_zE hs ⟨h1, h2⟩ hj hk l]
  have h := zE_mem hs T j k hl
  exact onTri_ptT h.1 h.2.1 h.2.2

theorem phiE_injOn {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {j k : Fin N}
    (hj : MemT j T) (hk : MemT k T) (hjk : j ≠ k) : InjOn (phiE Z j k) (Icc 0 1) := by
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hT
  intro l hl l' hl' e
  rw [← ptT_zE hs ⟨h1, h2⟩ hj hk l, ← ptT_zE hs ⟨h1, h2⟩ hj hk l'] at e
  have e' := injOn_ptT hZ hinj hpos hN hs hT (zE_mem hs T j k hl) (zE_mem hs T j k hl') e
  rw [zE_sub T j k l l', left_eq_add, smul_eq_zero] at e'
  rcases e' with e' | e'
  · linarith
  · exact absurd (sub_eq_zero.mp e').symm (cornerC_ne hs h1 h2 hj hk hjk)

end Inj

/-! ### The global family -/

section Glob

variable {N : ℕ} (Z : Fin N → Space) (s : ℝ) (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty)
    (oW : Fin Sr.M → NNReal) (u : ℝ)

open Classical in
/-- The chart sets of the global family (empty off `𝒯`). -/
noncomputable def Cg (T : Fin N × Fin N × Fin N) (i : PI Sr.M s Sr.k u) : Set ℂ :=
  if T ∈ surfTri Z then piece Z s Sr W hW oW T u i.1 else ∅

/-- **The global family** `𝒦_u` of all pieces, placed on the sphere. -/
noncomputable def Kg (p : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u) : Set Space :=
  (fun z => ptT Z p.1 (coA s z) (coB s z)) '' Cg Z s Sr W hW oW u p.1 p.2

variable {Z s Sr W hW oW u}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

theorem mem_Kg {T : Fin N × Fin N × Fin N} {i : PI Sr.M s Sr.k u} {x : Space}
    (hx : x ∈ Kg Z s Sr W hW oW u (T, i)) :
    T ∈ surfTri Z ∧ ∃ z, z ∈ piece Z s Sr W hW oW T u i.1 ∧ z ∈ Tcl s ∧
      Fcl Z s Sr W hW oW T z ≤ u ∧ x = ptT Z T (coA s z) (coB s z) := by
  classical
  unfold Kg Cg at hx
  simp only at hx
  split_ifs at hx with hT
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := piece_sub hZ hinj hpos hN hs Sr W hW oW hT u i.1 hz
    exact ⟨hT, z, hz, h1, h2, rfl⟩
  · simp at hx

theorem onTri_of_Kg {T : Fin N × Fin N × Fin N} {i : PI Sr.M s Sr.k u} {x : Space}
    (hx : x ∈ Kg Z s Sr W hW oW u (T, i)) :
    T ∈ surfTri Z ∧ (∃ a b, OnTri Z T x a b) ∧ fW Z s Sr W hW oW x ≤ u := by
  obtain ⟨hT, z, -, hz, hf, rfl⟩ := mem_Kg hZ hinj hpos hN hs hx
  exact ⟨hT, ⟨_, _, onTri_ptT hz.1 hz.2.1 hz.2.2⟩, hf⟩

/-- **Classification**: a common point of a `J` using at least two triangles, not an adjacent
pair, is a common vertex. -/
theorem inter_vertex {J : Finset ((Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u)}
    (h2 : 2 ≤ (J.image Prod.fst).card) (hna : ¬IsAdj Z (J.image Prod.fst)) {x : Space}
    (hx : x ∈ interJ (Kg Z s Sr W hW oW u) J) :
    ∃ w, x = Z w ∧ ∀ T ∈ J.image Prod.fst, T ∈ surfTri Z ∧ MemT w T := by
  set Sl := J.image Prod.fst with hSd
  have hmem : ∀ T ∈ Sl, T ∈ surfTri Z ∧ ∃ a b, OnTri Z T x a b := by
    intro T hT
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hT
    have hxp : x ∈ Kg Z s Sr W hW oW u p := by
      simp only [interJ, mem_iInter] at hx; exact hx p hp
    obtain ⟨a, b, -⟩ := onTri_of_Kg hZ hinj hpos hN hs (T := p.1) (i := p.2) hxp
    exact ⟨a, b⟩
  obtain ⟨T1, h1, T2, h2', h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sl.card)
  obtain ⟨hT1, a1, b1, o1⟩ := hmem T1 h1
  obtain ⟨hT2, a2, b2, o2⟩ := hmem T2 h2'
  rcases inter_cases hZ hinj hpos hN hT1 hT2 h12 o1 o2 with
    ⟨w, rfl, -, -⟩ | ⟨i, j, o, l, hs3, hij, mi1, mj1, mi2, mj2, hl0, hl1, hq⟩
  · refine ⟨w, rfl, fun T hT => ⟨(hmem T hT).1, ?_⟩⟩
    obtain ⟨hTs, a, b, oT⟩ := hmem T hT
    exact vertex_mem hZ hinj hpos hN hTs oT
  · exfalso
    by_cases hc : Sl.card = 2
    · apply hna
      have hS : Sl = {T1, T2} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2'))
        (by rw [hc, Finset.card_pair h12])).symm
      refine ⟨i, j, pair_of_two hZ hinj hpos hN hT1 mi1 mj1 hij, ?_⟩
      rw [hS]
      exact pair_eq_Etri hZ hinj hpos hN hT1 hT2 h12 hij mi1 mj1 mi2 mj2
    · obtain ⟨T3, h3, h3n⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ({T1, T2} : Finset _)) (t := Sl) (by rw [Finset.card_pair h12]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3n
      obtain ⟨hT3, a3, b3, o3⟩ := hmem T3 h3
      obtain ⟨mi3, mj3⟩ := edge_pt_mem hZ hinj hpos hN hs3 hl0 hl1 hq hT3 o3
      exact no_three hZ hinj hpos hN hT1 hT2 hT3 h12 (Ne.symm h3n.1) (Ne.symm h3n.2) hij
        ⟨mi1, mj1⟩ ⟨mi2, mj2⟩ ⟨mi3, mj3⟩

omit hs in
/-- A set of at least two triangles, not adjacent, has at most one common vertex. -/
theorem star_unique {S : Finset (Fin N × Fin N × Fin N)} (h2 : 2 ≤ S.card) (hna : ¬IsAdj Z S)
    {w w' : Fin N} (hw : ∀ T ∈ S, T ∈ surfTri Z ∧ MemT w T) (hw' : ∀ T ∈ S, MemT w' T) :
    w = w' := by
  by_contra hne
  obtain ⟨T1, h1, T2, h2', h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  by_cases hc : S.card = 2
  · apply hna
    have hS : S = {T1, T2} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2'))
      (by rw [hc, Finset.card_pair h12])).symm
    refine ⟨w, w', pair_of_two hZ hinj hpos hN (hw T1 h1).1 (hw T1 h1).2 (hw' T1 h1) hne, ?_⟩
    rw [hS]
    exact pair_eq_Etri hZ hinj hpos hN (hw T1 h1).1 (hw T2 h2').1 h12 hne (hw T1 h1).2
      (hw' T1 h1) (hw T2 h2').2 (hw' T2 h2')
  · obtain ⟨T3, h3, h3n⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({T1, T2} : Finset _)) (t := S) (by rw [Finset.card_pair h12]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3n
    exact no_three hZ hinj hpos hN (hw T1 h1).1 (hw T2 h2').1 (hw T3 h3).1 h12 (Ne.symm h3n.1)
      (Ne.symm h3n.2) hne ⟨(hw T1 h1).2, hw' T1 h1⟩ ⟨(hw T2 h2').2, hw' T2 h2'⟩
      ⟨(hw T3 h3).2, hw' T3 h3⟩

/-- Singletons: the members of one triangle give `χ_N(T)`. -/
theorem chiN_fib (T : Fin N × Fin N × Fin N) :
    chiN (fibK (Kg Z s Sr W hW oW u) T) =
      if T ∈ surfTri Z then chiN (fun i : PI Sr.M s Sr.k u => piece Z s Sr W hW oW T u i.1) else
          0 := by
  classical
  split_ifs with hT
  · have e : fibK (Kg Z s Sr W hW oW u) T =
        fun i => (fun z => ptT Z T (coA s z) (coB s z)) '' piece Z s Sr W hW oW T u i.1 := by
      funext i
      simp only [fibK, Kg, Cg, if_pos hT]
    rw [e, chiN_image _ _ (injOn_ptT hZ hinj hpos hN hs hT)
      (fun i z hz => (piece_sub hZ hinj hpos hN hs Sr W hW oW hT u i.1 hz).1)]
  · rw [chiN_point _ (0 : Space)]
    · rw [if_neg]
      rintro ⟨i, x, hx⟩
      exact hT (mem_Kg hZ hinj hpos hN hs hx).1
    · intro i x hx
      exact absurd (mem_Kg hZ hinj hpos hN hs hx).1 hT

/-- Every vertex lies in some triangle of `𝒯`. -/
theorem triAt_nonempty (j : Fin N) : (triAt Z j).Nonempty := by
  classical
  obtain ⟨t, ht, a, b, hab⟩ := surf_cover hZ hinj hpos hN (hZ j)
  exact ⟨t, Finset.mem_filter.mpr ⟨ht, vertex_mem hZ hinj hpos hN ht hab⟩⟩

/-- A vertex below the level lies in a piece of every triangle at it. -/
theorem corner_in_Kg {j : Fin N} (hlt : fW Z s Sr W hW oW (Z j) < u) {T : Fin N × Fin N × Fin N}
    (hT : T ∈ triAt Z j) : ∃ i, Z j ∈ Kg Z s Sr W hW oW u (T, i) := by
  classical
  obtain ⟨hTs, hjT⟩ := Finset.mem_filter.mp hT
  obtain ⟨g1, g2, -⟩ := mem_surfTri.mp hTs
  set zc := cornerC s T j
  have hzc : zc ∈ Tcl s := cornerC_mem hs T j
  have hpt : ptT Z T (coA s zc) (coB s zc) = Z j := by
    rw [coA_corner hs, coB_corner hs, ptT_corner hZ ⟨g1, g2⟩ hjT]
  have hmem : zc ∈ ⋃ i : PI Sr.M s Sr.k u, piece Z s Sr W hW oW T u i.1 := by
    rw [iUnion_piece hZ hinj hpos hN hs Sr W hW oW hTs u]
    refine ⟨hzc, ?_⟩
    simp only [Fcl, hpt]
    exact hlt.le
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  refine ⟨i, zc, ?_, hpt⟩
  simp only [Cg, if_pos hTs]
  exact hi

omit hZ hinj hpos hN hs in
/-- A level avoiding the source values avoids the vertex values. -/
theorem ne_fW_vertex (hu : ∀ a, u ≠ fW Z s Sr W hW oW (Sr.Y a)) (j : Fin N) :
    u ≠ fW Z s Sr W hW oW (Z j) := by
  obtain ⟨a, ha⟩ := Sr.hasZ j
  rw [← ha]
  exact hu a

/-- **Vertex stars.** -/
theorem vertex_sum (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) (j : Fin N) :
    ∑ S ∈ (triAt Z j).powerset.filter (fun S => 2 ≤ S.card ∧ S ∉ adjAt Z j),
      PhiN (Kg Z s Sr W hW oW u) S = if fW Z s Sr W hW oW (Z j) < u then 1 else 0 := by
  classical
  have hstar : ∀ S ∈ (triAt Z j).powerset.filter (fun S => 2 ≤ S.card ∧ S ∉ adjAt Z j),
      2 ≤ S.card ∧ ¬IsAdj Z S ∧ ∀ T ∈ S, T ∈ surfTri Z ∧ MemT j T := by
    intro S hS
    obtain ⟨hSA, h2, hna⟩ := Finset.mem_filter.mp hS
    have hSA' := Finset.mem_powerset.mp hSA
    refine ⟨h2, fun hadj => hna (Finset.mem_filter.mpr ⟨hSA, hadj⟩), fun T hT => ?_⟩
    exact Finset.mem_filter.mp (hSA' hT)
  have hsub : ∀ S ∈ (triAt Z j).powerset.filter (fun S => 2 ≤ S.card ∧ S ∉ adjAt Z j),
      ∀ J : Finset ((Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u), J.Nonempty →
        J.image Prod.fst = S → interJ (Kg Z s Sr W hW oW u) J ⊆ {Z j} := by
    intro S hS J _ hJS x hx
    obtain ⟨h2, hna, hj⟩ := hstar S hS
    rw [← hJS] at h2 hna hj
    obtain ⟨w, rfl, hw⟩ := inter_vertex hZ hinj hpos hN hs h2 hna hx
    rw [star_unique hZ hinj hpos hN h2 hna hw fun T hT => (hj T hT).2]
    rfl
  split_ifs with hlt
  · rw [Finset.sum_congr rfl fun S hS => Phi_restrictJ _ (hsub S hS)]
    have h𝒜 : ∀ S ∈ adjAt Z j, S ⊆ triAt Z j ∧ S.card = 2 := by
      intro S hS
      obtain ⟨hSA, a, b, hab, rfl⟩ := Finset.mem_filter.mp hS
      exact ⟨Finset.mem_powerset.mp hSA, card_Etri hZ hinj hpos hN hab⟩
    rw [sum_Phi_point _ (triAt_nonempty hZ hinj hpos hN hs j) (x₀ := Z j)
      (fun i _ => inter_subset_right) (fun T hT => ?_) h𝒜]
    · have e1 := card_triAt hZ hinj hpos hN j
      have e2 := card_adjAt hZ hinj hpos hN j
      have : (triAt Z j).card = (adjAt Z j).card := by exact_mod_cast e1.trans e2.symm
      rw [this]
      ring
    · obtain ⟨i, hi⟩ := corner_in_Kg hZ hinj hpos hN hs hlt hT
      exact ⟨i, Z j, hi, rfl⟩
  · refine Finset.sum_eq_zero fun S hS => Phi_eq_zero _ fun J hJ hJS => ?_
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have hxj := hsub S hS J hJ hJS hx
    rw [mem_singleton_iff] at hxj
    obtain ⟨p, hp⟩ := hJ
    have hxp : x ∈ Kg Z s Sr W hW oW u p := by
      simp only [interJ, mem_iInter] at hx; exact hx p hp
    have hf := (onTri_of_Kg hZ hinj hpos hN hs (T := p.1) (i := p.2) hxp).2.2
    rw [hxj] at hf
    exact hlt (lt_of_le_of_ne hf (ne_fW_vertex hu j).symm)

open Classical in
/-- **The non-adjacent groups** add up to the number of vertices below the level. -/
theorem rest_sum (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) :
    ∑ S ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).powerset.filter
      (fun S => 2 ≤ S.card ∧ ¬IsAdj Z S), PhiN (Kg Z s Sr W hW oW u) S =
      ∑ j, if fW Z s Sr W hW oW (Z j) < u then 1 else 0 := by
  classical
  rw [← Finset.sum_congr rfl fun j _ => vertex_sum hZ hinj hpos hN hs hu j]
  have hpt : ∀ S ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).powerset.filter
      (fun S => 2 ≤ S.card ∧ ¬IsAdj Z S), PhiN (Kg Z s Sr W hW oW u) S =
        ∑ j, if S ⊆ triAt Z j then PhiN (Kg Z s Sr W hW oW u) S else 0 := by
    intro S hS
    obtain ⟨-, h2, hna⟩ := Finset.mem_filter.mp hS
    by_cases hex : ∃ j, S ⊆ triAt Z j
    · obtain ⟨j0, hj0⟩ := hex
      have hw : ∀ T ∈ S, T ∈ surfTri Z ∧ MemT j0 T := fun T hT => Finset.mem_filter.mp (hj0 hT)
      rw [Finset.sum_eq_single j0]
      · rw [if_pos hj0]
      · intro j _ hne
        rw [if_neg]
        intro hj
        exact hne (star_unique hZ hinj hpos hN h2 hna
          (fun T hT => Finset.mem_filter.mp (hj hT)) fun T hT => (hw T hT).2)
      · intro h; exact absurd (Finset.mem_univ j0) h
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ => if_neg (hex j)]
      refine Phi_eq_zero _ fun J _ hJS => eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      rw [← hJS] at h2 hna
      obtain ⟨w, -, hw⟩ := inter_vertex hZ hinj hpos hN hs h2 hna hx
      rw [hJS] at hw
      exact hex w fun T hT => Finset.mem_filter.mpr (hw T hT)
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, adjAt]
  tauto

end Glob

end RouteAGL
end RSZ
