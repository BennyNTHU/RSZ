import Mathlib
import RouteA.Fiala.Local

/-!
# Route A, item 8, M6 brick (d1): gluing the triangle identities to Lemma GB


* `card_triAt`: the number of triangles of `𝒯` at a vertex `j` is `surfDeg Z j` (each edge at
  `j` lies in exactly two triangles, each triangle at `j` has two edges at `j`).
* `sum_verts_below`: `Σ_T #{corners V of T : f(V) < u} = Σ_{j : f(Z j) < u} surfDeg Z j`.
* `gauss_bonnet`: **Lemma GB** at a level `u ≠ f(Z j)`,
  `Θ(u) = 2π χ_glue(u) − ω(u)`, where `Θ` is the total turning of the level fronts (arcs, interior
  germs, edge germs `β − π/2` per chart), `ω(u) = Σ_{f(Z j) < u} (2π − surfDeg Z j · π/3)`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec
open scoped RealInnerProductSpace

/-! ### Vertices of the triangles of `𝒯` -/

section Deg

variable {N : ℕ}

/-- `j` is a vertex of `T`. -/
def MemT (j : Fin N) (T : Fin N × Fin N × Fin N) : Prop := T.1 = j ∨ T.2.1 = j ∨ T.2.2 = j

open Classical in
/-- The triangles of `𝒯` at the vertex `j`. -/
def triAt (Z : Fin N → Space) (j : Fin N) : Finset (Fin N × Fin N × Fin N) :=
  (surfTri Z).filter (MemT j)

open Classical in
/-- A sum over the vertices of a triangle with distinct vertices. -/
theorem sum_memT {T : Fin N × Fin N × Fin N} (h1 : T.1 < T.2.1) (h2 : T.2.1 < T.2.2)
    {M : Type*} [AddCommMonoid M] (g : Fin N → M) :
    ∑ j, (if MemT j T then g j else 0) = g T.1 + g T.2.1 + g T.2.2 := by
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun j => MemT j T) = {T.1, T.2.1, T.2.2} := by
    ext j
    simp only [MemT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor <;> rintro (h | h | h) <;> simp [h]
  rw [e, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simpa using h2.ne
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1.ne, (h1.trans h2).ne⟩

/-- The third vertex of a triangle with two given vertices `j`, `k`. -/
def third (j k : Fin N) (T : Fin N × Fin N × Fin N) : Fin N :=
  if T.1 ≠ j ∧ T.1 ≠ k then T.1 else if T.2.1 ≠ j ∧ T.2.1 ≠ k then T.2.1 else T.2.2

theorem third_eq {j k w : Fin N} {T : Fin N × Fin N × Fin N} (hjk : j ≠ k) (hjw : j ≠ w)
    (hkw : k ≠ w) (h1 : T.1 < T.2.1) (h2 : T.2.1 < T.2.2)
    (hx : T.1 = j ∨ T.1 = k ∨ T.1 = w) (hy : T.2.1 = j ∨ T.2.1 = k ∨ T.2.1 = w)
    (hz : T.2.2 = j ∨ T.2.2 = k ∨ T.2.2 = w) :
    third j k T = w ∧ MemT j T ∧ MemT k T ∧ MemT w T := by
  obtain ⟨x, y, z⟩ := T
  simp only at h1 h2 hx hy hz
  have hxy := h1.ne
  have hyz := h2.ne
  have hxz := (h1.trans h2).ne
  have hyx := hxy.symm
  have hzy := hyz.symm
  have hzx := hxz.symm
  unfold third MemT
  simp only
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

omit hZ hinj hpos hN in
/-- Two vertices of a triangle of `𝒯` span an edge of `𝒯`. -/
theorem pair_of_memT {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {j k : Fin N}
    (hj : MemT j T) (hk : MemT k T) (hjk : j ≠ k) :
    ∃ w, strictExposedTriple (genericRescale Z) j k w ∧ (T.1 = j ∨ T.1 = k ∨ T.1 = w) ∧
      (T.2.1 = j ∨ T.2.1 = k ∨ T.2.1 = w) ∧ (T.2.2 = j ∨ T.2.2 = k ∨ T.2.2 = w) := by
  have ht := (mem_surfTri.mp hT).2.2
  have hj' : j = T.1 ∨ j = T.2.1 ∨ j = T.2.2 := by
    rcases hj with h | h | h <;> simp [h]
  have hk' : k = T.1 ∨ k = T.2.1 ∨ k = T.2.2 := by
    rcases hk with h | h | h <;> simp [h]
  obtain ⟨w, hw, a, b, c⟩ := strict_of_mem ht hj' hk' hjk
  exact ⟨w, hw, by rcases a with h | h | h <;> simp [h], by rcases b with h | h | h <;> simp [h],
    by rcases c with h | h | h <;> simp [h]⟩

open Classical in
/-- **Each edge of `𝒯` lies in exactly two triangles of `𝒯`.** -/
theorem card_edge_tri {j k : Fin N} (h : strictExposedPair (genericRescale Z) j k) :
    ((surfTri Z).filter fun T => MemT j T ∧ MemT k T).card = 2 := by
  obtain ⟨k₁, k₂, hk12, h1, h2, huniq⟩ := generic_edge_two_tri hZ hinj hpos (has4_fin hN) h
  have hjk : j ≠ k := h.1
  have dist : ∀ {w}, strictExposedTriple (genericRescale Z) j k w → j ≠ w ∧ k ≠ w :=
    fun hw => ⟨hw.2.2.1, hw.2.1⟩
  rw [← Finset.card_pair hk12]
  refine Finset.card_bij (fun T _ => third j k T) ?_ ?_ ?_
  · intro T hT
    obtain ⟨hTs, hj, hk⟩ := Finset.mem_filter.mp hT
    obtain ⟨w, hw, a, b, c⟩ := pair_of_memT hTs hj hk hjk
    obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hTs
    rw [(third_eq hjk (dist hw).1 (dist hw).2 h1 h2 a b c).1]
    rcases huniq w hw with rfl | rfl <;> simp
  · intro T hT T' hT' e
    have e' : third j k T = third j k T' := e
    obtain ⟨hTs, hj, hk⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTs', hj', hk'⟩ := Finset.mem_filter.mp hT'
    obtain ⟨w, hw, a, b, c⟩ := pair_of_memT hTs hj hk hjk
    obtain ⟨w', hw', a', b', c'⟩ := pair_of_memT hTs' hj' hk' hjk
    obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hTs
    obtain ⟨h1', h2', -⟩ := mem_surfTri.mp hTs'
    have E := third_eq hjk (dist hw).1 (dist hw).2 h1 h2 a b c
    have E' := third_eq hjk (dist hw').1 (dist hw').2 h1' h2' a' b' c'
    have ww : w' = w := by rw [← E.1, ← E'.1]; exact e'.symm
    subst ww
    have back : ∀ m, MemT m T → m = T.1 ∨ m = T.2.1 ∨ m = T.2.2 := fun m h => by
      rcases h with h | h | h <;> simp [h]
    have key : ∀ m, (m = j ∨ m = k ∨ m = w') → m = T.1 ∨ m = T.2.1 ∨ m = T.2.2 := by
      rintro m (rfl | rfl | rfl)
      · exact back _ E.2.1
      · exact back _ E.2.2.1
      · exact back _ E.2.2.2
    have := sorted_eq h1 h2 h1' h2' (by
      intro m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl
      · exact key _ a'
      · exact key _ b'
      · exact key _ c')
    exact this.symm
  · intro m hm
    have hm' : strictExposedTriple (genericRescale Z) j k m := by
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact h1
      · rw [Finset.mem_singleton.mp hm]; exact h2
    obtain ⟨x, y, z, hmem, hx, hy, hz⟩ := sorted_of_strict hm'
    obtain ⟨h1', h2', -⟩ := mem_surfTri.mp hmem
    have := third_eq hjk (dist hm').1 (dist hm').2 h1' h2' hx hy hz
    exact ⟨(x, y, z), Finset.mem_filter.mpr ⟨hmem, this.2.1, this.2.2.1⟩, this.1⟩

open Classical in
/-- **Triangles at a vertex = `surfDeg`.** -/
theorem card_triAt (j : Fin N) : ((triAt Z j).card : ℝ) = surfDeg Z j := by
  classical
  have hdeg : (surfDeg Z j : ℝ) =
      ((Finset.univ.filter fun k => strictExposedPair (genericRescale Z) j k).card : ℝ) := by
    simp only [surfDeg, if_pos hpos, delaunayDeg]
  rw [hdeg]
  -- double count the pairs `(T, k)` with `j, k` vertices of `T`, `k ≠ j`
  have hS1 : ∑ T ∈ surfTri Z, ∑ k, (if MemT j T ∧ MemT k T ∧ k ≠ j then (1 : ℝ) else 0) =
      2 * (triAt Z j).card := by
    rw [triAt, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hT
    by_cases hj : MemT j T
    · have e : ∀ k, (if MemT j T ∧ MemT k T ∧ k ≠ j then (1 : ℝ) else 0) =
          if MemT k T then (if k ≠ j then 1 else 0) else 0 := fun k => by
        by_cases a : MemT k T <;> by_cases b : k ≠ j <;> simp [hj, a, b]
      simp only [e, sum_memT h1 h2, if_pos hj, Nat.cast_one, mul_one]
      have hxy := h1.ne
      have hyz := h2.ne
      have hxz := (h1.trans h2).ne
      rcases hj with h | h | h <;> subst h <;> simp [hxy, hyz, hxz, hxy.symm, hyz.symm,
        hxz.symm] <;> norm_num
    · simp [hj]
  have hS2 : ∑ T ∈ surfTri Z, ∑ k, (if MemT j T ∧ MemT k T ∧ k ≠ j then (1 : ℝ) else 0) =
      2 * (Finset.univ.filter fun k => strictExposedPair (genericRescale Z) j k).card := by
    rw [Finset.sum_comm, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter]
    by_cases hp : strictExposedPair (genericRescale Z) j k
    · have hjk : j ≠ k := hp.1
      have e : (surfTri Z).filter (fun T => MemT j T ∧ MemT k T ∧ k ≠ j) =
          (surfTri Z).filter (fun T => MemT j T ∧ MemT k T) := by
        ext T; simp [hjk.symm]
      rw [e, Finset.sum_const, card_edge_tri hZ hinj hpos hN hp, if_pos hp]
      simp
    · have e : (surfTri Z).filter (fun T => MemT j T ∧ MemT k T ∧ k ≠ j) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun T hT ⟨hj, hk, hkj⟩ => hp ?_
        obtain ⟨w, hw, -⟩ := pair_of_memT hT hj hk (Ne.symm hkj)
        exact generic_tri_edge hZ hinj hpos (has4_fin hN) hw
      rw [e, if_neg hp]
      simp
  have := hS1.symm.trans hS2
  linarith

end Deg

/-! ### Corners of the charts below the level -/

section Verts

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

include hZ hs in
theorem Fcl_corners (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    (T : Fin N × Fin N
    × Fin N) :
    Fcl Z s S W hW oW T (flatPos s 0 0) = fW Z s S W hW oW (Z T.1) ∧
      Fcl Z s S W hW oW T (flatPos s 1 0) = fW Z s S W hW oW (Z T.2.1) ∧
      Fcl Z s S W hW oW T (flatPos s 0 1) = fW Z s S W hW oW (Z T.2.2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold Fcl
    rw [coA_flatPos hs.ne', coB_flatPos hs.ne']
    congr 1
    simp [ptT, Bary, bary, hZ]

open Classical in
include hZ hs in
/-- The corners of the chart of `T` below the level. -/
theorem card_verts_below (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) {T : Fin N ×
    Fin N × Fin N}
    (h1 : T.1 < T.2.1) (h2 : T.2.1 < T.2.2) (u : ℝ) :
    (((vertsT s).filter fun V => Fcl Z s S W hW oW T V < u).card : ℝ) =
      ∑ j, (if MemT j T then (if fW Z s S W hW oW (Z j) < u then (1 : ℝ) else 0) else 0) := by
  rw [sum_memT h1 h2, Finset.card_filter, Nat.cast_sum]
  obtain ⟨c1, c2, c3⟩ := Fcl_corners hZ hs S W hW oW T
  have n1 : flatPos s 0 0 ∉ ({flatPos s 1 0, flatPos s 0 1} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨flatPos_ne hs (by simp), flatPos_ne hs (by simp)⟩
  have n2 : flatPos s 1 0 ∉ ({flatPos s 0 1} : Finset ℂ) := by
    simp only [Finset.mem_singleton]
    exact flatPos_ne hs (by simp)
  rw [vertsT, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton, c1, c2, c3]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_assoc]

open Classical in
include hZ hinj hpos hN hs in
/-- **Vertex bookkeeping**: `Σ_T #{corners below u} = Σ_{f(Z j) < u} surfDeg Z j`. -/
theorem sum_verts_below (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) (u : ℝ) :
    ∑ T ∈ surfTri Z, (((vertsT s).filter fun V => Fcl Z s S W hW oW T V < u).card : ℝ) =
      ∑ j, (if fW Z s S W hW oW (Z j) < u then (surfDeg Z j : ℝ) else 0) := by
  rw [Finset.sum_congr rfl fun T hT => card_verts_below hZ hs S W hW oW (mem_surfTri.mp hT).1
    (mem_surfTri.mp hT).2.1 u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have := card_triAt hZ hinj hpos hN j
  rw [triAt] at this
  rw [this]
  split_ifs <;> ring

end Verts

/-! ### Lemma GB -/

section GB

variable {N : ℕ} (Z : Fin N → Space) (s : ℝ) (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty)
    (oW : Fin S.M →
    NNReal) (u : ℝ)

open Classical in
/-- The fixed points of the chart of `T` on the level set. -/
def LevT (T : Fin N × Fin N × Fin N) : Finset ℂ :=
  (fixC Z s S W hW oW T u).filter fun y => y ∈ Tcl s ∧ Fcl Z s S W hW oW T y = u

/-- The germ `∫ τ(y, ·)` of the pieces of `T` at `y`. -/
def germT (T : Fin N × Fin N × Fin N) (y : ℂ) : ℝ :=
  ∫ θ in Ioc 0 (2 * π), (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)

/-- The arc angles of the fronts in the chart of `T`. -/
def arcT (T : Fin N × Fin N × Fin N) : ℝ :=
  ∑ p ∈ circC Z s S W hW oW T u, volume.real (frontP Z s S W hW oW T u p ∩ Ioc 0 (2 * π))

open Classical in
/-- The turning of the level front in the chart of `T`: arcs, interior germs, and edge germs
`β − π/2` (each edge point is seen from two charts; `β₁ + β₂ − π` per edge point). -/
def turnT (T : Fin N × Fin N × Fin N) : ℝ :=
  arcT Z s S W hW oW u T + ∑ y ∈ LevT Z s S W hW oW u T,
    (germT Z s S W hW oW u T y - if y ∈ Topen s then 0 else π / 2)

/-- **The total turning `Θ(u)`** of the level set. -/
def Theta : ℝ := ∑ T ∈ surfTri Z, turnT Z s S W hW oW u T

open Classical in
/-- The number of (chart) edge points on the level set. -/
def edgeCnt : ℝ := ∑ T ∈ surfTri Z, (((LevT Z s S W hW oW u T).filter fun y => y ∉ Topen s).card :
    ℝ)

open Classical in
/-- **The glued Euler characteristic**
`χ = Σ_T χ_N(T) − Σ_E #intervals(E) + #{V : f(V) < u}`, with
`#intervals(E) = (#level points on E + #ends of E below u) / 2` and `#edges at V = surfDeg V`. -/
def chiGlue : ℝ :=
  ∑ T ∈ surfTri Z, (chiN (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) : ℝ) -
    edgeCnt Z s S W hW oW u / 4 -
    (∑ j, if fW Z s S W hW oW (Z j) < u then (surfDeg Z j : ℝ) else 0) / 2 +
    ∑ j, if fW Z s S W hW oW (Z j) < u then (1 : ℝ) else 0

open Classical in
/-- **The vertex curvature below the level**: `ω(u) = Σ_{f(Z j) < u} (2π − surfDeg Z j · π/3)`. -/
def omegaL : ℝ := ∑ j, if fW Z s S W hW oW (Z j) < u then 2 * π - surfDeg Z j * π / 3 else 0

variable {Z s S W hW oW u}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

/-- **Lemma GB** (paper): at every level `u ≠ f(Z j)`, `Θ(u) = 2π χ_glue(u) − ω(u)`. -/
theorem gauss_bonnet (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) :
    Theta Z s S W hW oW u = 2 * π * chiGlue Z s S W hW oW u - omegaL Z s S W hW oW u := by
  classical
  have hT : ∀ T ∈ surfTri Z, turnT Z s S W hW oW u T =
      2 * π * (chiN (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) : ℝ) -
        2 * π / 3 * (((vertsT s).filter fun V => Fcl Z s S W hW oW T V < u).card : ℝ) -
        π / 2 * (((LevT Z s S W hW oW u T).filter fun y => y ∉ Topen s).card : ℝ) := by
    intro T hT
    rw [two_pi_chiN_front hZ hinj hpos hN hs S W hW oW hT hu, turnT, Finset.sum_sub_distrib,
      Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    simp only [LevT, arcT, germT]
    ring
  rw [Theta, Finset.sum_congr rfl hT, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_verts_below hZ hinj hpos hN hs S W hW oW u, chiGlue, omegaL, edgeCnt]
  have e : (∑ j, if fW Z s S W hW oW (Z j) < u then 2 * π - surfDeg Z j * π / 3 else 0) =
      2 * π * (∑ j, if fW Z s S W hW oW (Z j) < u then (1 : ℝ) else 0) -
        π / 3 * ∑ j, if fW Z s S W hW oW (Z j) < u then (surfDeg Z j : ℝ) else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [e]
  ring

end GB

/-! ### Edge points are paired across the two triangles of an edge -/

section Pair

theorem exists_edge {s : ℝ} (hs : 0 < s) {y : ℂ} (hy : y ∈ Tcl s) (hyo : y ∉ Topen s) :
    ∃ L ∈ edgesT s, OnL L y := by
  obtain ⟨e1, e2, e3⟩ := onL_edges hs y
  obtain ⟨ha, hb, hab⟩ := hy
  by_contra h
  push Not at h
  exact hyo ⟨lt_of_le_of_ne ha fun e =>
      h _ (mem_edgesT.mpr (Or.inr (Or.inr rfl))) (e3.mpr e.symm),
    lt_of_le_of_ne hb fun e => h _ (mem_edgesT.mpr (Or.inl rfl)) (e1.mpr e.symm),
    lt_of_le_of_ne hab fun e => h _ (mem_edgesT.mpr (Or.inr (Or.inl rfl))) (e2.mpr e)⟩

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

omit hZ hinj hpos hN in
/-- An edge point of the chart of `T` lies on an open edge `pq` of `T`. -/
theorem edge_onTri {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {y : ℂ} (hy : y ∈ Tcl s)
    (hyo : y ∉ Topen s)
    (hv : ¬(coA s y = 0 ∧ coB s y = 0) ∧ ¬(coA s y = 1 ∧ coB s y = 0) ∧
      ¬(coA s y = 0 ∧ coB s y = 1)) :
    ∃ p q r : Fin N, strictExposedTriple (genericRescale Z) p q r ∧
      (MemT p T ∧ MemT q T ∧ MemT r T) ∧
      ∃ a, 0 < a ∧ a < 1 ∧ OnTri Z (p, q, r) (ptT Z T (coA s y) (coB s y)) a 0 := by
  have ht := (mem_surfTri.mp hT).2.2
  obtain ⟨ha, hb, hab⟩ := hy
  have hO := onTri_ptT (Z := Z) (T := T) ha hb hab
  obtain ⟨hv1, hv2, hv3⟩ := hv
  have m1 : MemT T.1 T := Or.inl rfl
  have m2 : MemT T.2.1 T := Or.inr (Or.inl rfl)
  have m3 : MemT T.2.2 T := Or.inr (Or.inr rfl)
  have hcase : coB s y = 0 ∨ coA s y + coB s y = 1 ∨ coA s y = 0 := by
    by_contra h
    push Not at h
    exact hyo ⟨lt_of_le_of_ne ha (Ne.symm h.2.2), lt_of_le_of_ne hb (Ne.symm h.1),
      lt_of_le_of_ne hab h.2.1⟩
  rcases hcase with h | h | h
  · refine ⟨T.1, T.2.1, T.2.2, ht, ⟨m1, m2, m3⟩, coA s y,
      lt_of_le_of_ne ha fun e => hv1 ⟨e.symm, h⟩,
      lt_of_le_of_ne (by linarith) fun e => hv2 ⟨e, h⟩, ?_⟩
    have := hO
    rw [h] at this ⊢
    exact this
  · refine ⟨T.2.1, T.2.2, T.1, strict_swap23 (strict_swap12 ht), ⟨m2, m3, m1⟩, coB s y,
      lt_of_le_of_ne hb fun e => hv2 ⟨by linarith, e.symm⟩,
      lt_of_le_of_ne (by linarith) fun e => hv3 ⟨by linarith, e⟩, ?_⟩
    have := onTri_swap23 (onTri_swap12 hO)
    rwa [show 1 - coA s y - coB s y = 0 by linarith] at this
  · refine ⟨T.1, T.2.2, T.2.1, strict_swap23 ht, ⟨m1, m3, m2⟩, coB s y,
      lt_of_le_of_ne hb fun e => hv1 ⟨h, e.symm⟩,
      lt_of_le_of_ne (by linarith) fun e => hv3 ⟨h, e⟩, ?_⟩
    have := onTri_swap23 hO
    rw [h] at this ⊢
    exact this

include hZ hinj hpos hN hs

/-- **Edge level points are fixed points** of the chart (a circle meets a side line). -/
theorem edge_mem_fixC {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin
    N × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ Tcl s)
    (hyf : Fcl Z s S W hW oW T y = u) {L : ℂ × ℂ} (hL : L ∈ edgesT s) (hyL : OnL L y) :
    y ∈ fixC Z s S W hW oW T u := by
  classical
  have hy' : y ∈ ⋃ j : PI S.M s S.k u, piece Z s S W hW oW T u j.1 := by
    rw [iUnion_piece hZ hinj hpos hN hs S W hW oW hT u]
    exact ⟨hy, hyf.le⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
  obtain ⟨h1, h2, h3, h4⟩ := front_on_circle hZ hinj hpos hN hs hT hu hj hyf
  have hg : GoodP Z s S T j.1 ∧ NDp s S.k j.1 ∧ 0 < u - fW Z s S W hW oW (S.Y j.1.1) := ⟨h1, h2, h3⟩
  have hc : Cst.disc (lp s S.k j.1.2.1) (u - fW Z s S W hW oW (S.Y j.1.1)) ∈ allC Z s S W hW oW T
      u :=
    Finset.mem_biUnion.mpr ⟨j.1, j.2, (disc_pieceC hg).mpr rfl⟩
  have hc' : halfX L.1 L.2 1 ∈ allC Z s S W hW oW T u := by
    refine Finset.mem_biUnion.mpr ⟨j.1, j.2, ?_⟩
    rw [pieceC_of hg]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (halfX_edge_mem hL))
  have hLL : L ∈ Lines s S.k 0 := edgesT_lines hs S.k_pos hL
  have hn : ((1 : ℝ) : ℂ) * nv L.1 L.2 ≠ 0 := mul_ne_zero (by simp) (nvL_ne hLL)
  have hyl : dotp (((1 : ℝ) : ℂ) * nv L.1 L.2) y = 1 * dotp (nv L.1 L.2) L.1 := by
    have := dotp_halfX_sub L.1 L.2 y 1
    rw [show cross L.1 L.2 y = 0 from hyL, mul_zero, sub_eq_zero] at this
    exact this
  refine Finset.mem_union_left _ ((finite_Xset _).mem_toFinset.mpr
    ⟨_, hc, _, hc', ?_, ?_, ?_⟩)
  · exact (finite_line_sphere hn (1 * dotp (nv L.1 L.2) L.1) (lp s S.k j.1.2.1)
      (u - fW Z s S W hW oW (S.Y j.1.1))).subset fun z hz => ⟨hz.2, hz.1⟩
  · show y ∈ Metric.sphere _ _
    rw [mem_sphere_iff_norm]
    exact h4
  · exact hyl

end Pair

section PairSum

variable {N : ℕ} (Z : Fin N → Space) (s : ℝ) (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty)
    (oW : Fin S.M →
    NNReal) (u : ℝ)

open Classical in
/-- The edge level points of the chart of `T`. -/
def EdgeLev (T : Fin N × Fin N × Fin N) : Finset ℂ :=
  (LevT Z s S W hW oW u T).filter fun y => y ∉ Topen s

/-- All (triangle, chart edge level point) pairs. -/
def edgeP : Finset (Σ _ : Fin N × Fin N × Fin N, ℂ) :=
  (surfTri Z).sigma (EdgeLev Z s S W hW oW u)

/-- The point of the sphere of a chart point. -/
def edgePt (p : Σ _ : Fin N × Fin N × Fin N, ℂ) : Space := ptT Z p.1 (coA s p.2) (coB s p.2)

open Classical in
/-- **The edge level points on the sphere.** -/
def edgeX : Finset Space := (edgeP Z s S W hW oW u).image (edgePt Z s)

variable {Z s S W hW oW u}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

open Classical in
/-- **Pairing**: every edge level point of the sphere is seen from exactly two charts (the two
triangles of its edge). -/
theorem fiber_two (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {p : Σ _ : Fin N × Fin N × Fin N, ℂ}
    (hp : p ∈ edgeP Z s S W hW oW u) :
    ((edgeP Z s S W hW oW u).filter fun p' => edgePt Z s p' = edgePt Z s p).card = 2 := by
  obtain ⟨T1, y1⟩ := p
  obtain ⟨hT1, hy1⟩ := Finset.mem_sigma.mp hp
  simp only [EdgeLev, LevT, Finset.mem_filter] at hy1
  obtain ⟨⟨-, hy1T, hyf1⟩, hyo1⟩ := hy1
  have h4 := has4_fin hN
  obtain ⟨p, q, r, hpqr, ⟨mp, mq, mr⟩, a, ha0, ha1, hxa⟩ :=
    edge_onTri hT1 hy1T hyo1 (not_vertex hZ hu hyf1)
  set x := ptT Z T1 (coA s y1) (coB s y1) with hx
  have hpq : p ≠ q := hpqr.1
  have hqr : q ≠ r := hpqr.2.1
  have hpr : p ≠ r := hpqr.2.2.1
  obtain ⟨k₁, k₂, hk12, hk1, hk2, huniq⟩ :=
    generic_edge_two_tri hZ hinj hpos h4 (generic_tri_edge hZ hinj hpos h4 hpqr)
  obtain ⟨r', hr'r, hpqr', hall⟩ : ∃ r', r' ≠ r ∧ strictExposedTriple (genericRescale Z) p q r' ∧
      ∀ w, strictExposedTriple (genericRescale Z) p q w → w = r ∨ w = r' := by
    rcases huniq r hpqr with rfl | rfl
    · exact ⟨k₂, Ne.symm hk12, hk2, huniq⟩
    · exact ⟨k₁, hk12, hk1, fun w hw => (huniq w hw).symm⟩
  have hpr' : p ≠ r' := hpqr'.2.2.1
  have hqr' : q ≠ r' := hpqr'.2.1
  obtain ⟨t1, t2, t3, hT2, hx2, hy2, hz2⟩ := sorted_of_strict hpqr'
  obtain ⟨o1, o2, -⟩ := mem_surfTri.mp hT2
  have E2 := third_eq hpq hpr' hqr' (T := (t1, t2, t3)) o1 o2 hx2 hy2 hz2
  obtain ⟨ψ, hψ⟩ := permPlaced_of_mem (V := Z) s o1.ne o2.ne (o1.trans o2).ne hx2 hy2 hz2
  obtain ⟨a', b', hO2, -⟩ := hψ.2.2 x a 0 (onTri_edge_swap hxa)
  set T2 : Fin N × Fin N × Fin N := (t1, t2, t3) with hT2def
  set y2 := flatPos s a' b' with hy2def
  have cA : coA s y2 = a' := coA_flatPos hs.ne' a' b'
  have cB : coB s y2 = b' := coB_flatPos hs.ne' a' b'
  have hy2T : y2 ∈ Tcl s := flatPos_mem_Tcl hs hO2.1 hO2.2.1 hO2.2.2.1
  have hpt2 : edgePt Z s ⟨T2, y2⟩ = x := by
    show ptT Z T2 (coA s y2) (coB s y2) = x
    rw [cA, cB]
    exact hO2.2.2.2.symm
  have back : ∀ {T : Fin N × Fin N × Fin N} {m}, MemT m T → m = T.1 ∨ m = T.2.1 ∨ m = T.2.2 :=
    fun {T m} h => by rcases h with h | h | h <;> simp [h]
  have hne : T1 ≠ T2 := by
    intro e
    have hr : r = p ∨ r = q ∨ r = r' := by
      have := back (e ▸ mr)
      simp only [hT2def] at this
      rcases this with h | h | h
      · rw [h]; exact hx2
      · rw [h]; exact hy2
      · rw [h]; exact hz2
    rcases hr with e | e | e
    · exact hpr e.symm
    · exact hqr e.symm
    · exact hr'r e.symm
  have hO1 : OnTri Z T1 x (coA s y1) (coB s y1) := onTri_ptT hy1T.1 hy1T.2.1 hy1T.2.2
  have hyf2 : Fcl Z s S W hW oW T2 y2 = u := by
    rw [← hyf1]
    show fW Z s S W hW oW (ptT Z T2 (coA s y2) (coB s y2)) = fW Z s S W hW oW x
    rw [cA, cB]
    exact congrArg _ hO2.2.2.2.symm
  have hyo2 : y2 ∉ Topen s := by
    intro h
    obtain ⟨g1, g2, g3⟩ := h
    rw [cA] at g1 g3
    rw [cB] at g2 g3
    exact hne (surfTri_int hZ hinj hpos hN hT2 T1 hT1 hO2 g1 g2 g3 hO1)
  have hmem2 : (⟨T2, y2⟩ : Σ _ : Fin N × Fin N × Fin N, ℂ) ∈ edgeP Z s S W hW oW u := by
    refine Finset.mem_sigma.mpr ⟨hT2, ?_⟩
    simp only [EdgeLev, LevT, Finset.mem_filter]
    obtain ⟨L, hL, hyL⟩ := exists_edge hs hy2T hyo2
    exact ⟨⟨edge_mem_fixC hZ hinj hpos hN hs hT2 hu hy2T hyf2 hL hyL, hy2T, hyf2⟩, hyo2⟩
  -- the fiber is exactly the two chart points
  have hfib : (edgeP Z s S W hW oW u).filter (fun p' => edgePt Z s p' = edgePt Z s ⟨T1, y1⟩) =
      {⟨T1, y1⟩, ⟨T2, y2⟩} := by
    ext ⟨T', y'⟩
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp', hpt⟩
      obtain ⟨hT', hy'⟩ := Finset.mem_sigma.mp hp'
      simp only [EdgeLev, LevT, Finset.mem_filter] at hy'
      obtain ⟨⟨-, hy'T, -⟩, -⟩ := hy'
      have hO' : OnTri Z T' x (coA s y') (coB s y') := by
        have := onTri_ptT (Z := Z) (T := T') hy'T.1 hy'T.2.1 hy'T.2.2
        rwa [show ptT Z T' (coA s y') (coB s y') = x from hpt] at this
      have hst' := (mem_surfTri.mp hT').2.2
      obtain ⟨ip, iq⟩ := generic_edge_int hZ hinj hpos h4 hpqr hst' hxa ha0 ha1 hO'
      have mp' : MemT p T' := by rcases ip with h | h | h <;> simp [MemT, h]
      have mq' : MemT q T' := by rcases iq with h | h | h <;> simp [MemT, h]
      obtain ⟨w, hw, c1, c2, c3⟩ := pair_of_memT hT' mp' mq' hpq
      obtain ⟨o1', o2', -⟩ := mem_surfTri.mp hT'
      have coords : ∀ {T : Fin N × Fin N × Fin N} {y : ℂ}, T ∈ surfTri Z →
          OnTri Z T x (coA s y) (coB s y) → OnTri Z T x (coA s y') (coB s y') → y' = y := by
        intro T y hT hy hy'
        obtain ⟨e1, e2⟩ := surfTri_uniq hZ hinj hpos hN hT hy' hy
        rw [← flatPos_co hs.ne' y', ← flatPos_co hs.ne' y, e1, e2]
      rcases hall w hw with rfl | rfl
      · left
        have hTT : T' = T1 := by
          obtain ⟨g1, g2, -⟩ := mem_surfTri.mp hT1
          have := sorted_eq g1 g2 o1' o2' (by
            intro m hm
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
            rcases hm with rfl | rfl | rfl
            · rcases c1 with rfl | rfl | rfl <;> [exact back mp; exact back mq; exact back mr]
            · rcases c2 with rfl | rfl | rfl <;> [exact back mp; exact back mq; exact back mr]
            · rcases c3 with rfl | rfl | rfl <;> [exact back mp; exact back mq; exact back mr])
          exact this
        subst hTT
        rw [coords hT1 hO1 hO']
      · right
        have hTT : T' = T2 := by
          have := sorted_eq o1 o2 o1' o2' (by
            intro m hm
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
            rcases hm with rfl | rfl | rfl
            · rcases c1 with rfl | rfl | rfl <;> [exact back E2.2.1; exact back E2.2.2.1;
                exact back E2.2.2.2]
            · rcases c2 with rfl | rfl | rfl <;> [exact back E2.2.1; exact back E2.2.2.1;
                exact back E2.2.2.2]
            · rcases c3 with rfl | rfl | rfl <;> [exact back E2.2.1; exact back E2.2.2.1;
                exact back E2.2.2.2])
          exact this
        subst hTT
        have hO2' : OnTri Z T2 x (coA s y2) (coB s y2) := by rw [cA, cB]; exact hO2
        rw [coords hT2 hO2' hO']
    · rintro (h | h)
      · rw [h]; exact ⟨hp, rfl⟩
      · rw [h]; exact ⟨hmem2, hpt2⟩
  rw [hfib, Finset.card_pair]
  intro e
  exact hne (congrArg Sigma.fst e)

open Classical in
/-- **The edge count is twice the number of edge level points of the sphere.** -/
theorem edgeCnt_eq (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) :
    edgeCnt Z s S W hW oW u = 2 * ((edgeX Z s S W hW oW u).card : ℝ) := by
  have h1 : edgeCnt Z s S W hW oW u = ((edgeP Z s S W hW oW u).card : ℝ) := by
    rw [edgeCnt, edgeP, Finset.card_sigma, Nat.cast_sum]
    rfl
  rw [h1, Finset.card_eq_sum_card_image (edgePt Z s), Nat.cast_sum, edgeX]
  conv_rhs => rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  rw [fiber_two hZ hinj hpos hN hs hu hp]
  norm_num

open Classical in
/-- **Edge turning on the sphere**: the per-chart edge terms `β − π/2` add up to
`Σ_{x} (β_{T₁}(x) + β_{T₂}(x) − π)`. -/
theorem sum_edge_turn (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) :
    ∑ T ∈ surfTri Z, ∑ y ∈ EdgeLev Z s S W hW oW u T, (germT Z s S W hW oW u T y - π / 2) =
      ∑ x ∈ edgeX Z s S W hW oW u, ((∑ p ∈ (edgeP Z s S W hW oW u).filter (fun p => edgePt Z s p =
          x),
        germT Z s S W hW oW u p.1 p.2) - π) := by
  have hsig := Finset.sum_sigma (surfTri Z) (EdgeLev Z s S W hW oW u)
    (fun p => germT Z s S W hW oW u p.1 p.2 - π / 2)
  simp only at hsig
  rw [← hsig, show (surfTri Z).sigma (EdgeLev Z s S W hW oW u) = edgeP Z s S W hW oW u from rfl]
  rw [← Finset.sum_fiberwise_of_maps_to (s := edgeP Z s S W hW oW u) (t := edgeX Z s S W hW oW u)
    (g := edgePt Z s) (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.sum_sub_distrib, Finset.sum_const, fiber_two hZ hinj hpos hN hs hu hp]
  simp only [edgeP]
  ring

open Classical in
/-- **Lemma GB on the sphere.** With `X` the edge level points of the sphere (`#X/2` level
intervals' worth of endpoints on the edges),
`Σ_T (arcs_T + Σ_{interior level y} germ_T(y)) + Σ_{x ∈ X} (β_{T₁}(x) + β_{T₂}(x) − π)
  = 2π χ_glue − ω`, and `χ_glue = Σ_T χ_N(T) − (#X + Σ_{f(Z j) < u} surfDeg Z j)/2
  + #{j : f(Z j) < u}`. -/
theorem gauss_bonnet_sphere (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) :
    (∑ T ∈ surfTri Z, (arcT Z s S W hW oW u T +
        ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s), germT Z s S W hW oW u T y)) +
      ∑ x ∈ edgeX Z s S W hW oW u, ((∑ p ∈ (edgeP Z s S W hW oW u).filter (fun p => edgePt Z s p =
          x),
        germT Z s S W hW oW u p.1 p.2) - π) =
      2 * π * chiGlue Z s S W hW oW u - omegaL Z s S W hW oW u ∧
    chiGlue Z s S W hW oW u =
      ∑ T ∈ surfTri Z, (chiN (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) : ℝ) -
        ((edgeX Z s S W hW oW u).card +
          ∑ j, if fW Z s S W hW oW (Z j) < u then (surfDeg Z j : ℝ) else 0) / 2 +
        ∑ j, if fW Z s S W hW oW (Z j) < u then (1 : ℝ) else 0 := by
  refine ⟨?_, ?_⟩
  · rw [← gauss_bonnet hZ hinj hpos hN hs hu, ← sum_edge_turn hZ hinj hpos hN hs hu, Theta,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [turnT, ← Finset.sum_filter_add_sum_filter_not (LevT Z s S W hW oW u T)
      (fun y => y ∈ Topen s)]
    have e1 : ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s),
        (germT Z s S W hW oW u T y - if y ∈ Topen s then 0 else π / 2) =
        ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s), germT Z s S W hW oW u T y :=
      Finset.sum_congr rfl fun y hy => by rw [if_pos (Finset.mem_filter.mp hy).2, sub_zero]
    have e2 : ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => ¬ y ∈ Topen s),
        (germT Z s S W hW oW u T y - if y ∈ Topen s then 0 else π / 2) =
        ∑ y ∈ EdgeLev Z s S W hW oW u T, (germT Z s S W hW oW u T y - π / 2) :=
      Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.mem_filter.mp hy).2]
    rw [e1, e2]
    ring
  · rw [chiGlue, edgeCnt_eq hZ hinj hpos hN hs hu]
    ring

end PairSum

/-! ### The terms of Lemma GB at a generic level -/

section Terms

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

/-- **The germs of Lemma GB at a generic level** (`u ∉ Exc`, `u + 2 ≤ R`, `u ≠ f(Z j)`): at an
interior level point the germ is `0` or `−γ(e_a, e_b)` for two transversal active normals; at an
edge level point `y` lies on exactly one side `L` and the germ is `β = γ(e_c, n_L)`. -/
theorem germT_cases {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ LevT Z s S W hW oW u T) :
    (y ∈ Topen s → germT Z s S W hW oW u T y = 0 ∨
      ∃ a b : AI Z s S W hW oW T u y, crs (y - lp s S.k a.1.2.1) (y - lp s S.k b.1.2.1) ≠ 0 ∧
        germT Z s S W hW oW u T y = -arccos (dotp (y - lp s S.k a.1.2.1) (y - lp s S.k b.1.2.1) /
          (‖y - lp s S.k a.1.2.1‖ * ‖y - lp s S.k b.1.2.1‖))) ∧
    (y ∉ Topen s → ∃ L ∈ edgesT s, OnL L y ∧ (∀ L' ∈ edgesT s, OnL L' y → L' = L) ∧
      ∃ c : AI Z s S W hW oW T u y, germT Z s S W hW oW u T y =
        arccos (dotp (y - lp s S.k c.1.2.1) (nvL L) / (‖y - lp s S.k c.1.2.1‖ * ‖nvL L‖))) := by
  classical
  simp only [LevT, Finset.mem_filter] at hy
  obtain ⟨-, hyT, hyf⟩ := hy
  exact ⟨fun h => germ_int_level hZ hinj hpos hN hs hT hR hgen hu h hyf,
    fun h => germ_edge_level hZ hinj hpos hN hs hT hR hgen hu hyT h hyf⟩

end Terms

end RouteAGL
end RSZ
