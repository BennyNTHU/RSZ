import Mathlib
import RouteA.Fiala.Iv
import RouteA.Surface.Unfold

/-!
# Route A, item 8, brick (h2b): how triangles of `𝒯` meet

For the nerve splitting we need to know where two triangles of `𝒯` can meet on the sphere.

* `vertex_mem` : a vertex point `Z v` lies in the closed triangle `T` only if `v` is a vertex of
  `T`. Proof: on the supporting plane `⟪u, ·⟫ = h` the planar point `B` has `‖B‖ ≥ 1`, so
  `‖B‖ = 1`; and `1 − ‖B‖² = Σ_{i<j} λ_i λ_j ‖Z_i − Z_j‖²` forces one weight to be `1`.
* `inter_cases` : two different triangles meet in a common vertex point or in an open common
  edge.
* `no_three` : no three triangles contain a common pair of vertices.
* `Etri`, `IsAdj` : the two triangles of an edge, and adjacent pairs; `card_adj_at` : the
  number of adjacent pairs at `j` inside the star of `j` is `surfDeg Z j`.
-/

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec
open scoped RealInnerProductSpace

section Comb

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)

omit hinj hpos hN in
/-- `1 − ‖B‖² = Σ_{i<j} λ_i λ_j ‖Z_i − Z_j‖²` for a convex combination of unit vectors. -/
theorem one_sub_norm_sq (x y z : Space) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (a b : ℝ) :
    1 - ‖x + a • (y - x) + b • (z - x)‖ ^ 2 =
      (1 - a - b) * a * ‖x - y‖ ^ 2 + (1 - a - b) * b * ‖x - z‖ ^ 2 + a * b * ‖y - z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hxx, hyy, hzz, real_inner_comm x y, real_inner_comm x z,
    real_inner_comm y z, RCLike.conj_to_real]
  ring

include hZ hinj hpos hN in
/-- **Vertex points.** If `Z v` is a point of the closed triangle `T ∈ 𝒯`, then `v` is a vertex
of `T`. -/
theorem vertex_mem {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {v : Fin N} {a b : ℝ}
    (h : OnTri Z T (Z v) a b) : MemT v T := by
  obtain ⟨u, h2, h3, hh, hmax⟩ := surfTri_weak hZ hinj hpos hN hT
  obtain ⟨g1, g2, -⟩ := mem_surfTri.mp hT
  obtain ⟨ha, hb, hab, hv⟩ := h
  set B := Bary Z T a b with hBd
  have hBu : ⟪u, B⟫ = ⟪u, Z T.1⟫ := by
    rw [hBd, Bary, bary, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_sub_right, inner_sub_right, h2, h3]
    ring
  have hB0 : B ≠ 0 := by
    intro e; rw [e, inner_zero_right] at hBu; linarith
  have hBn : 0 < ‖B‖ := norm_pos_iff.mpr hB0
  have hge : 1 ≤ ‖B‖ := by
    have := hmax v
    rw [hv, inner_smul_right, hBu] at this
    have h' : ‖B‖⁻¹ ≤ 1 := by nlinarith
    rw [inv_le_one₀ hBn] at h'
    exact h'
  have hle : ‖B‖ ≤ 1 := by
    have e : B = (1 - a - b) • Z T.1 + a • Z T.2.1 + b • Z T.2.2 := by
      rw [hBd, Bary, bary]; module
    rw [e]
    have n1 := norm_add_le ((1 - a - b) • Z T.1 + a • Z T.2.1) (b • Z T.2.2)
    have n2 := norm_add_le ((1 - a - b) • Z T.1) (a • Z T.2.1)
    rw [norm_smul, norm_smul, hZ, hZ, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg ha] at n2
    rw [norm_smul, hZ, Real.norm_of_nonneg hb] at n1
    linarith
  have hB1 : ‖B‖ = 1 := le_antisymm hle hge
  have key := one_sub_norm_sq (Z T.1) (Z T.2.1) (Z T.2.2) (hZ _) (hZ _) (hZ _) a b
  rw [show Z T.1 + a • (Z T.2.1 - Z T.1) + b • (Z T.2.2 - Z T.1) = B from rfl, hB1] at key
  have d12 : 0 < ‖Z T.1 - Z T.2.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne g1.ne))
  have d13 : 0 < ‖Z T.1 - Z T.2.2‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (g1.trans g2).ne))
  have d23 : 0 < ‖Z T.2.1 - Z T.2.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne g2.ne))
  have hl : 0 ≤ 1 - a - b := by linarith
  have t1 : 0 ≤ (1 - a - b) * a * ‖Z T.1 - Z T.2.1‖ ^ 2 := by positivity
  have t2 : 0 ≤ (1 - a - b) * b * ‖Z T.1 - Z T.2.2‖ ^ 2 := by positivity
  have t3 : 0 ≤ a * b * ‖Z T.2.1 - Z T.2.2‖ ^ 2 := by positivity
  have z1 : (1 - a - b) * a = 0 := by
    have : (1 - a - b) * a * ‖Z T.1 - Z T.2.1‖ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (by positivity)
  have z2 : (1 - a - b) * b = 0 := by
    have : (1 - a - b) * b * ‖Z T.1 - Z T.2.2‖ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (by positivity)
  have z3 : a * b = 0 := by
    have : a * b * ‖Z T.2.1 - Z T.2.2‖ ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (by positivity)
  have hvB : Z v = B := by rw [hv, hB1, inv_one, one_smul]
  rcases mul_eq_zero.mp z3 with ha0 | hb0
  · rcases mul_eq_zero.mp z2 with hl0 | hb0
    · -- b = 1
      have hb1 : b = 1 := by linarith
      have : Z v = Z T.2.2 := by rw [hvB, hBd, Bary, bary, ha0, hb1]; module
      exact Or.inr (Or.inr (hinj this).symm)
    · have : Z v = Z T.1 := by rw [hvB, hBd, Bary, bary, ha0, hb0]; module
      exact Or.inl (hinj this).symm
  · rcases mul_eq_zero.mp z1 with hl0 | ha0
    · have ha1 : a = 1 := by linarith
      have : Z v = Z T.2.1 := by rw [hvB, hBd, Bary, bary, ha1, hb0]; module
      exact Or.inr (Or.inl (hinj this).symm)
    · have : Z v = Z T.1 := by rw [hvB, hBd, Bary, bary, ha0, hb0]; module
      exact Or.inl (hinj this).symm

omit hZ hinj hpos hN in
theorem memT_of_perm3 {T : Fin N × Fin N × Fin N} {i j o : Fin N} (h : Perm3 T (i, j, o)) :
    MemT i T ∧ MemT j T ∧ MemT o T := by
  obtain ⟨-, -, -, a, b, c⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [MemT] at * <;> [rcases a with h | h | h;
    rcases b with h | h | h; rcases c with h | h | h] <;> simp [h]

omit hZ hinj hpos hN in
theorem memT_of_or {T : Fin N × Fin N × Fin N} {i : Fin N} (h : i = T.1 ∨ i = T.2.1 ∨ i = T.2.2) :
    MemT i T := by
  rcases h with h | h | h <;> simp [MemT, h]

include hZ hinj hpos hN in
/-- **Two triangles meet in a common vertex point or in an open common edge.** -/
theorem inter_cases {T T' : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (hT' : T' ∈ surfTri Z)
    (hne : T ≠ T') {x : Space} {a b a' b' : ℝ} (hx : OnTri Z T x a b) (hx' : OnTri Z T' x a' b') :
    (∃ w, x = Z w ∧ MemT w T ∧ MemT w T') ∨
      (∃ i j o : Fin N, ∃ l : ℝ, strictExposedTriple (genericRescale Z) i j o ∧ i ≠ j ∧
        MemT i T ∧ MemT j T ∧ MemT i T' ∧ MemT j T' ∧ 0 < l ∧ l < 1 ∧
        OnTri Z (i, j, o) x l 0) := by
  by_cases hv : ∃ w, x = Z w
  · obtain ⟨w, rfl⟩ := hv
    exact Or.inl ⟨w, rfl, vertex_mem hZ hinj hpos hN hT hx, vertex_mem hZ hinj hpos hN hT' hx'⟩
  · push Not at hv
    obtain ⟨i, j, o, o', l, hs, -, -, hP, hP', hl0, hl1, hq⟩ :=
      surf_junction hZ hinj hpos hN hT hT' hne hx hx' hv
    exact Or.inr ⟨i, j, o, l, hs, hs.1, (memT_of_perm3 hP).1, (memT_of_perm3 hP).2.1,
      (memT_of_perm3 hP').1, (memT_of_perm3 hP').2.1, hl0, hl1, hq⟩

include hZ hinj hpos hN in
/-- A point of an open edge `ij` lies in a triangle of `𝒯` only if `i, j` are its vertices. -/
theorem edge_pt_mem {i j o : Fin N} (hs : strictExposedTriple (genericRescale Z) i j o)
    {x : Space} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hx : OnTri Z (i, j, o) x l 0)
    {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {a b : ℝ} (hxT : OnTri Z T x a b) :
    MemT i T ∧ MemT j T := by
  obtain ⟨-, -, hsT⟩ := mem_surfTri.mp hT
  obtain ⟨hi, hj⟩ := generic_edge_int hZ hinj hpos (has4_fin hN) hs hsT hx hl0 hl1 hxT
  exact ⟨memT_of_or (by rcases hi with h | h | h <;> simp [h]),
    memT_of_or (by rcases hj with h | h | h <;> simp [h])⟩

omit hZ hinj hpos hN in
/-- Two triangles of `𝒯` with three common vertices are equal. -/
theorem eq_of_three {T T' : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (hT' : T' ∈ surfTri Z)
    {p q r : Fin N} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hp : MemT p T) (hq : MemT q T)
    (hr : MemT r T) (hp' : MemT p T') (hq' : MemT q T') (hr' : MemT r T') : T = T' := by
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hT
  obtain ⟨h1', h2', -⟩ := mem_surfTri.mp hT'
  have hd : T.1 ≠ T.2.1 ∧ T.2.1 ≠ T.2.2 ∧ T.1 ≠ T.2.2 := ⟨h1.ne, h2.ne, (h1.trans h2).ne⟩
  -- every vertex of `T` is one of `p, q, r`
  have back : ∀ m, MemT m T' → m = p ∨ m = q ∨ m = r := by
    intro m hm
    have hd' : T'.1 ≠ T'.2.1 ∧ T'.2.1 ≠ T'.2.2 ∧ T'.1 ≠ T'.2.2 :=
      ⟨h1'.ne, h2'.ne, (h1'.trans h2').ne⟩
    simp only [MemT] at hp' hq' hr' hm
    rcases hm with rfl | rfl | rfl <;> rcases hp' with e1 | e1 | e1 <;>
      rcases hq' with e2 | e2 | e2 <;> rcases hr' with e3 | e3 | e3 <;> subst_vars <;>
      simp_all
  have key : ∀ m ∈ ({T'.1, T'.2.1, T'.2.2} : Set (Fin N)), m = T.1 ∨ m = T.2.1 ∨ m = T.2.2 := by
    intro m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    have hm' : MemT m T' := by rcases hm with rfl | rfl | rfl <;> simp [MemT]
    have toT : ∀ x, MemT x T → x = T.1 ∨ x = T.2.1 ∨ x = T.2.2 := fun x h => by
      rcases h with h | h | h <;> simp [h]
    rcases back m hm' with rfl | rfl | rfl
    · exact toT _ hp
    · exact toT _ hq
    · exact toT _ hr
  obtain ⟨x, y, z⟩ := T
  obtain ⟨x', y', z'⟩ := T'
  exact (sorted_eq h1 h2 h1' h2' key).symm

open Classical in
/-- The triangles of `𝒯` containing the vertices `j` and `k`. -/
noncomputable def Etri (Z : Fin N → Space) (j k : Fin N) : Finset (Fin N × Fin N × Fin N) :=
  (surfTri Z).filter fun T => MemT j T ∧ MemT k T

theorem mem_Etri {j k : Fin N} {T : Fin N × Fin N × Fin N} :
    T ∈ Etri Z j k ↔ T ∈ surfTri Z ∧ MemT j T ∧ MemT k T := by
  classical
  unfold Etri
  exact Finset.mem_filter

/-- An adjacent pair: the two triangles of an edge of `𝒯`. -/
def IsAdj (Z : Fin N → Space) (S : Finset (Fin N × Fin N × Fin N)) : Prop :=
  ∃ j k, strictExposedPair (genericRescale Z) j k ∧ S = Etri Z j k

include hZ hinj hpos hN in
theorem card_Etri {j k : Fin N} (h : strictExposedPair (genericRescale Z) j k) :
    (Etri Z j k).card = 2 :=
  card_edge_tri hZ hinj hpos hN h

include hZ hinj hpos hN in
theorem pair_of_two {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {j k : Fin N}
    (hj : MemT j T) (hk : MemT k T) (hjk : j ≠ k) : strictExposedPair (genericRescale Z) j k := by
  obtain ⟨w, hw, -⟩ := pair_of_memT hT hj hk hjk
  exact generic_tri_edge hZ hinj hpos (has4_fin hN) hw

include hZ hinj hpos hN in
/-- **No three triangles on an edge.** -/
theorem no_three {T₁ T₂ T₃ : Fin N × Fin N × Fin N} (h₁ : T₁ ∈ surfTri Z) (h₂ : T₂ ∈ surfTri Z)
    (h₃ : T₃ ∈ surfTri Z) (h12 : T₁ ≠ T₂) (h13 : T₁ ≠ T₃) (h23 : T₂ ≠ T₃) {j k : Fin N}
    (hjk : j ≠ k) (a₁ : MemT j T₁ ∧ MemT k T₁) (a₂ : MemT j T₂ ∧ MemT k T₂)
    (a₃ : MemT j T₃ ∧ MemT k T₃) : False := by
  classical
  have hc := card_Etri hZ hinj hpos hN (pair_of_two hZ hinj hpos hN h₁ a₁.1 a₁.2 hjk)
  have hsub : ({T₁, T₂, T₃} : Finset _) ⊆ Etri Z j k := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact mem_Etri.mpr ⟨h₁, a₁⟩
    · exact mem_Etri.mpr ⟨h₂, a₂⟩
    · exact mem_Etri.mpr ⟨h₃, a₃⟩
  have := Finset.card_le_card hsub
  rw [hc, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23] at this
  omega

include hZ hinj hpos hN in
/-- Two different triangles with two common vertices form the adjacent pair of that edge. -/
theorem pair_eq_Etri {T T' : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (hT' : T' ∈ surfTri Z)
    (hne : T ≠ T') {j k : Fin N} (hjk : j ≠ k) (hj : MemT j T) (hk : MemT k T) (hj' : MemT j T')
    (hk' : MemT k T') : ({T, T'} : Finset _) = Etri Z j k := by
  classical
  have hp := pair_of_two hZ hinj hpos hN hT hj hk hjk
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact mem_Etri.mpr ⟨hT, hj, hk⟩
    · exact mem_Etri.mpr ⟨hT', hj', hk'⟩
  · rw [card_Etri hZ hinj hpos hN hp, Finset.card_pair hne]

include hZ hinj hpos hN in
/-- The vertices common to an adjacent pair are exactly the two edge vertices. -/
theorem common_of_Etri {j k : Fin N} (h : strictExposedPair (genericRescale Z) j k) {w : Fin N}
    (hw : ∀ T ∈ Etri Z j k, MemT w T) : w = j ∨ w = k := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨T, T', hTT, e⟩ := Finset.card_eq_two.mp (card_Etri hZ hinj hpos hN h)
  have mT : T ∈ Etri Z j k := by rw [e]; simp
  have mT' : T' ∈ Etri Z j k := by rw [e]; simp
  obtain ⟨hT, hj, hk⟩ := mem_Etri.mp mT
  obtain ⟨hT', hj', hk'⟩ := mem_Etri.mp mT'
  exact hTT (eq_of_three hT hT' h.1 (Ne.symm hc.1) (Ne.symm hc.2) hj hk (hw T mT) hj' hk'
    (hw T' mT'))

open Classical in
/-- The adjacent pairs inside the star of `j`. -/
noncomputable def adjAt (Z : Fin N → Space) (j : Fin N) : Finset (Finset (Fin N × Fin N × Fin N)) :=
  (triAt Z j).powerset.filter (IsAdj Z)

include hZ hinj hpos hN in
/-- **Adjacent pairs at a vertex = `surfDeg`.** -/
theorem card_adjAt (j : Fin N) : ((adjAt Z j).card : ℝ) = surfDeg Z j := by
  classical
  have hdeg : (surfDeg Z j : ℝ) =
      ((Finset.univ.filter fun k => strictExposedPair (genericRescale Z) j k).card : ℝ) := by
    simp only [surfDeg, if_pos hpos, delaunayDeg]
  rw [hdeg, Nat.cast_inj]
  symm
  refine Finset.card_bij (fun k _ => Etri Z j k) ?_ ?_ ?_
  · intro k hk
    have hp := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun T hT => ?_, k, j, ?_, ?_⟩
    · obtain ⟨hTs, hj, -⟩ := mem_Etri.mp hT
      exact Finset.mem_filter.mpr ⟨hTs, hj⟩
    · obtain ⟨T, hT⟩ := Finset.card_pos.mp (by rw [card_Etri hZ hinj hpos hN hp]; norm_num)
      obtain ⟨hTs, hj, hk⟩ := mem_Etri.mp hT
      exact pair_of_two hZ hinj hpos hN hTs hk hj hp.1.symm
    · ext T; simp only [mem_Etri]; tauto
  · intro k hk k' hk' e
    have hp := (Finset.mem_filter.mp hk).2
    have hp' := (Finset.mem_filter.mp hk').2
    by_contra hkk
    obtain ⟨T, T', hTT, e2⟩ := Finset.card_eq_two.mp (card_Etri hZ hinj hpos hN hp)
    have mT : T ∈ Etri Z j k := by rw [e2]; simp
    have mT' : T' ∈ Etri Z j k := by rw [e2]; simp
    have nT : T ∈ Etri Z j k' := e ▸ mT
    have nT' : T' ∈ Etri Z j k' := e ▸ mT'
    obtain ⟨hT, hj, hk1⟩ := mem_Etri.mp mT
    obtain ⟨hT', hj', hk1'⟩ := mem_Etri.mp mT'
    exact hTT (eq_of_three hT hT' hp.1 hp'.1 hkk hj hk1 (mem_Etri.mp nT).2.2 hj' hk1'
      (mem_Etri.mp nT').2.2)
  · intro S hS
    obtain ⟨hSA, a, b, hab, rfl⟩ := Finset.mem_filter.mp hS
    -- `j` is one of `a, b`
    have hj : ∀ T ∈ Etri Z a b, MemT j T := fun T hT =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hSA hT)).2
    rcases common_of_Etri hZ hinj hpos hN hab hj with rfl | rfl
    · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
    · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · obtain ⟨T, hT⟩ := Finset.card_pos.mp (by rw [card_Etri hZ hinj hpos hN hab]; norm_num)
        obtain ⟨hTs, ha, hb⟩ := mem_Etri.mp hT
        exact pair_of_two hZ hinj hpos hN hTs hb ha hab.1.symm
      · ext T; simp only [mem_Etri]; tauto

end Comb

end RouteAGL
end RSZ
