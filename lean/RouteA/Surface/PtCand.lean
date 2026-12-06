import Mathlib
import RouteA.Surface.Cand

/-!
# Route A, item 8, M8 brick (m5a): point sources on a fine lattice


The outer sweep uses sources at points of a fine grid, not only at vertices. A point `p` is a
*grid point of mesh `1 / k`* (`GridPt Z k p`) if its coordinates in every exposed triangle
containing it lie in `(1 / k) ℤ`. Every vertex is a grid point (`grid_vertex`).

* `Src` : a finite family of grid sources containing all vertices; each source is a vertex or
  lies in the open interior of every triangle containing it. `Src.self Z` : the vertices.
* `lat_mono`, `fine_placeOf`, `lat_coords_fine` : the fine lattice `Lat (s / k)`.
* `cand_of_chain_pt` : the candidate lower bound from a grid point.
* `dL_pt_min` : **`d_L` from a grid source is a minimum of finitely many candidates**, with
  centres on the fine lattice and last sources among `Y` (which contains all vertices).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec
open scoped RealInnerProductSpace

section Fine

theorem lat_mono {s : ℝ} {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ Lat s) : z ∈ Lat (s / k) := by
  obtain ⟨m, n, rfl⟩ := hz
  refine ⟨k * m, k * n, ?_⟩
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp

theorem fine_placeOf {ι : Type*} {s : ℝ} {k : ℕ} (hk : 0 < k) {P : ι → ℂ} {t : ι × ι × ι}
    (h1 : P t.1 ∈ Lat s) (h2 : P t.2.1 ∈ Lat s) (h3 : P t.2.2 ∈ Lat s) (α β : ℤ) :
    placeOf P t (α / k) (β / k) ∈ Lat (s / k) := by
  obtain ⟨m1, n1, e1⟩ := h1
  obtain ⟨m2, n2, e2⟩ := h2
  obtain ⟨m3, n3, e3⟩ := h3
  refine ⟨k * m1 + α * (m2 - m1) + β * (m3 - m1), k * n1 + α * (n2 - n1) + β * (n3 - n1), ?_⟩
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [placeOf, e1, e2, e3]
  push_cast
  field_simp
  ring

/-- In a lattice equilateral triangle, every fine lattice point has coordinates in `(1/k) ℤ`. -/
theorem lat_coords_fine {ι : Type*} {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {P : ι → ℂ}
    {t : ι × ι × ι} (hE : Equi s P t) (h1 : P t.1 ∈ Lat s) (h2 : P t.2.1 ∈ Lat s)
    (h3 : P t.2.2 ∈ Lat s) {W : ℂ} (hW : W ∈ Lat (s / k)) :
    ∃ α β : ℤ, W = placeOf P t (α / k) (β / k) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hW' : P t.1 + (k : ℂ) * (W - P t.1) ∈ Lat s := by
    obtain ⟨m, n, rfl⟩ := hW
    obtain ⟨m1, n1, e1⟩ := h1
    rw [e1]
    refine ⟨m + (1 - k) * m1, n + (1 - k) * n1, ?_⟩
    push_cast
    field_simp
    ring
  obtain ⟨α, β, h⟩ := lat_coords hs hE h1 h2 h3 hW'
  refine ⟨α, β, ?_⟩
  rw [placeOf] at h ⊢
  push_cast
  have : W = P t.1 + ((k : ℂ) * (W - P t.1)) / k := by field_simp; ring
  rw [this, show (k : ℂ) * (W - P t.1) = (k : ℂ) * (W - P t.1) + P t.1 - P t.1 by ring,
    add_comm _ (P t.1), h]
  field_simp
  push_cast
  ring

end Fine

section Grid

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)

variable (Z) in
/-- `p` is a grid point of mesh `1 / k`: its coordinates in every exposed triangle containing it
lie in `(1 / k) ℤ`. -/
def GridPt (k : ℕ) (p : Space) : Prop :=
  ∀ t : Fin N × Fin N × Fin N, strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2 →
    ∀ a b : ℝ, OnTri Z t p a b → ∃ α β : ℤ, a = α / k ∧ b = β / k

include hZ hinj hpos hN in
/-- Every vertex is a grid point. -/
theorem grid_vertex {k : ℕ} (hk : 0 < k) (j : Fin N) : GridPt Z k (Z j) := by
  intro t ht a b h
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rcases vertex_corner hZ hinj hpos hN ht h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, 0, by simp, by simp⟩
  · exact ⟨k, 0, by push_cast; field_simp, by simp⟩
  · exact ⟨0, k, by simp, by push_cast; field_simp⟩

variable (Z) in
/-- A finite family of sources of mesh `1 / k` that contains every vertex. Each source is a
vertex, or a unit grid point lying in the open interior of every triangle containing it. -/
structure Src where
  M : ℕ
  Y : Fin M → Space
  k : ℕ
  k_pos : 0 < k
  hasZ : ∀ j, ∃ a, Y a = Z j
  vint : ∀ a, (∃ j, Y a = Z j) ∨ (‖Y a‖ = 1 ∧ GridPt Z k (Y a) ∧
    ∀ t : Fin N × Fin N × Fin N, strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2 →
      ∀ a' b' : ℝ, OnTri Z t (Y a) a' b' → 0 < a' ∧ 0 < b' ∧ a' + b' < 1)

variable (Z) in
/-- The vertices themselves, mesh `1`. -/
def Src.self : Src Z := ⟨N, Z, 1, one_pos, fun j => ⟨j, rfl⟩, fun j => Or.inl ⟨j, rfl⟩⟩

include hZ in
/-- Every source is a unit vector. -/
theorem Src.unit (S : Src Z) (a : Fin S.M) : ‖S.Y a‖ = 1 := by
  rcases S.vint a with ⟨j, hj⟩ | h
  · rw [hj]; exact hZ j
  · exact h.1

include hZ hinj hpos hN in
/-- Every source is a grid point. -/
theorem Src.grid (S : Src Z) (a : Fin S.M) : GridPt Z S.k (S.Y a) := by
  rcases S.vint a with ⟨j, hj⟩ | h
  · rw [hj]; exact grid_vertex hZ hinj hpos hN S.k_pos j
  · exact h.2.1

include hZ hinj hpos hN in
/-- A source never lies in the relative interior of a side `(·, 0)` of an exposed triangle. -/
theorem Src.not_edge (S : Src Z) {t : Fin N × Fin N × Fin N}
    (ht : strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2) (b : Fin S.M) {a : ℝ}
    (h : OnTri Z t (S.Y b) a 0) (h0 : 0 < a) (h1 : a < 1) : False := by
  rcases S.vint b with ⟨i, hi⟩ | hint
  · rw [hi] at h
    rcases vertex_corner hZ hinj hpos hN ht h with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> linarith
  · exact lt_irrefl 0 (hint.2.2 t ht a 0 h).2.1

end Grid

/-- The integer box `[-K, K]` with `K = ⌈k · 2t/s⌉ + k`. -/
def fbx (s : ℝ) (k : ℕ) (t : ℝ) : Finset ℤ :=
  Finset.Icc (-((⌈(k : ℝ) * (2 * t / s)⌉₊ + k : ℕ) : ℤ)) ((⌈(k : ℝ) * (2 * t / s)⌉₊ + k : ℕ) : ℤ)

theorem int_mem_fbx {r t s : ℝ} {k : ℕ} (hk : 0 < k) {α : ℤ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (h : |r - α / k| ≤ 2 * t / s) : α ∈ fbx s k t := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc := Nat.le_ceil ((k : ℝ) * (2 * t / s))
  rw [abs_le] at h
  have e : (α : ℝ) = k * (α / k) := by field_simp
  have l1 := mul_le_mul_of_nonneg_left (show -(2 * t / s) ≤ (α : ℝ) / k by linarith) hk0.le
  have l2 := mul_le_mul_of_nonneg_left (show (α : ℝ) / k ≤ 2 * t / s + 1 by linarith) hk0.le
  rw [fbx, Finset.mem_Icc]
  constructor
  · have : (-((⌈(k : ℝ) * (2 * t / s)⌉₊ + k : ℕ) : ℝ)) ≤ α := by
      rw [e]; push_cast; nlinarith
    exact_mod_cast this
  · have : (α : ℝ) ≤ ((⌈(k : ℝ) * (2 * t / s)⌉₊ + k : ℕ) : ℝ) := by
      rw [e]; push_cast; nlinarith
    exact_mod_cast this

theorem mem_fbx_small (s t : ℝ) {k : ℕ} {m : ℤ} (hm : -(k : ℤ) ≤ m ∧ m ≤ k) : m ∈ fbx s k t := by
  rw [fbx, Finset.mem_Icc]
  have h0 : (0 : ℤ) ≤ ((⌈(k : ℝ) * (2 * t / s)⌉₊ : ℕ) : ℤ) := Int.natCast_nonneg _
  push_cast
  constructor <;> linarith [hm.1, hm.2]

theorem fbx_mono {s t t' : ℝ} (hs : 0 < s) (k : ℕ) (h : t ≤ t') : fbx s k t ⊆ fbx s k t' := by
  unfold fbx
  have hK : (⌈(k : ℝ) * (2 * t / s)⌉₊ + k : ℕ) ≤ ⌈(k : ℝ) * (2 * t' / s)⌉₊ + k :=
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) hs.le) (Nat.cast_nonneg k))) k
  exact Finset.Icc_subset_Icc (neg_le_neg (by exact_mod_cast hK)) (by exact_mod_cast hK)

section PtCand

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

/-- **Candidate lower bound from a grid point.** At an interior point `x` (coordinates
`(a, b)`) of `T ∈ 𝒯`, every chain from a grid point `p` costs at least
`d_L(p, w) + |(a, b) − (α, β) / k|_s` for `w = p` or a vertex, with
`d_L(w, x) ≤ |(a, b) − (α, β) / k|_s`. -/
theorem cand_of_chain_pt {k : ℕ} (hk : 0 < k) {p : Space} (hp : GridPt Z k p)
    {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {x : Space}
    {a b : ℝ} (hx : OnTri Z T x a b) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (c : Chain Z (surfTri Z) s p x) :
    ∃ (w : Space) (α β : ℤ), (w = p ∨ ∃ j, w = Z j) ∧
      Nonempty (Chain Z (surfTri Z) s p w) ∧ Nonempty (Chain Z (surfTri Z) s w x) ∧
      dL Z (surfTri Z) s w x ≤ √(refSq s (a - α / k) (b - β / k)) ∧
      dL Z (surfTri Z) s p w + √(refSq s (a - α / k) (b - β / k)) ≤ c.cost := by
  obtain ⟨w, hw, c₁, c₂, hcost, h⟩ := last_source hZ hinj hpos hN hs c
  have hwg : GridPt Z k w := by
    rcases hw with rfl | ⟨j, rfl⟩
    · exact hp
    · exact grid_vertex hZ hinj hpos hN hk j
  rcases h with ⟨rfl, h0⟩ | ⟨S, ⟨D, hD, rfl⟩, J, W, B, hJ, hW, hB, -, hc₂⟩
  · obtain ⟨α, β, rfl, rfl⟩ := hwg T (mem_surfTri.mp hT).2.2 _ _ hx
    have hr : √(refSq s ((α : ℝ) / k - α / k) ((β : ℝ) / k - β / k)) = 0 := by
      simp [refSq]
    refine ⟨_, α, β, hw, ⟨c₁⟩, ⟨c₂⟩, ?_, ?_⟩
    · rw [hr]; exact (dL_le c₂).trans h0.le
    · rw [hr]; have := dL_le c₁; linarith
  change J ≤ D.n at hJ
  change D.plc Z s J W w at hW
  change D.plc Z s D.n B x at hB
  obtain ⟨a', b', hW1, rfl⟩ := hW
  obtain ⟨α', β', rfl, rfl⟩ := hwg _ (JunData.st_spec hD hJ).2 a' b' hW1
  have hWL : placeOf (D.pos s J) (D.st J) (α' / k) (β' / k) ∈ Lat (s / k) :=
    fine_placeOf hk (JunData.pos_lat hD hs J hJ _) (JunData.pos_lat hD hs J hJ _)
      (JunData.pos_lat hD hs J hJ _) α' β'
  have hP : Perm3 (D.st D.n) (D.T D.n) :=
    perm3_symm (JunData.dist3' (hD.1 D.n le_rfl)) (JunData.st_spec hD le_rfl).1
  have hB' := hB
  obtain ⟨a₁, b₁, hx1, -⟩ := hB'
  obtain ⟨a₂, b₂, hx2, -⟩ := permRel_of_perm3 hP x a₁ b₁ hx1
  have hTn : D.T D.n = T := surfTri_int hZ hinj hpos hN hT _ (hD.1 D.n le_rfl) hx ha hb hab hx2
  have hxn : OnTri Z (D.T D.n) x a b := by rw [hTn]; exact hx
  have hBe := JunData.placed_eq hD hZ hinj hpos hN le_rfl hB hxn
  have hE : Equi s (D.pos s D.n) (D.T D.n) :=
    equi_of_perm3 hP (JunData.equi_pos hD hs D.n le_rfl)
  obtain ⟨α, β, hαβ⟩ := lat_coords_fine hs hk hE (JunData.pos_lat hD hs _ le_rfl _)
    (JunData.pos_lat hD hs _ le_rfl _) (JunData.pos_lat hD hs _ le_rfl _) hWL
  have hlen : c₂.cost = √(refSq s (a - α / k) (b - β / k)) := by
    rw [hc₂, hBe, hαβ, norm_placeOf_sub hE]
  refine ⟨w, α, β, hw, ⟨c₁⟩, ⟨c₂⟩, ?_, ?_⟩
  · exact (dL_le c₂).trans_eq hlen
  · have := dL_le c₁
    linarith

/-- **`d_L` from a grid source is a minimum of finitely many candidates.** Let `Y` contain all
vertices and let `Y a₀` be a grid point of mesh `1 / k`. At an interior point `x` of `T ∈ 𝒯`,
`d_L(Y a₀, x) = d_L(Y a₀, Y j) + |(a, b) − (α, β) / k|_s` for some `j` and integers `α, β`
such that the candidate is valid at `x`. -/
theorem dL_pt_min {M : ℕ} {Y : Fin M → Space} (hYZ : ∀ j, ∃ a, Y a = Z j) {k : ℕ} (hk : 0 < k)
    {a₀ : Fin M} (hY0 : GridPt Z k (Y a₀)) (hY0u : ‖Y a₀‖ = 1)
    {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {x : Space}
    {a b : ℝ} (hx : OnTri Z T x a b) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    ∃ (j : Fin M) (α β : ℤ), Nonempty (Chain Z (surfTri Z) s (Y a₀) (Y j)) ∧
      Nonempty (Chain Z (surfTri Z) s (Y j) x) ∧
      dL Z (surfTri Z) s (Y j) x ≤ √(refSq s (a - α / k) (b - β / k)) ∧
      dL Z (surfTri Z) s (Y a₀) x =
        dL Z (surfTri Z) s (Y a₀) (Y j) + √(refSq s (a - α / k) (b - β / k)) := by
  classical
  have hxu : ‖x‖ = 1 := region_unit (surfTri_weak hZ hinj hpos hN hT).nonDeg ⟨a, b, hx⟩
  obtain ⟨c₀⟩ := surf_chain_nonempty hZ hinj hpos hN hs hY0u hxu
  set R := c₀.cost + 1 with hR
  have hR0 : 0 < R := by have := c₀.cost_nonneg; linarith
  have hbd : ∀ {u v : ℝ}, √(refSq s u v) < R → |u| ≤ 2 * R / s := by
    intro u v h
    have hq : refSq s u v < R ^ 2 := by
      have h0 := Real.sqrt_nonneg (refSq s u v)
      have := Real.sq_sqrt (refSq_nonneg s u v)
      nlinarith
    have hq' : (u * s) ^ 2 ≤ (2 * R) ^ 2 := by
      unfold refSq at hq
      nlinarith [sq_nonneg (u + 2 * v), sq_nonneg s]
    rw [le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul]
    exact abs_le_of_sq_le_sq hq' (by linarith)
  set K : ℕ := ⌈(k : ℝ) * (2 * R / s + 1)⌉₊ with hK
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hint : ∀ {r : ℝ} {α : ℤ}, 0 ≤ r → r ≤ 1 → |r - α / k| ≤ 2 * R / s →
      α ∈ Finset.Icc (-(K : ℤ)) K := by
    intro r α h0 h1 h
    have hc := Nat.le_ceil ((k : ℝ) * (2 * R / s + 1))
    have hB : 0 ≤ 2 * R / s := by positivity
    rw [abs_le] at h
    have e : (α : ℝ) = k * (α / k) := by field_simp
    have l1 := mul_le_mul_of_nonneg_left (show -(2 * R / s + 1) ≤ (α : ℝ) / k by linarith)
      hk0.le
    have l2 := mul_le_mul_of_nonneg_left (show (α : ℝ) / k ≤ 2 * R / s + 1 by linarith)
      hk0.le
    rw [Finset.mem_Icc]
    constructor
    · have : (-(K : ℝ)) ≤ α := by rw [hK, e]; linarith
      exact_mod_cast this
    · have : (α : ℝ) ≤ K := by rw [hK, e]; linarith
      exact_mod_cast this
  let F : Finset (Fin M × ℤ × ℤ) :=
    (Finset.univ ×ˢ (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K)).filter fun e =>
      Nonempty (Chain Z (surfTri Z) s (Y a₀) (Y e.1)) ∧
        Nonempty (Chain Z (surfTri Z) s (Y e.1) x) ∧
        dL Z (surfTri Z) s (Y e.1) x ≤ √(refSq s (a - e.2.1 / k) (b - e.2.2 / k))
  let g : Fin M × ℤ × ℤ → ℝ := fun e =>
    dL Z (surfTri Z) s (Y a₀) (Y e.1) + √(refSq s (a - e.2.1 / k) (b - e.2.2 / k))
  have hmem : ∀ c : Chain Z (surfTri Z) s (Y a₀) x, c.cost < R → ∃ e ∈ F, g e ≤ c.cost := by
    intro c hc
    obtain ⟨w, α, β, hw, h1, h2, h3, h4⟩ :=
      cand_of_chain_pt hZ hinj hpos hN hs hk hY0 hT hx ha hb hab c
    obtain ⟨j, rfl⟩ : ∃ j, w = Y j := by
      rcases hw with rfl | ⟨i, rfl⟩
      · exact ⟨a₀, rfl⟩
      · obtain ⟨j, hj⟩ := hYZ i
        exact ⟨j, hj.symm⟩
    refine ⟨(j, α, β), ?_, h4⟩
    have hd := dL_nonneg (V := Z) (Tri := surfTri Z) (s := s) (Y a₀) (Y j)
    have hsq : √(refSq s (a - α / k) (b - β / k)) < R := by linarith
    have hsq' : √(refSq s (b - β / k) (a - α / k)) < R := by
      rw [show refSq s (b - β / k) (a - α / k) = refSq s (a - α / k) (b - β / k) by
        unfold refSq; ring]
      exact hsq
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨⟨hint ha.le (by linarith) (hbd hsq), hint hb.le (by linarith) (hbd hsq')⟩, h1, h2, h3⟩
  obtain ⟨e₀, he₀, hg₀⟩ := hmem c₀ (by linarith)
  obtain ⟨e, he, hmin⟩ := F.exists_min_image g ⟨e₀, he₀⟩
  have hle : g e ≤ dL Z (surfTri Z) s (Y a₀) x := by
    refine le_csInf ⟨_, c₀, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    by_cases hc : c.cost < R
    · obtain ⟨e', he', hg'⟩ := hmem c hc
      exact (hmin e' he').trans hg'
    · exact (hmin e₀ he₀).trans (hg₀.trans (by linarith))
  simp only [F, Finset.mem_filter] at he
  obtain ⟨-, h1, h2, h3⟩ := he
  refine ⟨e.1, e.2.1, e.2.2, h1, h2, h3, le_antisymm ?_ hle⟩
  exact (dL_triangle h1 h2).trans (add_le_add_right h3 _)

end PtCand

end RouteAGL
end RSZ
