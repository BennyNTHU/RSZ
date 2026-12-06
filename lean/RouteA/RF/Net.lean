import Mathlib
import RouteA.RF.Band
import RouteA.Fiala.Comp

/-!
# Route A, item 8, milestone M8, brick (m5e): the net source of the outer sweep


The sources of the outer sweep are the vertices and the interior grid points of mesh `1/k`
(`netSrc`). The active ones are those off the inside `I` of the polygon `P` (`netW`), with
offset `0`. For `k` large:

* (e1) every active source is off `I` (by definition);
* (e2) `f ≤ a₀` off `I` (`net_cover`): a point `p ∉ I` has `⟪N_θ, p⟫ ≥ 0` for some side `θ`;
  some triangle `T ∋ p` has `⟪N_θ, ·⟫ > 0` somewhere (`exists_pos_tri`); a homothety towards a
  uniform box (`exists_unif_box`, `homo_grid`) gives a grid point off `I` near `p` in `T`;
* (e3) `c(u) ≤ 1` for `u ≥ a₀` (`cls_net`): the complement of `I` on the sphere is connected
  (`isPreconnected_outside`) and the sublevel sets of `f` are closed (`isClosed_subl`);
* (e4) every vertex off `I` has `f ≤ a₀`, so it is swallowed at every level `u > a₀`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec Filter Topology
open scoped ENNReal RealInnerProductSpace

/-! ## 1. Interior grid points -/

section GridInt

/-- Coordinates of mesh `1/k`, strictly inside the triangle. -/
def GCo (k : ℕ) (a b : ℝ) : Prop :=
  (∃ α β : ℤ, a = α / k ∧ b = β / k) ∧ 0 < a ∧ 0 < b ∧ a + b < 1

theorem GCo.swap12 {k : ℕ} (hk : 0 < k) {a b : ℝ} (h : GCo k a b) : GCo k (1 - a - b) b := by
  obtain ⟨⟨α, β, rfl, rfl⟩, ha, hb, hab⟩ := h
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨⟨k - α - β, β, ?_, rfl⟩, by linarith, hb, by linarith⟩
  push_cast; field_simp

theorem GCo.swap23 {k : ℕ} {a b : ℝ} (h : GCo k a b) : GCo k b a := by
  obtain ⟨⟨α, β, rfl, rfl⟩, ha, hb, hab⟩ := h
  exact ⟨⟨β, α, rfl, rfl⟩, hb, ha, by linarith⟩

/-- Grid coordinates in one vertex order give grid coordinates in every other order. -/
theorem gco_perm {ι : Type*} {V : ι → Space} {k : ℕ} (hk : 0 < k) {t t' : ι × ι × ι}
    (h : Perm3 t t') {p : Space} {a b : ℝ} (hp : OnTri V t p a b) (hg : GCo k a b) :
    ∃ a' b', OnTri V t' p a' b' ∧ GCo k a' b' := by
  have s12 : ∀ {x y z : ι}, (∃ a' b', OnTri V (x, y, z) p a' b' ∧ GCo k a' b') →
      ∃ a' b', OnTri V (y, x, z) p a' b' ∧ GCo k a' b' :=
    fun ⟨a', b', h1, h2⟩ => ⟨_, _, onTri_swap12 h1, h2.swap12 hk⟩
  have s23 : ∀ {x y z : ι}, (∃ a' b', OnTri V (x, y, z) p a' b' ∧ GCo k a' b') →
      ∃ a' b', OnTri V (x, z, y) p a' b' ∧ GCo k a' b' :=
    fun ⟨a', b', h1, h2⟩ => ⟨_, _, onTri_swap23 h1, h2.swap23⟩
  obtain ⟨i, j, l⟩ := t
  obtain ⟨x, y, z⟩ := t'
  obtain ⟨hxy, hyz, hxz, hx, hy, hz⟩ := h
  have P0 : ∃ a' b', OnTri V (i, j, l) p a' b' ∧ GCo k a' b' := ⟨a, b, hp, hg⟩
  have P1 := s12 P0
  have P2 := s23 P0
  have P3 := s23 P1
  have P4 := s12 P2
  have P5 := s12 P3
  simp only at hxy hyz hxz hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    | exact P0 | exact P1 | exact P2 | exact P3 | exact P4 | exact P5

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

/-- **An interior grid point of a triangle of `𝒯`** is a grid point, strictly interior to every
exposed triangle containing it. -/
theorem grid_int {k : ℕ} (hk : 0 < k) {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z)
    {p : Space} {a b : ℝ} (hp : OnTri Z T p a b) (hg : GCo k a b) :
    GridPt Z k p ∧ ∀ t : Fin N × Fin N × Fin N,
      strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2 →
      ∀ a' b' : ℝ, OnTri Z t p a' b' → 0 < a' ∧ 0 < b' ∧ a' + b' < 1 := by
  have key : ∀ t : Fin N × Fin N × Fin N,
      strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2 →
      ∀ a' b' : ℝ, OnTri Z t p a' b' → GCo k a' b' := by
    intro t ht a' b' hp'
    obtain ⟨-, -, hsT⟩ := mem_surfTri.mp hT
    obtain ⟨i, j, l⟩ := T
    obtain ⟨x, y, z⟩ := t
    have hsub := generic_interior hZ hinj hpos (has4_fin hN) hsT ht hp hg.2.1 hg.2.2.1 hg.2.2.2
      hp'
    have hwk : WeakExposed Z (x, y, z) :=
      weakExposed_of_triple ((generic_props hZ hinj hpos).2.2.2.2 _ _ _
        (weak_of_strict (generic_props hZ hinj hpos).2.2.1 (has4_fin hN) ht))
    obtain ⟨hxy, hyz, hxz, -⟩ := ht
    have hP : Perm3 (i, j, l) (x, y, z) :=
      ⟨hxy, hyz, hxz, hsub x (by simp), hsub y (by simp), hsub z (by simp)⟩
    obtain ⟨a'', b'', h'', hg''⟩ := gco_perm hk hP hp hg
    obtain ⟨e1, e2⟩ := onTri_unique hZ hwk (hinj.ne hxy) (hinj.ne hxz) (hinj.ne hyz) hp' h''
    rw [e1, e2]; exact hg''
  refine ⟨fun t ht a' b' h => ?_, fun t ht a' b' h => (key t ht a' b' h).2⟩
  exact (key t ht a' b' h).1

end GridInt

/-! ## 2. The net source -/

section Net

variable {N : ℕ} (Z : Fin N → Space)

open Classical in
/-- Interior grid indices `(T, α, β)` of mesh `1/k`. -/
def gIdx (k : ℕ) : Finset ((Fin N × Fin N × Fin N) × ℕ × ℕ) :=
  (surfTri Z ×ˢ (Finset.range k ×ˢ Finset.range k)).filter
    fun g => 0 < g.2.1 ∧ 0 < g.2.2 ∧ g.2.1 + g.2.2 < k

/-- The point of a grid index. -/
def gPt (k : ℕ) (g : (Fin N × Fin N × Fin N) × ℕ × ℕ) : Space :=
  ptT Z g.1 (g.2.1 / k) (g.2.2 / k)

/-- The net: the vertices, then the interior grid points. -/
def netY (k : ℕ) : Fin (N + (gIdx Z k).card) → Space :=
  Fin.append Z fun i => gPt Z k ((gIdx Z k).equivFin.symm i).1

theorem mem_gIdx {k : ℕ} {g : (Fin N × Fin N × Fin N) × ℕ × ℕ} :
    g ∈ gIdx Z k ↔ g.1 ∈ surfTri Z ∧ (g.2.1 < k ∧ g.2.2 < k) ∧
      0 < g.2.1 ∧ 0 < g.2.2 ∧ g.2.1 + g.2.2 < k := by
  classical
  unfold gIdx
  simp [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]

theorem gco_of_gIdx {k : ℕ} {g : (Fin N × Fin N × Fin N) × ℕ × ℕ} (hg : g ∈ gIdx Z k) :
    GCo k (g.2.1 / k) (g.2.2 / k) := by
  obtain ⟨-, -, h1, h2, h3⟩ := (mem_gIdx Z).mp hg
  have hk : (0 : ℝ) < k := by have : 0 < k := by omega
                              exact_mod_cast this
  refine ⟨⟨g.2.1, g.2.2, by push_cast; rfl, by push_cast; rfl⟩, by positivity, by positivity, ?_⟩
  rw [← add_div, div_lt_one hk]
  exact_mod_cast h3

theorem onTri_gPt {k : ℕ} {g : (Fin N × Fin N × Fin N) × ℕ × ℕ} (hg : g ∈ gIdx Z k) :
    OnTri Z g.1 (gPt Z k g) (g.2.1 / k) (g.2.2 / k) := by
  obtain ⟨-, h1, h2, h3⟩ := gco_of_gIdx Z hg
  exact onTri_ptT h1.le h2.le h3.le

variable {Z} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)

/-- **The net source of mesh `1/k`.** -/
def netSrc {k : ℕ} (hk : 0 < k) : Src Z where
  M := N + (gIdx Z k).card
  Y := netY Z k
  k := k
  k_pos := hk
  hasZ := fun j => ⟨Fin.castAdd _ j, by simp [netY]⟩
  vint := fun a => by
    refine Fin.addCases (fun j => ?_) (fun i => ?_) a
    · exact Or.inl ⟨j, by simp [netY]⟩
    · right
      set g := ((gIdx Z k).equivFin.symm i).1
      have hg : g ∈ gIdx Z k := ((gIdx Z k).equivFin.symm i).2
      have hT := ((mem_gIdx Z).mp hg).1
      have hon := onTri_gPt Z hg
      have e : netY Z k (Fin.natAdd N i) = gPt Z k g := by simp [netY, g]
      rw [e]
      obtain ⟨h1, h2⟩ := grid_int hZ hinj hpos hN hk hT hon (gco_of_gIdx Z hg)
      exact ⟨region_unit (surfTri_weak hZ hinj hpos hN hT).nonDeg ⟨_, _, hon⟩, h1, h2⟩

theorem netSrc_Y {k : ℕ} (hk : 0 < k) :
    (netSrc hZ hinj hpos hN hk).Y = netY Z k := rfl

theorem netY_natAdd {k : ℕ} {g : (Fin N × Fin N × Fin N) × ℕ × ℕ} (hg : g ∈ gIdx Z k) :
    netY Z k (Fin.natAdd N ((gIdx Z k).equivFin ⟨g, hg⟩)) = gPt Z k g := by
  simp [netY]

end Net

/-! ## 3. A triangle where a linear form is positive -/

section PosTri

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

/-- **Some triangle through `p` sees `⟪n, ·⟫ > 0`.** If `⟪n, p⟫ ≥ 0` (`n ≠ 0`, `p` unit), then
some `T ∈ 𝒯` contains `p` and has `⟪n, Bary_T⟫ > 0` at some point of the closed simplex. -/
theorem exists_pos_tri {n p : Space} (hn : n ≠ 0) (hp : ‖p‖ = 1) (hnp : 0 ≤ ⟪n, p⟫) :
    ∃ T ∈ surfTri Z, ∃ a b, OnTri Z T p a b ∧
      ∃ a' b', 0 ≤ a' ∧ 0 ≤ b' ∧ a' + b' ≤ 1 ∧ 0 < ⟪n, Bary Z T a' b'⟫ := by
  classical
  by_contra H
  push Not at H
  -- triangles not containing `p` stay away from `p`
  have hfar : ∀ᶠ y in 𝓝 p, ∀ T ∈ surfTri Z, p ∉ region Z T → y ∉ region Z T := by
    rw [Filter.eventually_all_finset]
    intro T hT
    by_cases hpT : p ∈ region Z T
    · exact Filter.Eventually.of_forall fun _ h => absurd hpT h
    · have hc := region_closed Z T (surfTri_weak hZ hinj hpos hN hT).nonDeg
      filter_upwards [hc.isOpen_compl.mem_nhds hpT] with y hy _ using hy
  set q : ℝ → Space := fun ε => ‖p + ε • n‖⁻¹ • (p + ε • n) with hq
  have hq0 : q 0 = p := by simp [hq, hp]
  have hqc : ContinuousAt q 0 := by
    have hne : p + (0 : ℝ) • n ≠ 0 := by
      rw [zero_smul, add_zero]; exact norm_ne_zero_iff.mp (by rw [hp]; norm_num)
    exact ((continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt.inv₀
      (norm_ne_zero_iff.mpr hne)).smul
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hlim : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    rw [← hq0]; exact hqc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε1, hε0⟩ := ((hlim.eventually hfar).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε0
  have hpos' : 0 < ⟪n, p + ε • n⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < ‖n‖ ^ 2 := by have := norm_pos_iff.mpr hn; positivity
    nlinarith
  have hne : p + ε • n ≠ 0 := fun h => by rw [h, inner_zero_right] at hpos'; exact lt_irrefl 0 hpos'
  have hqu : ‖q ε‖ = 1 := by
    simp only [hq, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  obtain ⟨T, hT, a', b', hq'⟩ := surf_cover hZ hinj hpos hN hqu
  have hpT : p ∈ region Z T := by
    by_contra hpT; exact hε1 T hT hpT ⟨a', b', hq'⟩
  obtain ⟨a, b, hpab⟩ := hpT
  have hle := H T hT a b hpab a' b' hq'.1 hq'.2.1 hq'.2.2.1
  -- but `⟪n, q ε⟫ > 0`
  have hBne : Bary Z T a' b' ≠ 0 :=
    (surfTri_weak hZ hinj hpos hN hT).nonDeg a' b' hq'.1 hq'.2.1 hq'.2.2.1
  have hqv : q ε = ‖Bary Z T a' b'‖⁻¹ • Bary Z T a' b' := hq'.2.2.2
  have h1 : ⟪n, q ε⟫ ≤ 0 := by
    rw [hqv, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hle
  have h2 : 0 < ⟪n, q ε⟫ := by
    simp only [hq, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) hpos'
  linarith

end PosTri

/-! ## 4. Boxes where the linear form is positive -/

section Box

variable {N : ℕ} {Z : Fin N → Space}

/-- `⟪n, Bary_T⟫` is affine in the coordinates. -/
theorem inner_Bary_comb (n : Space) (T : Fin N × Fin N × Fin N) (a b a' b' t : ℝ) :
    ⟪n, Bary Z T ((1 - t) * a + t * a') ((1 - t) * b + t * b')⟫ =
      (1 - t) * ⟪n, Bary Z T a b⟫ + t * ⟪n, Bary Z T a' b'⟫ := by
  simp only [inner_Bary]; ring

variable (Z) in
/-- The box of radius `r` about `(c₁, c₂)` is strictly inside the simplex and `⟪n, Bary_T⟫ > 0`
on it. -/
def BoxOK (n : Space) (T : Fin N × Fin N × Fin N) (c₁ c₂ r : ℝ) : Prop :=
  ∀ x y, |x - c₁| ≤ r → |y - c₂| ≤ r → 0 < x ∧ 0 < y ∧ x + y < 1 ∧ 0 < ⟪n, Bary Z T x y⟫

theorem BoxOK.mono {n : Space} {T : Fin N × Fin N × Fin N} {c₁ c₂ r r' : ℝ}
    (h : BoxOK Z n T c₁ c₂ r) (hr : r' ≤ r) : BoxOK Z n T c₁ c₂ r' :=
  fun x y hx hy => h x y (hx.trans hr) (hy.trans hr)

/-- **A box of positivity.** If `⟪n, Bary_T⟫ > 0` at a point of the closed simplex, it is
positive on a box strictly inside the simplex. -/
theorem box_of_pos {n : Space} {T : Fin N × Fin N × Fin N} {a' b' : ℝ} (ha : 0 ≤ a')
    (hb : 0 ≤ b') (hab : a' + b' ≤ 1) (hv : 0 < ⟪n, Bary Z T a' b'⟫) :
    ∃ c₁ c₂ r, 0 < r ∧ BoxOK Z n T c₁ c₂ r := by
  set v := ⟪n, Bary Z T a' b'⟫ with hvd
  set L0 := ⟪n, Z T.1⟫
  set A := ⟪n, Z T.2.1⟫ - L0
  set B := ⟪n, Z T.2.2⟫ - L0
  have hL : ∀ x y, ⟪n, Bary Z T x y⟫ = L0 + x * A + y * B := by
    intro x y; rw [inner_Bary]; ring
  set M := |L0 + 1 / 3 * A + 1 / 3 * B|
  have hM : 0 ≤ M := abs_nonneg _
  set δ := v / (2 * (v + M)) with hδd
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδd, div_le_iff₀ (by positivity)]; nlinarith
  have hδv : δ * (v + M) = v / 2 := by rw [hδd]; field_simp
  set c₁ := (1 - δ) * a' + δ * (1 / 3)
  set c₂ := (1 - δ) * b' + δ * (1 / 3)
  have hc : ⟪n, Bary Z T c₁ c₂⟫ ≥ v / 2 := by
    have e := inner_Bary_comb (Z := Z) n T a' b' (1 / 3) (1 / 3) δ
    rw [e, hL (1 / 3) (1 / 3)]
    have : -M ≤ L0 + 1 / 3 * A + 1 / 3 * B := neg_abs_le _
    nlinarith
  set r := min (δ / 12) (v / (4 * (|A| + |B| + 1))) with hrd
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨c₁, c₂, r, hr0, fun x y hx hy => ?_⟩
  have hr1 : r ≤ δ / 12 := min_le_left _ _
  have hr2 : r ≤ v / (4 * (|A| + |B| + 1)) := min_le_right _ _
  rw [abs_le] at hx hy
  have hc1 : δ / 3 ≤ c₁ := by
    have : 0 ≤ (1 - δ) * a' := by nlinarith
    show δ / 3 ≤ (1 - δ) * a' + δ * (1 / 3); linarith
  have hc2 : δ / 3 ≤ c₂ := by
    have : 0 ≤ (1 - δ) * b' := by nlinarith
    show δ / 3 ≤ (1 - δ) * b' + δ * (1 / 3); linarith
  have hc12 : c₁ + c₂ ≤ 1 - δ / 3 := by
    have : (1 - δ) * (a' + b') ≤ 1 - δ := by nlinarith
    show (1 - δ) * a' + δ * (1 / 3) + ((1 - δ) * b' + δ * (1 / 3)) ≤ 1 - δ / 3; nlinarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hxy : ⟪n, Bary Z T x y⟫ = ⟪n, Bary Z T c₁ c₂⟫ + (x - c₁) * A + (y - c₂) * B := by
    rw [hL, hL]; ring
  have hAB : |x - c₁| * |A| + |y - c₂| * |B| ≤ r * (|A| + |B|) := by
    have h1 : |x - c₁| ≤ r := abs_le.mpr ⟨hx.1, hx.2⟩
    have h2 : |y - c₂| ≤ r := abs_le.mpr ⟨hy.1, hy.2⟩
    nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg (x - c₁), abs_nonneg (y - c₂)]
  have hrAB : r * (|A| + |B|) < v / 2 := by
    have hpos' : 0 < 4 * (|A| + |B| + 1) := by positivity
    have : r * (4 * (|A| + |B| + 1)) ≤ v := by rwa [le_div_iff₀ hpos'] at hr2
    nlinarith [abs_nonneg A, abs_nonneg B]
  have e1 : -(|x - c₁| * |A|) ≤ (x - c₁) * A := by
    rw [← abs_mul]; exact neg_abs_le _
  have e2 : -(|y - c₂| * |B|) ≤ (y - c₂) * B := by
    rw [← abs_mul]; exact neg_abs_le _
  linarith

/-- **Uniform radius over a finite family**, for a property that passes to smaller radii. -/
theorem exists_unif {α : Type*} [DecidableEq α] (S : Finset α) (P : α → ℝ → Prop)
    (hmono : ∀ i r r', 0 < r' → r' ≤ r → P i r → P i r') (h : ∀ i ∈ S, ∃ r > 0, P i r) :
    ∃ r > 0, ∀ i ∈ S, P i r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i S hi ih =>
    obtain ⟨r₁, hr₁, h₁⟩ := h i (Finset.mem_insert_self i S)
    obtain ⟨r₂, hr₂, h₂⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hmono j r₁ _ (lt_min hr₁ hr₂) (min_le_left _ _) h₁
    · exact hmono j r₂ _ (lt_min hr₁ hr₂) (min_le_right _ _) (h₂ j hj)

/-- **A grid point near `(a, b)` in the positive part.** Move `(a, b)` towards the box by the
factor `t`, then round down to the grid `(1/k) ℕ²`. -/
theorem homo_grid {n : Space} {T : Fin N × Fin N × Fin N} {c₁ c₂ r : ℝ}
    (hbox : BoxOK Z n T c₁ c₂ r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hL : 0 ≤ ⟪n, Bary Z T a b⟫) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {k : ℕ} (hk : 0 < k)
    (hkt : 1 / (k : ℝ) ≤ t * r) :
    ∃ α β : ℕ, 0 < α ∧ 0 < β ∧ α + β < k ∧ 0 < ⟪n, Bary Z T (α / k) (β / k)⟫ ∧
      |a - α / k| ≤ t ∧ |b - β / k| ≤ t := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 ≤ r := by
    have : 0 < t * r := (by positivity : (0:ℝ) < 1 / k).trans_le hkt
    exact (pos_of_mul_pos_right this ht.le).le
  obtain ⟨hc1, hc2, -, -⟩ := hbox c₁ c₂ (by simp [hr]) (by simp [hr])
  set q₁ := (1 - t) * a + t * c₁
  set q₂ := (1 - t) * b + t * c₂
  have hq₁ : 0 ≤ q₁ := by have : 0 ≤ (1 - t) * a := by nlinarith
                          nlinarith
  have hq₂ : 0 ≤ q₂ := by have : 0 ≤ (1 - t) * b := by nlinarith
                          nlinarith
  set α := ⌊(k : ℝ) * q₁⌋₊
  set β := ⌊(k : ℝ) * q₂⌋₊
  have hround : ∀ q : ℝ, 0 ≤ q → |(⌊(k : ℝ) * q⌋₊ : ℝ) / k - q| ≤ 1 / k := by
    intro q hq
    have h1 := Nat.floor_le (by positivity : 0 ≤ (k : ℝ) * q)
    have h2 := Nat.lt_floor_add_one ((k : ℝ) * q)
    have e : (⌊(k : ℝ) * q⌋₊ : ℝ) / k - q = ((⌊(k : ℝ) * q⌋₊ : ℝ) - k * q) / k := by
      field_simp
    rw [e, abs_div, abs_of_pos hk0, div_le_div_iff_of_pos_right hk0, abs_le]
    constructor <;> linarith
  set x := (α : ℝ) / k
  set y := (β : ℝ) / k
  set c₁' := c₁ + (x - q₁) / t
  set c₂' := c₂ + (y - q₂) / t
  have hx' : x = (1 - t) * a + t * c₁' := by simp only [c₁', q₁]; field_simp; ring
  have hy' : y = (1 - t) * b + t * c₂' := by simp only [c₂', q₂]; field_simp; ring
  have hd : ∀ (d q : ℝ), |d - q| ≤ 1 / k → |d - q| / t ≤ r := by
    intro d q h
    rw [div_le_iff₀ ht]; linarith
  have hb1 : |c₁' - c₁| ≤ r := by
    simp only [c₁', add_sub_cancel_left, abs_div, abs_of_pos ht]; exact hd _ _ (hround q₁ hq₁)
  have hb2 : |c₂' - c₂| ≤ r := by
    simp only [c₂', add_sub_cancel_left, abs_div, abs_of_pos ht]; exact hd _ _ (hround q₂ hq₂)
  obtain ⟨p1, p2, p3, p4⟩ := hbox c₁' c₂' hb1 hb2
  have hxpos : 0 < x := by rw [hx']; nlinarith
  have hypos : 0 < y := by rw [hy']; nlinarith
  have hxy1 : x + y < 1 := by
    rw [hx', hy']
    have : (1 - t) * (a + b) ≤ 1 - t := by nlinarith
    nlinarith
  refine ⟨α, β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < α := by
      have := hxpos; simp only [x] at this
      exact (div_pos_iff_of_pos_right hk0).mp this
    exact_mod_cast this
  · have : (0 : ℝ) < β := by
      have := hypos; simp only [y] at this
      exact (div_pos_iff_of_pos_right hk0).mp this
    exact_mod_cast this
  · have : ((α : ℝ) + β) / k < 1 := by rw [add_div]; exact hxy1
    rw [div_lt_one hk0] at this
    exact_mod_cast this
  · show 0 < ⟪n, Bary Z T x y⟫
    rw [hx', hy', inner_Bary_comb]
    have : 0 ≤ (1 - t) * ⟪n, Bary Z T a b⟫ := mul_nonneg (by linarith) hL
    nlinarith
  · show |a - x| ≤ t
    rw [hx', show a - ((1 - t) * a + t * c₁') = t * (a - c₁') by ring, abs_mul, abs_of_pos ht]
    have : |a - c₁'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  · show |b - y| ≤ t
    rw [hy', show b - ((1 - t) * b + t * c₂') = t * (b - c₂') by ring, abs_mul, abs_of_pos ht]
    have : |b - c₂'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith

end Box

/-! ## 5. (e2): `f ≤ a₀` off `I` -/

section Cover

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
  {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
include hZ hinj hpos hN hs

/-- **(e2): a grid point off `I` near every point off `I`.** For every `a₀ > 0` there is a mesh
`1/k` such that every unit vector `p ∉ I` is within `d_L`-distance `a₀` of an interior grid point
off `I`. -/
theorem net_cover {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : Space, ‖p‖ = 1 → p ∉ Inside P →
      ∃ g ∈ gIdx Z k, gPt Z k g ∉ Inside P ∧ dL Z (surfTri Z) s (gPt Z k g) p ≤ a₀ := by
  classical
  obtain ⟨r₀, hr₀, hbox⟩ := exists_unif (surfTri Z ×ˢ P.Θ)
    (fun i r => (∃ a' b', 0 ≤ a' ∧ 0 ≤ b' ∧ a' + b' ≤ 1 ∧ 0 < ⟪sideN P i.2, Bary Z i.1 a' b'⟫) →
      ∃ c₁ c₂, BoxOK Z (sideN P i.2) i.1 c₁ c₂ r)
    (fun i r r' _ hr' h hex => by
      obtain ⟨c₁, c₂, hc⟩ := h hex; exact ⟨c₁, c₂, hc.mono hr'⟩)
    (fun i _ => by
      by_cases hex : ∃ a' b', 0 ≤ a' ∧ 0 ≤ b' ∧ a' + b' ≤ 1 ∧
          0 < ⟪sideN P i.2, Bary Z i.1 a' b'⟫
      · obtain ⟨a', b', h1, h2, h3, h4⟩ := hex
        obtain ⟨c₁, c₂, r, hr, hb⟩ := box_of_pos h1 h2 h3 h4
        exact ⟨r, hr, fun _ => ⟨c₁, c₂, hb⟩⟩
      · exact ⟨1, one_pos, fun h => absurd h hex⟩)
  set t := min 1 (a₀ / (2 * s)) with htd
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ a₀ / (2 * s) := min_le_right _ _
  set k := ⌈1 / (t * r₀)⌉₊ + 1 with hkd
  have hk : 0 < k := Nat.succ_pos _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkt : 1 / (k : ℝ) ≤ t * r₀ := by
    have h1 : 1 / (t * r₀) ≤ k := by
      rw [hkd]; push_cast; linarith [Nat.le_ceil (1 / (t * r₀))]
    rw [div_le_iff₀ hk0]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  refine ⟨k, hk, fun p hp hpI => ?_⟩
  simp only [Inside, Set.mem_setOf_eq, not_forall, not_lt] at hpI
  obtain ⟨θ, hθ, hnp⟩ := hpI
  obtain ⟨T, hT, a, b, hpab, a', b', h1, h2, h3, h4⟩ :=
    exists_pos_tri hZ hinj hpos hN (sideN_ne P θ) hp hnp
  obtain ⟨c₁, c₂, hb⟩ := hbox (T, θ) (Finset.mem_product.mpr ⟨hT, hθ⟩) ⟨a', b', h1, h2, h3, h4⟩
  have hBpos : 0 < ‖Bary Z T a b‖ :=
    norm_pos_iff.mpr ((surfTri_weak hZ hinj hpos hN hT).nonDeg a b hpab.1 hpab.2.1 hpab.2.2.1)
  have hL : 0 ≤ ⟪sideN P θ, Bary Z T a b⟫ := by
    have e : p = ‖Bary Z T a b‖⁻¹ • Bary Z T a b := hpab.2.2.2
    rw [e, real_inner_smul_right] at hnp
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hBpos)).mp hnp
  obtain ⟨α, β, hα, hβ, hαβ, hpos', hda, hdb⟩ :=
    homo_grid hb hpab.1 hpab.2.1 hpab.2.2.1 hL ht0 ht1 hk hkt
  have hg : (T, α, β) ∈ gIdx Z k :=
    (mem_gIdx Z).mpr ⟨hT, ⟨show α < k by omega, show β < k by omega⟩, hα, hβ, hαβ⟩
  refine ⟨(T, α, β), hg, ?_, ?_⟩
  · intro hI
    have hneg := hI θ hθ
    have hon := onTri_gPt Z hg
    have e : gPt Z k (T, α, β) = ‖Bary Z T (α / k) (β / k)‖⁻¹ • Bary Z T (α / k) (β / k) :=
      hon.2.2.2
    rw [e, real_inner_smul_right] at hneg
    have hB' : 0 < ‖Bary Z T (α / k) (β / k)‖ :=
      norm_pos_iff.mpr ((surfTri_weak hZ hinj hpos hN hT).nonDeg _ _ hon.1 hon.2.1 hon.2.2.1)
    have : 0 < ‖Bary Z T (α / k) (β / k)‖⁻¹ * ⟪sideN P θ, Bary Z T (α / k) (β / k)⟫ :=
      mul_pos (inv_pos.mpr hB') hpos'
    linarith
  · have hstep : Step Z s T (gPt Z k (T, α, β)) p
        √(refSq s ((α : ℝ) / k - a) ((β : ℝ) / k - b)) :=
      ⟨_, _, _, _, onTri_gPt Z hg, hpab, rfl⟩
    refine (dL_le_step hT hstep).trans ?_
    have hda' : |(α : ℝ) / k - a| ≤ t := by rw [abs_sub_comm]; exact hda
    have hdb' : |(β : ℝ) / k - b| ≤ t := by rw [abs_sub_comm]; exact hdb
    have hsq : refSq s ((α : ℝ) / k - a) ((β : ℝ) / k - b) ≤ a₀ ^ 2 := by
      unfold refSq
      set u := (α : ℝ) / k - a
      set w := (β : ℝ) / k - b
      have hu2 : u ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hda' 2
      have hw2 : w ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdb' 2
      have huw : u * w ≤ t ^ 2 := by
        have h := mul_le_mul hda' hdb' (abs_nonneg _) ht0.le
        rw [← abs_mul] at h
        nlinarith [le_abs_self (u * w)]
      have hst : 2 * s * t ≤ a₀ := by rw [le_div_iff₀ (by positivity)] at ht2; linarith
      have : s ^ 2 * (u ^ 2 + u * w + w ^ 2) ≤ s ^ 2 * (3 * t ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : (2 * s * t) ^ 2 ≤ a₀ ^ 2 := pow_le_pow_left₀ (by positivity) hst 2
      nlinarith [sq_nonneg (s * t)]
    calc √(refSq s ((α : ℝ) / k - a) ((β : ℝ) / k - b)) ≤ √(a₀ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = a₀ := Real.sqrt_sq ha₀.le

end Cover

/-! ## 6. (e3): `c(u) ≤ 1` -/

section Conn

variable {N : ℕ} {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)

/-- The unit vectors off `I`. -/
def outsideF : Set Space := {p | ‖p‖ = 1 ∧ p ∉ Inside P}

/-- **The complement of `I` on the sphere is connected**, given a unit vector `o` positive for
every side normal: each closed hemisphere `⟪N_θ, ·⟫ ≥ 0` is joined to `o` by a normalized
segment. -/
theorem isPreconnected_outside {o : Space} (ho : ‖o‖ = 1)
    (hI : ∀ θ ∈ P.Θ, 0 < ⟪sideN P θ, o⟫) : IsPreconnected (outsideF P) := by
  refine isPreconnected_of_forall o fun y hy => ?_
  obtain ⟨hyu, hyI⟩ := hy
  simp only [Inside, Set.mem_setOf_eq, not_forall, not_lt] at hyI
  obtain ⟨θ, hθ, hny⟩ := hyI
  set n := sideN P θ
  set v : ℝ → Space := fun τ => (1 - τ) • y + τ • o with hv
  have hvc : Continuous v := by fun_prop
  have hnv : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ ⟪n, v τ⟫ := by
    intro τ hτ
    simp only [hv, inner_add_right, real_inner_smul_right]
    have := hI θ hθ
    nlinarith [hτ.1, hτ.2]
  have hv0 : ∀ τ ∈ Icc (0 : ℝ) 1, v τ ≠ 0 := by
    intro τ hτ h
    rcases eq_or_lt_of_le hτ.1 with h0 | h0
    · subst h0; simp only [hv, sub_zero, one_smul, zero_smul, add_zero] at h
      rw [h, norm_zero] at hyu; exact zero_ne_one hyu
    · have : 0 < ⟪n, v τ⟫ := by
        simp only [hv, inner_add_right, real_inner_smul_right]
        have := hI θ hθ
        nlinarith [hτ.2]
      rw [h, inner_zero_right] at this; exact lt_irrefl 0 this
  set γ : ℝ → Space := fun τ => ‖v τ‖⁻¹ • v τ with hγ
  have hγc : ContinuousOn γ (Icc 0 1) :=
    (hvc.norm.continuousOn.inv₀ fun τ hτ => norm_ne_zero_iff.mpr (hv0 τ hτ)).smul
      hvc.continuousOn
  have hunit : ∀ v : Space, v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun v hv0 => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  refine ⟨γ '' Icc 0 1, ?_, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩,
    isPreconnected_Icc.image γ hγc⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨hunit _ (hv0 τ hτ), fun hin => ?_⟩
    have h1 := hin θ hθ
    simp only [hγ, real_inner_smul_right] at h1
    have := mul_nonneg (inv_nonneg.mpr (norm_nonneg (v τ))) (hnv τ hτ)
    linarith
  · simp [hγ, hv, ho]
  · simp [hγ, hv, hyu]

variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

omit P in
/-- **Sublevel sets of `f` are closed**: they are the finite unions of the closed pieces `𝒦_u`. -/
theorem isClosed_subl (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty)
    (oW : Fin Sr.M → NNReal) (u : ℝ) :
    IsClosed {x : Space | ‖x‖ = 1 ∧ fW Z s Sr W hW oW x ≤ u} := by
  have e : {x : Space | ‖x‖ = 1 ∧ fW Z s Sr W hW oW x ≤ u} = ⋃ p, Kg Z s Sr W hW oW u p := by
    ext x
    constructor
    · rintro ⟨hx, hf⟩
      exact mem_iUnion.mpr (mem_some_Kg hZ hinj hpos hN hs hx hf)
    · intro hx
      obtain ⟨⟨T, i⟩, hp⟩ := mem_iUnion.mp hx
      refine ⟨unit_of_Kg hZ hinj hpos hN hs hp, ?_⟩
      obtain ⟨-, z, -, -, hFz, rfl⟩ := mem_Kg hZ hinj hpos hN hs hp
      exact hFz
  rw [e]
  exact isClosed_iUnion_of_finite fun p => isClosed_Kg hZ hinj hpos hN hs p

omit P in
/-- `d_L` is symmetric (reversed chains). -/
theorem dL_le_rev {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dL Z (surfTri Z) s x y ≤ dL Z (surfTri Z) s y x := by
  obtain ⟨c₀⟩ := surf_chain_nonempty hZ hinj hpos hN hs hy hx
  refine le_csInf ⟨_, c₀, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩
  exact (dL_le c.reverse).trans_eq (Chain.reverse_cost c)

/-- **(e3): one class.** If the active sources are off `I`, `f ≤ a₀` off `I` (zero offsets),
and the complement of `I` is connected, then `c(u) ≤ 1` for `u ≥ a₀`. -/
theorem cls_le_one_net (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty) {a₀ u : ℝ}
    (ha₀ : 0 ≤ a₀) (hu : a₀ ≤ u) (hpre : IsPreconnected (outsideF P))
    (hsrc : ∀ j ∈ W, Sr.Y j ∉ Inside P)
    (hcov : ∀ p : Space, ‖p‖ = 1 → p ∉ Inside P → fW Z s Sr W hW 0 p ≤ a₀) :
    cls Z s Sr W 0 u ≤ 1 := by
  classical
  unfold cls b0P
  set r := fun a b : {i // SrcRelLe Z s Sr W 0 u i i} => SrcRelLe Z s Sr W 0 u a b with hr
  haveI : Finite (Quot r) := Finite.of_surjective _ Quot.mk_surjective
  rw [Finite.card_le_one_iff_subsingleton]
  have hu0 : 0 ≤ u := ha₀.trans hu
  have hrefl : ∀ c (hc : c ∈ W), SrcRelLe Z s Sr W 0 u ⟨c, hc⟩ ⟨c, hc⟩ := by
    intro c hc
    show ((0 : Fin Sr.M → NNReal) c : ℝ) + (0 : Fin Sr.M → NNReal) c +
      dL Z (surfTri Z) s (Sr.Y c) (Sr.Y c) ≤ 2 * u
    rw [dL_self']; simp; linarith
  constructor
  intro x y
  induction x using Quot.ind with | mk a => ?_
  induction y using Quot.ind with | mk b => ?_
  apply Quot.eqvGen_sound
  by_contra hab
  set C : Fin Sr.M → Prop := fun c => ∃ hc : c ∈ W, Relation.EqvGen r a ⟨⟨c, hc⟩, hrefl c hc⟩
  have hCa : C a.1.1 := ⟨a.1.2, Relation.EqvGen.refl _⟩
  have hCb : ¬ C b.1.1 := by
    rintro ⟨hb, h⟩; exact hab h
  set A := W.filter C
  set B := W.filter fun c => ¬ C c
  have hA : A.Nonempty := ⟨a.1.1, Finset.mem_filter.mpr ⟨a.1.2, hCa⟩⟩
  have hB : B.Nonempty := ⟨b.1.1, Finset.mem_filter.mpr ⟨b.1.2, hCb⟩⟩
  set FA := {x : Space | ‖x‖ = 1 ∧ fW Z s Sr A hA 0 x ≤ a₀}
  set FB := {x : Space | ‖x‖ = 1 ∧ fW Z s Sr B hB 0 x ≤ a₀}
  have hfW : ∀ (V : Finset (Fin Sr.M)) (hV : V.Nonempty) (x : Space),
      ∃ j ∈ V, fW Z s Sr V hV 0 x = dL Z (surfTri Z) s (Sr.Y j) x := by
    intro V hV x
    obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_inf' hV
      (fun j => ((0 : Fin Sr.M → NNReal) j : ℝ) + dL Z (surfTri Z) s (Sr.Y j) x)
    refine ⟨j, hj, ?_⟩
    have : fW Z s Sr V hV 0 x = ((0 : Fin Sr.M → NNReal) j : ℝ) +
      dL Z (surfTri Z) s (Sr.Y j) x := e
    rw [this]; simp
  have hle : ∀ (V : Finset (Fin Sr.M)) (hV : V.Nonempty) (x : Space) (j : Fin Sr.M), j ∈ V →
      fW Z s Sr V hV 0 x ≤ dL Z (surfTri Z) s (Sr.Y j) x := by
    intro V hV x j hj
    refine (Finset.inf'_le _ hj).trans ?_
    simp
  have hsub : outsideF P ⊆ FA ∪ FB := by
    rintro p ⟨hp, hpI⟩
    obtain ⟨j, hj, e⟩ := hfW W hW p
    have hd : dL Z (surfTri Z) s (Sr.Y j) p ≤ a₀ := e ▸ hcov p hp hpI
    by_cases hCj : C j
    · exact Or.inl ⟨hp, (hle A hA p j (Finset.mem_filter.mpr ⟨hj, hCj⟩)).trans hd⟩
    · exact Or.inr ⟨hp, (hle B hB p j (Finset.mem_filter.mpr ⟨hj, hCj⟩)).trans hd⟩
  have hdisj : outsideF P ∩ (FA ∩ FB) = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨hp, hpA⟩ ⟨-, hpB⟩
    obtain ⟨j₁, hj₁, e₁⟩ := hfW A hA p
    obtain ⟨j₂, hj₂, e₂⟩ := hfW B hB p
    obtain ⟨hj₁W, hC₁⟩ := Finset.mem_filter.mp hj₁
    obtain ⟨hj₂W, hC₂⟩ := Finset.mem_filter.mp hj₂
    have hy₁ := Sr.unit hZ j₁
    have hy₂ := Sr.unit hZ j₂
    have hd : dL Z (surfTri Z) s (Sr.Y j₁) (Sr.Y j₂) ≤ 2 * u := by
      have t1 := dL_triangle (surf_chain_nonempty hZ hinj hpos hN hs hy₁ hp)
        (surf_chain_nonempty hZ hinj hpos hN hs hp hy₂)
      have t2 := dL_le_rev hZ hinj hpos hN hs hp hy₂
      rw [← e₁] at t1; rw [← e₂] at t2
      linarith
    apply hC₂
    obtain ⟨hc₁, h₁⟩ := hC₁
    refine ⟨hj₂W, h₁.trans _ _ _ (Relation.EqvGen.rel _ _ ?_)⟩
    show ((0 : Fin Sr.M → NNReal) j₁ : ℝ) + (0 : Fin Sr.M → NNReal) j₂ +
      dL Z (surfTri Z) s (Sr.Y j₁) (Sr.Y j₂) ≤ 2 * u
    simpa using hd
  have hcl := (isPreconnected_iff_subset_of_disjoint_closed.mp hpre) FA FB
    (by simpa [FA] using isClosed_subl hZ hinj hpos hN hs Sr A hA 0 a₀)
    (by simpa [FB] using isClosed_subl hZ hinj hpos hN hs Sr B hB 0 a₀) hsub hdisj
  have hmem : ∀ c ∈ W, Sr.Y c ∈ outsideF P := fun c hc => ⟨Sr.unit hZ c, hsrc c hc⟩
  have hzero : ∀ (V : Finset (Fin Sr.M)) (hV : V.Nonempty) (c : Fin Sr.M), c ∈ V →
      fW Z s Sr V hV 0 (Sr.Y c) ≤ a₀ := fun V hV c hc =>
    (hle V hV _ c hc).trans (by rw [dL_self']; exact ha₀)
  have hAm : a.1.1 ∈ A := Finset.mem_filter.mpr ⟨a.1.2, hCa⟩
  have hBm : b.1.1 ∈ B := Finset.mem_filter.mpr ⟨b.1.2, hCb⟩
  rcases hcl with h | h
  · have h1 := h (hmem _ b.1.2)
    have : Sr.Y b.1.1 ∈ outsideF P ∩ (FA ∩ FB) :=
      ⟨hmem _ b.1.2, h1, ⟨Sr.unit hZ _, hzero B hB _ hBm⟩⟩
    rw [hdisj] at this; exact this
  · have h1 := h (hmem _ a.1.2)
    have : Sr.Y a.1.1 ∈ outsideF P ∩ (FA ∩ FB) :=
      ⟨hmem _ a.1.2, ⟨Sr.unit hZ _, hzero A hA _ hAm⟩, h1⟩
    rw [hdisj] at this; exact this

end Conn

/-! ## 7. Brick (m5e) -/

section Main

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
  {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
include hZ hinj hpos hN hs

/-- **Brick (m5e): the net source.** If `x₀` (a unit vector) is inside `P`, then for every
`a₀ > 0` there are sources `Sr` and active sources `W` (offset `0`) such that the active
sources are off `I`, `f ≤ a₀` off `I`, and `c(u) ≤ 1` for every `u ≥ a₀`. These are the
hypotheses of `lam_le_len`, and the connectedness input of the outer Fiala inequality. -/
theorem exists_net (hx₀ : ‖x₀‖ = 1) (hin : ∀ θ ∈ P.Θ, ⟪sideN P θ, x₀⟫ < 0) {a₀ : ℝ}
    (ha₀ : 0 < a₀) :
    ∃ (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty),
      (∀ j ∈ W, Sr.Y j ∉ Inside P) ∧
      (∀ p : Space, ‖p‖ = 1 → p ∉ Inside P → fW Z s Sr W hW 0 p ≤ a₀) ∧
      (∀ u, a₀ ≤ u → cls Z s Sr W 0 u ≤ 1) := by
  classical
  obtain ⟨k, hk, hcov⟩ := net_cover hZ hinj hpos hN hs P ha₀
  set Sr := netSrc hZ hinj hpos hN hk
  set W : Finset (Fin Sr.M) := Finset.univ.filter fun j => Sr.Y j ∉ Inside P
  have hidx : ∀ g (hg : g ∈ gIdx Z k), gPt Z k g ∉ Inside P →
      Fin.natAdd N ((gIdx Z k).equivFin ⟨g, hg⟩) ∈ W ∧
        Sr.Y (Fin.natAdd N ((gIdx Z k).equivFin ⟨g, hg⟩)) = gPt Z k g := by
    intro g hg hgI
    have e : Sr.Y (Fin.natAdd N ((gIdx Z k).equivFin ⟨g, hg⟩)) = gPt Z k g :=
      netY_natAdd hg
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e]; exact hgI⟩, e⟩
  have hout0 : -x₀ ∉ Inside P := fun h => by
    have := h 0 P.zero_mem
    rw [inner_neg_right] at this
    linarith [hin 0 P.zero_mem]
  have hu0 : ‖-x₀‖ = 1 := by rw [norm_neg, hx₀]
  obtain ⟨g₀, hg₀, hg₀I, -⟩ := hcov (-x₀) hu0 hout0
  have hW : W.Nonempty := ⟨_, (hidx g₀ hg₀ hg₀I).1⟩
  have hsrc : ∀ j ∈ W, Sr.Y j ∉ Inside P := fun j hj => (Finset.mem_filter.mp hj).2
  have hf : ∀ p : Space, ‖p‖ = 1 → p ∉ Inside P → fW Z s Sr W hW 0 p ≤ a₀ := by
    intro p hp hpI
    obtain ⟨g, hg, hgI, hd⟩ := hcov p hp hpI
    obtain ⟨hj, e⟩ := hidx g hg hgI
    refine (Finset.inf'_le _ hj).trans ?_
    show ((0 : Fin Sr.M → NNReal) _ : ℝ) + dL Z (surfTri Z) s (Sr.Y _) p ≤ a₀
    rw [e]
    have h0 : ((0 : Fin Sr.M → NNReal) (Fin.natAdd N ((gIdx Z k).equivFin ⟨g, hg⟩)) : ℝ) = 0 :=
      rfl
    rw [h0, zero_add]; exact hd
  have hpre := isPreconnected_outside P hu0 fun θ hθ => by
    rw [inner_neg_right]; linarith [hin θ hθ]
  exact ⟨Sr, W, hW, hsrc, hf, fun u hu =>
    cls_le_one_net P hZ hinj hpos hN hs Sr W hW ha₀.le hu hpre hsrc hf⟩

end Main

end RouteAGL
end RSZ
