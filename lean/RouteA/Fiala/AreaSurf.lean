import Mathlib
import RouteA.Surface.PtCand
import RouteA.Fiala.Area

/-!
# Route A, item 8, milestone M7a: area ≤ ∫Λ on each triangle of `𝒯` (inner sweep)


Sources (brick (m5a)): a source family `S : Src Z` (points `S.Y a`, each a vertex or a unit
point on the fine grid `(1/S.k)`-lattice of every exposed triangle, interior to them), a nonempty
set `W` of source indices with offsets `o_a ≥ 0`, `f = min_{a ∈ W} (o_a + d_L(S.Y a, ·))` (`fW`).
The vertex case is `Src.self Z`. Offsets (brick (j2)) let the source be a union of `g_L`-balls
at level `C`. The inner sweep uses `o = 0`. A triangle `T ∈ 𝒯` is charted by
`z = flatPos s a b` (`a, b` its coordinates); `Topen s` is the open flat triangle and `Ftri` is
`f` read in this chart.

* `fW_lip` : `f` is `1`-Lipschitz in the flat chart, so `Ftri` is measurable.
* `cover_tri` : below level `t`, `Ftri` agrees at each point with one of the finitely many
  candidates `fW(S.Y a) + |z − flatPos s (α/k) (β/k)|`, `|α|, |β| ≤ k(2t/s + 1)` (`candT`), by
  `dL_pt_min`.
* `area_tri_le` : `area {z ∈ Topen : Ftri z < t} ≤ Σ_{g ∈ candT} ∫_0^t (u − d_g)|arc_g(u)| du`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory ChandlerSpec
open scoped ENNReal RealInnerProductSpace

section Chart

/-- Second flat coordinate of `z = s (a + b ω)`. -/
def coB (s : ℝ) (z : ℂ) : ℝ := 2 * z.im / (s * √3)

/-- First flat coordinate of `z = s (a + b ω)`. -/
def coA (s : ℝ) (z : ℂ) : ℝ := z.re / s - coB s z / 2

theorem flatPos_co {s : ℝ} (hs : s ≠ 0) (z : ℂ) : flatPos s (coA s z) (coB s z) = z := by
  have h3 : √3 ≠ 0 := by positivity
  apply Complex.ext <;>
    simp only [flatPos, flatVec, coA, coB, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im] <;> field_simp <;> ring

theorem continuous_coA (s : ℝ) : Continuous (coA s) := by unfold coA coB; fun_prop
theorem continuous_coB (s : ℝ) : Continuous (coB s) := by unfold coB; fun_prop

/-- The open flat triangle. -/
def Topen (s : ℝ) : Set ℂ := {z | 0 < coA s z ∧ 0 < coB s z ∧ coA s z + coB s z < 1}

theorem measurableSet_Topen (s : ℝ) : MeasurableSet (Topen s) := by
  have hA := (continuous_coA s).measurable
  have hB := (continuous_coB s).measurable
  exact (measurableSet_lt measurable_const hA).inter ((measurableSet_lt measurable_const hB).inter
    (measurableSet_lt (hA.add hB) measurable_const))

/-- A candidate of norm below `R` has small coordinate difference. -/
theorem refSq_bound {s R u v : ℝ} (hs : 0 < s) (h : √(refSq s u v) < R) : |u| ≤ 2 * R / s := by
  have hR : 0 < R := lt_of_le_of_lt (Real.sqrt_nonneg _) h
  have hq : refSq s u v < R ^ 2 := by
    have h0 := Real.sqrt_nonneg (refSq s u v)
    have := Real.sq_sqrt (refSq_nonneg s u v)
    nlinarith
  have hq' : (u * s) ^ 2 ≤ (2 * R) ^ 2 := by
    unfold refSq at hq
    nlinarith [sq_nonneg (u + 2 * v), sq_nonneg s]
  rw [le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul]
  exact abs_le_of_sq_le_sq hq' (by linarith)

theorem int_mem_Icc {r R s : ℝ} {α : ℤ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (h : |r - α| ≤ 2 * R / s) :
    α ∈ Finset.Icc (-((⌈2 * R / s⌉₊ + 1 : ℕ) : ℤ)) ((⌈2 * R / s⌉₊ + 1 : ℕ) : ℤ) := by
  have hc := Nat.le_ceil (2 * R / s)
  rw [abs_le] at h
  rw [Finset.mem_Icc]
  constructor
  · have : (-((⌈2 * R / s⌉₊ + 1 : ℕ) : ℝ)) ≤ α := by push_cast; linarith
    exact_mod_cast this
  · have : (α : ℝ) ≤ ((⌈2 * R / s⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

end Chart

section Surf

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

variable (Z s) in
/-- The distance from a nonempty set `W` of vertices. -/
def fW (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (x : Space) :
    ℝ :=
  W.inf' hW fun j => (oW j : ℝ) + dL Z (surfTri Z) s (S.Y j) x

/-- The point of `T` with coordinates `(a, b)`. -/
def ptT (Z : Fin N → Space) (T : Fin N × Fin N × Fin N) (a b : ℝ) : Space :=
  ‖Bary Z T a b‖⁻¹ • Bary Z T a b

open Classical in
variable (Z s) in
/-- `f` read in the flat chart of `T`, extended by `0` off the open triangle. -/
def Ftri (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N) :
    ℂ → ℝ :=
  (Topen s).piecewise (fun z => fW Z s S W hW oW (ptT Z T (coA s z) (coB s z))) 0

theorem fW_nonneg (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (x :
    Space) : 0 ≤ fW
    Z s S W hW oW x :=
  (Finset.le_inf'_iff _ _).mpr fun j _ => add_nonneg (oW j).2 (dL_nonneg _ _)

include hZ hinj hpos hN hs

theorem fW_le (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {x y :
    Space} (hx : ‖x‖
    = 1)
    (hy : ‖y‖ = 1) : fW Z s S W hW oW y ≤ fW Z s S W hW oW x + dL Z (surfTri Z) s x y := by
  obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_inf' hW
    fun j => (oW j : ℝ) + dL Z (surfTri Z) s (S.Y j) x
  unfold fW
  rw [e, add_assoc]
  exact (Finset.inf'_le _ hk).trans (add_le_add_right (dL_triangle
    (surf_chain_nonempty hZ hinj hpos hN hs (S.unit hZ k) hx)
    (surf_chain_nonempty hZ hinj hpos hN hs hx hy)) _)

omit hZ hinj hpos hN hs in
theorem onTri_ptT {T : Fin N × Fin N × Fin N} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : OnTri Z T (ptT Z T a b) a b := ⟨ha, hb, hab, rfl⟩

/-- `f` is `1`-Lipschitz in the flat chart of a triangle. -/
theorem fW_lip (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) : LipschitzOnWith 1
      (fun z => fW Z s S W hW oW (ptT Z T (coA s z) (coB s z))) (Topen s) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  have hnd := (surfTri_weak hZ hinj hpos hN hT).nonDeg
  have hon : ∀ w ∈ Topen s, OnTri Z T (ptT Z T (coA s w) (coB s w)) (coA s w) (coB s w) :=
    fun w ⟨h1, h2, h3⟩ => onTri_ptT h1.le h2.le h3.le
  have hu : ∀ w ∈ Topen s, ‖ptT Z T (coA s w) (coB s w)‖ = 1 :=
    fun w hw => region_unit hnd ⟨_, _, hon w hw⟩
  have hd : ∀ w ∈ Topen s, ∀ w' ∈ Topen s,
      dL Z (surfTri Z) s (ptT Z T (coA s w) (coB s w)) (ptT Z T (coA s w') (coB s w')) ≤
        dist w w' := by
    intro w hw w' hw'
    refine (dL_le_step hT ⟨_, _, _, _, hon w hw, hon w' hw', rfl⟩).trans_eq ?_
    rw [← norm_flatPos_sub, flatPos_co hs.ne', flatPos_co hs.ne', dist_eq_norm]
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · have := fW_le hZ hinj hpos hN hs S W hW oW (hu z hz) (hu z' hz')
    have := hd z hz z' hz'
    linarith
  · have := fW_le hZ hinj hpos hN hs S W hW oW (hu z' hz') (hu z hz)
    have := hd z' hz' z hz
    rw [dist_comm] at this
    linarith

theorem measurable_Ftri (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) {T : Fin N ×
    Fin N × Fin N}
    (hT : T ∈ surfTri Z) : Measurable (Ftri Z s S W hW oW T) := by
  classical
  exact (fW_lip hZ hinj hpos hN hs S W hW oW hT).continuousOn.measurable_piecewise
    continuousOn_const (measurableSet_Topen s)

variable (Z s) in
/-- The finite set of candidates `(centre, offset)` on a triangle below level `t`. -/
def candT (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (t : ℝ) :
    Finset (ℂ × ℝ) :=
  (Finset.univ ×ˢ (fbx s S.k t ×ˢ fbx s S.k t)).image
    fun e : Fin S.M × ℤ × ℤ => (flatPos s (e.2.1 / S.k) (e.2.2 / S.k), fW Z s S W hW oW (S.Y e.1))

/-- **Cover by candidates.** Below level `t`, `f` agrees in the chart of `T` with a candidate. -/
theorem cover_tri (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) (t : ℝ) :
    ∀ z ∈ Topen s, Ftri Z s S W hW oW T z < t →
      ∃ g ∈ candT Z s S W hW oW t, Ftri Z s S W hW oW T z = g.2 + ‖z - g.1‖ := by
  classical
  intro z hz hzt
  obtain ⟨ha, hb, hab⟩ := hz
  set a := coA s z
  set b := coB s z
  set x := ptT Z T a b with hxdef
  have hx : OnTri Z T x a b := onTri_ptT ha.le hb.le hab.le
  have hxu : ‖x‖ = 1 := region_unit (surfTri_weak hZ hinj hpos hN hT).nonDeg ⟨a, b, hx⟩
  have hF : Ftri Z s S W hW oW T z = fW Z s S W hW oW x := by
    simp only [Ftri, Set.piecewise, show z ∈ Topen s from ⟨ha, hb, hab⟩, if_true]
    rfl
  rw [hF] at hzt ⊢
  obtain ⟨j₀, hj₀, e₀⟩ := Finset.exists_mem_eq_inf' hW
    fun j => (oW j : ℝ) + dL Z (surfTri Z) s (S.Y j) x
  obtain ⟨j, α, β, -, h2, h3, h4⟩ := dL_pt_min hZ hinj hpos hN hs S.hasZ S.k_pos (S.grid hZ hinj
      hpos hN j₀)
    (S.unit hZ j₀) hT hx ha hb hab
  have hn : √(refSq s (a - α / S.k) (b - β / S.k)) = ‖z - flatPos s (α / S.k) (β / S.k)‖ := by
    rw [← norm_flatPos_sub, flatPos_co hs.ne']
  have hfx : fW Z s S W hW oW x = (oW j₀ : ℝ) + dL Z (surfTri Z) s (S.Y j₀) x := e₀
  have hge : fW Z s S W hW oW (S.Y j) ≤ (oW j₀ : ℝ) + dL Z (surfTri Z) s (S.Y j₀) (S.Y j) :=
    Finset.inf'_le _ hj₀
  have hle := fW_le hZ hinj hpos hN hs S W hW oW (S.unit hZ j) hxu
  have heq : fW Z s S W hW oW x =
      fW Z s S W hW oW (S.Y j) + √(refSq s (a - α / S.k) (b - β / S.k)) := by
    apply le_antisymm
    · linarith
    · rw [hfx, h4]; linarith
  have hsq : √(refSq s (a - α / S.k) (b - β / S.k)) < t := by
    have := fW_nonneg (Z := Z) (s := s) S W hW oW (S.Y j)
    linarith
  have hsq' : √(refSq s (b - β / S.k) (a - α / S.k)) < t := by
    rw [show refSq s (b - β / S.k) (a - α / S.k) = refSq s (a - α / S.k) (b - β / S.k) by
      unfold refSq; ring]
    exact hsq
  refine ⟨(flatPos s (α / S.k) (β / S.k), fW Z s S W hW oW (S.Y j)),
    Finset.mem_image.mpr ⟨(j, α, β), ?_, rfl⟩, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨int_mem_fbx S.k_pos ha.le (by linarith) (refSq_bound hs hsq),
      int_mem_fbx S.k_pos hb.le (by linarith) (refSq_bound hs hsq')⟩
  · rw [heq, hn]

/-- **M7a on a triangle: area ≤ ∫Λ.** The area of `{f < t}` in the open flat triangle of
`T ∈ 𝒯` is at most the integral up to `t` of the total candidate arc length. -/
theorem area_tri_le (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) (t : ℝ) :
    volume {z | z ∈ Topen s ∧ Ftri Z s S W hW oW T z < t} ≤
      ∑ g ∈ candT Z s S W hW oW t, ∫⁻ u in Ioo 0 t,
        ENNReal.ofReal (u - g.2) * volume (arcSet (Topen s) (Ftri Z s S W hW oW T) g.1 g.2 u) := by
  refine area_le_arcs (measurableSet_Topen s) (measurable_Ftri hZ hinj hpos hN hs S W hW oW hT)
    _ (fun g hg => ?_) t (cover_tri hZ hinj hpos hN hs S W hW oW hT t)
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hg
  exact fW_nonneg S W hW oW _

end Surf

end RouteAGL
end RSZ
