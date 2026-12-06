import Mathlib
import RouteA.Fiala.Piece
import RouteA.Fiala.AreaSurf

/-!
# Route A, item 8, M6 brick (a): convex pieces on a triangle of `𝒯`


Sources: a family `S : Src Z` (vertices or interior fine-grid points), a nonempty set `W` of
source indices and `f = min_{a ∈ W} (o_a + d_L(S.Y a, ·))` (`fW`). `T ∈ 𝒯` is charted by
`z = flatPos s a b`. `Tcl s` is the closed flat triangle and `Fcl` is `f` read in this chart.

A piece has an index `i = (j, m, E)`: a source `j`, a fine lattice point `ŝ = lp s k m` of the
chart, and a finite set `E` of chart lattice edges.

* `Kp s i = Tcl ∩ ⋂_{e ∈ E} shadow(ŝ, e)`.
* `GoodP i`: `d_L(S.Y j, ·) ≤ |· − ŝ|` on all of `Kp s i`.
* `piece u i = Kp s i ∩ B̄(ŝ, u − f(S.Y j))` if `GoodP i`, and `∅` otherwise.

Main results:

* `convex_piece`, `isCompact_piece` : every piece is compact and convex.
* `sublevel_eq_pieces` : **brick (a).** `{z ∈ T̄ | f(z) ≤ u}` is the union of the pieces over
  the finite index set `pidx S.M s S.k (u + 1)`.

Proof of the cover:

* At a *generic* point (in the open triangle, on no line through two lattice points of the box),
  `last_source` gives a strip.
* `Strip.near_of_generic` and `Strip.realize` show that its piece is good and contains the
  point (`cand_strip`).
* General points are limits of generic ones, and the good pieces form a finite closed family.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec
open scoped RealInnerProductSpace

/-! ## Chart geometry -/

section ChartGeom

theorem coB_flatPos {s : ℝ} (hs : s ≠ 0) (a b : ℝ) : coB s (flatPos s a b) = b := by
  have h3 : √3 ≠ 0 := by positivity
  simp only [coB, flatPos, flatVec, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.add_re]
  field_simp
  ring

theorem coA_flatPos {s : ℝ} (hs : s ≠ 0) (a b : ℝ) : coA s (flatPos s a b) = a := by
  unfold coA
  rw [coB_flatPos hs]
  simp only [flatPos, flatVec, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_im, Complex.add_im]
  field_simp
  ring

theorem coA_line (s : ℝ) (p q : ℂ) (t : ℝ) :
    coA s (p + (t : ℂ) * (q - p)) = coA s p + t * (coA s q - coA s p) := by
  simp only [coA, coB, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

theorem coB_line (s : ℝ) (p q : ℂ) (t : ℝ) :
    coB s (p + (t : ℂ) * (q - p)) = coB s p + t * (coB s q - coB s p) := by
  simp only [coB, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im]
  ring

theorem coA_comb (s : ℝ) (x y : ℂ) (a b : ℝ) :
    coA s (a • x + b • y) = a * coA s x + b * coA s y := by
  simp only [coA, coB, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem coB_comb (s : ℝ) (x y : ℂ) (a b : ℝ) :
    coB s (a • x + b • y) = a * coB s x + b * coB s y := by
  simp only [coB, Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The closed flat triangle. -/
def Tcl (s : ℝ) : Set ℂ := {z | 0 ≤ coA s z ∧ 0 ≤ coB s z ∧ coA s z + coB s z ≤ 1}

theorem convex_Tcl (s : ℝ) : Convex ℝ (Tcl s) := by
  intro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · rw [coA_comb]; exact add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1)
  · rw [coB_comb]; exact add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2)
  · rw [coA_comb, coB_comb]
    nlinarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]

theorem isCompact_Tcl {s : ℝ} (hs : 0 < s) : IsCompact (Tcl s) := by
  have hΔ : IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
      exact ⟨⟨h1, by simp only at *; linarith⟩, ⟨h2, by simp only at *; linarith⟩⟩
  convert hΔ.image (continuous_flatPos s) using 1
  ext z
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(coA s z, coB s z), ⟨h1, h2, h3⟩, flatPos_co hs.ne' z⟩
  · rintro ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, rfl⟩
    simp only [Tcl, mem_setOf_eq, coA_flatPos hs.ne', coB_flatPos hs.ne']
    exact ⟨h1, h2, h3⟩

theorem Topen_sub_Tcl (s : ℝ) : Topen s ⊆ Tcl s :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1.le, h2.le, h3.le⟩

theorem isOpen_Topen (s : ℝ) : IsOpen (Topen s) :=
  (isOpen_lt continuous_const (continuous_coA s)).inter
    ((isOpen_lt continuous_const (continuous_coB s)).inter
      (isOpen_lt ((continuous_coA s).add (continuous_coB s)) continuous_const))

/-- The chart of a placed triangle: `flatPos s a b ↦ placeOf P t a b`. -/
def psi (s : ℝ) {ι : Type*} (P : ι → ℂ) (t : ι × ι × ι) (z : ℂ) : ℂ :=
  placeOf P t (coA s z) (coB s z)

variable {ι : Type*}

theorem psi_line (s : ℝ) (P : ι → ℂ) (t : ι × ι × ι) (p q : ℂ) (r : ℝ) :
    psi s P t (p + (r : ℂ) * (q - p)) = psi s P t p + (r : ℂ) * (psi s P t q - psi s P t p) := by
  simp only [psi, placeOf, coA_line, coB_line]
  push_cast
  ring

theorem psi_flatPos {s : ℝ} (hs : s ≠ 0) (P : ι → ℂ) (t : ι × ι × ι) (a b : ℝ) :
    psi s P t (flatPos s a b) = placeOf P t a b := by
  simp only [psi, coA_flatPos hs, coB_flatPos hs]

theorem norm_psi_sub {s : ℝ} (hs : s ≠ 0) {P : ι → ℂ} {t : ι × ι × ι} (hE : Equi s P t)
    (z z' : ℂ) : ‖psi s P t z - psi s P t z'‖ = ‖z - z'‖ := by
  rw [psi, psi, norm_placeOf_sub hE, ← norm_flatPos_sub, flatPos_co hs, flatPos_co hs]

theorem psi_inj {s : ℝ} (hs : s ≠ 0) {P : ι → ℂ} {t : ι × ι × ι} (hE : Equi s P t) {z z' : ℂ}
    (h : psi s P t z = psi s P t z') : z = z' := by
  have := norm_psi_sub hs hE z z'
  rw [h, sub_self, norm_zero] at this
  exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)

theorem cross_placeOf3 (P : ι → ℂ) (t : ι × ι × ι) (a1 b1 a2 b2 a3 b3 : ℝ) :
    cross (placeOf P t a1 b1) (placeOf P t a2 b2) (placeOf P t a3 b3) =
      ((a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)) * cross (P t.1) (P t.2.1) (P t.2.2) := by
  simp only [cross, placeOf, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
  ring

theorem cross_flatPos3 (s a1 b1 a2 b2 a3 b3 : ℝ) :
    cross (flatPos s a1 b1) (flatPos s a2 b2) (flatPos s a3 b3) =
      ((a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)) * (-(s ^ 2 * √3 / 2)) := by
  simp only [cross, flatPos, flatVec, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
  ring

/-- The chart of a nondegenerate placed triangle keeps points off lines. -/
theorem cross_psi_ne {s : ℝ} (hs : s ≠ 0) {P : ι → ℂ} {t : ι × ι × ι}
    (hc : cross (P t.1) (P t.2.1) (P t.2.2) ≠ 0) {p q z : ℂ} (h : cross p q z ≠ 0) :
    cross (psi s P t p) (psi s P t q) (psi s P t z) ≠ 0 := by
  rw [← flatPos_co hs p, ← flatPos_co hs q, ← flatPos_co hs z, cross_flatPos3] at h
  rw [psi, psi, psi, cross_placeOf3]
  exact mul_ne_zero (left_ne_zero_of_mul h) hc

/-- Conversely, the chart of a placed triangle maps points on a line to points on a line. -/
theorem cross_of_psi_ne {s : ℝ} (hs : s ≠ 0) {P : ι → ℂ} {t : ι × ι × ι} {p q z : ℂ}
    (h : cross (psi s P t p) (psi s P t q) (psi s P t z) ≠ 0) : cross p q z ≠ 0 := by
  intro h0
  apply h
  rw [← flatPos_co hs p, ← flatPos_co hs q, ← flatPos_co hs z, cross_flatPos3] at h0
  rw [psi, psi, psi, cross_placeOf3]
  have hc : (-(s ^ 2 * √3 / 2)) ≠ 0 := by
    have : 0 < s ^ 2 := by positivity
    have : 0 < √3 := by positivity
    nlinarith
  rw [(mul_eq_zero.mp h0).resolve_right hc, zero_mul]

/-- A corner of a nondegenerate triangle is not in the relative interior of the side `[X, Y]`. -/
theorem corner_not_mid {X Y O W u v : ℂ} (hXY : X ≠ Y) (hc : cross X Y O ≠ 0)
    (hW : W = X ∨ W = Y ∨ W = O) (huv : u = X ∧ v = Y ∨ u = Y ∧ v = X) {l : ℝ} (h0 : 0 < l)
    (h1 : l < 1) : W ≠ u + (l : ℂ) * (v - u) := by
  intro h
  have hl : (l : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hl' : (1 - l : ℂ) ≠ 0 := by
    have : (1 - l : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hYX : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] at h
  · rcases hW with hW | hW | hW <;> rw [hW] at h
    · have : (l : ℂ) * (Y - X) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · exact hl h'
      · exact hYX h'
    · have : (1 - l : ℂ) * (Y - X) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact hl' h'
      · exact hYX h'
    · apply hc; rw [h]; exact cross_edge _ _ _
  · rcases hW with hW | hW | hW <;> rw [hW] at h
    · have : (1 - l : ℂ) * (Y - X) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · exact hl' h'
      · exact hYX h'
    · have : (l : ℂ) * (Y - X) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact hl h'
      · exact hYX h'
    · apply hc
      rw [h, show Y + (l : ℂ) * (X - Y) = X + ((1 - l : ℝ) : ℂ) * (Y - X) by push_cast; ring]
      exact cross_edge _ _ _

/-- A point of the open triangle is not on the line of the side `[X, Y]`. -/
theorem interior_not_mid {X Y O u v : ℂ} (hc : cross X Y O ≠ 0) {a' b' : ℝ} (hb : 0 < b')
    (huv : u = X ∧ v = Y ∨ u = Y ∧ v = X) (l : ℝ) :
    X + (a' : ℂ) * (Y - X) + (b' : ℂ) * (O - X) ≠ u + (l : ℂ) * (v - u) := by
  intro h
  have e1 : cross X Y (X + (a' : ℂ) * (Y - X) + (b' : ℂ) * (O - X)) = b' * cross X Y O := by
    simp only [cross, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
    ring
  have e2 : cross X Y (u + (l : ℂ) * (v - u)) = 0 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cross_edge _ _ _
    · simp only [cross, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
      ring
  rw [h, e2] at e1
  exact mul_ne_zero hb.ne' hc e1.symm

/-- Off finitely many lines, every nonempty open set has a point. -/
theorem exists_off_lines {κ : Type*} (F : Finset κ) (p q : κ → ℂ) (hpq : ∀ k ∈ F, p k ≠ q k)
    {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, ∀ k ∈ F, cross (p k) (q k) y ≠ 0 := by
  have hd : ∀ k ∈ (F : Set κ), Dense {y | cross (p k) (q k) y ≠ 0} := by
    intro k hk
    have hcl : IsClosed {y | cross (p k) (q k) y = 0} :=
      isClosed_eq (by unfold cross; fun_prop) continuous_const
    have hint : interior {y | cross (p k) (q k) y = 0} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
      set d := q k - p k
      have hd0 : d ≠ 0 := sub_ne_zero.mpr (hpq k hk).symm
      set κ' := r / (2 * (‖d‖ + 1))
      have hκ : 0 < κ' := by positivity
      have hmem : y + (κ' : ℂ) * (d * Complex.I) ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
        have : κ' * ‖d‖ < r := by
          rw [show κ' * ‖d‖ = r / 2 * (‖d‖ / (‖d‖ + 1)) by simp only [κ']; field_simp]
          have : ‖d‖ / (‖d‖ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
          nlinarith
        exact this
      have e1 : cross (p k) (q k) y = 0 :=
        (interior_subset hy : y ∈ {y | cross (p k) (q k) y = 0})
      have e2 : cross (p k) (q k) (y + (κ' : ℂ) * (d * Complex.I)) = 0 := hball hmem
      have e3 : cross (p k) (q k) (y + (κ' : ℂ) * (d * Complex.I)) =
          cross (p k) (q k) y - κ' * (d.re ^ 2 + d.im ^ 2) := by
        simp only [cross, d, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
          Complex.sub_im]
        ring
      have hsq : 0 < d.re ^ 2 + d.im ^ 2 := by
        by_contra hc
        push Not at hc
        have h1 : d.re = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
        have h2 : d.im = 0 := by nlinarith [sq_nonneg d.re, sq_nonneg d.im]
        exact hd0 (Complex.ext h1 h2)
      have := mul_pos hκ hsq
      linarith
    have := (interior_eq_empty_iff_dense_compl.mp hint)
    simpa [Set.compl_setOf] using this
  have hD : Dense (⋂ k ∈ (F : Set κ), {y | cross (p k) (q k) y ≠ 0}) :=
    dense_biInter_of_isOpen (fun k _ => isOpen_ne_fun (by unfold cross; fun_prop)
      continuous_const) F.countable_toSet hd
  obtain ⟨y, hyO, hy⟩ := hD.inter_open_nonempty O hO hne
  exact ⟨y, hyO, fun k hk => by simpa using mem_iInter₂.mp hy k hk⟩

end ChartGeom

/-! ## Pieces -/

/-- The point `(m₁, m₂) / k` of the fine chart lattice. -/
def lp (s : ℝ) (k : ℕ) (m : ℤ × ℤ) : ℂ := flatPos s (m.1 / k) (m.2 / k)

/-- The integer box of half-width `⌈k (2(R + s)/s + 1)⌉`. -/
def bx (s : ℝ) (k : ℕ) (R : ℝ) : Finset ℤ := fbx s k (R + s)

/-- Lattice points of the box. -/
def pts (s : ℝ) (k : ℕ) (R : ℝ) : Finset (ℤ × ℤ) := bx s k R ×ˢ bx s k R

/-- Index of a piece: source, centre, edge set. -/
abbrev PIdx (M : ℕ) := Fin M × (ℤ × ℤ) × Finset ((ℤ × ℤ) × (ℤ × ℤ))

/-- The finite index set below level `R`. -/
def pidx (M : ℕ) (s : ℝ) (k : ℕ) (R : ℝ) : Finset (PIdx M) :=
  Finset.univ ×ˢ (pts s k R ×ˢ (pts s k R ×ˢ pts s k R).powerset)

/-- The convex set of a piece. -/
def Kp {M : ℕ} (s : ℝ) (k : ℕ) (i : PIdx M) : Set ℂ :=
  pieceK (Tcl s) (lp s k i.2.1) i.2.2 fun e => segP (lp s k e.1) (lp s k e.2)

/-- `z` lies on no line through two distinct lattice points of the box. -/
def Gen (s : ℝ) (k : ℕ) (R : ℝ) (z : ℂ) : Prop :=
  ∀ p ∈ pts s k R, ∀ q ∈ pts s k R, lp s k p ≠ lp s k q → cross (lp s k p) (lp s k q) z ≠ 0

theorem convex_Kp {M : ℕ} (s : ℝ) (k : ℕ) (i : PIdx M) : Convex ℝ (Kp s k i) :=
  convex_pieceK (convex_Tcl s) _ _ fun _ => convex_segP _ _

theorem isCompact_Kp {M : ℕ} {s : ℝ} (hs : 0 < s) (k : ℕ) (i : PIdx M) :
    IsCompact (Kp s k i) :=
  isCompact_pieceK (isCompact_Tcl hs) _ _ fun _ => isClosed_segP _ _

theorem mem_pts_of_norm {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {R : ℝ} {z : ℂ}
    (hz : z ∈ Tcl s) {m : ℤ × ℤ} (h : ‖lp s k m - z‖ < R + s) : m ∈ pts s k R := by
  rw [← flatPos_co hs.ne' z, lp, norm_flatPos_sub] at h
  have h1 := refSq_bound hs h
  have h' : √(refSq s (m.2 / k - coB s z) (m.1 / k - coA s z)) < R + s := by
    rw [show refSq s (m.2 / k - coB s z) (m.1 / k - coA s z) =
      refSq s (m.1 / k - coA s z) (m.2 / k - coB s z) by unfold refSq; ring]
    exact h
  have h2 := refSq_bound hs h'
  obtain ⟨z1, z2, z3⟩ := hz
  exact Finset.mem_product.mpr ⟨int_mem_fbx hk z1 (by linarith) (by rwa [abs_sub_comm]),
    int_mem_fbx hk z2 (by linarith) (by rwa [abs_sub_comm])⟩

section Surf

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

variable (Z s) in
/-- `f` read in the closed chart of `T`. -/
def Fcl (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N) (z
    : ℂ) : ℝ :=
  fW Z s S W hW oW (ptT Z T (coA s z) (coB s z))

variable (Z s) in
/-- The piece is good: the straight candidate is an upper bound on all of `Kp s k i`. -/
def GoodP (S : Src Z) (T : Fin N × Fin N × Fin N) (i : PIdx S.M) : Prop :=
  ∀ z ∈ Kp s S.k i,
    dL Z (surfTri Z) s (S.Y i.1) (ptT Z T (coA s z) (coB s z)) ≤ ‖z - lp s S.k i.2.1‖

/-- The centre of the piece is off the line of each of its edges. -/
def NDp {M : ℕ} (s : ℝ) (k : ℕ) (i : PIdx M) : Prop :=
  ∀ e ∈ i.2.2, cross (lp s k e.1) (lp s k e.2) (lp s k i.2.1) ≠ 0

open Classical in
variable (Z s) in
/-- The piece `i` of `{f ≤ u}`. -/
def piece (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ)
    (i : PIdx S.M) : Set ℂ :=
  if GoodP Z s S T i ∧ NDp s S.k i then Kp s S.k i ∩ Metric.closedBall (lp s S.k i.2.1) (u - fW Z s
      S W hW oW
      (S.Y i.1))
  else ∅

theorem convex_piece (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    (T : Fin N × Fin
    N × Fin N) (u : ℝ)
    (i : PIdx S.M) : Convex ℝ (piece Z s S W hW oW T u i) := by
  classical
  unfold piece
  split_ifs
  · exact (convex_Kp s S.k i).inter (convex_closedBall _ _)
  · exact convex_empty

include hs in
theorem isCompact_piece (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ) (i : PIdx S.M) : IsCompact (piece Z s S W hW oW T u i) := by
  classical
  unfold piece
  split_ifs
  · exact (isCompact_Kp hs S.k i).inter_right Metric.isClosed_closedBall
  · exact isCompact_empty

include hZ hinj hpos hN hs

omit hs in
theorem ptT_unit {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {z : ℂ} (hz : z ∈ Tcl s) :
    ‖ptT Z T (coA s z) (coB s z)‖ = 1 :=
  region_unit (surfTri_weak hZ hinj hpos hN hT).nonDeg
    ⟨_, _, onTri_ptT hz.1 hz.2.1 hz.2.2⟩

/-- Pieces lie in the sublevel set. -/
theorem piece_sub (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) (u : ℝ) (i : PIdx S.M) {z : ℂ} (hz : z ∈ piece Z s S W hW oW T u i) :
    z ∈ Tcl s ∧ Fcl Z s S W hW oW T z ≤ u := by
  classical
  unfold piece at hz
  split_ifs at hz with hg
  · obtain ⟨hK, hb⟩ := hz
    have hzT : z ∈ Tcl s := hK.1
    refine ⟨hzT, ?_⟩
    have h1 := hg.1 z hK
    rw [Metric.mem_closedBall, dist_eq_norm] at hb
    have h2 := fW_le hZ hinj hpos hN hs S W hW oW (S.unit hZ i.1) (ptT_unit hZ hinj hpos hN hT hzT)
    unfold Fcl
    linarith
  · exact absurd hz (notMem_empty z)

/-- `f` is `1`-Lipschitz on the closed chart. -/
theorem fcl_lip (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) : LipschitzOnWith 1 (Fcl Z s S W hW oW T) (Tcl s) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  have hon : ∀ w ∈ Tcl s, OnTri Z T (ptT Z T (coA s w) (coB s w)) (coA s w) (coB s w) :=
    fun w ⟨h1, h2, h3⟩ => onTri_ptT h1 h2 h3
  have hd : ∀ w ∈ Tcl s, ∀ w' ∈ Tcl s,
      dL Z (surfTri Z) s (ptT Z T (coA s w) (coB s w)) (ptT Z T (coA s w') (coB s w')) ≤
        dist w w' := by
    intro w hw w' hw'
    refine (dL_le_step hT ⟨_, _, _, _, hon w hw, hon w' hw', rfl⟩).trans_eq ?_
    rw [← norm_flatPos_sub, flatPos_co hs.ne', flatPos_co hs.ne', dist_eq_norm]
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  unfold Fcl
  constructor
  · have := fW_le hZ hinj hpos hN hs S W hW oW (ptT_unit hZ hinj hpos hN hT hz)
      (ptT_unit hZ hinj hpos hN hT hz')
    have := hd z hz z' hz'
    linarith
  · have := fW_le hZ hinj hpos hN hs S W hW oW (ptT_unit hZ hinj hpos hN hT hz')
      (ptT_unit hZ hinj hpos hN hT hz)
    have := hd z' hz' z hz
    rw [dist_comm] at this
    linarith

/-- **The candidate of a chain, with its piece** (generic points). Every chain from a source
to a generic point `z` of the open triangle, of cost `< R`, costs at least
`d_L(Y j₀, Y j) + |z − ŝ|` for a good piece `(j, ŝ, E)` of the index set that contains `z`. -/
theorem cand_strip (S : Src Z) {j₀ : Fin S.M} {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z)
    {R : ℝ} {z : ℂ} (hz : z ∈ Topen s) (hg : Gen s S.k R z)
    (c : Chain Z (surfTri Z) s (S.Y j₀) (ptT Z T (coA s z) (coB s z))) (hc : c.cost < R) :
    ∃ i ∈ pidx S.M s S.k R, GoodP Z s S T i ∧ NDp s S.k i ∧ z ∈ Kp s S.k i ∧
      dL Z (surfTri Z) s (S.Y j₀) (S.Y i.1) + ‖z - lp s S.k i.2.1‖ ≤ c.cost := by
  classical
  have hk := S.k_pos
  have hzT := Topen_sub_Tcl s hz
  obtain ⟨ha, hb, hab⟩ := hz
  have hx : OnTri Z T (ptT Z T (coA s z) (coB s z)) (coA s z) (coB s z) :=
    onTri_ptT ha.le hb.le hab.le
  obtain ⟨w, hw, c₁, c₂, hcost, h⟩ := last_source hZ hinj hpos hN hs c
  obtain ⟨j, rfl⟩ : ∃ j, w = S.Y j := by
    rcases hw with rfl | ⟨i, rfl⟩
    · exact ⟨j₀, rfl⟩
    · obtain ⟨j, hj⟩ := S.hasZ i
      exact ⟨j, hj.symm⟩
  have hwg := S.grid hZ hinj hpos hN j
  rcases h with ⟨hxe, h0⟩ | ⟨Sp, ⟨D, hD, rfl⟩, J, W, B, hJ, hW, hB, hrun, hc₂⟩
  · -- the source is the point itself: the piece without edges
    have hx' := hx
    rw [← hxe] at hx'
    obtain ⟨α, β, hα, hβ⟩ := hwg T (mem_surfTri.mp hT).2.2 _ _ hx'
    have hzl : lp s S.k (α, β) = z := by
      rw [lp]
      simp only
      rw [← hα, ← hβ, flatPos_co hs.ne']
    refine ⟨(j, (α, β), ∅), ?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · refine mem_pts_of_norm hs hk hzT ?_
        rw [hzl, sub_self, norm_zero]
        have := c.cost_nonneg
        linarith
      · exact Finset.empty_mem_powerset _
    · intro z' hz'
      have hz'T : z' ∈ Tcl s := hz'.1
      rw [hxe]
      refine (dL_le_step hT ⟨_, _, _, _, onTri_ptT ha.le hb.le hab.le,
        onTri_ptT hz'T.1 hz'T.2.1 hz'T.2.2, rfl⟩).trans_eq ?_
      rw [← norm_flatPos_sub, flatPos_co hs.ne', flatPos_co hs.ne', hzl, norm_sub_rev]
    · intro e he
      exact absurd he (Finset.notMem_empty e)
    · exact ⟨hzT, mem_iInter₂.mpr fun e he => absurd he (Finset.notMem_empty e)⟩
    · simp only
      rw [hzl, sub_self, norm_zero, add_zero]
      have := dL_le c₁
      linarith
  have hW0 := hW
  change J ≤ D.n at hJ
  change D.plc Z s J W (S.Y j) at hW
  change D.plc Z s D.n B _ at hB
  obtain ⟨a', b', hW1, hWe⟩ := hW
  have hWL : W ∈ Lat (s / S.k) := by
    rw [hWe]
    obtain ⟨α', β', rfl, rfl⟩ := hwg _ (JunData.st_spec hD hJ).2 a' b' hW1
    exact fine_placeOf hk (JunData.pos_lat hD hs J hJ _) (JunData.pos_lat hD hs J hJ _)
      (JunData.pos_lat hD hs J hJ _) α' β'
  have hP : Perm3 (D.st D.n) (D.T D.n) :=
    perm3_symm (JunData.dist3' (hD.1 D.n le_rfl)) (JunData.st_spec hD le_rfl).1
  have hB' := hB
  obtain ⟨a₁, b₁, hx1, -⟩ := hB'
  obtain ⟨a₂, b₂, hx2, -⟩ := permRel_of_perm3 hP _ a₁ b₁ hx1
  have hTn : D.T D.n = T := surfTri_int hZ hinj hpos hN hT _ (hD.1 D.n le_rfl) hx ha hb hab hx2
  have hxn : OnTri Z (D.T D.n) (ptT Z T (coA s z) (coB s z)) (coA s z) (coB s z) := by
    rw [hTn]; exact hx
  have hBe := JunData.placed_eq hD hZ hinj hpos hN le_rfl hB hxn
  have hE : Equi s (D.pos s D.n) (D.T D.n) :=
    equi_of_perm3 hP (JunData.equi_pos hD hs D.n le_rfl)
  set Ψ := psi s (D.pos s D.n) (D.T D.n) with hΨ
  have hBz : B = Ψ z := hBe
  have hlat : ∀ X ∈ Lat (s / S.k), ∃ m : ℤ × ℤ, X = Ψ (lp s S.k m) := by
    intro X hX
    obtain ⟨α, β, e⟩ := lat_coords_fine hs hk hE (JunData.pos_lat hD hs _ le_rfl _)
      (JunData.pos_lat hD hs _ le_rfl _) (JunData.pos_lat hD hs _ le_rfl _) hX
    exact ⟨(α, β), by rw [e, hΨ, lp, psi_flatPos hs.ne']⟩
  obtain ⟨m₀, hm₀⟩ := hlat W hWL
  have hulat : ∀ k, k ≤ D.n → ∃ m : ℤ × ℤ, D.u s k = Ψ (lp s S.k m) := by
    intro k hk
    apply hlat
    apply lat_mono S.k_pos
    unfold JunData.u
    split_ifs <;> exact JunData.pos_lat hD hs k hk _
  have hvlat : ∀ k, k ≤ D.n → ∃ m : ℤ × ℤ, D.v s k = Ψ (lp s S.k m) := by
    intro k hk
    apply hlat
    apply lat_mono S.k_pos
    unfold JunData.v
    split_ifs <;> exact JunData.pos_lat hD hs k hk _
  choose! mu hmu using hulat
  choose! mv hmv using hvlat
  have hΨn : ∀ y y', ‖Ψ y - Ψ y'‖ = ‖y - y'‖ := norm_psi_sub hs.ne' hE
  have hc₁ := c₁.cost_nonneg
  have hBW : ‖z - lp s S.k m₀‖ = c₂.cost := by
    rw [hc₂, hBz, hm₀, hΨn]
  -- the edge lengths
  have huv : ∀ k, k < D.n → ‖D.v s k - D.u s k‖ = s := by
    intro k hk
    have hE' := JunData.equi_pos hD hs k hk.le
    rw [JunData.st_lt hk] at hE'
    obtain ⟨h1, -, -⟩ := hE'
    simp only at h1
    unfold JunData.u JunData.v
    split_ifs
    · exact h1
    · rw [norm_sub_rev]; exact h1
  -- crossing data
  have hcr : ∀ k, J ≤ k → k < D.n → ∃ l t : ℝ, 0 < l ∧ l < 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      D.u s k + (l : ℂ) * (D.v s k - D.u s k) = W + (t : ℂ) * (B - W) := by
    intro k h1 h2
    obtain ⟨l, hl0, hl1, hbt⟩ := hrun k h1 h2
    obtain ⟨t, ht0, ht1, e⟩ := wbtw_param hbt
    exact ⟨l, t, hl0, hl1, ht0, ht1, e⟩
  -- the box
  have hmem : ∀ X : ℂ, ∀ m : ℤ × ℤ, X = Ψ (lp s S.k m) → ‖X - B‖ < R + s → m ∈ pts s S.k R := by
    intro X m hX h
    refine mem_pts_of_norm hs hk hzT ?_
    rwa [hX, hBz, hΨn] at h
  have hWB : ‖W - B‖ < R := by
    rw [norm_sub_rev, ← hc₂]; linarith
  have hend : ∀ k, J ≤ k → k < D.n → ‖D.u s k - B‖ < R + s ∧ ‖D.v s k - B‖ < R + s := by
    intro k h1 h2
    obtain ⟨l, t, hl0, hl1, ht0, ht1, e⟩ := hcr k h1 h2
    have hPB : ‖D.u s k + (l : ℂ) * (D.v s k - D.u s k) - B‖ ≤ ‖W - B‖ := by
      rw [e, show W + (t : ℂ) * (B - W) - B = ((1 - t : ℝ) : ℂ) * (W - B) by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (W - B)]
    have hs' := huv k h2
    constructor
    · have : ‖D.u s k - B‖ ≤ ‖(l : ℂ) * (D.v s k - D.u s k)‖ +
          ‖D.u s k + (l : ℂ) * (D.v s k - D.u s k) - B‖ := by
        rw [← norm_neg ((l : ℂ) * _)]
        refine (le_of_eq ?_).trans (norm_add_le _ _)
        congr 1; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0, hs'] at this
      nlinarith
    · have : ‖D.v s k - B‖ ≤ ‖((1 - l : ℝ) : ℂ) * (D.v s k - D.u s k)‖ +
          ‖D.u s k + (l : ℂ) * (D.v s k - D.u s k) - B‖ := by
        refine (le_of_eq ?_).trans (norm_add_le _ _)
        congr 1; push_cast; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hs'] at this
      nlinarith
  have hc0 := equi_cross_ne hs hE
  have hgen : ∀ k, J ≤ k → k < D.n → cross (D.u s k) (D.v s k) B ≠ 0 := by
    intro k h1 h2
    have hne : lp s S.k (mu k) ≠ lp s S.k (mv k) := by
      intro e
      apply JunData.toStrip_ne hD hs h2
      rw [hmu k h2.le, hmv k h2.le, e]
    rw [hmu k h2.le, hmv k h2.le, hBz]
    exact cross_psi_ne hs.ne' hc0 (hg _ (hmem _ _ (hmu k h2.le) (hend k h1 h2).1) _
      (hmem _ _ (hmv k h2.le) (hend k h1 h2).2) hne)
  have hJ' : J < D.n → ∀ l : ℝ, 0 < l → l < 1 → W ≠ D.u s J + (l : ℂ) * (D.v s J - D.u s J) := by
    intro hJn l hl0 hl1
    have hEJ := JunData.equi_pos hD hs J hJ
    rw [JunData.st_lt hJn] at hEJ
    have hcJ := equi_cross_ne hs hEJ
    obtain ⟨h1, -, -⟩ := hEJ
    simp only at h1 hcJ
    have hXY : D.pos s J (D.I J) ≠ D.pos s J (D.J J) := by
      intro h; rw [h, sub_self, norm_zero] at h1; linarith
    have huv : D.u s J = D.pos s J (D.I J) ∧ D.v s J = D.pos s J (D.J J) ∨
        D.u s J = D.pos s J (D.J J) ∧ D.v s J = D.pos s J (D.I J) := by
      unfold JunData.u JunData.v
      split_ifs
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    rcases S.vint j with ⟨i, hi⟩ | hint
    · have hWc : W = D.pos s J (D.I J) ∨ W = D.pos s J (D.J J) ∨ W = D.pos s J (D.O J) := by
        rw [hWe]
        rw [hi] at hW1
        have := vertex_placeOf hZ hinj hpos hN (JunData.st_spec hD hJ).2 hW1 (D.pos s J)
        rw [JunData.st_lt hJn] at this ⊢
        exact this
      exact corner_not_mid hXY hcJ hWc huv hl0 hl1
    · obtain ⟨-, hb', -⟩ := hint.2.2 _ (JunData.st_spec hD hJ).2 a' b' hW1
      have e : placeOf (D.pos s J) (D.st J) a' b' = D.pos s J (D.I J) +
          (a' : ℂ) * (D.pos s J (D.J J) - D.pos s J (D.I J)) +
          (b' : ℂ) * (D.pos s J (D.O J) - D.pos s J (D.I J)) := by
        rw [JunData.st_lt hJn]
        rfl
      rw [hWe, e]
      exact interior_not_mid hcJ hb' huv l
  have hnear := (D.toStrip hD hZ hs).near_of_generic hB hrun hgen hJ'
  set E : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (Finset.Ico J D.n).image fun k => (mu k, mv k) with hEd
  refine ⟨(j, m₀, E), ?_, ?_, ?_, ?_, ?_⟩
  · -- the index is in the box
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact hmem W m₀ hm₀ (by linarith)
    · rw [Finset.mem_powerset]
      intro e he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact Finset.mem_product.mpr ⟨hmem _ _ (hmu k h2.le) (hend k h1 h2).1,
        hmem _ _ (hmv k h2.le) (hend k h1 h2).2⟩
  · -- the piece is good
    intro z' hz'
    obtain ⟨hz'T, hz'E⟩ := hz'
    have hplc : D.plc Z s D.n (Ψ z') (ptT Z T (coA s z') (coB s z')) := by
      have hon : OnTri Z (D.T D.n) (ptT Z T (coA s z') (coB s z')) (coA s z') (coB s z') := by
        rw [hTn]; exact onTri_ptT hz'T.1 hz'T.2.1 hz'T.2.2
      exact JunData.plc_of_onTri s (JunData.st_spec hD le_rfl).1 hon
    have hmeet : ∀ k, J ≤ k → k < D.n → ∃ t l : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ l ∧ l ≤ 1 ∧
        W + (t : ℂ) * (Ψ z' - W) = D.u s k + (l : ℂ) * (D.v s k - D.u s k) := by
      intro k h1 h2
      have hk : (mu k, mv k) ∈ E := Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩
      obtain ⟨t, ht0, ht1, hseg⟩ := mem_iInter₂.mp hz'E _ hk
      obtain ⟨l, ⟨hl0, hl1⟩, e⟩ := hseg
      refine ⟨t, l, ht0, ht1, hl0, hl1, ?_⟩
      have := congrArg Ψ e
      simp only [hΨ, psi_line] at this
      rw [hm₀, hmu k h2.le, hmv k h2.le, hΨ]
      exact this.symm
    obtain ⟨c', hc'⟩ := (D.toStrip hD hZ hs).realize hJ hW0 hplc hnear hmeet
    refine (dL_le c').trans_eq ?_
    rw [hc', hm₀, hΨn]
  · -- the centre is off the edge lines
    intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    apply cross_of_psi_ne (s := s) (P := D.pos s D.n) (t := D.T D.n) hs.ne'
    rw [← hΨ, ← hmu k h2.le, ← hmv k h2.le, ← hm₀]
    exact (hnear k h1 h2).ne
  · -- `z` is in the piece
    refine ⟨hzT, mem_iInter₂.mpr fun e he => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
    obtain ⟨l, t, hl0, hl1, ht0, ht1, e⟩ := hcr k h1 h2
    refine ⟨t, ht0, ht1, l, ⟨hl0.le, hl1.le⟩, ?_⟩
    apply psi_inj hs.ne' hE
    simp only [psi_line]
    rw [← hΨ, ← hm₀, ← hmu k h2.le, ← hmv k h2.le, ← hBz]
    exact e
  · have := dL_le c₁
    simp only
    linarith

/-- At a generic point below level `R`, `f` is attained by a good piece containing it. -/
theorem gen_value (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {R : ℝ} {z : ℂ} (hz : z ∈ Topen s) (hg : Gen s S.k R z)
    (hf : Fcl Z s S W hW oW T z < R) :
    ∃ i ∈ pidx S.M s S.k R, GoodP Z s S T i ∧ NDp s S.k i ∧ z ∈ Kp s S.k i ∧
      fW Z s S W hW oW (S.Y i.1) + ‖z - lp s S.k i.2.1‖ ≤ Fcl Z s S W hW oW T z := by
  classical
  have hxu : ‖ptT Z T (coA s z) (coB s z)‖ = 1 :=
    ptT_unit hZ hinj hpos hN hT (Topen_sub_Tcl s hz)
  obtain ⟨j₀, hj₀, e₀⟩ := Finset.exists_mem_eq_inf' hW
    fun j => (oW j : ℝ) + dL Z (surfTri Z) s (S.Y j) (ptT Z T (coA s z) (coB s z))
  have hfx : Fcl Z s S W hW oW T z =
      (oW j₀ : ℝ) + dL Z (surfTri Z) s (S.Y j₀) (ptT Z T (coA s z) (coB s z)) := e₀
  let F := (pidx S.M s S.k R).filter fun i => (GoodP Z s S T i ∧ NDp s S.k i) ∧ z ∈ Kp s S.k i
  let g : PIdx S.M → ℝ := fun i => dL Z (surfTri Z) s (S.Y j₀) (S.Y i.1) + ‖z - lp s S.k i.2.1‖
  have hmem : ∀ c : Chain Z (surfTri Z) s (S.Y j₀) (ptT Z T (coA s z) (coB s z)), c.cost < R →
      ∃ i ∈ F, g i ≤ c.cost := by
    intro c hc
    obtain ⟨i, hi, h1, h1', h2, h3⟩ := cand_strip hZ hinj hpos hN hs S hT hz hg c hc
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, ⟨h1, h1'⟩, h2⟩, h3⟩
  have hne : (Set.range fun c : Chain Z (surfTri Z) s (S.Y j₀) (ptT Z T (coA s z) (coB s z)) =>
      c.cost).Nonempty := by
    obtain ⟨c⟩ := surf_chain_nonempty hZ hinj hpos hN hs (S.unit hZ j₀) hxu
    exact ⟨_, c, rfl⟩
  have hlt : dL Z (surfTri Z) s (S.Y j₀) (ptT Z T (coA s z) (coB s z)) < R := by
    have := (oW j₀).2
    rw [hfx] at hf
    linarith
  obtain ⟨_, ⟨c₀, rfl⟩, hc₀⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨i₀, hi₀, hg₀⟩ := hmem c₀ hc₀
  obtain ⟨i, hi, hmin⟩ := F.exists_min_image g ⟨i₀, hi₀⟩
  have hle : g i ≤ dL Z (surfTri Z) s (S.Y j₀) (ptT Z T (coA s z) (coB s z)) := by
    refine le_csInf hne ?_
    rintro _ ⟨c, rfl⟩
    by_cases hc : c.cost < R
    · obtain ⟨i', hi', hg'⟩ := hmem c hc
      exact (hmin i' hi').trans hg'
    · exact (hmin i₀ hi₀).trans (hg₀.trans (by linarith))
  obtain ⟨hiR, ⟨h1, h1'⟩, h2⟩ := Finset.mem_filter.mp hi
  refine ⟨i, hiR, h1, h1', h2, ?_⟩
  have hge : fW Z s S W hW oW (S.Y i.1) ≤ (oW j₀ : ℝ) + dL Z (surfTri Z) s (S.Y j₀) (S.Y i.1) :=
    Finset.inf'_le _ hj₀
  have : g i = dL Z (surfTri Z) s (S.Y j₀) (S.Y i.1) + ‖z - lp s S.k i.2.1‖ := rfl
  rw [hfx]
  linarith

/-- **Brick (a): convex pieces.** In the closed flat chart of `T ∈ 𝒯`, the sublevel set
`{f ≤ u}` is the union of the compact convex pieces over the finite index set
`pidx S.M s S.k (u + 1)`. -/
theorem sublevel_eq_pieces (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) {T : Fin N
    × Fin N × Fin N}
    (hT : T ∈ surfTri Z) (u : ℝ) :
    {z | z ∈ Tcl s ∧ Fcl Z s S W hW oW T z ≤ u} = ⋃ i ∈ pidx S.M s S.k (u + 1), piece Z s S W hW oW
        T u i :=
        by
  classical
  ext z
  constructor
  · rintro ⟨hzT, hzu⟩
    have hlip := fcl_lip hZ hinj hpos hN hs S W hW oW hT
    let A : PIdx S.M → Set ℂ := fun i => Kp s S.k i ∩ (Tcl s ∩
      (fun y => Fcl Z s S W hW oW T y - fW Z s S W hW oW (S.Y i.1) - ‖y - lp s S.k i.2.1‖) ⁻¹' Ici
          0)
    have hA : ∀ i, IsClosed (A i) := fun i => (isCompact_Kp hs S.k i).isClosed.inter
      (ContinuousOn.preimage_isClosed_of_isClosed
        ((hlip.continuousOn.sub continuousOn_const).sub
          (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
        (isCompact_Tcl hs).isClosed isClosed_Ici)
    let G : Set ℂ := {y | y ∈ Topen s ∧ Gen s S.k (u + 1) y ∧ Fcl Z s S W hW oW T y < u + 1}
    have hG : G ⊆ ⋃ i ∈ (pidx S.M s S.k (u + 1)).filter (fun i => GoodP Z s S T i ∧ NDp s S.k i), A
        i := by
      rintro y ⟨hy1, hy2, hy3⟩
      obtain ⟨i, hi, h1, h1', h2, h3⟩ := gen_value hZ hinj hpos hN hs S W hW oW hT hy1 hy2 hy3
      refine mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h1, h1'⟩, h2, Topen_sub_Tcl s hy1, ?_⟩
      simp only [mem_preimage, mem_Ici]
      linarith
    have hcl : z ∈ closure G := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set c := flatPos s (1 / 3) (1 / 3)
      set d := ‖c - z‖
      set m := min ε 1
      have hm : 0 < m := lt_min hε one_pos
      set δ := min 1 (m / (2 * (d + 1)))
      have hδ : 0 < δ := lt_min one_pos (by positivity)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδd : δ * d < m := by
        have h1 : δ ≤ m / (2 * (d + 1)) := min_le_right _ _
        have h2 : δ * d ≤ m / (2 * (d + 1)) * d := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        have h3 : m / (2 * (d + 1)) * d < m := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (c - z)]
        linarith
      set zδ := z + (δ : ℂ) * (c - z)
      have hcA : coA s c = 1 / 3 := coA_flatPos hs.ne' _ _
      have hcB : coB s c = 1 / 3 := coB_flatPos hs.ne' _ _
      have hzδ : zδ ∈ Topen s := by
        obtain ⟨z1, z2, z3⟩ := hzT
        refine ⟨?_, ?_, ?_⟩
        · rw [coA_line, hcA]; nlinarith
        · rw [coB_line, hcB]; nlinarith
        · rw [coA_line, coB_line, hcA, hcB]; nlinarith
      have hdist : ‖zδ - z‖ = δ * d := by
        rw [show zδ - z = (δ : ℂ) * (c - z) by simp only [zδ]; ring, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hδ]
      have hFδ : Fcl Z s S W hW oW T zδ < u + 1 := by
        have := hlip.dist_le_mul zδ (Topen_sub_Tcl s hzδ) z hzT
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, hdist] at this
        have h' := (abs_le.mp this).2
        have : m ≤ 1 := min_le_right _ _
        linarith
      let O : Set ℂ := (Topen s ∩ Fcl Z s S W hW oW T ⁻¹' Iio (u + 1)) ∩ Metric.ball z ε
      have hO : IsOpen O :=
        ((hlip.continuousOn.mono (Topen_sub_Tcl s)).isOpen_inter_preimage (isOpen_Topen s)
          isOpen_Iio).inter Metric.isOpen_ball
      have hzO : zδ ∈ O := by
        refine ⟨⟨hzδ, hFδ⟩, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, hdist]
        have : m ≤ ε := min_le_left _ _
        linarith
      obtain ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hy⟩ := exists_off_lines
        ((pts s S.k (u + 1) ×ˢ pts s S.k (u + 1)).filter fun pq => lp s S.k pq.1 ≠ lp s S.k pq.2)
        (fun pq => lp s S.k pq.1) (fun pq => lp s S.k pq.2)
        (fun pq h => by rw [Finset.mem_filter] at h; exact h.2) hO ⟨zδ, hzO⟩
      refine ⟨y, ⟨hy1, fun p hp q hq hpq => hy (p, q) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩), hy2⟩, ?_⟩
      rw [dist_comm]
      exact hy3
    have hzU := closure_minimal hG (isClosed_biUnion_finset fun i _ => hA i) hcl
    obtain ⟨i, hi, hzA⟩ := mem_iUnion₂.mp hzU
    obtain ⟨hiR, hgood⟩ := Finset.mem_filter.mp hi
    refine mem_iUnion₂.mpr ⟨i, hiR, ?_⟩
    simp only [piece, if_pos hgood]
    refine ⟨hzA.1, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := hzA.2.2
    simp only [mem_preimage, mem_Ici] at this
    linarith
  · intro hz
    obtain ⟨i, -, hzi⟩ := mem_iUnion₂.mp hz
    exact piece_sub hZ hinj hpos hN hs S W hW oW hT u i hzi

end Surf

end RouteAGL
end RSZ
