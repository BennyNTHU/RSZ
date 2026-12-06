import Mathlib
import RouteA.Fiala.Front
import RouteA.Fiala.TopLocal

/-!
# Route A, item 8, M6 brick (c4): the fixed points and the assembly of (c)


**(c4b) The triangle.** With `V₀ = 0, V₁ = s, V₂ = s e^{iπ/3}` the corners of the flat
triangle,
* `top_Tcl_iff` : a point `y` of `T̄` is a top in direction `θ` iff
  `h(y) ≥ max(h(V₀), h(V₁), h(V₂))`;
* `top_Tcl_vertex` : for a.e. `θ`, every top of `T̄` is a corner;
* `wedge` : `|{θ ∈ (0, 2π] : cos(θ - α) ≤ 0, cos(θ - α - δ) ≤ 0}| = π - δ` (`0 ≤ δ < π`);
* `vol_top_corner` : each corner is a top for a set of directions of measure `2π/3`.

**(c4c) Fixed points below the level.** If `y ∈ T̄` and `f(y) < u`, the union of the pieces
equals `T̄` near `y` (`sublevel_eq_pieces`, `fcl_lip`), so by `tau_single`
`∫ τ(y) = 2π/3` at a corner and `0` elsewhere. Away from `{f ≤ u}`, `τ(y) = 0`.

**Assembly** (`two_pi_chiN_front`).

  `2π χ_N(pieces) = Σ_{p ∈ circC} |frontP p ∩ (0, 2π]| + (2π/3) #{corners V : f(V) < u}`
  `                 + Σ_{y ∈ fixC, y ∈ T̄, f(y) = u} ∫_0^{2π} τ(y, θ) dθ`.

The last sum is over the finitely many fixed points on the level set `{f = u}` (corners of the
sublevel set). Its terms are local germs and are evaluated in brick (d)/(f).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory Real ChandlerSpec
open scoped RealInnerProductSpace

/-! ### (c4b) The wedge -/

/-- The directions in which two lines at angle `δ` both look downhill. -/
def wedge (α δ : ℝ) : Set ℝ := {θ | cos (θ - α) ≤ 0 ∧ cos (θ - α - δ) ≤ 0}

theorem isClosed_wedge (α δ : ℝ) : IsClosed (wedge α δ) :=
  (isClosed_le (continuous_cos.comp (continuous_id.sub continuous_const)) continuous_const).inter
    (isClosed_le (continuous_cos.comp ((continuous_id.sub continuous_const).sub
      continuous_const)) continuous_const)

theorem wedge_inter_Ioc {α δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < π) :
    wedge α δ ∩ Ioc (α - π / 2) (α - π / 2 + 2 * π) = Icc (α + π / 2 + δ) (α + 3 * π / 2) := by
  ext θ
  simp only [wedge, mem_inter_iff, mem_setOf_eq, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hA : π / 2 ≤ θ - α := by
      by_contra h
      push Not at h
      exact absurd h1 (not_le.mpr (cos_pos_of_mem_Ioo ⟨by linarith, h⟩))
    have hB : π / 2 ≤ θ - α - δ := by
      by_contra h
      push Not at h
      exact absurd h2 (not_le.mpr (cos_pos_of_mem_Ioo ⟨by linarith, h⟩))
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith),
      cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)⟩, by linarith, by linarith⟩

/-- **Wedge lemma.** `|{θ ∈ (0, 2π] : cos(θ - α) ≤ 0, cos(θ - α - δ) ≤ 0}| = π - δ`. -/
theorem wedge_vol (α : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < π) :
    volume.real (wedge α δ ∩ Ioc 0 (2 * π)) = π - δ := by
  have hm : MeasurableSet (wedge α δ) := (isClosed_wedge α δ).measurableSet
  have hper : Function.Periodic ((wedge α δ).indicator (1 : ℝ → ℝ)) (2 * π) := by
    intro θ
    have : θ + 2 * π ∈ wedge α δ ↔ θ ∈ wedge α δ := by
      simp only [wedge, mem_setOf_eq]
      rw [show θ + 2 * π - α - δ = (θ - α - δ) + 2 * π by ring,
        show θ + 2 * π - α = (θ - α) + 2 * π by ring, cos_add_two_pi, cos_add_two_pi]
    by_cases h : θ ∈ wedge α δ
    · rw [indicator_of_mem h, indicator_of_mem (this.mpr h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt this.mp h)]
  have key : ∀ a : ℝ, volume.real (wedge α δ ∩ Ioc a (a + 2 * π)) =
      ∫ θ in a..a + 2 * π, (wedge α δ).indicator (1 : ℝ → ℝ) θ := by
    intro a
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_indicator_one hm,
      measureReal_restrict_apply hm]
  have e0 := key 0
  rw [zero_add] at e0
  rw [e0, ← zero_add (2 * π), hper.intervalIntegral_add_eq 0 (α - π / 2), ← key,
    wedge_inter_Ioc hδ0 hδ, volume_real_Icc_of_le (by linarith)]
  ring

/-! ### (c4b) Tops of the triangle -/

theorem hgt_flatPos (s a b θ : ℝ) :
    hgt θ (flatPos s a b) = a * hgt θ (flatPos s 1 0) + b * hgt θ (flatPos s 0 1) := by
  simp only [hgt, flatPos, flatVec, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem flatPos_zero (s : ℝ) : flatPos s 0 0 = 0 := by
  simp [flatPos, flatVec]

theorem flatPos_mem_Tcl {s : ℝ} (hs : 0 < s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : flatPos s a b ∈ Tcl s := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coA_flatPos hs.ne', coB_flatPos hs.ne'] <;> assumption

/-- A point of `T̄` is a top iff it is at least as high as the three corners. -/
theorem top_Tcl_iff {s : ℝ} (hs : 0 < s) {y : ℂ} (hy : y ∈ Tcl s) (θ : ℝ) :
    IsTop (Tcl s) θ y ↔ 0 ≤ hgt θ y ∧ hgt θ (flatPos s 1 0) ≤ hgt θ y ∧
      hgt θ (flatPos s 0 1) ≤ hgt θ y := by
  constructor
  · intro h
    refine ⟨?_, h.2 _ (flatPos_mem_Tcl hs (a := 1) (b := 0) zero_le_one le_rfl (by norm_num)),
      h.2 _ (flatPos_mem_Tcl hs (a := 0) (b := 1) le_rfl zero_le_one (by norm_num))⟩
    have := h.2 _ (flatPos_mem_Tcl hs (a := 0) (b := 0) le_rfl le_rfl (by norm_num))
    rwa [flatPos_zero, show hgt θ 0 = 0 by simp [hgt]] at this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨hy, fun z hz => ?_⟩
    obtain ⟨ha, hb, hab⟩ := hz
    rw [← flatPos_co hs.ne' z, hgt_flatPos]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h1), mul_nonneg hb (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr hab) h0]

/-- Directions in which two corners have the same height. -/
def badT (s : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioc 0 (2 * π) ∧ ¬ (hgt θ (flatPos s 1 0) ≠ 0 ∧ hgt θ (flatPos s 0 1) ≠ 0 ∧
    hgt θ (flatPos s 0 1 - flatPos s 1 0) ≠ 0)}

theorem flatPos_ne {s : ℝ} (hs : 0 < s) {a b a' b' : ℝ} (h : (a, b) ≠ (a', b')) :
    flatPos s a b ≠ flatPos s a' b' := by
  intro e
  apply h
  have ea := congrArg (coA s) e
  have eb := congrArg (coB s) e
  rw [coA_flatPos hs.ne', coA_flatPos hs.ne'] at ea
  rw [coB_flatPos hs.ne', coB_flatPos hs.ne'] at eb
  rw [ea, eb]

theorem finite_badT {s : ℝ} (hs : 0 < s) : (badT s).Finite := by
  have h10 : flatPos s 1 0 ≠ 0 := flatPos_zero s ▸ flatPos_ne hs (by simp)
  have h01 : flatPos s 0 1 ≠ 0 := flatPos_zero s ▸ flatPos_ne hs (by simp)
  have hd : flatPos s 0 1 - flatPos s 1 0 ≠ 0 := sub_ne_zero.mpr (flatPos_ne hs (by simp))
  refine ((finite_hgt_eq_zero h10).union ((finite_hgt_eq_zero h01).union
    (finite_hgt_eq_zero hd))).subset ?_
  rintro θ ⟨hθ, h⟩
  by_cases a : hgt θ (flatPos s 1 0) = 0
  · exact Or.inl ⟨hθ, a⟩
  by_cases b : hgt θ (flatPos s 0 1) = 0
  · exact Or.inr (Or.inl ⟨hθ, b⟩)
  by_cases c : hgt θ (flatPos s 0 1 - flatPos s 1 0) = 0
  · exact Or.inr (Or.inr ⟨hθ, c⟩)
  exact absurd ⟨a, b, c⟩ h

/-- In a generic direction every top of `T̄` is a corner. -/
theorem top_Tcl_vertex {s : ℝ} (hs : 0 < s) {θ : ℝ}
    (hθ : hgt θ (flatPos s 1 0) ≠ 0 ∧ hgt θ (flatPos s 0 1) ≠ 0 ∧
      hgt θ (flatPos s 0 1 - flatPos s 1 0) ≠ 0) {y : ℂ} (h : IsTop (Tcl s) θ y) :
    y = flatPos s 0 0 ∨ y = flatPos s 1 0 ∨ y = flatPos s 0 1 := by
  obtain ⟨n1, n2, n3⟩ := hθ
  rw [hgt_sub] at n3
  have hy := h.1
  obtain ⟨h0, h1, h2⟩ := (top_Tcl_iff hs hy θ).mp h
  obtain ⟨ha, hb, hab⟩ := hy
  set a := coA s y
  set b := coB s y
  set H1 := hgt θ (flatPos s 1 0)
  set H2 := hgt θ (flatPos s 0 1)
  have hH : hgt θ y = a * H1 + b * H2 := by
    rw [← flatPos_co hs.ne' y, hgt_flatPos]
  rw [hH] at h0 h1 h2
  have hsum : (1 - a - b) * (a * H1 + b * H2) + a * (a * H1 + b * H2 - H1) +
      b * (a * H1 + b * H2 - H2) = 0 := by ring
  have t1 := mul_nonneg (sub_nonneg.mpr hab) h0
  have t2 := mul_nonneg ha (sub_nonneg.mpr h1)
  have t3 := mul_nonneg hb (sub_nonneg.mpr h2)
  have z1 : (1 - a - b) * (a * H1 + b * H2) = 0 := by linarith
  have z2 : a * (a * H1 + b * H2 - H1) = 0 := by linarith
  have z3 : b * (a * H1 + b * H2 - H2) = 0 := by linarith
  have ey : y = flatPos s a b := (flatPos_co hs.ne' y).symm
  rcases ha.eq_or_lt with ha0 | ha0 <;> rcases hb.eq_or_lt with hb0 | hb0
  · left; rw [ey, ← ha0, ← hb0]
  · -- a = 0, b > 0
    have e2 : a * H1 + b * H2 = H2 := by
      have := (mul_eq_zero.mp z3).resolve_left hb0.ne'; linarith
    right; right
    rcases (mul_eq_zero.mp z1) with h | h
    · rw [ey, ← ha0, show b = 1 by linarith]
    · exact absurd (e2 ▸ h) n2
  · -- a > 0, b = 0
    have e1 : a * H1 + b * H2 = H1 := by
      have := (mul_eq_zero.mp z2).resolve_left ha0.ne'; linarith
    right; left
    rcases (mul_eq_zero.mp z1) with h | h
    · rw [ey, ← hb0, show a = 1 by linarith]
    · exact absurd (e1 ▸ h) n1
  · have e1 : a * H1 + b * H2 = H1 := by
      have := (mul_eq_zero.mp z2).resolve_left ha0.ne'; linarith
    have e2 : a * H1 + b * H2 = H2 := by
      have := (mul_eq_zero.mp z3).resolve_left hb0.ne'; linarith
    exact absurd (by linarith : H2 - H1 = 0) n3

/-- A point of `T̄` that is not a corner is a top only for a null set of directions. -/
theorem integral_top_noncorner {s : ℝ} (hs : 0 < s) {y : ℂ}
    (hy : y ≠ flatPos s 0 0 ∧ y ≠ flatPos s 1 0 ∧ y ≠ flatPos s 0 1) :
    open Classical in
    ∫ θ in Ioc 0 (2 * π), ((if IsTop (Tcl s) θ y then 1 else 0 : ℤ) : ℝ) = 0 := by
  classical
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), ¬ IsTop (Tcl s) θ y := by
    refine ae_of_finite_bad ((finite_badT hs).subset ?_)
    rintro θ ⟨hθ, h⟩
    push Not at h
    refine ⟨hθ, fun hg => ?_⟩
    rcases top_Tcl_vertex hs hg h with e | e | e
    · exact hy.1 e
    · exact hy.2.1 e
    · exact hy.2.2 e
  rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
  · simp
  · filter_upwards [hae] with θ hθ
    simp [hθ]

theorem hgt_V1 (s θ : ℝ) : hgt θ (flatPos s 1 0) = s * cos θ := by
  simp only [hgt, flatPos, flatVec, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem hgt_V2 (s θ : ℝ) : hgt θ (flatPos s 0 1) = s * cos (θ - π / 3) := by
  rw [cos_sub, cos_pi_div_three, sin_pi_div_three]
  simp only [hgt, flatPos, flatVec, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem hgt_V21 (s θ : ℝ) :
    hgt θ (flatPos s 0 1) - hgt θ (flatPos s 1 0) = s * cos (θ - 2 * π / 3) := by
  have c : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have sn : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  rw [cos_sub, c, sn]
  simp only [hgt, flatPos, flatVec, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The set of directions in which a corner is a top of `T̄` is a wedge of angle `π - π/3`. -/
theorem top_corner_eq {s : ℝ} (hs : 0 < s) (j : Fin 3) :
    {θ | IsTop (Tcl s) θ (![flatPos s 0 0, flatPos s 1 0, flatPos s 0 1] j)} =
      wedge (![0, 2 * π / 3, 4 * π / 3] j) (π / 3) := by
  have hm : ∀ x : ℝ, s * x ≤ 0 ↔ x ≤ 0 := fun x =>
    ⟨fun h => nonpos_of_mul_nonpos_right h hs, fun h => mul_nonpos_of_nonneg_of_nonpos hs.le h⟩
  ext θ
  simp only [mem_setOf_eq, wedge]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [top_Tcl_iff hs (flatPos_mem_Tcl hs le_rfl le_rfl (by norm_num)), flatPos_zero,
      show hgt θ 0 = 0 by simp [hgt], hgt_V1, hgt_V2]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨by simpa using (hm _).mp h1, by simpa using (hm _).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_rfl, (hm (cos θ)).mpr (by simpa using h1),
        (hm (cos (θ - π / 3))).mpr (by simpa using h2)⟩
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [top_Tcl_iff hs (flatPos_mem_Tcl hs zero_le_one le_rfl (by norm_num)),
      show θ - 2 * π / 3 - π / 3 = θ - π by ring, cos_sub_pi]
    have := hgt_V21 s θ
    rw [hgt_V1] at this ⊢
    constructor
    · rintro ⟨h0, -, h2⟩
      have := (mul_nonneg_iff_of_pos_left hs).mp h0
      exact ⟨(hm _).mp (by linarith), by linarith⟩
    · rintro ⟨h1, h2⟩
      have := (hm _).mpr h1
      exact ⟨(mul_nonneg_iff_of_pos_left hs).mpr (by linarith), le_rfl, by linarith⟩
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    rw [top_Tcl_iff hs (flatPos_mem_Tcl hs le_rfl zero_le_one (by norm_num)),
      show θ - 4 * π / 3 = θ - π / 3 - π by ring,
      show θ - π / 3 - π - π / 3 = θ - 2 * π / 3 - π by ring, cos_sub_pi, cos_sub_pi]
    have := hgt_V21 s θ
    rw [hgt_V2] at this ⊢
    constructor
    · rintro ⟨h0, h1, -⟩
      have := (mul_nonneg_iff_of_pos_left hs).mp h0
      have h3 : 0 ≤ s * cos (θ - 2 * π / 3) := by linarith
      have := (mul_nonneg_iff_of_pos_left hs).mp h3
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have := (mul_nonneg_iff_of_pos_left hs).mpr (show 0 ≤ cos (θ - 2 * π / 3) by linarith)
      exact ⟨(mul_nonneg_iff_of_pos_left hs).mpr (by linarith), by linarith, le_rfl⟩

/-- **Corner angle.** Each corner of `T̄` is a top for directions of total measure `2π/3`. -/
theorem integral_top_corner {s : ℝ} (hs : 0 < s) (j : Fin 3) :
    open Classical in
    ∫ θ in Ioc 0 (2 * π), ((if IsTop (Tcl s) θ
        (![flatPos s 0 0, flatPos s 1 0, flatPos s 0 1] j) then 1 else 0 : ℤ) : ℝ) =
      2 * π / 3 := by
  classical
  have hm := (isClosed_wedge (![0, 2 * π / 3, 4 * π / 3] j) (π / 3)).measurableSet
  have e : (fun θ => ((if IsTop (Tcl s) θ
      (![flatPos s 0 0, flatPos s 1 0, flatPos s 0 1] j) then 1 else 0 : ℤ) : ℝ)) =
      (wedge (![0, 2 * π / 3, 4 * π / 3] j) (π / 3)).indicator 1 := by
    funext θ
    rw [← top_corner_eq hs j]
    simp only [Set.indicator_apply, mem_setOf_eq, Pi.one_apply]
    split_ifs <;> simp
  rw [e, integral_indicator_one hm, measureReal_restrict_apply hm,
    wedge_vol _ (by positivity) (by linarith [pi_pos])]
  ring

/-! ### (c4c) Fixed points below the level, and the assembly of (c) -/

open Classical in
/-- The three corners of the flat triangle. -/
def vertsT (s : ℝ) : Finset ℂ := {flatPos s 0 0, flatPos s 1 0, flatPos s 0 1}

theorem vertsT_sub_Tcl {s : ℝ} (hs : 0 < s) {y : ℂ} (hy : y ∈ vertsT s) : y ∈ Tcl s := by
  simp only [vertsT, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact flatPos_mem_Tcl hs le_rfl le_rfl (by norm_num)
  · exact flatPos_mem_Tcl hs zero_le_one le_rfl (by norm_num)
  · exact flatPos_mem_Tcl hs le_rfl zero_le_one (by norm_num)

section Surf

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

include hZ hinj hpos hN hs

/-- The union of the pieces is the sublevel set. -/
theorem iUnion_piece (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    {T : Fin N × Fin
    N × Fin N}
    (hT : T ∈ surfTri Z) (u : ℝ) :
    (⋃ i : PI S.M s S.k u, piece Z s S W hW oW T u i.1) = {z | z ∈ Tcl s ∧ Fcl Z s S W hW oW T z ≤
        u} := by
  rw [sublevel_eq_pieces hZ hinj hpos hN hs S W hW oW hT u, Set.iUnion_subtype]

/-- Below the level, `τ(y)` is the top indicator of the triangle. -/
theorem tau_below (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} {y : ℂ} (hy : y ∈ Tcl s) (hf : Fcl Z s S W hW oW T y < u)
    (θ : ℝ) :
    open Classical in
    tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y =
      if IsTop (Tcl s) θ y then 1 else 0 := by
  have hU : (⋃ i : PI S.M s S.k u, piece Z s S W hW oW T u i.1) ∩
      Metric.closedBall y (u - Fcl Z s S W hW oW T y) =
      Tcl s ∩ Metric.closedBall y (u - Fcl Z s S W hW oW T y) := by
    rw [iUnion_piece hZ hinj hpos hN hs S W hW oW hT u]
    ext z
    simp only [mem_inter_iff, mem_setOf_eq, Metric.mem_closedBall]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      have := (fcl_lip hZ hinj hpos hN hs S W hW oW hT).dist_le_mul z h1 y hy
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
      linarith [le_abs_self (Fcl Z s S W hW oW T z - Fcl Z s S W hW oW T y)]
  exact tau_single (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1)
    (fun i => isCompact_piece hs S W hW oW T u i.1) (fun i => convex_piece S W hW oW T u i.1)
    (isCompact_Tcl hs) (convex_Tcl s) (sub_pos.mpr hf) hU θ

open Classical in
/-- **(c4c).** At a point off the level set `{f = u}`, `∫ τ(y) = 2π/3` if `y` is a corner below
the level, and `0` otherwise. -/
theorem integral_tau_fix (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) {T : Fin N ×
    Fin N × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} {y : ℂ} (hy : ¬ (y ∈ Tcl s ∧ Fcl Z s S W hW oW T y = u)) :
    ∫ θ in Ioc 0 (2 * π), (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ) =
      if y ∈ vertsT s ∧ Fcl Z s S W hW oW T y < u then 2 * π / 3 else 0 := by
  by_cases hin : y ∈ Tcl s ∧ Fcl Z s S W hW oW T y ≤ u
  · have hlt : Fcl Z s S W hW oW T y < u := lt_of_le_of_ne hin.2 fun h => hy ⟨hin.1, h⟩
    have e : (fun θ => (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)) =
        fun θ => ((if IsTop (Tcl s) θ y then 1 else 0 : ℤ) : ℝ) :=
      funext fun θ => by rw [tau_below hZ hinj hpos hN hs S W hW oW hT hin.1 hlt θ]
    rw [e]
    by_cases hv : y ∈ vertsT s
    · rw [if_pos ⟨hv, hlt⟩]
      simp only [vertsT, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact integral_top_corner hs 0
      · exact integral_top_corner hs 1
      · exact integral_top_corner hs 2
    · rw [if_neg fun h => hv h.1]
      simp only [vertsT, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact integral_top_noncorner hs hv
  · have hy' : y ∉ ⋃ i : PI S.M s S.k u, piece Z s S W hW oW T u i.1 := by
      rw [iUnion_piece hZ hinj hpos hN hs S W hW oW hT u]; exact hin
    have e : (fun θ => (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)) =
        fun _ => (0 : ℝ) :=
      funext fun θ => by rw [tau_eq_zero_of_notMem _ hy' θ]; simp
    rw [e, if_neg fun h => hin ⟨vertsT_sub_Tcl hs h.1, h.2.le⟩]
    simp

open Classical in
/-- **Brick (c), assembled.** For `T ∈ 𝒯` and a generic level `u`,

  `2π χ_N(pieces) = Σ_{p ∈ circC} |frontP p ∩ (0, 2π]| + (2π/3) #{corners V : f(V) < u}`
  `                 + Σ_{y ∈ fixC, y ∈ T̄, f(y) = u} ∫_0^{2π} τ(y, θ) dθ`. -/
theorem two_pi_chiN_front (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) {T : Fin N ×
    Fin N × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) :
    2 * π * (chiN (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) : ℝ) =
      ∑ p ∈ circC Z s S W hW oW T u, volume.real (frontP Z s S W hW oW T u p ∩ Ioc 0 (2 * π)) +
      2 * π / 3 * ((vertsT s).filter fun V => Fcl Z s S W hW oW T V < u).card +
      ∑ y ∈ (fixC Z s S W hW oW T u).filter (fun y => y ∈ Tcl s ∧ Fcl Z s S W hW oW T y = u),
        ∫ θ in Ioc 0 (2 * π), (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y :
            ℝ) := by
  rw [two_pi_chiN_pieces hs S W hW oW T hu, Fintype.sum_sum_type]
  have h1 : ∑ p : {p // p ∈ circC Z s S W hW oW T u}, ∫ θ in Ioc 0 (2 * π),
      (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ
        (ell (circC Z s S W hW oW T u) (fixC Z s S W hW oW T u) (Sum.inl p) θ) : ℝ) =
      ∑ p ∈ circC Z s S W hW oW T u, volume.real (frontP Z s S W hW oW T u p ∩ Ioc 0 (2 * π)) := by
    rw [← Finset.sum_coe_sort (circC Z s S W hW oW T u)]
    exact Finset.sum_congr rfl fun p _ =>
      integral_tau_front hZ hinj hpos hN hs S W hW oW hT hu p.2
  have h2 : ∑ y : {y // y ∈ fixC Z s S W hW oW T u}, ∫ θ in Ioc 0 (2 * π),
      (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ
        (ell (circC Z s S W hW oW T u) (fixC Z s S W hW oW T u) (Sum.inr y) θ) : ℝ) =
      ∑ y ∈ fixC Z s S W hW oW T u, ∫ θ in Ioc 0 (2 * π),
        (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ) :=
    Finset.sum_coe_sort (fixC Z s S W hW oW T u) fun y => ∫ θ in Ioc 0 (2 * π),
      (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)
  rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not (fixC Z s S W hW oW T u)
    (fun y => y ∈ Tcl s ∧ Fcl Z s S W hW oW T y = u)]
  have h3 : ∑ y ∈ (fixC Z s S W hW oW T u).filter
      (fun y => ¬ (y ∈ Tcl s ∧ Fcl Z s S W hW oW T y = u)), ∫ θ in Ioc 0 (2 * π),
        (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ) =
      ∑ y ∈ (fixC Z s S W hW oW T u).filter (fun y => ¬ (y ∈ Tcl s ∧ Fcl Z s S W hW oW T y = u)),
        if y ∈ (vertsT s).filter (fun V => Fcl Z s S W hW oW T V < u) then 2 * π / 3 else 0 := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [integral_tau_fix hZ hinj hpos hN hs S W hW oW hT (Finset.mem_filter.mp hy).2]
    simp only [Finset.mem_filter]
  have hsub : (vertsT s).filter (fun V => Fcl Z s S W hW oW T V < u) ⊆
      (fixC Z s S W hW oW T u).filter (fun y => ¬ (y ∈ Tcl s ∧ Fcl Z s S W hW oW T y = u)) := by
    intro V hV
    obtain ⟨hV, hlt⟩ := Finset.mem_filter.mp hV
    refine Finset.mem_filter.mpr ⟨?_, fun h => hlt.ne h.2⟩
    unfold fixC
    exact Finset.mem_union_right _ hV
  rw [h3, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul]
  ring

end Surf

end RouteAGL
end RSZ
