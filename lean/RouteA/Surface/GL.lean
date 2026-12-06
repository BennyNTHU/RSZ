import Mathlib
import Bridge.ChandlerBridge

/-!
# Route A, item 7: local comparison between the lattice metric `g_L` and the round metric

On a strict Delaunay triangle `T = (xi, xj, xk)` (unit vectors), `g_L` is the pull-back of the
flat metric of the equilateral triangle `Δ_s` of side `s = a_N` through
`refMap s xi xj xk : Δ_s → conv T` (affine) followed by the radial projection to the sphere.
This file proves the per-triangle comparisons used by the distance comparison lemma
(`lem:dist` of the paper), with explicit constants:

* `refMap_dist_sq` : `‖refMap p − refMap q‖² = triForm s xi xj xk (p − q)`.
* `good_affine` : on a `0.01`-good triangle (`ChandlerSpec.triGood`) the affine part distorts
  lengths by at most `e^{±0.01}`.
* `bary_norm_sq`, `bary_inner_edge` : barycentric identities for unit vertices.
* `unit_chord_sq` : `‖x‖‖y‖·‖x̂ − ŷ‖² = ‖x − y‖² − (‖x‖ − ‖y‖)²`.
* `good_chord` : on a `0.01`-good triangle with `s ≤ 0.1`, for `p, q ∈ Δ_s`,
  `e^{-0.02}(1 − 1.3 s²)|p − q|² ≤ ‖P̂ − Q̂‖² ≤ e^{0.02}|p − q|²/(1 − 0.35 s²)`,
  `P = refMap p`, `Q = refMap q`, `P̂ = P/‖P‖` (the chord on the unit sphere).
* `good_step` : for `s ≤ 0.02` the great-circle distance `2 arcsin(‖P̂ − Q̂‖/2)` and `|p − q|`
  agree up to `e^{±0.011}`.
* `ref_diam` : `Δ_s` has diameter `s` (bad triangles have `g_L`-diameter `a_N`).
* `chain_surgery`, `dist_comparison` : the distance comparison (`lem:dist`) as a greedy surgery
  on a chain of pieces; one statement gives both the upper and the lower bound.

The global metric `g_L` (gluing the triangles of a triangulation of `S²`) is not constructed
here; see the progress report.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec
open scoped RealInnerProductSpace

/-- The affine map from the equilateral triangle of side `s` with vertices
`(0,0), (s,0), (s/2, s√3/2)` onto the triangle `xi, xj, xk`. -/
def refMap (s : ℝ) (xi xj xk : Space) (x y : ℝ) : Space :=
  xi + ((x - y / √3) / s) • (xj - xi) + ((2 * y / √3) / s) • (xk - xi)

theorem refMap_sub (s : ℝ) (xi xj xk : Space) (x y x' y' : ℝ) :
    refMap s xi xj xk x y - refMap s xi xj xk x' y' =
      (((x - x') - (y - y') / √3) / s) • (xj - xi) + ((2 * (y - y') / √3) / s) • (xk - xi) := by
  unfold refMap
  have h1 : ((x - x') - (y - y') / √3) / s = (x - y / √3) / s - (x' - y' / √3) / s := by ring
  have h2 : (2 * (y - y') / √3) / s = (2 * y / √3) / s - (2 * y' / √3) / s := by ring
  rw [h1, h2, sub_smul, sub_smul]
  abel

theorem refMap_dist_sq (s : ℝ) (xi xj xk : Space) (x y x' y' : ℝ) :
    ‖refMap s xi xj xk x y - refMap s xi xj xk x' y'‖ ^ 2 =
      triForm s xi xj xk (x - x') (y - y') := by
  rw [refMap_sub]; rfl

theorem le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

theorem exp_sq_half (t : ℝ) : exp (2 * t) = exp t ^ 2 := by
  rw [sq, ← exp_add]; ring_nf

/-- **Affine comparison** on a `0.01`-good triangle. -/
theorem good_affine {s : ℝ} {xi xj xk : Space} (hg : triGood s xi xj xk) (x y x' y' : ℝ) :
    exp (-0.01) * √((x - x') ^ 2 + (y - y') ^ 2) ≤
        ‖refMap s xi xj xk x y - refMap s xi xj xk x' y'‖ ∧
      ‖refMap s xi xj xk x y - refMap s xi xj xk x' y'‖ ≤
        exp 0.01 * √((x - x') ^ 2 + (y - y') ^ 2) := by
  obtain ⟨h1, h2⟩ := hg (x - x') (y - y')
  rw [← refMap_dist_sq] at h1 h2
  have hD : 0 ≤ (x - x') ^ 2 + (y - y') ^ 2 := by positivity
  have e1 : exp (-0.02) = exp (-0.01) ^ 2 := by rw [← exp_sq_half]; norm_num
  have e2 : exp 0.02 = exp 0.01 ^ 2 := by rw [← exp_sq_half]; norm_num
  constructor
  · apply le_of_sq_le_sq' (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hD, ← e1]; exact h1
  · apply le_of_sq_le_sq' (by positivity)
    rw [mul_pow, Real.sq_sqrt hD, ← e2]; exact h2

/-! ## Barycentric identities for unit vertices -/

section Bary

variable {xi xj xk : Space}

theorem bary_eq (a b : ℝ) :
    xi + a • (xj - xi) + b • (xk - xi) = (1 - a - b) • xi + a • xj + b • xk := by
  simp only [smul_sub, sub_smul, one_smul]; abel

theorem sq_dist_unit {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y - x‖ ^ 2 = 2 - 2 * ⟪x, y⟫ := by
  rw [norm_sub_sq_real, hx, hy, real_inner_comm]; ring

/-- `‖Σ λ_c x_c‖² = 1 − Σ_{c<d} λ_c λ_d |x_c − x_d|²` for unit vertices. -/
theorem bary_norm_sq (hi : ‖xi‖ = 1) (hj : ‖xj‖ = 1) (hk : ‖xk‖ = 1) (a b : ℝ) :
    ‖xi + a • (xj - xi) + b • (xk - xi)‖ ^ 2 =
      1 - ((1 - a - b) * a * ‖xj - xi‖ ^ 2 + (1 - a - b) * b * ‖xk - xi‖ ^ 2
        + a * b * ‖xk - xj‖ ^ 2) := by
  rw [bary_eq, sq_dist_unit hi hj, sq_dist_unit hi hk, sq_dist_unit hj hk,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hi, hj,
    hk, real_inner_comm xj xi, real_inner_comm xk xi, real_inner_comm xk xj]
  ring

/-- `⟪x_j − x_i, z⟫` for a barycentric point `z`. -/
theorem bary_inner_edge (hi : ‖xi‖ = 1) (hj : ‖xj‖ = 1) (hk : ‖xk‖ = 1) (a b : ℝ) :
    ⟪xj - xi, xi + a • (xj - xi) + b • (xk - xi)⟫ =
      (a - (1 - a - b)) * ‖xj - xi‖ ^ 2 / 2 + b * (‖xk - xi‖ ^ 2 - ‖xk - xj‖ ^ 2) / 2 := by
  rw [bary_eq, sq_dist_unit hi hj, sq_dist_unit hi hk, sq_dist_unit hj hk]
  simp only [inner_add_right, inner_sub_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hi, hj, real_inner_comm xj xi,
    real_inner_comm xk xi, real_inner_comm xk xj]
  ring

theorem bary_inner_edge' (hi : ‖xi‖ = 1) (hj : ‖xj‖ = 1) (hk : ‖xk‖ = 1) (a b : ℝ) :
    ⟪xk - xi, xi + a • (xj - xi) + b • (xk - xi)⟫ =
      (b - (1 - a - b)) * ‖xk - xi‖ ^ 2 / 2 + a * (‖xj - xi‖ ^ 2 - ‖xk - xj‖ ^ 2) / 2 := by
  rw [bary_eq, sq_dist_unit hi hj, sq_dist_unit hi hk, sq_dist_unit hj hk]
  simp only [inner_add_right, inner_sub_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hi, hk, real_inner_comm xj xi,
    real_inner_comm xk xi, real_inner_comm xk xj]
  ring

end Bary

/-! ## Radial projection -/

/-- `‖x‖‖y‖·‖x̂ − ŷ‖² = ‖x − y‖² − (‖x‖ − ‖y‖)²`. -/
theorem unit_chord_sq {x y : Space} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ * ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 = ‖x - y‖ ^ 2 - (‖x‖ - ‖y‖) ^ 2 := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_norm,
    abs_norm]
  field_simp
  ring


/-! ## Barycentric form of `triGood` -/

/-- The point with barycentric coordinates `(1 - a - b, a, b)`. -/
def bary (xi xj xk : Space) (a b : ℝ) : Space := xi + a • (xj - xi) + b • (xk - xi)

/-- Squared flat length in `Δ_s` of the barycentric displacement `(da, db)`. -/
def refSq (s da db : ℝ) : ℝ := s ^ 2 * (da ^ 2 + da * db + db ^ 2)

theorem refMap_eq_bary (s : ℝ) (xi xj xk : Space) (x y : ℝ) :
    refMap s xi xj xk x y = bary xi xj xk ((x - y / √3) / s) ((2 * y / √3) / s) := rfl

theorem quad_nonneg' (u v : ℝ) : 0 ≤ u ^ 2 + u * v + v ^ 2 := by
  nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]

theorem refSq_nonneg (s u v : ℝ) : 0 ≤ refSq s u v := by
  unfold refSq; exact mul_nonneg (sq_nonneg s) (quad_nonneg' u v)

section Good

variable {s : ℝ} {xi xj xk : Space}

theorem triGood_bary (hs : s ≠ 0) (hg : triGood s xi xj xk) (da db : ℝ) :
    exp (-0.02) * refSq s da db ≤ ‖da • (xj - xi) + db • (xk - xi)‖ ^ 2 ∧
      ‖da • (xj - xi) + db • (xk - xi)‖ ^ 2 ≤ exp 0.02 * refSq s da db := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := by positivity
  have e1 : (s * (da + db / 2) - s * √3 / 2 * db / √3) / s = da := by field_simp; ring
  have e2 : 2 * (s * √3 / 2 * db) / √3 / s = db := by field_simp
  have e3 : (s * (da + db / 2)) ^ 2 + (s * √3 / 2 * db) ^ 2 = refSq s da db := by
    unfold refSq; linear_combination (s ^ 2 * db ^ 2 / 4) * h3
  obtain ⟨h1, h2⟩ := hg (s * (da + db / 2)) (s * √3 / 2 * db)
  unfold triForm at h1 h2
  rw [e1, e2, e3] at h1 h2
  exact ⟨h1, h2⟩

theorem exp_num : 0.98 ≤ exp (-0.02) ∧ exp (-0.02) ≤ 1 ∧ 1 ≤ exp 0.02 ∧ exp 0.02 ≤ 1.0205 := by
  have h1 : 0.98 ≤ exp (-0.02) := by have := add_one_le_exp (-0.02 : ℝ); linarith
  have h2 : exp 0.02 * exp (-0.02) = 1 := by rw [← exp_add]; norm_num
  have h4 : 1 ≤ exp 0.02 := by have := add_one_le_exp (0.02 : ℝ); linarith
  have h3 : 0 < exp 0.02 := exp_pos _
  refine ⟨h1, ?_, h4, ?_⟩ <;> nlinarith

/-- Edge lengths of a good triangle. -/
theorem edge_bounds (hs : s ≠ 0) (hg : triGood s xi xj xk) :
    (0.98 * s ^ 2 ≤ ‖xj - xi‖ ^ 2 ∧ ‖xj - xi‖ ^ 2 ≤ 1.0205 * s ^ 2) ∧
    (0.98 * s ^ 2 ≤ ‖xk - xi‖ ^ 2 ∧ ‖xk - xi‖ ^ 2 ≤ 1.0205 * s ^ 2) ∧
    (0.98 * s ^ 2 ≤ ‖xk - xj‖ ^ 2 ∧ ‖xk - xj‖ ^ 2 ≤ 1.0205 * s ^ 2) := by
  obtain ⟨e1, -, -, e4⟩ := exp_num
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have r1 : refSq s 1 0 = s ^ 2 := by unfold refSq; ring
  have r2 : refSq s 0 1 = s ^ 2 := by unfold refSq; ring
  have r3 : refSq s (-1) 1 = s ^ 2 := by unfold refSq; ring
  obtain ⟨a1, a2⟩ := triGood_bary hs hg 1 0
  obtain ⟨b1, b2⟩ := triGood_bary hs hg 0 1
  obtain ⟨c1, c2⟩ := triGood_bary hs hg (-1) 1
  have v1 : (1 : ℝ) • (xj - xi) + (0 : ℝ) • (xk - xi) = xj - xi := by simp
  have v2 : (0 : ℝ) • (xj - xi) + (1 : ℝ) • (xk - xi) = xk - xi := by simp
  have v3 : (-1 : ℝ) • (xj - xi) + (1 : ℝ) • (xk - xi) = xk - xj := by
    simp only [neg_smul, one_smul]; abel
  rw [v1, r1] at a1 a2; rw [v2, r2] at b1 b2; rw [v3, r3] at c1 c2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [mul_le_mul_of_nonneg_right e1 hs2,
    mul_le_mul_of_nonneg_right e4 hs2]

variable (hi : ‖xi‖ = 1) (hj : ‖xj‖ = 1) (hk : ‖xk‖ = 1)
include hi hj hk

/-- Norms of points of a good triangle: `1 - 0.35 s² ≤ ‖P‖² ≤ 1`. -/
theorem bary_norm_bounds (hs : s ≠ 0) (hg : triGood s xi xj xk) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    1 - 0.35 * s ^ 2 ≤ ‖bary xi xj xk a b‖ ^ 2 ∧ ‖bary xi xj xk a b‖ ^ 2 ≤ 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := edge_bounds hs hg
  unfold bary
  rw [bary_norm_sq hi hj hk]
  have hc : 0 ≤ 1 - a - b := by linarith
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hE1 : 0 ≤ ‖xj - xi‖ ^ 2 := sq_nonneg _
  have hE2 : 0 ≤ ‖xk - xi‖ ^ 2 := sq_nonneg _
  have hE3 : 0 ≤ ‖xk - xj‖ ^ 2 := sq_nonneg _
  have hca := mul_nonneg hc ha
  have hcb := mul_nonneg hc hb
  have hab' := mul_nonneg ha hb
  have hsym : (1 - a - b) * a + (1 - a - b) * b + a * b ≤ 1 / 3 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - (1 - a - b)), sq_nonneg (b - (1 - a - b))]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a2 hca, mul_le_mul_of_nonneg_left b2 hcb,
      mul_le_mul_of_nonneg_left c2 hab', mul_le_mul_of_nonneg_left hsym hs2]
  · nlinarith [mul_nonneg hca hE1, mul_nonneg hcb hE2, mul_nonneg hab' hE3]

theorem inner_e1_bound (hs : s ≠ 0) (hg : triGood s xi xj xk) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    |⟪xj - xi, bary xi xj xk a b⟫| ≤ 0.531 * s ^ 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := edge_bounds hs hg
  unfold bary
  rw [bary_inner_edge hi hj hk]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hE1 : 0 ≤ ‖xj - xi‖ ^ 2 := sq_nonneg _
  have t1 : 0 ≤ 1 - (a - (1 - a - b)) := by linarith
  have t2 : 0 ≤ 1 + (a - (1 - a - b)) := by linarith
  have u1 : 0 ≤ ‖xk - xi‖ ^ 2 - ‖xk - xj‖ ^ 2 + 0.0405 * s ^ 2 := by linarith
  have u2 : 0 ≤ 0.0405 * s ^ 2 - (‖xk - xi‖ ^ 2 - ‖xk - xj‖ ^ 2) := by linarith
  have hb1 : 0 ≤ 1 - b := by linarith
  rw [abs_le]; constructor <;>
    nlinarith [mul_nonneg t1 hE1, mul_nonneg t2 hE1, mul_nonneg hb u1, mul_nonneg hb u2,
      mul_nonneg hb1 hs2]

theorem inner_e2_bound (hs : s ≠ 0) (hg : triGood s xi xj xk) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    |⟪xk - xi, bary xi xj xk a b⟫| ≤ 0.531 * s ^ 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := edge_bounds hs hg
  unfold bary
  rw [bary_inner_edge' hi hj hk]
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hE2 : 0 ≤ ‖xk - xi‖ ^ 2 := sq_nonneg _
  have t1 : 0 ≤ 1 - (b - (1 - a - b)) := by linarith
  have t2 : 0 ≤ 1 + (b - (1 - a - b)) := by linarith
  have u1 : 0 ≤ ‖xj - xi‖ ^ 2 - ‖xk - xj‖ ^ 2 + 0.0405 * s ^ 2 := by linarith
  have u2 : 0 ≤ 0.0405 * s ^ 2 - (‖xj - xi‖ ^ 2 - ‖xk - xj‖ ^ 2) := by linarith
  have ha1 : 0 ≤ 1 - a := by linarith
  rw [abs_le]; constructor <;>
    nlinarith [mul_nonneg t1 hE2, mul_nonneg t2 hE2, mul_nonneg ha u1, mul_nonneg ha u2,
      mul_nonneg ha1 hs2]

omit hi hj hk in
theorem abs_add_sq_le (u v : ℝ) : (|u| + |v|) ^ 2 ≤ 4 * (u ^ 2 + u * v + v ^ 2) := by
  have h1 : |u| ^ 2 = u ^ 2 := sq_abs u
  have h2 : |v| ^ 2 = v ^ 2 := sq_abs v
  have h3 : -(|u| * |v|) ≤ u * v := by rw [← abs_mul]; exact neg_abs_le _
  nlinarith [sq_nonneg (|u| - |v|)]

/-- `(⟪P - Q, M⟫)² ≤ 1.128 s² |p - q|²` for `M` in the triangle. -/
theorem inner_disp_sq (hs : s ≠ 0) (hg : triGood s xi xj xk) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b ≤ 1) (da db : ℝ) :
    ⟪da • (xj - xi) + db • (xk - xi), bary xi xj xk a b⟫ ^ 2 ≤
      1.128 * s ^ 2 * refSq s da db := by
  have h1 := inner_e1_bound hi hj hk hs hg ha hb hab
  have h2 := inner_e2_bound hi hj hk hs hg ha hb hab
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hB : |da * ⟪xj - xi, bary xi xj xk a b⟫ + db * ⟪xk - xi, bary xi xj xk a b⟫| ≤
      0.531 * s ^ 2 * (|da| + |db|) := by
    calc _ ≤ |da| * |⟪xj - xi, bary xi xj xk a b⟫| + |db| * |⟪xk - xi, bary xi xj xk a b⟫| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |da| * (0.531 * s ^ 2) + |db| * (0.531 * s ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = _ := by ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hB 2
  rw [sq_abs] at hsq
  have hq := abs_add_sq_le da db
  have hs4 : 0 ≤ s ^ 4 := by positivity
  unfold refSq
  calc _ ≤ (0.531 * s ^ 2 * (|da| + |db|)) ^ 2 := hsq
    _ = 0.281961 * s ^ 4 * (|da| + |db|) ^ 2 := by ring
    _ ≤ 0.281961 * s ^ 4 * (4 * (da ^ 2 + da * db + db ^ 2)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ 1.128 * s ^ 2 * (s ^ 2 * (da ^ 2 + da * db + db ^ 2)) := by
        nlinarith [mul_nonneg hs4 (quad_nonneg' da db)]

/-- **Chord comparison** on a `0.01`-good triangle: for `P, Q` in the triangle, the chord between
their radial projections compares with the flat distance `|p - q|` of `Δ_s`. -/
theorem good_chord (hs : 0 < s) (hs1 : s ≤ 0.1) (hg : triGood s xi xj xk) {a b a' b' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hab' : a' + b' ≤ 1) :
    bary xi xj xk a b ≠ 0 ∧ bary xi xj xk a' b' ≠ 0 ∧
    exp (-0.02) * (1 - 1.3 * s ^ 2) * refSq s (a - a') (b - b') ≤
      ‖‖bary xi xj xk a b‖⁻¹ • bary xi xj xk a b -
        ‖bary xi xj xk a' b'‖⁻¹ • bary xi xj xk a' b'‖ ^ 2 ∧
    (1 - 0.35 * s ^ 2) * ‖‖bary xi xj xk a b‖⁻¹ • bary xi xj xk a b -
        ‖bary xi xj xk a' b'‖⁻¹ • bary xi xj xk a' b'‖ ^ 2 ≤
      exp 0.02 * refSq s (a - a') (b - b') := by
  have hs0 : s ≠ 0 := hs.ne'
  obtain ⟨e1, e2, e3, e4⟩ := exp_num
  set P := bary xi xj xk a b with hP
  set Q := bary xi xj xk a' b' with hQ
  set R := refSq s (a - a') (b - b') with hR
  have hR0 : 0 ≤ R := refSq_nonneg _ _ _
  obtain ⟨p1, p2⟩ := bary_norm_bounds hi hj hk hs0 hg ha hb hab
  obtain ⟨q1, q2⟩ := bary_norm_bounds hi hj hk hs0 hg ha' hb' hab'
  rw [← hP] at p1 p2; rw [← hQ] at q1 q2
  have hs2 : s ^ 2 ≤ 0.01 := by nlinarith
  have hs2' : 0 ≤ s ^ 2 := sq_nonneg s
  set L := 1 - 0.35 * s ^ 2 with hL
  have hL1 : 0.9965 ≤ L := by rw [hL]; linarith
  set n1 := ‖P‖
  set n2 := ‖Q‖
  have hn1 : 0 ≤ n1 := norm_nonneg _
  have hn2 : 0 ≤ n2 := norm_nonneg _
  have hP0 : P ≠ 0 := by
    intro h; have : n1 = 0 := by simp [n1, h]
    rw [this] at p1; nlinarith
  have hQ0 : Q ≠ 0 := by
    intro h; have : n2 = 0 := by simp [n2, h]
    rw [this] at q1; nlinarith
  have hn1le : n1 ≤ 1 := by nlinarith
  have hn2le : n2 ≤ 1 := by nlinarith
  have hn12 : L ≤ n1 * n2 := by
    apply le_of_sq_le_sq' (mul_nonneg hn1 hn2)
    rw [mul_pow]
    calc L ^ 2 = L * L := sq L
      _ ≤ n1 ^ 2 * n2 ^ 2 := mul_le_mul p1 q1 (by linarith) (sq_nonneg _)
  have hdiff : P - Q = (a - a') • (xj - xi) + (b - b') • (xk - xi) := by
    simp only [hP, hQ, bary]; module
  have hsum : P + Q = (2 : ℝ) • bary xi xj xk ((a + a') / 2) ((b + b') / 2) := by
    simp only [hP, hQ, bary]; module
  obtain ⟨d1, d2⟩ := triGood_bary hs0 hg (a - a') (b - b')
  rw [← hdiff, ← hR] at d1 d2
  have hnn : n1 ^ 2 - n2 ^ 2 = 2 * ⟪P - Q, bary xi xj xk ((a + a') / 2) ((b + b') / 2)⟫ := by
    have : n1 ^ 2 - n2 ^ 2 = ⟪P - Q, P + Q⟫ := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm P Q]; ring
    rw [this, hsum, real_inner_smul_right]
  have hM := inner_disp_sq hi hj hk hs0 hg (a := (a + a') / 2) (b := (b + b') / 2)
    (by linarith) (by linarith) (by linarith) (a - a') (b - b')
  rw [← hdiff, ← hR] at hM
  have hsq : (n1 ^ 2 - n2 ^ 2) ^ 2 ≤ 4.512 * s ^ 2 * R := by
    rw [hnn, mul_pow]; norm_num; linarith
  have hpm : (n1 - n2) ^ 2 ≤ 1.132 * s ^ 2 * R := by
    have hplus : 3.986 ≤ (n1 + n2) ^ 2 := by
      have : (n1 + n2) ^ 2 = n1 ^ 2 + 2 * (n1 * n2) + n2 ^ 2 := by ring
      linarith
    have hfac : (n1 - n2) ^ 2 * (n1 + n2) ^ 2 = (n1 ^ 2 - n2 ^ 2) ^ 2 := by ring
    have hsR : 0 ≤ s ^ 2 * R := mul_nonneg hs2' hR0
    have h := mul_le_mul_of_nonneg_left hplus (sq_nonneg (n1 - n2))
    linarith
  have hch := unit_chord_sq hP0 hQ0
  set C := ‖n1⁻¹ • P - n2⁻¹ • Q‖ ^ 2
  have hC0 : 0 ≤ C := sq_nonneg _
  have hn12le : n1 * n2 ≤ 1 := mul_le_one₀ hn1le hn2 hn2le
  refine ⟨hP0, hQ0, ?_, ?_⟩
  · have hsR : 0 ≤ s ^ 2 * R := mul_nonneg hs2' hR0
    have h1 : n1 * n2 * C ≤ C := mul_le_of_le_one_left hC0 hn12le
    have h2 := mul_le_mul_of_nonneg_right e1 hsR
    have h3 : exp (-0.02) * (1 - 1.3 * s ^ 2) * R =
        exp (-0.02) * R - 1.3 * (exp (-0.02) * (s ^ 2 * R)) := by ring
    rw [h3]; linarith
  · have h1 : L * C ≤ n1 * n2 * C := mul_le_mul_of_nonneg_right hn12 hC0
    linarith [sq_nonneg (n1 - n2)]

omit hi hj hk in
/-- `Δ_s` has diameter `s`: `|p - q|² ≤ s²` for `p, q ∈ Δ_s`. -/
theorem ref_diam {a b a' b' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hab' : a' + b' ≤ 1) : refSq s (a - a') (b - b') ≤ s ^ 2 := by
  have hq : (a - a') ^ 2 + (a - a') * (b - b') + (b - b') ^ 2 ≤ 1 := by
    have hc : 0 ≤ 1 - a - b := by linarith
    have hc' : 0 ≤ 1 - a' - b' := by linarith
    nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg hb hc, mul_nonneg ha' hb',
      mul_nonneg ha' hc', mul_nonneg hb' hc', mul_nonneg ha ha', mul_nonneg hb hb',
      mul_nonneg hc hc']
  unfold refSq; nlinarith [sq_nonneg s]

end Good

/-! ## Arc versus chord on the unit sphere -/

/-- Great-circle distance between unit vectors in terms of the chord. -/
def sphDist (x y : Space) : ℝ := 2 * arcsin (‖x - y‖ / 2)

theorem chord_le_arc {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 2) : c ≤ 2 * arcsin (c / 2) := by
  have h1 : sin (arcsin (c / 2)) = c / 2 := sin_arcsin (by linarith) (by linarith)
  have h2 : sin (arcsin (c / 2)) ≤ arcsin (c / 2) := sin_le (arcsin_nonneg.mpr (by linarith))
  linarith

theorem arc_le_chord {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 2) :
    2 * arcsin (c / 2) ≤ c / √(1 - c ^ 2 / 4) := by
  have hx : c / 2 ∈ Set.Ioo (-(1 : ℝ)) 1 := ⟨by linarith, by linarith⟩
  have he : (c / 2) ^ 2 = c ^ 2 / 4 := by ring
  rw [arcsin_eq_arctan hx, he]
  have hy : 0 ≤ c / 2 / √(1 - c ^ 2 / 4) := by positivity
  have h := le_tan (arctan_nonneg.mpr hy) (arctan_lt_pi_div_two _)
  rw [tan_arctan] at h
  have : c / √(1 - c ^ 2 / 4) = 2 * (c / 2 / √(1 - c ^ 2 / 4)) := by ring
  linarith

theorem exp_small : 1.002 ≤ exp 0.002 ∧ exp (-0.002) * 1.002 ≤ 1 := by
  have h1 : 1.002 ≤ exp 0.002 := by have := add_one_le_exp (0.002 : ℝ); linarith
  have h2 : exp 0.002 * exp (-0.002) = 1 := by rw [← exp_add]; norm_num
  have h3 : 0 < exp (-0.002) := exp_pos _
  exact ⟨h1, by nlinarith⟩

/-- Real-variable core of `good_step`. -/
theorem arc_bounds_aux {s c R : ℝ} (hs : 0 < s) (hs1 : s ≤ 0.02) (hc0 : 0 ≤ c) (hR0 : 0 ≤ R)
    (hdiam : R ≤ s ^ 2) (hlo : exp (-0.02) * (1 - 1.3 * s ^ 2) * R ≤ c ^ 2)
    (hup : (1 - 0.35 * s ^ 2) * c ^ 2 ≤ exp 0.02 * R) :
    exp (-0.011) * √R ≤ 2 * arcsin (c / 2) ∧ 2 * arcsin (c / 2) ≤ exp 0.011 * √R := by
  obtain ⟨e1, e2, e3, e4⟩ := exp_num
  obtain ⟨f1, f2⟩ := exp_small
  have hs2 : s ^ 2 ≤ 0.0004 := by nlinarith
  have hs2' : 0 ≤ s ^ 2 := sq_nonneg s
  have hL : 0.99986 ≤ 1 - 0.35 * s ^ 2 := by linarith
  -- `c² ≤ 1.00015 e^{0.02} R` and `c² ≤ 0.00041`
  have hc2 : c ^ 2 ≤ 1.00015 * exp 0.02 * R := by
    have hER : 0 ≤ exp 0.02 * R := mul_nonneg (by linarith) hR0
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg c)]
  have hc2' : c ^ 2 ≤ 0.00041 := by
    have : exp 0.02 * R ≤ 1.0205 * 0.0004 := by
      calc exp 0.02 * R ≤ 1.0205 * R := mul_le_mul_of_nonneg_right e4 hR0
        _ ≤ 1.0205 * 0.0004 := by nlinarith
    nlinarith
  have hc2lt : c < 2 := by nlinarith
  have hsq11 : (exp 0.011) ^ 2 = exp 0.02 * exp 0.002 := by
    rw [← exp_sq_half, ← exp_add]; norm_num
  have hsq11' : (exp (-0.011)) ^ 2 = exp (-0.02) * exp (-0.002) := by
    rw [← exp_sq_half, ← exp_add]; norm_num
  constructor
  · -- lower bound: arc ≥ chord ≥ e^{-0.011} √R
    refine le_trans ?_ (chord_le_arc hc0 hc2lt.le)
    apply le_of_sq_le_sq' hc0
    rw [mul_pow, Real.sq_sqrt hR0, hsq11']
    have hE : 0 ≤ exp (-0.02) * R := mul_nonneg (exp_pos _).le hR0
    have h13 : 0.99948 ≤ 1 - 1.3 * s ^ 2 := by linarith
    have hm : exp (-0.02) * exp (-0.002) * R ≤ exp (-0.02) * (1 - 1.3 * s ^ 2) * R := by
      have : exp (-0.002) ≤ 1 - 1.3 * s ^ 2 := by nlinarith [exp_pos (-0.002)]
      nlinarith [mul_le_mul_of_nonneg_left this hE]
    linarith
  · -- upper bound: arc ≤ c / √(1 - c²/4) ≤ e^{0.011} √R
    refine le_trans (arc_le_chord hc0 hc2lt) ?_
    have hden : 0.9998 ≤ 1 - c ^ 2 / 4 := by linarith
    have hsd : 0 < √(1 - c ^ 2 / 4) := Real.sqrt_pos.mpr (by linarith)
    apply le_of_sq_le_sq' (by positivity)
    rw [div_pow, Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt hR0, hsq11,
      div_le_iff₀ (by linarith)]
    have hER : 0 ≤ exp 0.02 * R := mul_nonneg (by linarith) hR0
    have hk1 : 1.002 * 0.9998 * (exp 0.02 * R) ≤ exp 0.02 * exp 0.002 * R * (1 - c ^ 2 / 4) := by
      have h1 := mul_le_mul f1 hden (by norm_num) (exp_pos _).le
      have h2 := mul_le_mul_of_nonneg_left h1 hER
      calc 1.002 * 0.9998 * (exp 0.02 * R) = (exp 0.02 * R) * (1.002 * 0.9998) := by ring
        _ ≤ (exp 0.02 * R) * (exp 0.002 * (1 - c ^ 2 / 4)) := h2
        _ = _ := by ring
    linarith


section Step

variable {s : ℝ} {xi xj xk : Space} (hi : ‖xi‖ = 1) (hj : ‖xj‖ = 1) (hk : ‖xk‖ = 1)
include hi hj hk

/-- **Per-step comparison** on a `0.01`-good triangle with `s ≤ 0.02`: the great-circle distance
between the radial projections of `P, Q ∈ T` and the flat distance `|p - q|` of `Δ_s` agree up to
`e^{±0.011}`. -/
theorem good_step (hs : 0 < s) (hs1 : s ≤ 0.02) (hg : triGood s xi xj xk) {a b a' b' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (hab' : a' + b' ≤ 1) :
    exp (-0.011) * √(refSq s (a - a') (b - b')) ≤
        sphDist (‖bary xi xj xk a b‖⁻¹ • bary xi xj xk a b)
          (‖bary xi xj xk a' b'‖⁻¹ • bary xi xj xk a' b') ∧
      sphDist (‖bary xi xj xk a b‖⁻¹ • bary xi xj xk a b)
          (‖bary xi xj xk a' b'‖⁻¹ • bary xi xj xk a' b') ≤
        exp 0.011 * √(refSq s (a - a') (b - b')) := by
  obtain ⟨-, -, hlo, hup⟩ := good_chord hi hj hk hs (by linarith) hg ha hb hab ha' hb' hab'
  exact arc_bounds_aux hs hs1 (norm_nonneg _) (refSq_nonneg _ _ _)
    (ref_diam (s := s) ha hb hab ha' hb' hab') hlo hup

end Step

/-! ## The distance comparison as a chain surgery

`lem:dist` of the paper, in the form used there.  A path is cut at points `y 0, …, y m`; the
piece from `y k` to `y (k+1)` lies in the triangle `T k`.  `d` is a pseudo-metric (the one whose
distance is being bounded) and `dL` measures the pieces in the other metric.  On a good triangle
the step satisfies `d ≤ c · dL` (`good_step`, `c = e^{0.011}`); any two points of one bad
triangle have `d ≤ D` (`ref_diam`: `D = a_N` for `g_L`; for the round metric, the round
diameter).  The greedy surgery (jump from the first entry of a bad triangle to its last exit)
gives `d(y 0, y m) ≤ c Σ dL + D · #(bad triangles met)`.

Applied to a `g_L`-shortest path (`Σ dL = d_L`) with `d` the round distance, this is the lower
bound of `lem:dist`; applied to a round minimizing arc (`Σ d = d`) with the roles exchanged, it
is the upper bound. -/

section Chain

variable {α β : Type*} [DecidableEq β] (y : ℕ → α) (T : ℕ → β) (bad : β → Prop)
  [DecidablePred bad]

/-- Bad triangles met by the steps `j ≤ k < m`. -/
def badSet (j m : ℕ) : Finset β := ((Finset.Ico j m).filter (fun k => bad (T k))).image T

theorem badSet_mono {j j' m : ℕ} (h : j ≤ j') : badSet T bad j' m ⊆ badSet T bad j m := by
  intro t ht
  simp only [badSet, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
  obtain ⟨k, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
  exact ⟨k, ⟨⟨by omega, h2⟩, h3⟩, h4⟩

theorem chain_surgery (d dL : α → α → ℝ) (m : ℕ) (c D : ℝ) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hrefl : ∀ x, d x x ≤ 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hnn : ∀ k < m, 0 ≤ dL (y k) (y (k + 1)))
    (hgood : ∀ k < m, ¬ bad (T k) → d (y k) (y (k + 1)) ≤ c * dL (y k) (y (k + 1)))
    (hbad : ∀ k l, k ≤ l → l < m → T l = T k → bad (T k) → d (y k) (y (l + 1)) ≤ D) :
    ∀ j ≤ m, d (y j) (y m) ≤
      c * ∑ k ∈ Finset.Ico j m, dL (y k) (y (k + 1)) + D * (badSet T bad j m).card := by
  suffices H : ∀ n j, m - j = n → j ≤ m → d (y j) (y m) ≤
      c * ∑ k ∈ Finset.Ico j m, dL (y k) (y (k + 1)) + D * (badSet T bad j m).card from
    fun j hj => H _ j rfl hj
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hjn hj
  rcases eq_or_lt_of_le hj with rfl | hjm
  · simp [badSet, hrefl]
  have hsplit : ∑ k ∈ Finset.Ico j m, dL (y k) (y (k + 1)) =
      dL (y j) (y (j + 1)) + ∑ k ∈ Finset.Ico (j + 1) m, dL (y k) (y (k + 1)) :=
    Finset.sum_eq_sum_Ico_succ_bot hjm _
  by_cases hb : bad (T j)
  · classical
    set S := (Finset.Ico j m).filter (fun l => T l = T j) with hS
    have hjS : j ∈ S := by simp [S, hjm]
    have hSne : S.Nonempty := ⟨j, hjS⟩
    set l := S.max' hSne
    have hlS : l ∈ S := S.max'_mem hSne
    have hl : j ≤ l ∧ l < m ∧ T l = T j := by
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hlS
      exact ⟨hlS.1.1, hlS.1.2, hlS.2⟩
    have hmax : ∀ k, l < k → k < m → T k ≠ T j := by
      intro k hk hkm heq
      have hkS : k ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hkm⟩, heq⟩
      have := S.le_max' k hkS
      omega
    have IH := ih (m - (l + 1)) (by omega) (l + 1) rfl (by omega)
    have hstep := hbad j l hl.1 hl.2.1 hl.2.2 hb
    have hsum : ∑ k ∈ Finset.Ico (l + 1) m, dL (y k) (y (k + 1)) ≤
        ∑ k ∈ Finset.Ico j m, dL (y k) (y (k + 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
      intro k hk _
      simp only [Finset.mem_Ico] at hk
      exact hnn k hk.2
    have hnot : T j ∉ badSet T bad (l + 1) m := by
      intro hmem
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      exact hmax k (by omega) hk.1.2 heq
    have hsub : insert (T j) (badSet T bad (l + 1) m) ⊆ badSet T bad j m := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · simp only [badSet, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨j, ⟨⟨le_rfl, hjm⟩, hb⟩, rfl⟩
      · exact badSet_mono T bad (by omega) ht
    have hcard : (badSet T bad (l + 1) m).card + 1 ≤ (badSet T bad j m).card := by
      rw [← Finset.card_insert_of_notMem hnot]; exact Finset.card_le_card hsub
    have hcard' : ((badSet T bad (l + 1) m).card : ℝ) + 1 ≤ (badSet T bad j m).card := by
      exact_mod_cast hcard
    calc d (y j) (y m) ≤ d (y j) (y (l + 1)) + d (y (l + 1)) (y m) := htri _ _ _
      _ ≤ D + (c * ∑ k ∈ Finset.Ico (l + 1) m, dL (y k) (y (k + 1)) +
            D * (badSet T bad (l + 1) m).card) := add_le_add hstep IH
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left hsum hc, mul_le_mul_of_nonneg_left hcard' hD]
  · have IH := ih (m - (j + 1)) (by omega) (j + 1) rfl (by omega)
    have hcard : ((badSet T bad (j + 1) m).card : ℝ) ≤ (badSet T bad j m).card := by
      exact_mod_cast Finset.card_le_card (badSet_mono T bad (Nat.le_succ j))
    calc d (y j) (y m) ≤ d (y j) (y (j + 1)) + d (y (j + 1)) (y m) := htri _ _ _
      _ ≤ c * dL (y j) (y (j + 1)) + (c * ∑ k ∈ Finset.Ico (j + 1) m, dL (y k) (y (k + 1)) +
            D * (badSet T bad (j + 1) m).card) := add_le_add (hgood j hjm hb) IH
      _ ≤ _ := by rw [hsplit]; nlinarith [mul_le_mul_of_nonneg_left hcard hD]

/-- `lem:dist` in chain form: if the pieces are those of a shortest path for `dL`
(`Σ dL = dL(y 0, y m)`) and at most `nT` bad triangles are met, then
`d(y 0, y m) ≤ c · dL(y 0, y m) + D · nT`. -/
theorem dist_comparison (d dL : α → α → ℝ) (m nT : ℕ) (c D : ℝ) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hrefl : ∀ x, d x x ≤ 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hnn : ∀ k < m, 0 ≤ dL (y k) (y (k + 1)))
    (hgood : ∀ k < m, ¬ bad (T k) → d (y k) (y (k + 1)) ≤ c * dL (y k) (y (k + 1)))
    (hbad : ∀ k l, k ≤ l → l < m → T l = T k → bad (T k) → d (y k) (y (l + 1)) ≤ D)
    (hgeo : ∑ k ∈ Finset.range m, dL (y k) (y (k + 1)) = dL (y 0) (y m))
    (hnT : (badSet T bad 0 m).card ≤ nT) :
    d (y 0) (y m) ≤ c * dL (y 0) (y m) + D * nT := by
  have h := chain_surgery y T bad d dL m c D hc hD hrefl htri hnn hgood hbad 0 (Nat.zero_le m)
  rw [← Finset.range_eq_Ico, hgeo] at h
  have : D * ((badSet T bad 0 m).card : ℝ) ≤ D * nT :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hnT) hD
  linarith

end Chain

end RouteAGL
end RSZ
