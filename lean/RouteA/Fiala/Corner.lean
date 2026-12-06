import Mathlib
import RouteA.Fiala.Area

/-!
# Route A, item 8, milestone M5: kinematics of a front corner

the polyhedral Fiala inequality, Step 5.

Two candidate functions `d_a + |x − p_a|` and `d_b + |x − p_b|` (`L = |p_b − p_a| > 0`) meet on
the level `u` at the corners where the circles of radii `r = u − d_a` and `q = u − d_b` about
`p_a`, `p_b` intersect. Seen from `p_a`, the corners lie at angle `±φ(u)` from the direction of
`p_b`, with `cos φ = (r² + L² − q²)/(2rL)` (`cornerAng`). Under transversality
(`|r − q| < L < r + q`):

* `circ_corner`: the two points at angle `θ₀ ± φ(u)` lie on both circles;
* `hasDerivAt_cornerAng`: `φ'(u) = ρ(u)/r`, where `ρ = (L² − (d_b − d_a)²)/√H` and
  `H = ((r + L)² − q²)(q² − (r − L)²)` (Heron);
* `cornerGam_le`: the angle `γ` at the corner between the two radii satisfies `γ ≤ 2ρ`
  (indeed `ρ = tan(γ/2)`); `corner_inner`: `cos γ` is the inner product of the unit radii.

So the arc of `p_a` that stays alive (`|θ − θ₀| ≥ φ`) loses length at rate `r φ' = ρ = tan(γ/2)`
at each corner, and the two arcs at a corner lose `2 tan(γ/2) ≥ γ`, the turning angle that
Gauss–Bonnet charges to the corner. This is the corner part of `Λ' ≤ 2πχ − ω`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real

/-- Heron's product `16·area²` for the triangle with sides `r, q, L`. -/
def heron (r q L : ℝ) : ℝ := ((r + L) ^ 2 - q ^ 2) * (q ^ 2 - (r - L) ^ 2)

/-- Cosine of the angle at `p_a` between `p_b` and a corner. -/
def cornerCos (L da db u : ℝ) : ℝ := ((u - da) ^ 2 + L ^ 2 - (u - db) ^ 2) / (2 * (u - da) * L)

/-- Angle at `p_a` between `p_b` and a corner. -/
def cornerAng (L da db u : ℝ) : ℝ := arccos (cornerCos L da db u)

/-- Rate `ρ` at which an alive arc loses length at a corner. -/
def cornerRate (L da db u : ℝ) : ℝ := (L ^ 2 - (db - da) ^ 2) / √(heron (u - da) (u - db) L)

/-- Angle `γ` at the corner between the radii from `p_a` and from `p_b`. -/
def cornerGam (L da db u : ℝ) : ℝ :=
  arccos (((u - da) ^ 2 + (u - db) ^ 2 - L ^ 2) / (2 * (u - da) * (u - db)))

section Transversal

variable {L da db u : ℝ}

theorem heron_pos {r q : ℝ} (_hr : 0 < r) (hq : 0 < q) (h1 : |r - q| < L) (h2 : L < r + q) :
    0 < heron r q L := by
  have ⟨h3, h4⟩ := abs_lt.1 h1
  unfold heron
  have e1 : (r + L) ^ 2 - q ^ 2 = (r + L - q) * (r + L + q) := by ring
  have e2 : q ^ 2 - (r - L) ^ 2 = (q - r + L) * (q + r - L) := by ring
  rw [e1, e2]
  apply mul_pos <;> apply mul_pos <;> linarith

theorem one_sub_cornerCos_sq (_hr : 0 < u - da) (hL : 0 < L) :
    1 - cornerCos L da db u ^ 2 = heron (u - da) (u - db) L / (2 * (u - da) * L) ^ 2 := by
  unfold cornerCos heron
  field_simp
  ring

theorem sqrt_one_sub_cornerCos_sq (hr : 0 < u - da) (hL : 0 < L) :
    √(1 - cornerCos L da db u ^ 2) = √(heron (u - da) (u - db) L) / (2 * (u - da) * L) := by
  rw [one_sub_cornerCos_sq hr hL, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

theorem cornerCos_mem (hr : 0 < u - da) (hq : 0 < u - db) (hL : 0 < L)
    (h1 : |db - da| < L) (h2 : L < (u - da) + (u - db)) :
    -1 < cornerCos L da db u ∧ cornerCos L da db u < 1 := by
  have hH := heron_pos (L := L) hr hq
    (by rw [show u - da - (u - db) = db - da by ring]; exact h1) h2
  have : cornerCos L da db u ^ 2 < 1 := by
    have := one_sub_cornerCos_sq (db := db) hr hL
    have : 0 < 1 - cornerCos L da db u ^ 2 := by rw [this]; positivity
    linarith
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 this)

/-- **Derivative of the corner angle.** -/
theorem hasDerivAt_cornerAng (hr : 0 < u - da) (hq : 0 < u - db) (hL : 0 < L)
    (h1 : |db - da| < L) (h2 : L < (u - da) + (u - db)) :
    HasDerivAt (cornerAng L da db) (cornerRate L da db u / (u - da)) u := by
  obtain ⟨hK1, hK2⟩ := cornerCos_mem hr hq hL h1 h2
  have hH := heron_pos (L := L) hr hq
    (by rw [show u - da - (u - db) = db - da by ring]; exact h1) h2
  -- derivative of the cosine
  have hnum : HasDerivAt (fun u => (u - da) ^ 2 + L ^ 2 - (u - db) ^ 2) (2 * (db - da)) u := by
    have h := ((((hasDerivAt_id' u).sub_const da).pow 2).add_const (L ^ 2)).sub
      (((hasDerivAt_id' u).sub_const db).pow 2)
    exact h.congr_deriv (by norm_num; ring)
  have hden : HasDerivAt (fun u => 2 * (u - da) * L) (2 * L) u := by
    have h := (((hasDerivAt_id' u).sub_const da).const_mul 2).mul_const L
    exact h.congr_deriv (by ring)
  have hden0 : 2 * (u - da) * L ≠ 0 := by positivity
  have hK := hnum.div hden hden0
  have hA := (hasDerivAt_arccos hK1.ne' hK2.ne).comp u hK
  have hA' : HasDerivAt (cornerAng L da db) _ u := hA
  refine hA'.congr_deriv ?_
  rw [sqrt_one_sub_cornerCos_sq hr hL]
  unfold cornerRate
  have hs : 0 < √(heron (u - da) (u - db) L) := Real.sqrt_pos.2 hH
  field_simp
  ring

theorem cornerRate_pos (hr : 0 < u - da) (hq : 0 < u - db) (h1 : |db - da| < L)
    (h2 : L < (u - da) + (u - db)) : 0 < cornerRate L da db u := by
  have hH := heron_pos (L := L) hr hq
    (by rw [show u - da - (u - db) = db - da by ring]; exact h1) h2
  unfold cornerRate
  apply div_pos _ (Real.sqrt_pos.2 hH)
  have h0 : 0 ≤ |db - da| := abs_nonneg _
  have : (db - da) ^ 2 < L ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ h1 h0 two_ne_zero
  linarith

/-- **Corner loss beats the turning angle.** `γ ≤ 2ρ` (in fact `ρ = tan(γ/2)`). -/
theorem cornerGam_le (hr : 0 < u - da) (hq : 0 < u - db) (h1 : |db - da| < L)
    (h2 : L < (u - da) + (u - db)) :
    cornerGam L da db u ≤ 2 * cornerRate L da db u := by
  have hL : 0 < L := by have := abs_nonneg (db - da); linarith
  set r := u - da with hrdef
  set q := u - db with hqdef
  have hrq : r - q = db - da := by rw [hrdef, hqdef]; ring
  have hH := heron_pos (L := L) hr hq (by rw [hrq]; exact h1) h2
  set C := (r ^ 2 + q ^ 2 - L ^ 2) / (2 * r * q) with hC
  have hsq : 1 - C ^ 2 = heron r q L / (2 * r * q) ^ 2 := by
    rw [hC]; unfold heron; field_simp; ring
  have hC1 : C ^ 2 < 1 := by
    have : 0 < 1 - C ^ 2 := by rw [hsq]; positivity
    linarith
  obtain ⟨hCm, hCp⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hC1)
  set γ := arccos C with hγ
  have hγeq : cornerGam L da db u = γ := rfl
  have hγ0 : 0 < γ := arccos_pos.2 hCp
  have hγπ : γ < π := arccos_lt_pi.2 hCm
  -- sin γ and 1 + cos γ
  have hsin : sin γ = √(heron r q L) / (2 * r * q) := by
    rw [hγ, sin_arccos, hsq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcos : cos γ = C := cos_arccos hCm.le hCp.le
  -- tan (γ/2) = sin γ / (1 + cos γ)
  have hc2 : 0 < cos (γ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htan : tan (γ / 2) = sin γ / (1 + cos γ) := by
    have e1 : sin γ = 2 * sin (γ / 2) * cos (γ / 2) := by
      rw [← sin_two_mul]; ring_nf
    have e2 : cos γ = 2 * cos (γ / 2) ^ 2 - 1 := by
      rw [← cos_two_mul]; ring_nf
    rw [tan_eq_sin_div_cos, e1, e2]
    field_simp
    ring
  have hle := le_tan (le_of_lt (half_pos hγ0)) (by linarith)
  -- identify the rate
  have hrate : cornerRate L da db u = sin γ / (1 + cos γ) := by
    unfold cornerRate
    rw [← hrdef, ← hqdef, hsin, hcos, hC, ← hrq]
    have hs : 0 < √(heron r q L) := Real.sqrt_pos.2 hH
    have hss : √(heron r q L) ^ 2 = heron r q L := Real.sq_sqrt hH.le
    have hden : 0 < (r + q) ^ 2 - L ^ 2 := by
      have : L ^ 2 < (r + q) ^ 2 := pow_lt_pow_left₀ h2 hL.le two_ne_zero
      linarith
    have hden' : 1 + (r ^ 2 + q ^ 2 - L ^ 2) / (2 * r * q) =
        ((r + q) ^ 2 - L ^ 2) / (2 * r * q) := by
      field_simp; ring
    rw [hden', div_div_div_cancel_right₀ (by positivity)]
    rw [div_eq_div_iff hs.ne' hden.ne']
    rw [← sq, hss]
    unfold heron
    ring
  rw [hγeq, hrate, ← htan]
  linarith

end Transversal

section Geometry

/-- Law of cosines for `circ`. -/
theorem norm_circ_circ_sq (p : ℂ) (r L θ₀ φ : ℝ) :
    ‖circ p r (θ₀ + φ) - circ p L θ₀‖ ^ 2 = r ^ 2 + L ^ 2 - 2 * r * L * cos φ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [circ, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im,
    Complex.mul_im]
  have e := cos_sub (θ₀ + φ) θ₀
  rw [add_sub_cancel_left] at e
  rw [e]
  linear_combination r ^ 2 * sin_sq_add_cos_sq (θ₀ + φ) + L ^ 2 * sin_sq_add_cos_sq θ₀

variable {L da db u : ℝ}

/-- **The corners lie on both circles.** -/
theorem circ_corner (p : ℂ) (θ₀ : ℝ) (hr : 0 < u - da) (hq : 0 < u - db) (hL : 0 < L)
    (h1 : |db - da| < L) (h2 : L < (u - da) + (u - db)) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ‖circ p (u - da) (θ₀ + σ * cornerAng L da db u) - circ p L θ₀‖ = u - db := by
  obtain ⟨hK1, hK2⟩ := cornerCos_mem hr hq hL h1 h2
  have hcos : cos (σ * cornerAng L da db u) = cornerCos L da db u := by
    rcases hσ with rfl | rfl
    · rw [one_mul]; exact cos_arccos hK1.le hK2.le
    · rw [neg_one_mul, cos_neg]; exact cos_arccos hK1.le hK2.le
  have hsq := norm_circ_circ_sq p (u - da) L θ₀ (σ * cornerAng L da db u)
  rw [hcos] at hsq
  unfold cornerCos at hsq
  have hsq' : ‖circ p (u - da) (θ₀ + σ * cornerAng L da db u) - circ p L θ₀‖ ^ 2 =
      (u - db) ^ 2 := by
    rw [hsq]; field_simp; ring
  exact (pow_left_inj₀ (norm_nonneg _) hq.le two_ne_zero).1 hsq'

/-- The cosine of the corner angle is the inner product of the two unit radii. -/
theorem corner_inner {pa pb x : ℂ} {r q L : ℝ} (ha : ‖x - pa‖ = r) (hb : ‖x - pb‖ = q)
    (hL : ‖pb - pa‖ = L) :
    ((x - pa) * (starRingEnd ℂ) (x - pb)).re = (r ^ 2 + q ^ 2 - L ^ 2) / 2 := by
  have h := Complex.normSq_sub (x - pa) (x - pb)
  rw [show x - pa - (x - pb) = pb - pa by ring] at h
  simp only [Complex.normSq_eq_norm_sq, ha, hb, hL] at h
  linarith

end Geometry

end RouteAGL
end RSZ
