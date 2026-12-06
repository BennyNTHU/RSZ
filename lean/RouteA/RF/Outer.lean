import Mathlib
import RouteA.RF.Net
import RouteA.RF.InnerFin

/-!
# Route A, item 8, milestone M8, brick (m6): the outer sweep


Lemma R_F, outer sweep (`Q(W′) ≤ −1`). The sources are the net sources of (m5e) off the inside
`I` of the inscribed polygon `P` of `∂U` (`U` the cap of radius `ρ = ℓλ` about `x₀`), with zero
offsets, so `f = d_L(·, sources)`; the sweep runs from a level `u₀ ∈ (a, b)` (brick (m5d)) for
the time `T = 17λ`.

* §1 The polygon seen from `x₀`: the side normals (`side_struct`), `x₀ ∈ I` (`x0_inside`),
  points of small gnomonic radius are in `I` (`in_inside`), `∂U ∩ I = ∅` (`cpt_notin`),
  `I ⊂ U` (`inside_sub_U`), and the gaps between corners are small (`gap_le`).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec Filter Topology InnerProductGeometry
open scoped ENNReal RealInnerProductSpace

/-! ## 1. The polygon seen from `x₀` -/

section Frame

variable {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
include hx₀ h1 h2 h01 h02 h12

/-- Expansion in the frame `x₀, e₁, e₂`. -/
theorem frame_expand (v : Space) : v = ⟪x₀, v⟫ • x₀ + ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h00 : ⟪x₀, x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀]; norm_num
  have h10 : ⟪e₁, x₀⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪e₂, x₀⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hv0 := real_inner_comm v x₀
  have hv1 := real_inner_comm v e₁
  have hv2 := real_inner_comm v e₂
  have := frame_complete hx₀ h1 h2 h01 h02 h12
    (n := v - (⟪x₀, v⟫ • x₀ + ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂)) ?_ ?_ ?_
  · exact (sub_eq_zero.mp this)
  all_goals
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, h11, h22, h00, h10, h20,
      h21, h01, h02, h12]
    linarith

/-- `⟪n, v⟫` in the frame. -/
theorem inner_expand (n v : Space) :
    ⟪n, v⟫ = ⟪n, x₀⟫ * ⟪x₀, v⟫ + ⟪n, e₁⟫ * ⟪e₁, v⟫ + ⟪n, e₂⟫ * ⟪e₂, v⟫ := by
  conv_lhs => rw [frame_expand hx₀ h1 h2 h01 h02 h12 v]
  simp only [inner_add_right, real_inner_smul_right]
  ring

/-- `‖v‖² = ⟪x₀, v⟫² + ⟪e₁, v⟫² + ⟪e₂, v⟫²`. -/
theorem normsq_expand (v : Space) : ‖v‖ ^ 2 = ⟪x₀, v⟫ ^ 2 + ⟪e₁, v⟫ ^ 2 + ⟪e₂, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_expand hx₀ h1 h2 h01 h02 h12 v v,
    real_inner_comm v x₀, real_inner_comm v e₁, real_inner_comm v e₂]
  ring

end Frame

section Sides

variable {N : ℕ} {Z : Fin N → Space} {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1)
  (h2 : ‖e₂‖ = 1) (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (P : PolyData Z x₀ e₁ e₂ ρ) (h3 : 3 ≤ P.Θ.card)
include hx₀ h1 h2 h01 h02 h12 hρ0 hρ h3

/-- **The side normal in the frame.** With `m` the middle and `h` the half gap of side `θ`:
`N_θ = n₀ x₀ + u (cos m e₁ + sin m e₂)` with `u > 0` and `cos ρ n₀ = −sin ρ cos h u`. -/
theorem side_struct {θ : ℝ} (hθ : θ ∈ P.Θ) :
    ∃ u : ℝ, 0 < u ∧ ⟪sideN P θ, e₁⟫ = u * cos ((θ + nxt P.Θ θ) / 2) ∧
      ⟪sideN P θ, e₂⟫ = u * sin ((θ + nxt P.Θ θ) / 2) ∧
      cos ρ * ⟪sideN P θ, x₀⟫ = -(sin ρ * cos ((nxt P.Θ θ - θ) / 2) * u) := by
  set β := nxt P.Θ θ with hβ
  set m := (θ + β) / 2 with hm
  set h := (β - θ) / 2 with hh
  set n := sideN P θ with hn
  have hθβ : θ < β := (nxt_spec P.sub hθ).1
  have hβ2 : β < θ + 2 * π := nxt_lt_two_pi_add P (by omega) hθ
  have hh0 : 0 < h := by rw [hh]; linarith
  have hhπ : h < π := by rw [hh]; linarith
  have hsρ : 0 < sin ρ := sin_pos_of_pos_of_lt_pi hρ0 (by linarith [pi_pos])
  have hsh : 0 < sin h := sin_pos_of_pos_of_lt_pi hh0 hhπ
  have hch : cos h < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hhπ.le hh0
    rwa [cos_zero] at this
  set u := ⟪n, e₁⟫ * cos m + ⟪n, e₂⟫ * sin m with hu
  set w := ⟪n, e₁⟫ * sin m - ⟪n, e₂⟫ * cos m with hw
  have eθ : θ = m - h := by rw [hm, hh]; ring
  have eβ : β = m + h := by rw [hm, hh]; ring
  have zA := sideN_A P θ
  have zB := sideN_B P θ
  rw [inner_cpt] at zA zB
  rw [← hβ, ← hn] at zB
  rw [← hn] at zA
  rw [eθ, cos_sub, sin_sub] at zA
  rw [eβ, cos_add, sin_add] at zB
  have kA : cos ρ * ⟪n, x₀⟫ + sin ρ * (cos h * u + sin h * w) = 0 := by
    rw [← zA, hu, hw]; ring
  have kB : cos ρ * ⟪n, x₀⟫ + sin ρ * (cos h * u - sin h * w) = 0 := by
    rw [← zB, hu, hw]; ring
  have hw0 : w = 0 := by
    have : sin ρ * sin h * w = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_pos hsρ hsh).ne'
    · exact h'
  have hn0 : cos ρ * ⟪n, x₀⟫ = -(sin ρ * cos h * u) := by
    rw [hw0] at kA; linarith
  have hmid := (side_signs hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ).2 m
    ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  rw [inner_cpt, ← hn] at hmid
  have hmid' : 0 < sin ρ * (1 - cos h) * u := by
    have : cos ρ * ⟪n, x₀⟫ + sin ρ * (cos m * ⟪n, e₁⟫ + sin m * ⟪n, e₂⟫) =
        sin ρ * (1 - cos h) * u := by rw [hn0, hu]; ring
    linarith
  have hu0 : 0 < u := by
    by_contra hle; push Not at hle
    have : sin ρ * (1 - cos h) * u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsρ.le (by linarith)) hle
    linarith
  have hsc := sin_sq_add_cos_sq m
  refine ⟨u, hu0, ?_, ?_, hn0⟩
  · have : ⟪n, e₁⟫ = u * cos m + w * sin m := by rw [hu, hw]; linear_combination -⟪n, e₁⟫ * hsc
    rw [this, hw0]; ring
  · have : ⟪n, e₂⟫ = u * sin m - w * cos m := by rw [hu, hw]; linear_combination -⟪n, e₂⟫ * hsc
    rw [this, hw0]; ring

/-- **`x₀` is inside `P`** once every gap between consecutive corners is `< π`. -/
theorem x0_inside (hgap : ∀ θ ∈ P.Θ, nxt P.Θ θ - θ < π) : ∀ θ ∈ P.Θ, ⟪sideN P θ, x₀⟫ < 0 := by
  intro θ hθ
  obtain ⟨u, hu, -, -, hn0⟩ := side_struct hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ
  have hθβ : θ < nxt P.Θ θ := (nxt_spec P.sub hθ).1
  have hsρ : 0 < sin ρ := sin_pos_of_pos_of_lt_pi hρ0 (by linarith [pi_pos])
  have hcρ : 0 < cos ρ := cos_pos_of_mem_Ioo ⟨by linarith, hρ⟩
  have hch : 0 < cos ((nxt P.Θ θ - θ) / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [hgap θ hθ]⟩
  have : cos ρ * ⟪sideN P θ, x₀⟫ < 0 := by rw [hn0]; have := mul_pos (mul_pos hsρ hch) hu; linarith
  by_contra hle; push Not at hle
  have := mul_nonneg hcρ.le hle
  linarith

/-- **Points of small gnomonic radius are inside `P`.** If every gap is `≤ 2h₀` (`h₀ ≤ π`) and
`w` has `⟪x₀, w⟫ > 0` and `|(⟪e₁, w⟫, ⟪e₂, w⟫)| < tan ρ cos h₀ ⟪x₀, w⟫`, then `w ∈ I`. -/
theorem in_inside {h₀ : ℝ} (hh₀ : h₀ ≤ π) (hgap : ∀ θ ∈ P.Θ, nxt P.Θ θ - θ ≤ 2 * h₀)
    {w : Space} (hw0 : 0 < ⟪x₀, w⟫)
    (hw : √(⟪e₁, w⟫ ^ 2 + ⟪e₂, w⟫ ^ 2) < tan ρ * cos h₀ * ⟪x₀, w⟫) : w ∈ Inside P := by
  intro θ hθ
  obtain ⟨u, hu, hn1, hn2, hn0⟩ := side_struct hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ
  set m := (θ + nxt P.Θ θ) / 2
  set h := (nxt P.Θ θ - θ) / 2 with hh
  have hθβ : θ < nxt P.Θ θ := (nxt_spec P.sub hθ).1
  have hcρ : 0 < cos ρ := cos_pos_of_mem_Ioo ⟨by linarith, hρ⟩
  have hsρ : 0 < sin ρ := sin_pos_of_pos_of_lt_pi hρ0 (by linarith [pi_pos])
  have hcos : cos h₀ ≤ cos h :=
    cos_le_cos_of_nonneg_of_le_pi (by rw [hh]; linarith) hh₀ (by linarith [hgap θ hθ])
  set a := ⟪x₀, w⟫
  set w₁ := ⟪e₁, w⟫
  set w₂ := ⟪e₂, w⟫
  have hexp := inner_expand hx₀ h1 h2 h01 h02 h12 (sideN P θ) w
  rw [hn1, hn2] at hexp
  -- Cauchy–Schwarz for the azimuthal part
  have hX : w₁ * cos m + w₂ * sin m ≤ √(w₁ ^ 2 + w₂ ^ 2) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [sq_nonneg (w₁ * sin m - w₂ * cos m), sin_sq_add_cos_sq m]
  have htan : tan ρ * cos ρ = sin ρ := tan_mul_cos hcρ.ne'
  have key : cos ρ * ⟪sideN P θ, w⟫ < 0 := by
    have e1 : cos ρ * ⟪sideN P θ, w⟫ = a * (cos ρ * ⟪sideN P θ, x₀⟫) +
        cos ρ * u * (w₁ * cos m + w₂ * sin m) := by rw [hexp]; ring
    rw [e1, hn0]
    have h4 : cos ρ * u * (w₁ * cos m + w₂ * sin m) ≤ cos ρ * u * √(w₁ ^ 2 + w₂ ^ 2) :=
      mul_le_mul_of_nonneg_left hX (mul_nonneg hcρ.le hu.le)
    have h5 : cos ρ * u * √(w₁ ^ 2 + w₂ ^ 2) < cos ρ * u * (tan ρ * cos h₀ * a) :=
      mul_lt_mul_of_pos_left hw (mul_pos hcρ hu)
    have h6 : cos ρ * u * (tan ρ * cos h₀ * a) = sin ρ * cos h₀ * u * a := by
      rw [← htan]; ring
    have h7 : sin ρ * cos h₀ * u * a ≤ sin ρ * cos h * u * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcos hsρ.le) hu.le) hw0.le
    nlinarith
  by_contra hle; push Not at hle
  have := mul_nonneg hcρ.le hle
  linarith

/-- **Angle form of `in_inside`.** -/
theorem in_inside_ang {h₀ : ℝ} (hh₀ : h₀ ≤ π / 2) (hgap : ∀ θ ∈ P.Θ, nxt P.Θ θ - θ ≤ 2 * h₀)
    {p : Space} (hp : ‖p‖ = 1)
    (hA : sin (angle x₀ p) < tan ρ * cos h₀ * cos (angle x₀ p)) : p ∈ Inside P := by
  have hc : cos (angle x₀ p) = ⟪x₀, p⟫ := by
    rw [cos_angle, hx₀, hp]; ring
  have hs0 : 0 ≤ sin (angle x₀ p) :=
    sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
  have htan : 0 < tan ρ := tan_pos_of_pos_of_lt_pi_div_two hρ0 hρ
  have hh0 : 0 ≤ h₀ := by
    have := (nxt_spec P.sub P.zero_mem).1
    linarith [hgap 0 P.zero_mem]
  have hch : 0 ≤ cos h₀ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hh₀⟩
  have hn := normsq_expand hx₀ h1 h2 h01 h02 h12 p
  rw [hp] at hn
  have hsq : √(⟪e₁, p⟫ ^ 2 + ⟪e₂, p⟫ ^ 2) = sin (angle x₀ p) := by
    have : ⟪e₁, p⟫ ^ 2 + ⟪e₂, p⟫ ^ 2 = sin (angle x₀ p) ^ 2 := by
      rw [sin_sq, hc]; linarith
    rw [this, Real.sqrt_sq hs0]
  rw [hc] at hA
  have hpos : 0 < ⟪x₀, p⟫ := by
    by_contra hle; push Not at hle
    have : tan ρ * cos h₀ * ⟪x₀, p⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htan.le hch) hle
    linarith
  exact in_inside hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 (by linarith) hgap hpos
    (by rw [hsq]; exact hA)

omit hx₀ h1 h2 h01 h02 h12 hρ0 hρ h3 in
/-- Every angle in `[0, 2π)` lies in some `[θ, nxt θ)`. -/
theorem cover_arc {φ : ℝ} (hφ : φ ∈ Ico 0 (2 * π)) :
    ∃ θ ∈ P.Θ, θ ≤ φ ∧ φ < nxt P.Θ θ := by
  classical
  set S := P.Θ.filter (· ≤ φ)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨P.zero_mem, hφ.1⟩⟩
  obtain ⟨hθ, hθφ⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  refine ⟨S.max' hS, hθ, hθφ, ?_⟩
  by_contra hle; push Not at hle
  rcases nxt_mem_or P (S.max' hS) with hm | hm
  · have := Finset.le_max' S _ (Finset.mem_filter.mpr ⟨hm, hle⟩)
    linarith [(nxt_spec P.sub hθ).1]
  · rw [hm] at hle; linarith [hφ.2]

/-- **`∂U ∩ I = ∅`.** -/
theorem cpt_notin (φ : ℝ) : cpt x₀ e₁ e₂ ρ φ ∉ Inside P := by
  set φ' := toIcoMod two_pi_pos 0 φ
  have hφ' : φ' ∈ Ico 0 (2 * π) := by
    have := toIcoMod_mem_Ico two_pi_pos 0 φ; rwa [zero_add] at this
  have hcpt : cpt x₀ e₁ e₂ ρ φ = cpt x₀ e₁ e₂ ρ φ' := by
    have e := toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 φ
    rw [zsmul_eq_mul] at e
    conv_lhs => rw [← e]
    simp only [cpt, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    rfl
  rw [hcpt]
  intro hin
  obtain ⟨θ, hθ, hθφ, hφn⟩ := cover_arc P hφ'
  have hneg := hin θ hθ
  rcases eq_or_lt_of_le hθφ with he | hlt
  · rw [← he, sideN_A P θ] at hneg; exact lt_irrefl 0 hneg
  · have := (side_signs hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ).2 φ' ⟨hlt, hφn⟩
    linarith

/-- **`I ⊂ U`**: a unit vector inside `P` is within angle `ρ` of `x₀` (given `x₀ ∈ I`). -/
theorem inside_sub_U (hin : ∀ θ ∈ P.Θ, ⟪sideN P θ, x₀⟫ < 0) {p : Space} (hp : ‖p‖ = 1)
    (hpI : p ∈ Inside P) : angle x₀ p < ρ := by
  by_contra hA; push Not at hA
  have hc : cos (angle x₀ p) = ⟪x₀, p⟫ := by rw [cos_angle, hx₀, hp]; ring
  have hn := normsq_expand hx₀ h1 h2 h01 h02 h12 p
  rw [hp] at hn
  have hs0 : 0 ≤ sin (angle x₀ p) :=
    sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
  have hcρ : 0 < cos ρ := cos_pos_of_mem_Ioo ⟨by linarith, hρ⟩
  have hsρ : 0 < sin ρ := sin_pos_of_pos_of_lt_pi hρ0 (by linarith [pi_pos])
  set c := ⟪x₀, p⟫ with hcd
  set w₁ := ⟪e₁, p⟫
  set w₂ := ⟪e₂, p⟫
  set R := √(w₁ ^ 2 + w₂ ^ 2) with hRd
  have hR : R = sin (angle x₀ p) := by
    have : w₁ ^ 2 + w₂ ^ 2 = sin (angle x₀ p) ^ 2 := by rw [sin_sq, hc]; linarith
    rw [hRd, this, Real.sqrt_sq hs0]
  have hexp : ∀ θ, ⟪sideN P θ, p⟫ =
      ⟪sideN P θ, x₀⟫ * c + ⟪sideN P θ, e₁⟫ * w₁ + ⟪sideN P θ, e₂⟫ * w₂ :=
    fun θ => inner_expand hx₀ h1 h2 h01 h02 h12 _ p
  have hang0 : 0 < angle x₀ p := lt_of_lt_of_le hρ0 hA
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (w₁ ^ 2 + w₂ ^ 2)) with hR0 | hR0
  · -- `p = ±x₀`; `p = x₀` has angle `0`
    have hw : w₁ ^ 2 + w₂ ^ 2 = 0 := by
      have := Real.sqrt_eq_zero'.mp hR0.symm
      nlinarith [sq_nonneg w₁, sq_nonneg w₂]
    have hw1 : w₁ = 0 := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
    have hw2 : w₂ = 0 := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
    have hc1 : c < 1 := by
      have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (angle_le_pi x₀ p) hang0
      rw [cos_zero, hc] at this; exact this
    have hcm : c = -1 := by nlinarith
    have := hpI 0 P.zero_mem
    rw [hexp, hw1, hw2, hcm] at this
    linarith [hin 0 P.zero_mem]
  · set z : ℂ := ⟨w₁, w₂⟩
    have hzn : ‖z‖ = R := by rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hzn; linarith
    have hcos : cos (Complex.arg z) = w₁ / R := by rw [Complex.cos_arg hz0, hzn]
    have hsin : sin (Complex.arg z) = w₂ / R := by rw [Complex.sin_arg, hzn]
    have hnot := cpt_notin hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 (Complex.arg z)
    simp only [Inside, Set.mem_setOf_eq, not_forall, not_lt] at hnot
    obtain ⟨θ, hθ, hge⟩ := hnot
    rw [inner_cpt, hcos, hsin] at hge
    set n₀ := ⟪sideN P θ, x₀⟫
    set n₁ := ⟪sideN P θ, e₁⟫
    set n₂ := ⟪sideN P θ, e₂⟫
    have hn0 : n₀ < 0 := hin θ hθ
    set B := w₁ / R * n₁ + w₂ / R * n₂ with hB
    have hRB : R * B = n₁ * w₁ + n₂ * w₂ := by
      rw [hB, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hR0.ne',
        mul_div_cancel₀ _ hR0.ne']
      ring
    have hBpos : 0 < B := by
      have : 0 < sin ρ * B := by nlinarith
      by_contra hle; push Not at hle
      have := mul_nonpos_of_nonneg_of_nonpos hsρ.le hle
      linarith
    have hpθ := hpI θ hθ
    rw [hexp] at hpθ
    have e2 : n₀ * c + n₁ * w₁ + n₂ * w₂ = n₀ * c + R * B := by rw [hRB]; ring
    rw [e2] at hpθ
    rcases le_or_gt c 0 with hc0 | hc0
    · have := mul_nonneg_of_nonpos_of_nonpos hn0.le hc0
      have := mul_pos hR0 hBpos
      linarith
    · have hlt : angle x₀ p < π / 2 := by
        by_contra hge'; push Not at hge'
        have := cos_nonpos_of_pi_div_two_le_of_le hge' (by linarith [angle_le_pi x₀ p, pi_pos])
        rw [hc] at this; linarith
      have hcle : c ≤ cos ρ := by
        rw [← hc]; exact cos_le_cos_of_nonneg_of_le_pi hρ0.le (angle_le_pi _ _) hA
      have hsle : sin ρ ≤ R := by
        rw [hR]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hlt.le hA
      have k1 : n₀ * cos ρ ≤ n₀ * c := mul_le_mul_of_nonpos_left hcle hn0.le
      have k2 : sin ρ * B ≤ R * B := mul_le_mul_of_nonneg_right hsle hBpos.le
      have k3 : 0 ≤ cos ρ * n₀ + sin ρ * B := hge
      linarith [mul_comm n₀ (cos ρ)]

omit hx₀ h01 h02 h3 in
/-- **The gaps are small.** If every triangle has chord diameter `≤ D` and
`D < 2 sin ρ sin h₀` (`0 < h₀ ≤ π/2`), every gap between consecutive corners is `≤ 2h₀`. -/
theorem gap_le {D h₀ : ℝ}
    (hD : ∀ t ∈ surfTri Z, ∀ p ∈ region Z t, ∀ q ∈ region Z t, ‖p - q‖ ≤ D)
    (hh₀ : 0 < h₀) (hDlt : D < 2 * sin ρ * sin h₀) :
    ∀ θ ∈ P.Θ, nxt P.Θ θ - θ ≤ 2 * h₀ := by
  intro θ hθ
  by_contra hlt; push Not at hlt
  have hθβ := (nxt_spec P.sub hθ).1
  have ha := P.arc θ hθ θ ⟨le_rfl, hθβ.le⟩
  have hb := P.arc θ hθ (θ + 2 * h₀) ⟨by linarith, by linarith⟩
  have hd := hD _ (P.T_mem θ hθ) _ ha _ hb
  have hn := norm_sub_cpt_sq (x₀ := x₀) h1 h2 h12 ρ θ (θ + 2 * h₀)
  rw [show (θ - (θ + 2 * h₀)) / 2 = -h₀ by ring, sin_neg] at hn
  have h0 := norm_nonneg (cpt x₀ e₁ e₂ ρ θ - cpt x₀ e₁ e₂ ρ (θ + 2 * h₀))
  have hsq : (2 * sin ρ * sin h₀) ^ 2 ≤ D ^ 2 := by
    rw [show (2 * sin ρ * sin h₀) ^ 2 = (2 * sin ρ * -sin h₀) ^ 2 by ring, ← hn]
    exact pow_le_pow_left₀ h0 hd 2
  have hsρ : 0 < sin ρ := sin_pos_of_pos_of_lt_pi hρ0 (by linarith [pi_pos])
  nlinarith

end Sides


/-! ## 2. The thin strip inside `P` -/

section Strip

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
  {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (P : PolyData Z x₀ e₁ e₂ ρ) (h3 : 3 ≤ P.Θ.card)
  {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}
include hZ hinj hpos hN hs hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ h3

/-- **Area of the strip `I ∩ {f < b}`** (the per-triangle inclusion of `band_area_le` uses only
`ζ ∈ I` and `f < b`). -/
theorem inside_area_le {K b₀ : ℝ} (hK : 0 ≤ K) (hcfg : Cfg P s K b₀)
    (hsrc : ∀ a ∈ W, Sr.Y a ∉ Inside P) {b : ℝ} (hb : 0 < b) (hbb : b ≤ b₀) :
    ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ Inside P ∧
      Ftri Z s Sr W hW oW T z < b} ≤
      ENNReal.ofReal (b * P.len s + (4 * (surfTri Z).card * (Qpts Z P).card * (K + 6) ^ 2 +
        4 * ((surfTri Z).card + 1) * P.Θ.card) * b ^ 2) := by
  classical
  have hb0 := hb.le
  have hr0 : 0 ≤ (K + 6) * b := by positivity
  have hTb : ∀ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ Inside P ∧
      Ftri Z s Sr W hW oW T z < b} ≤ volume (CB Z P s T ((K + 6) * b)) +
        ∑ θ ∈ P.Θ, volume (A1 P s θ T b ∪ A2 P s θ T b) := by
    intro T hT
    refine (measure_mono (t := CB Z P s T ((K + 6) * b) ∪
      ⋃ θ ∈ P.Θ, (A1 P s θ T b ∪ A2 P s θ T b)) ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    rintro ζ ⟨hζ, hI, hb'⟩
    simp only [Ftri, Set.piecewise_eq_of_mem _ _ _ hζ] at hb'
    rcases band_classify hZ hinj hpos hN hs hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3 hK hb hbb hcfg
      hsrc hT hζ hI hb' with h | ⟨θ, hθ, h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨θ, hθ, h⟩)
  have hθb : ∀ θ ∈ P.Θ, ∑ T ∈ surfTri Z, volume (A1 P s θ T b ∪ A2 P s θ T b) ≤
      ENNReal.ofReal (b * slen P s θ + 4 * ((surfTri Z).card + 1) * b ^ 2) := by
    intro θ hθ
    have hsl := slen_nonneg P s θ
    have hA2e : ¬ Along P θ → ∀ U, A2 P s θ U b = ∅ := fun hal U =>
      Set.eq_empty_iff_forall_notMem.mpr fun ζ hζ => hal hζ.2.2.1
    have hper : ∀ T ∈ surfTri Z, volume (A1 P s θ T b ∪ A2 P s θ T b) ≤
        ENNReal.ofReal (b * (slen P s θ + 4 * b)) := by
      intro T hT
      by_cases hal : Along P θ
      · rw [A1_empty hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3 hθ hal, Set.empty_union]
        exact vol_A2 hZ hinj hpos hN hs P hθ hT hb0
      · rw [hA2e hal, Set.union_empty]; exact vol_A1 hs P hθ T hb0
    by_cases hl : slen P s θ = 0
    · refine (sum_vol_card _ _ hper (m := (surfTri Z).card)
        (Finset.card_filter_le _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hl]; nlinarith
    · refine (sum_vol_card _ _ hper (m := 1) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · refine Finset.card_le_one.mpr fun T hT T' hT' => ?_
        rw [Finset.mem_filter] at hT hT'
        by_cases hal : Along P θ
        · rw [A1_empty hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3 hθ hal, Set.empty_union] at hT hT'
          exact A2_unique hZ hinj hpos hN P hθ hl hT.1 hT'.1 hT.2 hT'.2
        · rw [hA2e hal, Set.union_empty] at hT hT'
          obtain ⟨ζ, hζ⟩ := hT.2
          obtain ⟨ζ', hζ'⟩ := hT'.2
          exact hζ.2.1.symm.trans hζ'.2.1
      · have : (0 : ℝ) ≤ (surfTri Z).card := Nat.cast_nonneg _
        push_cast; nlinarith
  have hsumT : ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ Inside P ∧
      Ftri Z s Sr W hW oW T z < b} ≤ ∑ T ∈ surfTri Z, volume (CB Z P s T ((K + 6) * b)) +
        ∑ θ ∈ P.Θ, ∑ T ∈ surfTri Z, volume (A1 P s θ T b ∪ A2 P s θ T b) := by
    calc _ ≤ ∑ T ∈ surfTri Z, (volume (CB Z P s T ((K + 6) * b)) +
          ∑ θ ∈ P.Θ, volume (A1 P s θ T b ∪ A2 P s θ T b)) := Finset.sum_le_sum hTb
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hCBsum : ∑ T ∈ surfTri Z, volume (CB Z P s T ((K + 6) * b)) ≤
      ENNReal.ofReal ((surfTri Z).card * ((Qpts Z P).card * (4 * ((K + 6) * b) ^ 2))) := by
    calc _ ≤ ∑ T ∈ surfTri Z, ENNReal.ofReal ((Qpts Z P).card * (4 * ((K + 6) * b) ^ 2)) :=
          Finset.sum_le_sum fun T hT => vol_CB hZ hinj hpos hN P hT hr0
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg (surfTri Z).card), ENNReal.ofReal_natCast]
  have hnn : ∀ θ ∈ P.Θ, 0 ≤ b * slen P s θ + 4 * ((surfTri Z).card + 1) * b ^ 2 :=
    fun θ _ => add_nonneg (mul_nonneg hb0 (slen_nonneg P s θ)) (by positivity)
  have hAsum : ∑ θ ∈ P.Θ, ∑ T ∈ surfTri Z, volume (A1 P s θ T b ∪ A2 P s θ T b) ≤
      ENNReal.ofReal (∑ θ ∈ P.Θ, (b * slen P s θ + 4 * ((surfTri Z).card + 1) * b ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_le_sum hθb
  refine hsumT.trans ((add_le_add hCBsum hAsum).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg hnn)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← len_eq_sum, Finset.sum_const, nsmul_eq_mul]
  apply le_of_eq
  ring


/-- **Brick (m5d), strengthened.** As `lam_le_len`, and moreover `b ≤ ε` and the strip
`I ∩ {f < b}` has total flat area `≤ b (len(P) + ε)` for any sources off `I`. -/
theorem lam_le_len2 {ε : ℝ} (hε : 0 < ε) : ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ ε ∧
    (∀ (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty) (oW : Fin Sr.M → NNReal),
      (∀ j ∈ W, Sr.Y j ∉ Inside P) →
      ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ Inside P ∧
        Ftri Z s Sr W hW oW T z < b} ≤ ENNReal.ofReal (b * (P.len s + ε))) ∧
    ∀ (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty) (oW : Fin Sr.M → NNReal),
      (∀ j ∈ W, Sr.Y j ∉ Inside P) →
      (∀ p : Space, ‖p‖ = 1 → p ∉ Inside P → fW Z s Sr W hW oW p ≤ a) →
      ∀ (R : ℝ) (N₀ : Set ℝ), volume N₀ = 0 →
        ∃ u ∈ Ioo a b, u ∉ N₀ ∧ Lam Z s Sr W hW oW R u ≤ P.len s + ε := by
  obtain ⟨K, hK, b₀, hb₀, hcfg⟩ := exists_cfg P hs
  set C : ℝ := 4 * (surfTri Z).card * (Qpts Z P).card * (K + 6) ^ 2 +
    4 * ((surfTri Z).card + 1) * P.Θ.card with hCdef
  have hC : 0 ≤ C := by positivity
  set L := P.len s
  have hL : 0 ≤ L := Finset.sum_nonneg fun θ _ => Real.sqrt_nonneg _
  set b := min b₀ (ε / (2 * (C + 1)))
  have hb : 0 < b := lt_min hb₀ (by positivity)
  have hbb : b ≤ b₀ := min_le_left _ _
  have hbε : b ≤ ε := by
    have h1 : b ≤ ε / (2 * (C + 1)) := min_le_right _ _
    have h2 : ε / (2 * (C + 1)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hbC : C * b < ε / 2 := by
    have h1 : b ≤ ε / (2 * (C + 1)) := min_le_right _ _
    have h2 : C * b ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h1 hC
    have h3 : C * (ε / (2 * (C + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hLε : 0 < L + ε := by linarith
  set κ := ε / (4 * (L + ε))
  have hκ : κ * (L + ε) = ε / 4 := by simp only [κ]; field_simp
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hab : b * κ < b := mul_lt_of_lt_one_right hb hκ1
  refine ⟨b * κ, b, mul_pos hb hκ0, hab, hbε, ?_, ?_⟩
  · intro Sr W hW oW hsrc
    refine (inside_area_le hZ hinj hpos hN hs hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3
      (Sr := Sr) (W := W) (hW := hW) (oW := oW) hK hcfg hsrc hb hbb).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have := mul_lt_mul_of_pos_left hbC hb
    nlinarith
  intro Sr W hW oW hsrc hout R N₀ hN₀
  have hpos' : 0 < (b - b * κ) * (L + ε) := mul_pos (by linarith) hLε
  have hbound := band_area_le hZ hinj hpos hN hs hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3
    (Sr := Sr) (W := W) (hW := hW) (oW := oW) hK hcfg hsrc hb hbb hout
  have hlt : b * L + C * b ^ 2 < (b - b * κ) * (L + ε) := by
    have e : (b - b * κ) * (L + ε) = b * (L + ε) - b * (κ * (L + ε)) := by ring
    rw [e, hκ]
    have := mul_lt_mul_of_pos_left hbC hb
    nlinarith
  obtain ⟨u, hu, huN, hlam⟩ := exists_lam_avg hZ hinj hpos hN hs (R := R) hab hN₀
    (hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hpos').mpr hlt))
  exact ⟨u, hu, huN, le_of_mul_le_mul_left hlam (by linarith)⟩

end Strip


/-! ## 3. The outer integrand `2π c − ω ≤ −7π/3 + swallowing` -/

section OmegaOut

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)}
  {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}

theorem omegaL_eq' (u : ℝ) : omegaL Z s Sr W hW oW u =
    π / 3 * ∑ j ∈ Finset.univ.filter (fun j => fW Z s Sr W hW oW (Z j) < u), qR Z j := by
  classical
  unfold omegaL qR
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

open Classical in
/-- The lower end `m_g = min_g f` of the swallowing window of a group (general sources). -/
def mGs (Z : Fin N → Space) (s : ℝ) (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty)
    (oW : Fin Sr.M → NNReal) (g : Finset (Fin N)) : ℝ :=
  if h : g.Nonempty then g.inf' h (fun j => fW Z s Sr W hW oW (Z j)) else 0

/-- The swallowing error `(π/3) Σ_g A_g 1_{(m_g, m_g+δ]}` (general sources). -/
def swErrS (Z : Fin N → Space) (s : ℝ) (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty)
    (oW : Fin Sr.M → NNReal) (G : Finset (Finset (Fin N))) (δ : ℝ) (u : ℝ) : ℝ :=
  ∑ g ∈ G, (Ioc (mGs Z s Sr W hW oW g) (mGs Z s Sr W hW oW g + δ)).indicator
    (fun _ => π / 3 * AG Z g) u

/-- **The partial charge of one group** (general sources). -/
theorem part_chargeS {g : Finset (Fin N)} {δ : ℝ}
    (hdiam : ∀ j ∈ g, ∀ k ∈ g, fW Z s Sr W hW oW (Z k) ≤ fW Z s Sr W hW oW (Z j) + δ)
    (hzero : ∑ j ∈ g, qR Z j = 0) (u : ℝ) :
    -(Ioc (mGs Z s Sr W hW oW g) (mGs Z s Sr W hW oW g + δ)).indicator (fun _ => AG Z g) u ≤
      ∑ j ∈ g.filter (fun j => fW Z s Sr W hW oW (Z j) < u), qR Z j := by
  classical
  set f := fun j => fW Z s Sr W hW oW (Z j) with hf
  by_cases hin : ∀ j ∈ g, f j < u
  · rw [Finset.filter_true_of_mem hin, hzero]
    simp only [neg_nonpos]
    exact indicator_nonneg (fun _ _ => AG_nonneg Z g) u
  by_cases hout : ∀ j ∈ g, ¬ f j < u
  · rw [Finset.filter_false_of_mem hout, Finset.sum_empty]
    simp only [neg_nonpos]
    exact indicator_nonneg (fun _ _ => AG_nonneg Z g) u
  push Not at hin hout
  obtain ⟨k, hk, hku⟩ := hin
  obtain ⟨j, hj, hju⟩ := hout
  have hne : g.Nonempty := ⟨j, hj⟩
  have hmem : u ∈ Ioc (mGs Z s Sr W hW oW g) (mGs Z s Sr W hW oW g + δ) := by
    obtain ⟨i, hi, hmi⟩ := Finset.exists_mem_eq_inf' hne f
    have hm : mGs Z s Sr W hW oW g = f i := by
      unfold mGs; rw [dif_pos hne]; exact hmi
    rw [hm]
    exact ⟨(hmi ▸ Finset.inf'_le f hj).trans_lt hju, hku.trans (hdiam i hi k hk)⟩
  rw [indicator_of_mem hmem]
  calc -AG Z g ≤ -∑ j ∈ g.filter (fun j => f j < u), |qR Z j| := by
        unfold AG
        exact neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ j ∈ g.filter (fun j => f j < u), qR Z j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ => neg_abs_le _

theorem swErrS_nonneg (G : Finset (Finset (Fin N))) (δ u : ℝ) :
    0 ≤ swErrS Z s Sr W hW oW G δ u :=
  Finset.sum_nonneg fun g _ => indicator_nonneg (fun _ _ => by
    have := pi_pos; have := AG_nonneg Z g; positivity) u

/-- **`ω ≥ 13π/3 − swallowing`** for the outer sweep: total charge `≥ 12` (Euler), the group
`W′` (charge `≤ −1`) not yet reached, and the other unreached charged vertices in zero-charge
groups. -/
theorem omega_outer (W' : Finset (Fin N)) (G : Finset (Finset (Fin N))) (δ : ℝ)
    (hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hGW : ∀ g ∈ G, Disjoint g W')
    (hdiam : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, fW Z s Sr W hW oW (Z k) ≤ fW Z s Sr W hW oW (Z j) + δ)
    (hzero : ∀ g ∈ G, ∑ j ∈ g, qR Z j = 0) (hQ : ∑ j ∈ W', qR Z j ≤ -1)
    (hq12 : 12 ≤ ∑ j, qR Z j) {u : ℝ} (hWu : ∀ a ∈ W', u ≤ fW Z s Sr W hW oW (Z a))
    (hcover : ∀ j, j ∉ W' → u ≤ fW Z s Sr W hW oW (Z j) → qR Z j ≠ 0 → ∃ g ∈ G, j ∈ g) :
    13 * π / 3 - swErrS Z s Sr W hW oW G δ u ≤ omegaL Z s Sr W hW oW u := by
  classical
  rw [omegaL_eq']
  set f := fun j => fW Z s Sr W hW oW (Z j) with hf
  set S := Finset.univ.filter (fun j => f j < u) with hS
  set S' := Finset.univ.filter (fun j => ¬ f j < u) with hS'
  set B := G.biUnion id with hB
  have htot : ∑ j ∈ S, qR Z j + ∑ j ∈ S', qR Z j = ∑ j, qR Z j :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hWS : W' ⊆ S' := fun j hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, not_lt.mpr (hWu j hj)⟩
  have hBW : Disjoint B W' := (Finset.disjoint_biUnion_left G id W').mpr fun g hg => hGW g hg
  have hsplit : ∑ j ∈ S', qR Z j = ∑ j ∈ W', qR Z j + ∑ j ∈ S' ∩ B, qR Z j +
      ∑ j ∈ (S' \ W') \ B, qR Z j := by
    rw [← Finset.sum_sdiff hWS, ← Finset.sum_inter_add_sum_sdiff (S' \ W') B]
    have h2 : (S' \ W') ∩ B = S' ∩ B := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, Finset.disjoint_left.mp hBW h2⟩, h2⟩
    rw [h2]
    ring
  have hrest : ∑ j ∈ (S' \ W') \ B, qR Z j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_sdiff, hS', Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hq
    obtain ⟨g, hg, hjg⟩ := hcover j hj.1.2 (not_lt.mp hj.1.1) hq
    exact hj.2 (Finset.mem_biUnion.mpr ⟨g, hg, hjg⟩)
  have hB' : ∑ j ∈ S' ∩ B, qR Z j = ∑ g ∈ G, ∑ j ∈ g.filter (fun j => ¬ f j < u), qR Z j := by
    rw [Finset.inter_comm, hB, Finset.biUnion_inter, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      ext j
      simp [hS']
    · intro g hg g' hg' hne
      exact (hdisj hg hg' hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hpart : ∑ j ∈ S' ∩ B, qR Z j ≤ ∑ g ∈ G, (Ioc (mGs Z s Sr W hW oW g)
      (mGs Z s Sr W hW oW g + δ)).indicator (fun _ => AG Z g) u := by
    rw [hB']
    refine Finset.sum_le_sum fun g hg => ?_
    have e := Finset.sum_filter_add_sum_filter_not g (fun j => f j < u) (qR Z)
    rw [hzero g hg] at e
    have := part_chargeS (hdiam g hg) (hzero g hg) u
    linarith
  have hsw : swErrS Z s Sr W hW oW G δ u = π / 3 * ∑ g ∈ G,
      (Ioc (mGs Z s Sr W hW oW g) (mGs Z s Sr W hW oW g + δ)).indicator (fun _ => AG Z g) u := by
    unfold swErrS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : u ∈ Ioc (mGs Z s Sr W hW oW g) (mGs Z s Sr W hW oW g + δ)
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [hsw]
  have := pi_pos
  nlinarith

end OmegaOut

/-! ### Indicator integrals on a general interval -/

theorem ind_intervalIntegrable (a b c x t : ℝ) :
    IntervalIntegrable ((Ioc a b).indicator fun _ => c) volume x t :=
  ((integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const measure_Ioc_lt_top.ne)).intervalIntegrable

theorem ind_integral_le' {a b c x t : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hxt : x ≤ t) :
    ∫ u in x..t, (Ioc a b).indicator (fun _ => c) u ≤ c * (b - a) := by
  have hi : Integrable ((Ioc a b).indicator fun _ : ℝ => c) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  rw [intervalIntegral.integral_of_le hxt]
  calc ∫ u in Ioc x t, (Ioc a b).indicator (fun _ => c) u
      ≤ ∫ u, (Ioc a b).indicator (fun _ => c) u :=
        setIntegral_le_integral hi (ae_of_all _ fun u => indicator_nonneg (fun _ _ => hc) u)
    _ = c * (b - a) := by
        rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab,
          smul_eq_mul, mul_comm]

section SwInt

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)}
  {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}

theorem swErrS_integrable (G : Finset (Finset (Fin N))) (δ x t : ℝ) :
    IntervalIntegrable (swErrS Z s Sr W hW oW G δ) volume x t := by
  have : swErrS Z s Sr W hW oW G δ = ∑ g ∈ G, (Ioc (mGs Z s Sr W hW oW g)
      (mGs Z s Sr W hW oW g + δ)).indicator (fun _ => π / 3 * AG Z g) := by
    funext u; unfold swErrS; rw [Finset.sum_apply]
  rw [this]
  exact IntervalIntegrable.sum _ fun g _ => ind_intervalIntegrable _ _ _ _ _

theorem swErrS_integral_le (G : Finset (Finset (Fin N))) {δ x t : ℝ} (hδ : 0 ≤ δ)
    (hxt : x ≤ t) :
    ∫ u in x..t, swErrS Z s Sr W hW oW G δ u ≤ π / 3 * δ * ∑ g ∈ G, AG Z g := by
  have : (fun u => swErrS Z s Sr W hW oW G δ u) = fun u => ∑ g ∈ G, (Ioc (mGs Z s Sr W hW oW g)
      (mGs Z s Sr W hW oW g + δ)).indicator (fun _ => π / 3 * AG Z g) u := rfl
  rw [this, intervalIntegral.integral_finsetSum fun g _ => ind_intervalIntegrable _ _ _ _ _,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have hcA : 0 ≤ π / 3 * AG Z g := by have := pi_pos; have := AG_nonneg Z g; positivity
  refine (ind_integral_le' (by linarith) hcA hxt).trans (le_of_eq ?_)
  ring

end SwInt

/-! ## 4. The outer Fiala inequality and the upper area bound -/

section FialaOut

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)}
  {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

/-- **Outer Fiala.** If every source is active by time `x` and some unit `p` is not reached by
time `t`, then `Λ(t) ≤ Λ(x) + ∫_x^t (2π c − ω)`. -/
theorem fiala_outer {R x t : ℝ} (hxt : x < t) (hR : t + 2 ≤ R)
    (hact : ∀ a ∈ W, (oW a : ℝ) ≤ x) {p : Space} (hp : ‖p‖ = 1)
    (hpt : t < fW Z s Sr W hW oW p) :
    Lam Z s Sr W hW oW R t ≤ Lam Z s Sr W hW oW R x +
      ∫ u in x..t, (2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u) := by
  refine fiala_main hZ hinj hpos hN hs hxt hR hp hpt
    (integrand_integrable hxt.le hact) ?_ fun u _ _ => le_rfl
  intro u hu hu'
  have hev : ∀ᶠ v in 𝓝[Ici u] u, (2 * π * (cls Z s Sr W oW v : ℝ) - omegaL Z s Sr W hW oW v) =
      2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u := by
    filter_upwards [cls_right Z s Sr W oW u,
      nhdsWithin_le_nhds (omega_right hZ hinj hpos hN hs hu')] with v h1 h2
    rw [h1, h2]
  exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

/-- **The outer length bound.** With `2π c − ω ≤ −7π/3 + d` on `(x, t)`, `d ≥ 0`:
`Λ(t′) ≤ Λ(x) − 7π/3 (t′ − x) + ∫_x^t d` for `x < t′ ≤ t`. -/
theorem lam_outer_bound {R x t : ℝ} (hR : t + 2 ≤ R) (hact : ∀ a ∈ W, (oW a : ℝ) ≤ x)
    {p : Space} (hp : ‖p‖ = 1) (hpt : t < fW Z s Sr W hW oW p)
    {d : ℝ → ℝ} (hdi : IntervalIntegrable d volume x t) (hd0 : ∀ u ∈ Icc x t, 0 ≤ d u)
    (hdom : ∀ u ∈ Ioo x t,
      2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u ≤ -(7 * π / 3) + d u)
    {t' : ℝ} (hxt' : x < t') (ht't : t' ≤ t) :
    Lam Z s Sr W hW oW R t' ≤
      Lam Z s Sr W hW oW R x - 7 * π / 3 * (t' - x) + ∫ u in x..t, d u := by
  have hF := fiala_outer hZ hinj hpos hN hs (R := R) hxt' (by linarith) hact hp
    (ht't.trans_lt hpt)
  have hdi' : IntervalIntegrable d volume x t' :=
    hdi.mono_set (by
      rw [uIcc_of_le hxt'.le, uIcc_of_le (hxt'.le.trans ht't)]
      exact Icc_subset_Icc le_rfl ht't)
  have hmono : ∫ u in x..t', (2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u) ≤
      ∫ u in x..t', (-(7 * π / 3) + d u) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hxt'.le
      (integrand_integrable hxt'.le hact)
      (intervalIntegrable_const.add hdi')
      fun u hu => hdom u ⟨hu.1, hu.2.trans_le ht't⟩
  have hsplit : ∫ u in x..t', (-(7 * π / 3) + d u) = -(7 * π / 3) * (t' - x) +
      ∫ u in x..t', d u := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hdi',
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hd : ∫ u in x..t', d u ≤ ∫ u in x..t, d u :=
    intervalIntegral.integral_mono_interval le_rfl hxt'.le ht't
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu =>
        hd0 u ⟨hu.1.le, hu.2⟩)) hdi
  linarith

/-- **Upper area bound of the outer sweep.** With `Λ(x) ≤ L₀`, `D = ∫_x^t d` and
`L₀ ≥ 7π/3 (t − x)`: `Σ_T area(T° ∩ {x ≤ f < t}) ≤ (L₀ + D)(t − x) − 7π/6 (t − x)²`. -/
theorem area_outer_upper {R x t : ℝ} (hx : 0 < x) (hxt : x < t) (hR : t + 2 ≤ R)
    (hact : ∀ a ∈ W, (oW a : ℝ) ≤ x) {p : Space} (hp : ‖p‖ = 1)
    (hpt : t < fW Z s Sr W hW oW p)
    {d : ℝ → ℝ} (hdi : IntervalIntegrable d volume x t) (hd0 : ∀ u ∈ Icc x t, 0 ≤ d u)
    (hdom : ∀ u ∈ Ioo x t,
      2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u ≤ -(7 * π / 3) + d u)
    {L₀ : ℝ} (hL₀ : Lam Z s Sr W hW oW R x ≤ L₀) (hL₀pos : 7 * π / 3 * (t - x) ≤ L₀) :
    ∑ T' ∈ surfTri Z, volume {z | z ∈ Topen s ∧ x ≤ Ftri Z s Sr W hW oW T' z ∧
      Ftri Z s Sr W hW oW T' z < t} ≤
      ENNReal.ofReal ((L₀ + ∫ u in x..t, d u) * (t - x) - 7 * π / 6 * (t - x) ^ 2) := by
  set D := ∫ u in x..t, d u with hDd
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg hxt.le fun u hu => hd0 u hu
  set b : ℝ → ℝ := fun u => L₀ + D - 7 * π / 3 * (u - x) with hbd
  have hbc : Continuous b := by fun_prop
  have hpt' : ∀ u ∈ Ico x t, Lam Z s Sr W hW oW R u ≤ b u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with he | hlt
    · rw [← he]; simp only [hbd, sub_self, mul_zero, sub_zero]; linarith
    · have := lam_outer_bound hZ hinj hpos hN hs hR hact hp hpt hdi hd0 hdom hlt hu.2.le
      simp only [hbd]; linarith
  refine (area_band_le hZ hinj hpos hN hs hx (by linarith : t ≤ R)).trans ?_
  refine (setLIntegral_mono (ENNReal.measurable_ofReal.comp hbc.measurable)
    fun u hu => ENNReal.ofReal_le_ofReal (hpt' u hu)).trans (le_of_eq ?_)
  show ∫⁻ u in Ico x t, ENNReal.ofReal (b u) = _
  have hint : IntegrableOn b (Ico x t) volume :=
    (hbc.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hnn : ∀ u ∈ Ico x t, 0 ≤ b u := by
    intro u hu
    simp only [hbd]
    have : 7 * π / 3 * (u - x) ≤ 7 * π / 3 * (t - x) :=
      mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ico).mpr (ae_of_all _ hnn)),
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hxt.le]
  congr 1
  simp only [hbd]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun u : ℝ => 7 * π / 3 * (u - x)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hlin : ∫ u in x..t, (u - x) = (t - x) ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun u : ℝ => u) (g := fun _ => x)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hlin]
  ring

end FialaOut


/-! ## 5. Covering a planar set by the gnomonic images of the triangles -/

section SetCover

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

open Classical in
/-- **Covering, set form.** If every `q ∈ E` maps (`q ↦ p = normalize(x₀ + q₁e₁ + q₂e₂)`) to a
point `p ∈ S` with `∠(x₀, p) < R₁`, then
`vol E ≤ (e^{0.011}/c²)² Σ_T vol{z ∈ T° : ptT z ∈ S} + n_U vol B̄(0, r/c²)`. -/
theorem set_area_cover (hs1 : s ≤ 0.02) (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
    {c Rc R₁ : ℝ} (hc : 0 < c)
    (hcang : ∀ y : Space, ‖y‖ = 1 → angle x₀ y < Rc → c ≤ ⟪x₀, y⟫) (hR : R₁ + r ≤ Rc)
    (nU : ℕ) (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < R₁)).card ≤ nU) (E : Set ℂ) (S : Set Space)
    (hE : ∀ q ∈ E, angle x₀ (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q) < R₁ ∧
      ‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q ∈ S) :
    MeasureTheory.volume E ≤
      ENNReal.ofReal ((exp 0.011 / c ^ 2) ^ 2) *
        ∑ T ∈ surfTri Z, MeasureTheory.volume
          {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ S} +
      nU * MeasureTheory.volume (Metric.closedBall (0 : ℂ) (r / c ^ 2)) := by
  set K := ENNReal.ofReal ((exp 0.011 / c ^ 2) ^ 2) with hK
  set X : Fin N × Fin N × Fin N → Set ℂ := fun T => {z | z ∈ Topen s ∧
    ptT Z T (coA s z) (coB s z) ∈ S ∧ c ≤ ⟪x₀, ptT Z T (coA s z) (coB s z)⟫} with hX
  set Y : Fin N × Fin N × Fin N → Set ℂ := fun T => {z |
    (coA s z = 0 ∨ coB s z = 0 ∨ coA s z + coB s z = 1) ∧
    (0 ≤ coA s z ∧ 0 ≤ coB s z ∧ coA s z + coB s z ≤ 1) ∧
    c ≤ ⟪x₀, ptT Z T (coA s z) (coB s z)⟫} with hY
  set G := (surfTri Z).filter (fun T => ¬ badV T.1) with hG
  set B := Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < R₁) with hB
  have hnd : ∀ T ∈ surfTri Z, NonDeg Z T := fun T hT =>
    (surfTri_weak hZ hinj hpos hN hT).nonDeg
  have hcov : E ⊆ (⋃ T ∈ G, (HT Z s x₀ e₁ e₂ T '' X T ∪ HT Z s x₀ e₁ e₂ T '' Y T)) ∪
      ⋃ v ∈ B, Metric.closedBall (gn x₀ e₁ e₂ (Z v)) (r / c ^ 2) := by
    intro q hq
    obtain ⟨hang, hS⟩ := hE q hq
    set w := Pq x₀ e₁ e₂ q with hwd
    have hw1 : ⟪x₀, w⟫ = 1 := inner_Pq hx₀ h01 h02 q
    have hw0 : w ≠ 0 := fun h => by rw [h, inner_zero_right] at hw1; norm_num at hw1
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set p := ‖w‖⁻¹ • w with hpd
    have hp : ‖p‖ = 1 := by
      rw [hpd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
    have hgnp : gn x₀ e₁ e₂ p = q := by
      rw [hpd, gn_smul (inv_pos.mpr hwn).ne', gn_Pq hx₀ h1 h2 h01 h02 h12]
    have hcp : c ≤ ⟪x₀, p⟫ := hcang p hp (by linarith)
    obtain ⟨T, hT, a, b, hon⟩ := surf_cover hZ hinj hpos hN hp
    obtain ⟨ha, hb, hab, hpe⟩ := hon
    have hpt : ptT Z T a b = p := hpe.symm
    by_cases hbad : badV T.1
    · refine Or.inr (Set.mem_biUnion (x := T.1) ?_ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, T, hT, rfl, p,
          ⟨a, b, ha, hb, hab, hpe⟩, hang⟩
      · have hvp : angle (Z T.1) p ≤ r := hrad T hT hbad p ⟨a, b, ha, hb, hab, hpe⟩
        have hxv : angle x₀ (Z T.1) < Rc := by
          have := angle_le_angle_add_angle x₀ p (Z T.1)
          rw [angle_comm p] at this
          linarith
        have hcv := hcang _ (hZ _) hxv
        rw [Metric.mem_closedBall, dist_eq_norm, ← hgnp]
        refine (gn_lip hx₀ h1 h2 h12 hc hp (hZ _) hcp hcv).trans ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine (chord_le_sphDist hp (hZ _)).trans ?_
        rw [sphDist_eq_angle hp (hZ _), angle_comm]
        exact hvp
    · refine Or.inl (Set.mem_biUnion (x := T) (Finset.mem_filter.mpr ⟨hT, hbad⟩) ?_)
      set z := flatPos s a b with hzd
      have hcoA : coA s z = a := coA_flatPos hs.ne' a b
      have hcoB : coB s z = b := coB_flatPos hs.ne' a b
      have hHz : HT Z s x₀ e₁ e₂ T z = q := by
        rw [HT, hcoA, hcoB, hpt, hgnp]
      by_cases hint : 0 < a ∧ 0 < b ∧ a + b < 1
      · refine Or.inl ⟨z, ⟨?_, ?_, ?_⟩, hHz⟩
        · show 0 < coA s z ∧ 0 < coB s z ∧ coA s z + coB s z < 1
          rw [hcoA, hcoB]; exact hint
        · rw [hcoA, hcoB, hpt]; exact hS
        · rw [hcoA, hcoB, hpt]; exact hcp
      · refine Or.inr ⟨z, ⟨?_, ?_, ?_⟩, hHz⟩
        · rw [hcoA, hcoB]
          by_contra hne
          push Not at hne
          exact hint ⟨lt_of_le_of_ne ha (Ne.symm hne.1), lt_of_le_of_ne hb (Ne.symm hne.2.1),
            lt_of_le_of_ne hab hne.2.2⟩
        · rw [hcoA, hcoB]; exact ⟨ha, hb, hab⟩
        · rw [hcoA, hcoB, hpt]; exact hcp
  have hYnull : ∀ T, MeasureTheory.volume (Y T) = 0 := fun T =>
    MeasureTheory.measure_mono_null (fun z hz => hz.1) (null_edges hs)
  have hgoodT : ∀ T ∈ G, MeasureTheory.volume (HT Z s x₀ e₁ e₂ T '' X T ∪
      HT Z s x₀ e₁ e₂ T '' Y T) ≤ K * MeasureTheory.volume
        {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ S} := by
    intro T hTG
    obtain ⟨hT, hgT⟩ := Finset.mem_filter.mp hTG
    have hg := hgood T hT hgT
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    have hA := HT_area hZ hs hs1 (hnd T hT) hg hx₀ h1 h2 h12 hc (X := X T)
      (fun z hz => ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2.le⟩) (fun z hz => hz.2.2)
    have hBd := HT_area hZ hs hs1 (hnd T hT) hg hx₀ h1 h2 h12 hc (X := Y T)
      (fun z hz => hz.2.1) (fun z hz => hz.2.2)
    rw [hYnull T, mul_zero] at hBd
    rw [nonpos_iff_eq_zero.mp hBd, add_zero]
    refine hA.trans ?_
    gcongr
    exact fun z hz => ⟨hz.1, hz.2.1⟩
  have hballs : ∀ v ∈ B, MeasureTheory.volume (Metric.closedBall (gn x₀ e₁ e₂ (Z v))
      (r / c ^ 2)) = MeasureTheory.volume (Metric.closedBall (0 : ℂ) (r / c ^ 2)) := by
    intro v _
    rw [Complex.volume_closedBall, Complex.volume_closedBall]
  calc MeasureTheory.volume E
      ≤ MeasureTheory.volume ((⋃ T ∈ G, (HT Z s x₀ e₁ e₂ T '' X T ∪
          HT Z s x₀ e₁ e₂ T '' Y T)) ∪
          ⋃ v ∈ B, Metric.closedBall (gn x₀ e₁ e₂ (Z v)) (r / c ^ 2)) :=
        MeasureTheory.measure_mono hcov
    _ ≤ ∑ T ∈ G, MeasureTheory.volume (HT Z s x₀ e₁ e₂ T '' X T ∪ HT Z s x₀ e₁ e₂ T '' Y T) +
        ∑ v ∈ B, MeasureTheory.volume (Metric.closedBall (gn x₀ e₁ e₂ (Z v)) (r / c ^ 2)) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add
          (MeasureTheory.measure_biUnion_finset_le _ _)
          (MeasureTheory.measure_biUnion_finset_le _ _))
    _ ≤ ∑ T ∈ G, K * MeasureTheory.volume
          {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ S} +
        ∑ v ∈ B, MeasureTheory.volume (Metric.closedBall (0 : ℂ) (r / c ^ 2)) :=
        add_le_add (Finset.sum_le_sum hgoodT) (le_of_eq (Finset.sum_congr rfl hballs))
    _ ≤ K * ∑ T ∈ surfTri Z, MeasureTheory.volume
          {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ S} +
        nU * MeasureTheory.volume (Metric.closedBall (0 : ℂ) (r / c ^ 2)) := by
        refine add_le_add ?_ ?_
        · rw [← Finset.mul_sum]
          gcongr
          exact Finset.filter_subset _ _
        · rw [Finset.sum_const, nsmul_eq_mul]
          gcongr

end SetCover


/-! ## 6. The gnomonic chart near `∂U` -/

section GnU

variable {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
include hx₀ h1 h2 h01 h02 h12

theorem norm_Pq (q : ℂ) : ‖Pq x₀ e₁ e₂ q‖ = √(1 + ‖q‖ ^ 2) := by
  have horth : ⟪x₀, q.re • e₁ + q.im • e₂⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_right, h01, h02]; ring
  have e : Pq x₀ e₁ e₂ q = x₀ + (q.re • e₁ + q.im • e₂) := by rw [Pq, add_assoc]
  have hsq : ‖Pq x₀ e₁ e₂ q‖ ^ 2 = 1 + ‖q‖ ^ 2 := by
    rw [e, norm_add_sq_real, horth, hx₀, norm_frame h1 h2 h12]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The normalized point `p_q` of the gnomonic chart. -/
theorem gn_pt (q : ℂ) :
    ‖‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q‖ = 1 ∧
      angle x₀ (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q) = arctan ‖q‖ := by
  have hn := norm_Pq hx₀ h1 h2 h01 h02 h12 q
  have hpos : 0 < ‖Pq x₀ e₁ e₂ q‖ := by rw [hn]; positivity
  have hu : ‖‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  refine ⟨hu, ?_⟩
  have h0 : 0 ≤ arctan ‖q‖ := arctan_nonneg.mpr (norm_nonneg _)
  have hlt : arctan ‖q‖ < π / 2 := arctan_lt_pi_div_two _
  unfold angle
  rw [hx₀, hu, mul_one, div_one, real_inner_smul_right, inner_Pq hx₀ h01 h02, mul_one, hn,
    show (√(1 + ‖q‖ ^ 2))⁻¹ = 1 / √(1 + ‖q‖ ^ 2) by ring, ← cos_arctan,
    arccos_cos h0 (by linarith [pi_pos])]

/-- **Distance from `p_q` to `∂U` along its meridian.** -/
theorem gn_cpt {q : ℂ} (hq : q ≠ 0) {ρ : ℝ} (hρa : arctan ‖q‖ ≤ ρ) (hρπ : ρ ≤ π) :
    angle (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q) (cpt x₀ e₁ e₂ ρ (Complex.arg q)) =
      ρ - arctan ‖q‖ := by
  have hn := norm_Pq hx₀ h1 h2 h01 h02 h12 q
  have hu := (gn_pt hx₀ h1 h2 h01 h02 h12 q).1
  have hc := norm_cpt hx₀ h1 h2 h01 h02 h12 ρ (Complex.arg q)
  have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hcos : cos (Complex.arg q) = q.re / ‖q‖ := Complex.cos_arg hq
  have hsin : sin (Complex.arg q) = q.im / ‖q‖ := Complex.sin_arg q
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h00 : ⟪x₀, x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀]; norm_num
  have h10 : ⟪e₁, x₀⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪e₂, x₀⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hnq : q.re * q.re + q.im * q.im = ‖q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hin : ⟪Pq x₀ e₁ e₂ q, cpt x₀ e₁ e₂ ρ (Complex.arg q)⟫ = cos ρ + sin ρ * ‖q‖ := by
    simp only [Pq, cpt, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h11, h22, h00, h10, h20, h21, h01, h02, h12, hcos, hsin]
    field_simp
    linear_combination sin ρ * hnq
  have hS : 0 < √(1 + ‖q‖ ^ 2) := by positivity
  have hval : ⟪‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q, cpt x₀ e₁ e₂ ρ (Complex.arg q)⟫ =
      cos (ρ - arctan ‖q‖) := by
    rw [real_inner_smul_left, hin, hn, cos_sub, cos_arctan, sin_arctan]
    field_simp
  have h0 : 0 ≤ arctan ‖q‖ := arctan_nonneg.mpr (norm_nonneg _)
  unfold angle
  rw [hu, hc, mul_one, div_one, hval, arccos_cos (by linarith) (by linarith)]

theorem angle_cpt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρπ : ρ ≤ π) (θ : ℝ) :
    angle x₀ (cpt x₀ e₁ e₂ ρ θ) = ρ := by
  have h00 : ⟪x₀, x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀]; norm_num
  unfold angle
  rw [hx₀, norm_cpt hx₀ h1 h2 h01 h02 h12, mul_one, div_one, inner_cpt, h00, h01, h02]
  simp only [mul_one, mul_zero, add_zero]
  exact arccos_cos hρ0 hρπ

end GnU

/-! ## 7. Containment: the sweep does not reach `B(x₀, λ)` -/

section Contain

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

open Classical in
/-- **Brick (m6c).** If every active source is at angle `≥ 18.8λ` from `x₀` (zero offsets),
then every unit vector within `λ` of `x₀` has `f > 17.05λ`. -/
theorem outer_contain (hs1 : s ≤ 0.02) (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty) {x₀ : Space} {lam ℓ : ℝ}
    (hlam : 0 < lam) (hℓ : ℓ ≤ 21) (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < 38 * lam)).card ≤ nU)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam)
    (hfar : ∀ j ∈ W, 18.8 * lam ≤ angle x₀ (Sr.Y j))
    {y : Space} (hy : ‖y‖ = 1) (hyx : angle x₀ y ≤ lam) :
    17.05 * lam < fW Z s Sr W hW 0 y := by
  by_contra hle; push Not at hle
  obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_inf' hW
    (fun j => ((0 : Fin Sr.M → NNReal) j : ℝ) + dL Z (surfTri Z) s (Sr.Y j) y)
  have hd : dL Z (surfTri Z) s (Sr.Y j) y ≤ 17.05 * lam := by
    have : fW Z s Sr W hW 0 y = ((0 : Fin Sr.M → NNReal) j : ℝ) +
        dL Z (surfTri Z) s (Sr.Y j) y := hfj
    have h0 : ((0 : Fin Sr.M → NNReal) j : ℝ) = 0 := rfl
    rw [h0, zero_add] at this
    linarith
  have hrev := dL_le_rev hZ hinj hpos hN hs hy (Sr.unit hZ j)
  have hne : (Set.range fun c : Chain Z (surfTri Z) s y (Sr.Y j) => c.cost).Nonempty :=
    Set.range_nonempty_iff_nonempty.mpr (surf_chain_nonempty hZ hinj hpos hN hs hy (Sr.unit hZ j))
  have hlt : sInf (Set.range fun c : Chain Z (surfTri Z) s y (Sr.Y j) => c.cost) <
      17.1 * lam := by
    have : dL Z (surfTri Z) s y (Sr.Y j) < 17.1 * lam := by linarith
    exact this
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne hlt
  have hnd : ∀ t ∈ surfTri Z, NonDeg Z t := fun t ht => (surfTri_weak hZ hinj hpos hN ht).nonDeg
  have he := RouteARF.exp_eta_le (η := 0.011) le_rfl
  have hc0 := c.cost_nonneg
  have h1 : exp 0.011 * c.cost ≤ 1.0112 * (17.1 * lam) :=
    mul_le_mul he hc.le hc0 (by norm_num)
  have hb : 2 * r * nU ≤ 0.42 * lam := by
    have := mul_le_mul_of_nonneg_right hℓ hlam.le
    linarith
  have hsum : lam + exp 0.011 * c.cost + 2 * r * nU < 18.8 * lam := by linarith
  have hnU' : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < 18.8 * lam)).card ≤ nU :=
    (Finset.card_le_card fun v hv => by
      obtain ⟨-, hb, t, ht, htv, p, hp, hpa⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, t, ht, htv, p, hp, by linarith⟩).trans
      hnU
  have key := chain_local_v hZ hs hs1 badV hnd hgood r hr hrad hy c x₀ (18.8 * lam) lam
    hyx nU (by convert hnU') hsum
  have := key c.m le_rfl
  rw [c.stop] at this
  linarith [hfar j hj]

end Contain

/-! ## 8. The outer arithmetic -/

/-- The numerical inequality of the outer sweep, in units `λ = 1`. -/
theorem outer_num {ℓ : ℝ} (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21) :
    1.03 * ((1.0112 * (2 * π * ℓ) + 0.02 * ℓ + 0.99) * 17 - 7 * π / 6 * 17 ^ 2 + 0.01) +
      0.71 + π * (1.0001 * (ℓ - 16.5)) ^ 2 < π * (0.99955 * ℓ) ^ 2 := by
  have hp1 := pi_gt_d2
  have hg : 23 ≤ (0.99955 * ℓ) ^ 2 - (1.0001 * (ℓ - 16.5)) ^ 2 -
      1.03 * (1.0112 * 2 * 17 * ℓ - 7 / 6 * 17 ^ 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ ℓ - 20) (by linarith : 0 ≤ 21 - ℓ)]
  have e : π * (0.99955 * ℓ) ^ 2 - (1.03 * ((1.0112 * (2 * π * ℓ) + 0.02 * ℓ + 0.99) * 17 -
      7 * π / 6 * 17 ^ 2 + 0.01) + 0.71 + π * (1.0001 * (ℓ - 16.5)) ^ 2) =
      π * ((0.99955 * ℓ) ^ 2 - (1.0001 * (ℓ - 16.5)) ^ 2 -
        1.03 * (1.0112 * 2 * 17 * ℓ - 7 / 6 * 17 ^ 2)) -
      (1.03 * ((0.02 * ℓ + 0.99) * 17 + 0.01) + 0.71) := by ring
  have : 3.14 * 23 ≤ π * ((0.99955 * ℓ) ^ 2 - (1.0001 * (ℓ - 16.5)) ^ 2 -
        1.03 * (1.0112 * 2 * 17 * ℓ - 7 / 6 * 17 ^ 2)) :=
    mul_le_mul hp1.le hg (by norm_num) (by linarith)
  nlinarith


/-! ## 9. Brick (m6): the outer sweep contradiction -/

section Lower

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

set_option maxHeartbeats 800000 in
open Classical in
/-- **Brick (m6d): the lower area bound.** In the gnomonic chart at `x₀`, the annulus
`tan((ℓ-16.5)λ) ≤ |q| < tan(ℓλ) cos 0.03` maps into `P ∩ {f < u₀ + 17λ}`; split it by
`f ≥ u₀` (the sweep band) and `f < u₀` (the strip `P ∩ {f < b}`) and cover both. -/
theorem outer_lower (hs1 : s ≤ 0.02) {ℓ lam : ℝ} (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21)
    (hlam : 0 < lam) (hlam1 : lam ≤ 5e-4) {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0)
    (h12 : ⟪e₁, e₂⟫ = 0) {ρ : ℝ} (hρd : ρ = ℓ * lam) (P : PolyData Z x₀ e₁ e₂ ρ)
    (h3 : 3 ≤ P.Θ.card)
    (hgap : ∀ θ ∈ P.Θ, nxt P.Θ θ - θ ≤ 2 * 0.03) (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ lam / 2)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    (nU : ℕ) (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < 38 * lam)).card ≤ nU)
    (hbud : 2 * s * nU < 0.01 * ℓ * lam)
    (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty) {a b u₀ U₁ U₂ : ℝ}
    (hau : a < u₀) (hub : u₀ < b)
    (hout : ∀ p : Space, ‖p‖ = 1 → p ∉ Inside P → fW Z s Sr W hW 0 p ≤ a)
    (hup : ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ u₀ ≤ Ftri Z s Sr W hW 0 T z ∧
      Ftri Z s Sr W hW 0 T z < u₀ + 17 * lam} ≤ ENNReal.ofReal U₁)
    (hst : ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ Inside P ∧
      Ftri Z s Sr W hW 0 T z < b} ≤ ENNReal.ofReal U₂)
    (hU₁0 : 0 ≤ U₁) (hU₂0 : 0 ≤ U₂) :
    π * (tan ρ * cos 0.03) ^ 2 ≤
      (exp 0.011 / cos ((ℓ + 1) * lam) ^ 2) ^ 2 * U₁ +
        nU * (π * (r / cos ((ℓ + 1) * lam) ^ 2) ^ 2) +
      ((exp 0.011 / cos ((ℓ + 1) * lam) ^ 2) ^ 2 * U₂ +
        nU * (π * (r / cos ((ℓ + 1) * lam) ^ 2) ^ 2)) +
      π * tan ((ℓ - 16.5) * lam) ^ 2 := by
  have hp1 := pi_gt_d2
  have he := RouteARF.exp_eta_le (η := 0.011) le_rfl
  have hnd : ∀ t ∈ surfTri Z, NonDeg Z t := fun t ht => (surfTri_weak hZ hinj hpos hN ht).nonDeg
  have hρ0 : 0 < ρ := by rw [hρd]; exact mul_pos (by linarith) hlam
  have hρ1 : ρ ≤ 0.0105 := by
    rw [hρd]; have := mul_le_mul hℓ.2 hlam1 hlam.le (by norm_num); linarith
  have hρ : ρ < π / 2 := by linarith
  set c := cos ((ℓ + 1) * lam) with hcd
  have hcl0 : 0 ≤ (ℓ + 1) * lam := mul_nonneg (by linarith) hlam.le
  have hcl : (ℓ + 1) * lam ≤ 0.011 := by
    have := mul_le_mul (by linarith : ℓ + 1 ≤ 22) hlam1 hlam.le (by norm_num); linarith
  have hc : 0.99993 ≤ c := by
    have := one_sub_sq_div_two_le_cos (x := (ℓ + 1) * lam)
    have := mul_le_mul hcl hcl (mul_nonneg (by linarith) hlam.le) (by norm_num); linarith
  have hc0 : 0 < c := by linarith
  have hcang : ∀ y : Space, ‖y‖ = 1 → angle x₀ y < (ℓ + 1) * lam → c ≤ ⟪x₀, y⟫ := by
    intro y hy hay
    have e := cos_angle x₀ y
    rw [hx₀, hy, mul_one, div_one] at e
    rw [← e]
    exact cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith) hay.le
  have hR1 : ρ + r ≤ (ℓ + 1) * lam := by
    have : (ℓ + 1) * lam = ρ + lam := by rw [hρd]; ring
    rw [this]; linarith
  set ρ₁ := tan ρ * cos 0.03 with hρ₁d
  set x16 := (ℓ - 16.5) * lam with hx16d
  set ρ₀ := tan x16 with hρ₀d
  have hx16 : 0 < x16 := mul_pos (by linarith) hlam
  have hx16' : x16 ≤ 0.00225 := by
    have := mul_le_mul (by linarith : ℓ - 16.5 ≤ 4.5) hlam1 hlam.le (by norm_num); linarith
  have hx16π : x16 < π / 2 := by linarith
  have hρ₀pos : 0 < ρ₀ := tan_pos_of_pos_of_lt_pi_div_two hx16 hx16π
  have htanpos : 0 < tan ρ := tan_pos_of_pos_of_lt_pi_div_two hρ0 hρ
  have hρ1le : ρ₁ ≤ tan ρ := mul_le_of_le_one_right htanpos.le (cos_le_one _)
  have hρ21 : ρ ≤ 21 * lam := by rw [hρd]; exact mul_le_mul_of_nonneg_right hℓ.2 hlam.le
  have hglob : ∀ (Q : Fin N → Prop) [DecidablePred Q], (∀ v, Q v → badV v ∧
      ∃ t ∈ surfTri Z, t.1 = v ∧ ∃ p ∈ region Z t, angle x₀ p < 38 * lam) →
      ((Finset.univ.filter Q).card : ℝ) ≤ nU := fun Q _ hQ' => by
    exact_mod_cast (Finset.card_le_card fun v hv => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hQ' v (Finset.mem_filter.mp hv).2⟩).trans hnU
  have hnUρ : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < ρ)).card ≤ nU := by
    have := hglob (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < ρ) fun v ⟨hb, t, ht, htv, p, hp, hpa⟩ =>
        ⟨hb, t, ht, htv, p, hp, by linarith⟩
    exact_mod_cast this
  have hann : ∀ q : ℂ, ρ₀ ≤ ‖q‖ → ‖q‖ < ρ₁ →
      angle x₀ (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q) < ρ ∧
      ‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q ∈ Inside P ∧
      fW Z s Sr W hW 0 (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q) < u₀ + 17 * lam := by
    intro q hq0 hq1
    have hq : q ≠ 0 := by intro h; rw [h, norm_zero] at hq0; linarith
    obtain ⟨hpu, hpa⟩ := gn_pt hx₀ h1 h2 h01 h02 h12 q
    have hat : arctan ‖q‖ < ρ := by
      have := arctan_strictMono (hq1.trans_le hρ1le)
      rwa [arctan_tan (by linarith) hρ] at this
    have hat0 : x16 ≤ arctan ‖q‖ := by
      have := arctan_strictMono.monotone hq0
      rwa [arctan_tan (by linarith) hx16π] at this
    refine ⟨by rw [hpa]; exact hat, ?_, ?_⟩
    · have hw : Pq x₀ e₁ e₂ q ∈ Inside P := by
        have h10 : ⟪e₁, x₀⟫ = 0 := by rw [real_inner_comm]; exact h01
        have h20 : ⟪e₂, x₀⟫ = 0 := by rw [real_inner_comm]; exact h02
        have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
        have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
        have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
        have e1 : ⟪e₁, Pq x₀ e₁ e₂ q⟫ = q.re := by
          simp only [Pq, inner_add_right, real_inner_smul_right, h10, h11, h12]; ring
        have e2 : ⟪e₂, Pq x₀ e₁ e₂ q⟫ = q.im := by
          simp only [Pq, inner_add_right, real_inner_smul_right, h20, h21, h22]; ring
        refine in_inside hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 (h₀ := 0.03)
          (by linarith only [hp1]) hgap ?_ ?_
        · rw [inner_Pq hx₀ h01 h02]; norm_num
        · rw [e1, e2, inner_Pq hx₀ h01 h02, mul_one, ← Complex.norm_eq_sqrt_sq_add_sq]
          exact hq1
      have hpos' : 0 < ‖Pq x₀ e₁ e₂ q‖ := by
        rw [norm_Pq hx₀ h1 h2 h01 h02 h12]; positivity
      intro θ hθ
      have := hw θ hθ
      rw [real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hpos') this
    · have hcptu := norm_cpt hx₀ h1 h2 h01 h02 h12 ρ (Complex.arg q)
      have hfc : fW Z s Sr W hW 0 (cpt x₀ e₁ e₂ ρ (Complex.arg q)) ≤ a :=
        hout _ hcptu (cpt_notin hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 _)
      have hle := fW_le hZ hinj hpos hN hs Sr W hW 0 hcptu hpu
      have hupv := dL_upper_v hZ hs hs1 badV hnd hgood
        (fun p hp => surf_cover hZ hinj hpos hN hp) hcptu hpu
      have hang : angle (cpt x₀ e₁ e₂ ρ (Complex.arg q))
          (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q) = ρ - arctan ‖q‖ := by
        rw [angle_comm]; exact gn_cpt hx₀ h1 h2 h01 h02 h12 hq hat.le (by linarith)
      rw [hang] at hupv
      have hupv' : dL Z (surfTri Z) s (cpt x₀ e₁ e₂ ρ (Complex.arg q))
          (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q) ≤ exp 0.011 * (ρ - arctan ‖q‖) + 2 * s * nU :=
        hupv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (by
            exact hglob _ fun v hv => by
              obtain ⟨hb, t, ht, htv, p, hp, hpa⟩ := hv
              refine ⟨hb, t, ht, htv, p, hp, ?_⟩
              have h1' := angle_le_angle_add_angle x₀ (cpt x₀ e₁ e₂ ρ (Complex.arg q)) p
              rw [angle_cpt hx₀ h1 h2 h01 h02 h12 hρ0.le (by linarith)] at h1'
              have h2' := angle_nonneg p (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q)
              have hρa : ρ - arctan ‖q‖ ≤ 16.5 * lam := by rw [hρd]; linarith
              linarith)
          (by linarith)))
      have k1 : exp 0.011 * (ρ - arctan ‖q‖) ≤ 1.0112 * (16.5 * lam) := by
        have : ρ - arctan ‖q‖ ≤ 16.5 * lam := by rw [hρd]; linarith
        exact mul_le_mul he this (by linarith) (by norm_num)
      have hb21 : 2 * s * nU < 0.21 * lam := by
        have := mul_le_mul_of_nonneg_right hℓ.2 hlam.le; linarith
      linarith
  set E₁ := {q : ℂ | ρ₀ ≤ ‖q‖ ∧ ‖q‖ < ρ₁ ∧
    u₀ ≤ fW Z s Sr W hW 0 (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q)} with hE₁
  set E₂ := {q : ℂ | ρ₀ ≤ ‖q‖ ∧ ‖q‖ < ρ₁ ∧
    fW Z s Sr W hW 0 (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q) < u₀} with hE₂
  set S₁ := {p : Space | u₀ ≤ fW Z s Sr W hW 0 p ∧ fW Z s Sr W hW 0 p < u₀ + 17 * lam}
    with hS₁
  set S₂ := {p : Space | p ∈ Inside P ∧ fW Z s Sr W hW 0 p < b} with hS₂
  have hcov1 := set_area_cover hZ hinj hpos hN hs hs1 badV hgood r hr hrad hx₀ h1 h2 h01 h02 h12
    hc0 hcang hR1 nU hnUρ E₁ S₁ fun q hq =>
      ⟨(hann q hq.1 hq.2.1).1, hq.2.2, (hann q hq.1 hq.2.1).2.2⟩
  have hcov2 := set_area_cover hZ hinj hpos hN hs hs1 badV hgood r hr hrad hx₀ h1 h2 h01 h02 h12
    hc0 hcang hR1 nU hnUρ E₂ S₂ fun q hq =>
      ⟨(hann q hq.1 hq.2.1).1, (hann q hq.1 hq.2.1).2.1, hq.2.2.trans hub⟩
  have hS1 : ∀ T, {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ S₁} =
      {z | z ∈ Topen s ∧ u₀ ≤ Ftri Z s Sr W hW 0 T z ∧
        Ftri Z s Sr W hW 0 T z < u₀ + 17 * lam} := by
    intro T; ext z
    simp only [Set.mem_setOf_eq, hS₁]
    constructor
    · rintro ⟨hz, k1, k2⟩
      rw [Ftri, Set.piecewise_eq_of_mem _ _ _ hz]; exact ⟨hz, k1, k2⟩
    · rintro ⟨hz, k1, k2⟩
      rw [Ftri, Set.piecewise_eq_of_mem _ _ _ hz] at k1 k2; exact ⟨hz, k1, k2⟩
  have hS2 : ∀ T, {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ S₂} =
      {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ Inside P ∧
        Ftri Z s Sr W hW 0 T z < b} := by
    intro T; ext z
    simp only [Set.mem_setOf_eq, hS₂]
    constructor
    · rintro ⟨hz, k1, k2⟩
      rw [Ftri, Set.piecewise_eq_of_mem _ _ _ hz]; exact ⟨hz, k1, k2⟩
    · rintro ⟨hz, k1, k2⟩
      rw [Ftri, Set.piecewise_eq_of_mem _ _ _ hz] at k2; exact ⟨hz, k1, k2⟩
  have hsum1 : ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ S₁} ≤
      ENNReal.ofReal U₁ :=
    (Finset.sum_congr rfl fun T _ => congrArg volume (hS1 T)).trans_le hup
  have hsum2 : ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ ptT Z T (coA s z) (coB s z) ∈ S₂} ≤
      ENNReal.ofReal U₂ :=
    (Finset.sum_congr rfl fun T _ => congrArg volume (hS2 T)).trans_le hst
  have hball : Metric.ball (0 : ℂ) ρ₁ ⊆ E₁ ∪ E₂ ∪ Metric.ball 0 ρ₀ := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    by_cases h0 : ρ₀ ≤ ‖q‖
    · by_cases hf : u₀ ≤ fW Z s Sr W hW 0 (‖Pq x₀ e₁ e₂ q‖⁻¹ • Pq x₀ e₁ e₂ q)
      · exact Or.inl (Or.inl ⟨h0, hq, hf⟩)
      · exact Or.inl (Or.inr ⟨h0, hq, lt_of_not_ge hf⟩)
    · right; rw [Metric.mem_ball, dist_zero_right]; exact lt_of_not_ge h0
  have hvol : volume (Metric.ball (0 : ℂ) ρ₁) ≤
      volume E₁ + volume E₂ + volume (Metric.ball (0 : ℂ) ρ₀) := by
    calc volume (Metric.ball (0 : ℂ) ρ₁) ≤ volume (E₁ ∪ E₂ ∪ Metric.ball 0 ρ₀) :=
          measure_mono hball
      _ ≤ volume (E₁ ∪ E₂) + volume (Metric.ball (0 : ℂ) ρ₀) := measure_union_le _ _
      _ ≤ _ := by gcongr; exact measure_union_le _ _
  have hρ1pos : 0 ≤ ρ₁ :=
    mul_nonneg htanpos.le (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  have vball : ∀ x : ℝ, 0 ≤ x → MeasureTheory.volume (Metric.ball (0:ℂ) x) =
      ENNReal.ofReal (π * x ^ 2) := fun x hx => by
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have vcball : MeasureTheory.volume (Metric.closedBall (0:ℂ) (r / c ^ 2)) =
      ENNReal.ofReal (π * (r / c ^ 2) ^ 2) := by
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
      mul_comm]
  have hKc0 : 0 ≤ (exp 0.011 / c ^ 2) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ nU := Nat.cast_nonneg _
  have hA1 := mul_nonneg hKc0 hU₁0
  have hA2 := mul_nonneg hKc0 hU₂0
  have hB : 0 ≤ (nU : ℝ) * (π * (r / c ^ 2) ^ 2) := by positivity
  have hC : 0 ≤ π * ρ₀ ^ 2 := by positivity
  have key : ENNReal.ofReal (π * ρ₁ ^ 2) ≤
      ENNReal.ofReal ((exp 0.011 / c ^ 2) ^ 2) * ENNReal.ofReal U₁ +
        nU * ENNReal.ofReal (π * (r / c ^ 2) ^ 2) +
      (ENNReal.ofReal ((exp 0.011 / c ^ 2) ^ 2) * ENNReal.ofReal U₂ +
        nU * ENNReal.ofReal (π * (r / c ^ 2) ^ 2)) + ENNReal.ofReal (π * ρ₀ ^ 2) := by
    rw [← vball ρ₁ hρ1pos]
    refine hvol.trans (add_le_add (add_le_add ?_ ?_) (vball ρ₀ hρ₀pos.le).le)
    · refine hcov1.trans ?_
      rw [vcball]
      gcongr
    · refine hcov2.trans ?_
      rw [vcball]
      gcongr
  rw [← ENNReal.ofReal_mul hKc0, ← ENNReal.ofReal_mul hKc0, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_add hA1 hB, ← ENNReal.ofReal_add hA2 hB,
    ← ENNReal.ofReal_add (add_nonneg hA1 hB) (add_nonneg hA2 hB),
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hA1 hB) (add_nonneg hA2 hB)) hC] at key
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (add_nonneg (add_nonneg hA1 hB) (add_nonneg hA2 hB)) hC)).mp key

end Lower

set_option maxHeartbeats 800000 in
/-- **The closing arithmetic of (m6).** The lower bound of `outer_lower` against the upper
bounds `U₁ ≤ (e^η 2πρ + 0.02ℓλ + 0.99λ)·17λ - 7π/6·(17λ)²` and `U₂ ≤ ε(L + 1)` with
`ε ≤ λ²/(100(L + 1))`. -/
theorem outer_close {ℓ lam ρ r U₁ U₂ ε L : ℝ} {nU : ℕ} (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21) (hlam : 0 < lam)
    (hρd : ρ = ℓ * lam) (hlam1 : lam ≤ 5e-4) (hr : 0 ≤ r) (hr1 : r ≤ lam / 2)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam) (hU₁0 : 0 ≤ U₁) (hU₂0 : 0 ≤ U₂)
    (hU₁ : U₁ ≤ (exp 0.011 * (2 * π * ρ) + 0.02 * ℓ * lam + 0.99 * lam) * (17 * lam) -
      7 * π / 6 * (17 * lam) ^ 2)
    (hL : 0 ≤ L) (hU₂ : U₂ ≤ ε * (L + 1)) (hε2 : ε ≤ lam ^ 2 / (100 * (L + 1)))
    (hmain : π * (tan ρ * cos 0.03) ^ 2 ≤
      (exp 0.011 / cos ((ℓ + 1) * lam) ^ 2) ^ 2 * U₁ +
        nU * (π * (r / cos ((ℓ + 1) * lam) ^ 2) ^ 2) +
      ((exp 0.011 / cos ((ℓ + 1) * lam) ^ 2) ^ 2 * U₂ +
        nU * (π * (r / cos ((ℓ + 1) * lam) ^ 2) ^ 2)) +
      π * tan ((ℓ - 16.5) * lam) ^ 2) : False := by
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have he := RouteARF.exp_eta_le (η := 0.011) le_rfl
  have hρ0 : 0 < ρ := by rw [hρd]; exact mul_pos (by linarith) hlam
  have hρ1 : ρ ≤ 0.0105 := by
    rw [hρd]; have := mul_le_mul hℓ.2 hlam1 hlam.le (by norm_num); linarith
  have hρ : ρ < π / 2 := by linarith
  set c := cos ((ℓ + 1) * lam) with hcd
  have hcl : (ℓ + 1) * lam ≤ 0.011 := by
    have := mul_le_mul (by linarith : ℓ + 1 ≤ 22) hlam1 hlam.le (by norm_num); linarith
  have hc : 0.99993 ≤ c := by
    have := one_sub_sq_div_two_le_cos (x := (ℓ + 1) * lam)
    have := mul_le_mul hcl hcl (mul_nonneg (by linarith) hlam.le) (by norm_num); linarith
  set x16 := (ℓ - 16.5) * lam with hx16d
  have hx16 : 0 < x16 := mul_pos (by linarith) hlam
  have hx16' : x16 ≤ 0.00225 := by
    have := mul_le_mul (by linarith : ℓ - 16.5 ≤ 4.5) hlam1 hlam.le (by norm_num); linarith
  have hx16π : x16 < π / 2 := by linarith
  have hρ₀pos : 0 < tan x16 := tan_pos_of_pos_of_lt_pi_div_two hx16 hx16π
  have htanpos : 0 < tan ρ := tan_pos_of_pos_of_lt_pi_div_two hρ0 hρ
  have htanρ : ρ ≤ tan ρ := le_tan hρ0.le hρ
  have hc3 : 0.99955 ≤ cos 0.03 := by
    have := one_sub_sq_div_two_le_cos (x := 0.03); norm_num at this ⊢; linarith
  set Kc := (exp 0.011 / c ^ 2) ^ 2 with hKcd
  set rc := r / c ^ 2 with hrcd
  set ρ₁ := tan ρ * cos 0.03 with hρ₁d
  set ρ₀ := tan x16 with hρ₀d
  have hc0 : 0 < c := by linarith
  have hc2 : 0.99986 ≤ c ^ 2 := by nlinarith
  have hc4 : 1 ≤ c ^ 4 * 1.0004 := by
    have : c ^ 4 = (c ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hKc : Kc ≤ 1.03 := by
    have : exp 0.011 / c ^ 2 ≤ 1.012 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h0 : 0 ≤ exp 0.011 / c ^ 2 := by positivity
    calc Kc ≤ 1.012 ^ 2 := pow_le_pow_left₀ h0 this 2
      _ ≤ 1.03 := by norm_num
  have hrc : (nU : ℝ) * (π * rc ^ 2) ≤ 0.355 * lam ^ 2 := by
    have hrc2 : rc ^ 2 ≤ r ^ 2 * 1.0004 := by
      have e : (r / c ^ 2) ^ 2 = r ^ 2 / c ^ 4 := by ring
      rw [hrcd, e, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hc4 (sq_nonneg r)]
    have hnr : (nU : ℝ) * r ^ 2 ≤ 0.105 * lam ^ 2 := by
      have h1' : r * nU ≤ 0.21 * lam := by
        have := mul_le_mul_of_nonneg_right hℓ.2 hlam.le; linarith
      have : (nU : ℝ) * r ^ 2 = (r * nU) * r := by ring
      rw [this]
      nlinarith [mul_le_mul h1' hr1 hr (by positivity)]
    have hn0 : (0 : ℝ) ≤ nU := Nat.cast_nonneg _
    calc (nU : ℝ) * (π * rc ^ 2) ≤ nU * (π * (r ^ 2 * 1.0004)) := by gcongr
      _ = π * 1.0004 * (nU * r ^ 2) := by ring
      _ ≤ 3.15 * 1.0004 * (0.105 * lam ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hp2.le (by norm_num)) hnr
            (by positivity) (by positivity)
      _ ≤ 0.355 * lam ^ 2 := by nlinarith [sq_nonneg lam]
  have hU₂' : U₂ ≤ 0.01 * lam ^ 2 := by
    have hL1 : L + 1 ≠ 0 := by linarith
    have : ε * (L + 1) ≤ lam ^ 2 / 100 := by
      calc ε * (L + 1) ≤ lam ^ 2 / (100 * (L + 1)) * (L + 1) :=
            mul_le_mul_of_nonneg_right hε2 (by linarith)
        _ = lam ^ 2 / 100 := by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hL1]
    linarith
  have hU₁' : U₁ ≤ ((1.0112 * (2 * π * ℓ) + 0.02 * ℓ + 0.99) * 17 - 7 * π / 6 * 17 ^ 2) *
      lam ^ 2 := by
    have hm : 0 ≤ 2 * π * (ℓ * lam) := mul_nonneg (by positivity) (mul_pos (by linarith) hlam).le
    have hL₀ : exp 0.011 * (2 * π * (ℓ * lam)) ≤ 1.0112 * (2 * π * ℓ) * lam := by
      have := mul_le_mul_of_nonneg_right he hm; linarith
    have h17 := mul_le_mul_of_nonneg_right hL₀ (by linarith : (0:ℝ) ≤ 17 * lam)
    rw [hρd] at hU₁
    linarith
  have hρ₁ : 0.99955 * ρ ≤ ρ₁ := by
    rw [hρ₁d]; linarith [mul_le_mul htanρ hc3 (by norm_num) htanpos.le]
  have hρ₀ : ρ₀ ≤ 1.0001 * x16 := by
    rw [hρ₀d, tan_eq_sin_div_cos]
    have hcx : 0.99999 ≤ cos x16 := by
      have := one_sub_sq_div_two_le_cos (x := x16)
      have := mul_le_mul hx16' hx16' hx16.le (by norm_num); linarith
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hcx (by linarith : (0:ℝ) ≤ 1.0001 * x16)
    linarith [sin_le hx16.le]
  have hnumL := outer_num hℓ
  have hl2 : 0 < lam ^ 2 := by positivity
  have k1 : π * (0.99955 * ℓ) ^ 2 * lam ^ 2 ≤ π * ρ₁ ^ 2 := by
    have : (0.99955 * ℓ) ^ 2 * lam ^ 2 ≤ ρ₁ ^ 2 := by
      rw [← mul_pow]
      have : 0.99955 * ℓ * lam = 0.99955 * ρ := by rw [hρd]; ring
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hρ₁ 2
    calc π * (0.99955 * ℓ) ^ 2 * lam ^ 2 = π * ((0.99955 * ℓ) ^ 2 * lam ^ 2) := by ring
      _ ≤ π * ρ₁ ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
  have k2 : π * ρ₀ ^ 2 ≤ π * (1.0001 * (ℓ - 16.5)) ^ 2 * lam ^ 2 := by
    have : ρ₀ ^ 2 ≤ (1.0001 * (ℓ - 16.5)) ^ 2 * lam ^ 2 := by
      rw [← mul_pow]
      have : 1.0001 * (ℓ - 16.5) * lam = 1.0001 * x16 := by rw [hx16d]; ring
      rw [this]
      exact pow_le_pow_left₀ hρ₀pos.le hρ₀ 2
    calc π * ρ₀ ^ 2 ≤ π * ((1.0001 * (ℓ - 16.5)) ^ 2 * lam ^ 2) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by ring
  have k3 : Kc * U₁ + Kc * U₂ ≤ 1.03 * (U₁ + U₂) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_right hKc (by linarith)
  have := mul_lt_mul_of_pos_right hnumL hl2
  linarith


section Final

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Brick (m6): the outer sweep of `R_F` is impossible.** Let `x₀` be a unit vector, `W′` a
set of vertices within `λ` of `x₀` with total charge `Q(W′) ≤ −1`, and suppose the other charged
vertices of `U = B(x₀, ℓλ)` lie in zero-charge groups `G` of `d_L`-diameter `δ` with
`(π/3) δ Σ_g A_g ≤ 0.99λ`. With the Euler identity `Σ_j q_j ≥ 12`, the mesh hypotheses
(`λ ≤ 5·10⁻⁴`, chord diameter of the triangles `≤ λ`, bad radius `r ≤ λ/2`) and the bad
budgets (`2r n_U ≤ 0.02ℓλ`, `2s n_U < 0.01ℓλ`, `s(6n_T + 1) ≤ 0.01ℓλ`), this is contradictory. -/
theorem outer_sweep_final (hs1 : s ≤ 0.02) {ℓ lam : ℝ} (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21)
    (hlam : 0 < lam) (hlam1 : lam ≤ 5e-4) {x₀ : Space} (hx₀ : ‖x₀‖ = 1)
    (W' : Finset (Fin N)) (hWx : ∀ a ∈ W', angle x₀ (Z a) ≤ lam)
    (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ lam / 2)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    (nU : ℕ) (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < 38 * lam)).card ≤ nU)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam) (hbud : 2 * s * nU < 0.01 * ℓ * lam)
    (hD : ∀ t ∈ surfTri Z, ∀ p ∈ region Z t, ∀ q ∈ region Z t, ‖p - q‖ ≤ lam)
    (nT : ℕ) (hnT : ((surfTri Z).filter (fun t : Fin N × Fin N × Fin N =>
      ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) ∧ ∃ p ∈ region Z t, angle x₀ p = ℓ * lam)).card ≤ nT)
    (hnTb : s * (6 * nT + 1) ≤ 0.01 * ℓ * lam)
    {δ : ℝ} (hδ : 0 ≤ δ) (G : Finset (Finset (Fin N)))
    (hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hGW : ∀ g ∈ G, Disjoint g W')
    (hdiam : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, dL Z (surfTri Z) s (Z j) (Z k) ≤ δ)
    (hzero : ∀ g ∈ G, ∑ j ∈ g, qR Z j = 0) (hQ : ∑ j ∈ W', qR Z j ≤ -1)
    (hq12 : 12 ≤ ∑ j, qR Z j)
    (hcov : ∀ j, j ∉ W' → angle x₀ (Z j) < ℓ * lam → qR Z j ≠ 0 → ∃ g ∈ G, j ∈ g)
    (hnum : π / 3 * δ * ∑ g ∈ G, AG Z g ≤ 0.99 * lam) : False := by
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have he := RouteARF.exp_eta_le (η := 0.011) le_rfl
  have hnd : ∀ t ∈ surfTri Z, NonDeg Z t := fun t ht => (surfTri_weak hZ hinj hpos hN ht).nonDeg
  -- scales
  set ρ := ℓ * lam with hρd
  have hρ0 : 0 < ρ := mul_pos (by linarith) hlam
  have hρ1 : ρ ≤ 0.0105 := by have := mul_le_mul hℓ.2 hlam1 hlam.le (by norm_num); linarith
  have hρ20 : 20 * lam ≤ ρ := mul_le_mul_of_nonneg_right hℓ.1 hlam.le
  have hρ21 : ρ ≤ 21 * lam := mul_le_mul_of_nonneg_right hℓ.2 hlam.le
  have hρ : ρ < π / 2 := by linarith
  obtain ⟨e₁, e₂, h1, h2, h01, h02, h12⟩ := exists_frame hx₀
  obtain ⟨P⟩ := exists_polyData hZ hinj hpos hN hx₀ h1 h2 h01 h02 h12 hρ0 hρ
  -- the gaps of `P` are `≤ 0.06`
  have hsρ : 19.99 * lam ≤ sin ρ := by
    have := sin_gt_sub_cube hρ0
    have : ρ ^ 3 / 6 ≤ 0.0001 * ρ := by
      have : ρ ^ 2 ≤ 0.0006 := by nlinarith
      nlinarith
    nlinarith
  have hs3 : 0.0299 ≤ sin 0.03 := by
    have := sin_gt_sub_cube (x := 0.03) (by norm_num); norm_num at this ⊢; linarith
  have hDlt : lam < 2 * sin ρ * sin 0.03 := by nlinarith
  have hgap := gap_le h1 h2 h12 hρ0 hρ P hD (by norm_num : (0:ℝ) < 0.03) hDlt
  have h3 : 3 ≤ P.Θ.card := by
    have hne : P.Θ.Nonempty := ⟨0, P.zero_mem⟩
    have hθm : P.Θ.max' hne ∈ P.Θ := Finset.max'_mem _ _
    have hnm : nxt P.Θ (P.Θ.max' hne) = 2 * π := by
      unfold nxt
      rw [dif_neg]
      rintro ⟨φ, hφ⟩
      obtain ⟨hφΘ, hlt⟩ := Finset.mem_filter.mp hφ
      exact absurd (Finset.le_max' _ _ hφΘ) (not_le.mpr hlt)
    have hgm := hgap _ hθm
    rw [hnm] at hgm
    have hθm0 : 0 < P.Θ.max' hne := by linarith
    have h0n := nxt_spec P.sub P.zero_mem
    have hn0 : nxt P.Θ 0 ≤ P.Θ.max' hne := h0n.2.2 _ hθm hθm0
    have hg0 := hgap 0 P.zero_mem
    have hn0mem : nxt P.Θ 0 ∈ P.Θ := by
      rcases nxt_mem_or P 0 with h | h
      · exact h
      · rw [h] at hg0; linarith
    have hsub : ({0, nxt P.Θ 0, P.Θ.max' hne} : Finset ℝ) ⊆ P.Θ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h]
      · exact P.zero_mem
      · exact hn0mem
      · exact hθm
    have hcard : ({0, nxt P.Θ 0, P.Θ.max' hne} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; intro h; linarith
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor <;> intro h <;> linarith
    calc 3 = _ := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hin := x0_inside hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 fun θ hθ => by
    linarith [hgap θ hθ]
  -- (m6a) the length of `P`
  have hnT' : ((surfTri Z).filter (fun t : Fin N × Fin N × Fin N =>
      ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) ∧ ∃ θ, cpt x₀ e₁ e₂ ρ θ ∈ region Z t)).card ≤
      nT := by
    refine (Finset.card_le_card fun t ht => ?_).trans hnT
    obtain ⟨htT, hng, θ, hθ⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htT, hng, _, hθ,
      angle_cpt hx₀ h1 h2 h01 h02 h12 hρ0.le (by linarith) θ⟩
  have hlen := P.len_le_rf hZ hinj hpos hN hx₀ h1 h2 h01 h02 h12 hρ0 hρ hs hs1 nT hnT'
  have hL0 : 0 ≤ P.len s := Finset.sum_nonneg fun θ _ => Real.sqrt_nonneg _
  set ε := min (0.01 * lam) (lam ^ 2 / (100 * (P.len s + 1))) with hεd
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ 0.01 * lam := min_le_left _ _
  have hε2 : ε ≤ lam ^ 2 / (100 * (P.len s + 1)) := min_le_right _ _
  obtain ⟨a, b, ha, hab, hbε, hstrip, hlamb⟩ :=
    lam_le_len2 hZ hinj hpos hN hs hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hε
  obtain ⟨Sr, W, hW, hsrc, hout, hcls⟩ := exists_net hZ hinj hpos hN hs P hx₀ hin ha
  set R := 17 * lam + 3 with hRd
  obtain ⟨u₀, hu₀, -, hΛ⟩ := hlamb Sr W hW 0 hsrc hout R ∅ measure_empty
  set t := u₀ + 17 * lam with htd
  have hu0pos : 0 < u₀ := ha.trans hu₀.1
  have hu0lam : u₀ < 0.01 * lam := by linarith [hu₀.2]
  -- (m6c) containment
  have hc3 : 0.99955 ≤ cos 0.03 := by
    have := one_sub_sq_div_two_le_cos (x := 0.03); norm_num at this ⊢; linarith
  have htanρ : ρ ≤ tan ρ := le_tan hρ0.le hρ
  have hfar : ∀ j ∈ W, 18.8 * lam ≤ angle x₀ (Sr.Y j) := by
    intro j hj
    by_contra hlt; push Not at hlt
    apply hsrc j hj
    refine in_inside_ang hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 (h₀ := 0.03) (by linarith only [hp1])
      hgap (Sr.unit hZ j) ?_
    set A := angle x₀ (Sr.Y j)
    have hA0 : 0 ≤ A := angle_nonneg _ _
    have hsA := sin_le hA0
    have hA1 : A ≤ 0.0094 := by linarith
    have hcA : 0.99995 ≤ cos A := by
      have := one_sub_sq_div_two_le_cos (x := A); nlinarith
    have k1 : ρ * 0.99955 ≤ tan ρ * cos 0.03 :=
      mul_le_mul htanρ hc3 (by norm_num) (by linarith)
    have k2 : ρ * 0.99955 * 0.99995 ≤ tan ρ * cos 0.03 * cos A :=
      mul_le_mul k1 hcA (by norm_num) (by nlinarith)
    nlinarith
  have hcon : ∀ y : Space, ‖y‖ = 1 → angle x₀ y ≤ lam → 17.05 * lam < fW Z s Sr W hW 0 y :=
    fun y hy hyx => outer_contain hZ hinj hpos hN hs hs1 badV hgood r hr hrad Sr W hW hlam
      hℓ.2 nU hnU hbudget hfar hy hyx
  have ht17 : t < 17.05 * lam := by rw [htd]; linarith
  have hx0ne : x₀ ≠ 0 := by rw [← norm_ne_zero_iff, hx₀]; norm_num
  have hpt : t < fW Z s Sr W hW 0 x₀ :=
    ht17.trans (hcon x₀ hx₀ (by rw [angle_self hx0ne]; exact hlam.le))
  -- (m6b) the integrand
  have hdom : ∀ u ∈ Ioo u₀ t, 2 * π * (cls Z s Sr W 0 u : ℝ) - omegaL Z s Sr W hW 0 u ≤
      -(7 * π / 3) + swErrS Z s Sr W hW 0 G δ u := by
    intro u hu
    have hc1 : (cls Z s Sr W 0 u : ℝ) ≤ 1 := by
      exact_mod_cast hcls u (by linarith [hu.1, hu₀.1])
    have hdiam' : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g,
        fW Z s Sr W hW 0 (Z k) ≤ fW Z s Sr W hW 0 (Z j) + δ := fun g hg j hj k hk =>
      (fW_le hZ hinj hpos hN hs Sr W hW 0 (hZ j) (hZ k)).trans
        (by linarith [hdiam g hg j hj k hk])
    have hWu : ∀ a ∈ W', u ≤ fW Z s Sr W hW 0 (Z a) := fun a ha =>
      (hu.2.trans (ht17.trans (hcon (Z a) (hZ a) (hWx a ha)))).le
    have hcover : ∀ j, j ∉ W' → u ≤ fW Z s Sr W hW 0 (Z j) → qR Z j ≠ 0 → ∃ g ∈ G, j ∈ g := by
      intro j hj hfu hq
      have hI : Z j ∈ Inside P := by
        by_contra hI
        have := hout (Z j) (hZ j) hI
        linarith [hu.1, hu₀.1]
      exact hcov j hj (inside_sub_U hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hin (hZ j) hI) hq
    have hom := omega_outer W' G δ hdisj hGW hdiam' hzero hQ hq12 hWu hcover
    nlinarith
  -- (m6a) the upper area bound
  set L₀ := exp 0.011 * (2 * π * ρ) + 0.02 * ℓ * lam with hL₀d
  have hΛ0 : Lam Z s Sr W hW 0 R u₀ ≤ L₀ := by
    have : ε ≤ 0.01 * ℓ * lam := by nlinarith
    linarith [hΛ, hlen, hnTb]
  have htu : t - u₀ = 17 * lam := by rw [htd]; ring
  have hL₀pos : 7 * π / 3 * (t - u₀) ≤ L₀ := by
    rw [htu]
    have he1 : 1 ≤ exp 0.011 := one_le_exp (by norm_num)
    have : 2 * π * ρ ≤ exp 0.011 * (2 * π * ρ) := le_mul_of_one_le_left (by positivity) he1
    nlinarith
  have hact : ∀ a ∈ W, ((0 : Fin Sr.M → NNReal) a : ℝ) ≤ u₀ := fun a _ => by
    simp only [Pi.zero_apply, NNReal.coe_zero]; exact hu0pos.le
  have hup := area_outer_upper hZ hinj hpos hN hs hu0pos (by linarith : u₀ < t)
    (by rw [hRd]; linarith : t + 2 ≤ R) hact hx₀ hpt
    (swErrS_integrable (Z := Z) (s := s) (Sr := Sr) (W := W) (hW := hW) (oW := 0) G δ u₀ t)
    (fun u _ => swErrS_nonneg (Z := Z) (s := s) (Sr := Sr) (W := W) (hW := hW) (oW := 0) G δ u)
    hdom hΛ0 hL₀pos
  have hDle := swErrS_integral_le (Z := Z) (s := s) (Sr := Sr) (W := W) (hW := hW) (oW := 0) G hδ
    (by linarith : u₀ ≤ t)
  set Dw := ∫ u in u₀..t, swErrS Z s Sr W hW 0 G δ u with hDwd
  have hDw0 : 0 ≤ Dw := intervalIntegral.integral_nonneg (by linarith)
    fun u _ => swErrS_nonneg (Z := Z) (s := s) (Sr := Sr) (W := W) (hW := hW) (oW := 0) G δ u
  set U₁ := (L₀ + Dw) * (t - u₀) - 7 * π / 6 * (t - u₀) ^ 2 with hU₁d
  have hU₁0 : 0 ≤ U₁ := by
    rw [hU₁d, htu]; rw [htu] at hL₀pos
    have h17 : 0 < 17 * lam := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hL₀pos h17.le, mul_nonneg hDw0 h17.le]
  -- the strip
  have hst := hstrip Sr W hW 0 hsrc
  set U₂ := b * (P.len s + ε) with hU₂d
  have hU₂0 : 0 ≤ U₂ := mul_nonneg (by linarith) (by linarith)
  have hU₂' : U₂ ≤ ε * (P.len s + 1) := by
    rw [hU₂d]; exact mul_le_mul hbε (by linarith) (by linarith) hε.le
  have hU₁ : U₁ ≤ (exp 0.011 * (2 * π * ρ) + 0.02 * ℓ * lam + 0.99 * lam) * (17 * lam) -
      7 * π / 6 * (17 * lam) ^ 2 := by
    rw [hU₁d, htu]
    have hD' : L₀ + Dw ≤ exp 0.011 * (2 * π * ρ) + 0.02 * ℓ * lam + 0.99 * lam := by
      rw [hL₀d]; linarith [hDle.trans hnum]
    have := mul_le_mul_of_nonneg_right hD' (by linarith : (0:ℝ) ≤ 17 * lam)
    linarith
  -- (m6d) the lower area bound, and the closing arithmetic
  rw [htd] at hup
  have hmain := outer_lower hZ hinj hpos hN hs hs1 hℓ hlam hlam1 hx₀ h1 h2 h01 h02 h12 hρd P h3 hgap
    badV hgood r hr hr1 hrad nU hnU hbud Sr W hW hu₀.1 hu₀.2 hout hup hst hU₁0 hU₂0
  exact outer_close hℓ hlam hρd hlam1 hr hr1 hbudget hU₁0 hU₂0 hU₁ hL0 hU₂' hε2 hmain

end Final

end RouteAGL
end RSZ
