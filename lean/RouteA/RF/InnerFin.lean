import Mathlib
import RouteA.RF.AreaLow

/-!
# Route A, item 8, milestone M8, brick (m4e): the area lower bound and the inner sweep

* `exists_frame` : an orthonormal frame `e₁, e₂` of the tangent plane at a unit vector;
* `area_arith` : the real arithmetic of the losses, `(1 − c⁴)πρ² + n_U π r² ≤ 0.86λ²` with
  `c = cos(ℓλ)`, `λ ≤ 5·10⁻⁴`, `r ≤ λ/2`;
* `area_lower` : the hypothesis `harea` of `inner_sweep_dom` for `η = 0.011`, from the covering
  inequality `disc_area_cover` (gnomonic chart about `x₀ = Z_{a₀}`) and `omega_sub_U`;
* `inner_sweep_final` : (m1)–(m4) assembled; the case `Q(W) ≥ 1` of `R_F` is impossible.

The remaining hypotheses of `inner_sweep_final` (groups, bad vertices, budgets) are data of the
`R_F` setting, supplied in (m7).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real ChandlerSpec InnerProductGeometry MeasureTheory
open scoped RealInnerProductSpace

/-- An orthonormal frame `e₁, e₂` of the tangent plane at a unit vector `x`. -/
theorem exists_frame {x : Space} (hx : ‖x‖ = 1) : ∃ e₁ e₂ : Space, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
    ⟪x, e₁⟫ = 0 ∧ ⟪x, e₂⟫ = 0 ∧ ⟪e₁, e₂⟫ = 0 := by
  have hx0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hx]; norm_num
  haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 hx0
  have hon := b.orthonormal
  refine ⟨b 0, b 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact hon.1 0
  · exact hon.1 1
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).2
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 1).2
  · have := hon.2 (show (0 : Fin 2) ≠ 1 by decide)
    exact this

/-- The real arithmetic of (m4e): the losses `(1 − c⁴)πρ² + n_U π r²` are `≤ 0.86λ²`. -/
theorem area_arith {lam ℓ r S : ℝ} (nU : ℕ) (hlam : 0 < lam) (hlam1 : lam ≤ 5e-4)
    (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21) (hr : 0 ≤ r) (hr1 : r ≤ lam / 2)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam)
    (hcov : π * (lam * (exp (-0.011) * (17 - 0.01 * ℓ))) ^ 2 ≤
      (exp 0.011 / cos (ℓ * lam) ^ 2) ^ 2 * S + nU * (π * (r / cos (ℓ * lam) ^ 2) ^ 2)) :
    lam ^ 2 * (exp (-(2 * 0.011)) * (π * (exp (-0.011) * (17 - 0.01 * ℓ)) ^ 2 - 0.86)) ≤ S := by
  set x := ℓ * lam with hxd
  set c := cos x with hcd
  set T := exp (-0.011) * (17 - 0.01 * ℓ) with hTd
  set E := exp 0.011 with hEd
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) hlam.le
  have hx1 : x ≤ 0.0105 := by
    have := mul_le_mul hℓ.2 hlam1 hlam.le (by norm_num); rw [hxd]; linarith
  have hclo : 1 - x ^ 2 / 2 ≤ c := one_sub_sq_div_two_le_cos
  have hc1 : c ≤ 1 := cos_le_one x
  have hc0 : 0 < c := by
    have : x ^ 2 ≤ 1 := by nlinarith
    linarith
  have hT0 : 0 ≤ T := mul_nonneg (exp_pos _).le (by linarith)
  have hT1 : T ≤ 17 := by
    have : exp (-0.011) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    have : 17 - 0.01 * ℓ ≤ 17 := by linarith
    calc T ≤ 1 * 17 := mul_le_mul (by assumption) this (by linarith) zero_le_one
      _ = 17 := one_mul _
  have hE : exp (-(2 * 0.011)) * E ^ 2 = 1 := by
    rw [hEd, sq, ← exp_add, ← exp_add]; norm_num
  have hc4 : 1 - c ^ 4 ≤ 2 * x ^ 2 := by
    have h4 : (1 + c) * (1 + c ^ 2) ≤ 4 := by nlinarith
    have : 1 - c ^ 4 = (1 - c) * ((1 + c) * (1 + c ^ 2)) := by ring
    rw [this]
    calc (1 - c) * ((1 + c) * (1 + c ^ 2)) ≤ (x ^ 2 / 2) * 4 :=
          mul_le_mul (by linarith) h4 (by positivity) (by positivity)
      _ = 2 * x ^ 2 := by ring
  have hc40 : 0 ≤ 1 - c ^ 4 := by
    have : c ^ 4 ≤ 1 := pow_le_one₀ hc0.le hc1
    linarith
  have hpi : π ≤ 3.1416 := pi_lt_d4.le
  -- the two losses
  have hL1 : (1 - c ^ 4) * (π * (lam * T) ^ 2) ≤ 0.21 * lam ^ 2 := by
    have hx2 : x ^ 2 ≤ 1.1025e-4 := by
      have := mul_le_mul hx1 hx1 hx0 (by norm_num); nlinarith
    have hTT : T ^ 2 ≤ 289 := by
      have := mul_le_mul hT1 hT1 hT0 (by norm_num); nlinarith
    calc (1 - c ^ 4) * (π * (lam * T) ^ 2) ≤ (2 * x ^ 2) * (π * (lam * T) ^ 2) :=
          mul_le_mul_of_nonneg_right hc4 (by positivity)
      _ = 2 * (x ^ 2 * π * T ^ 2) * lam ^ 2 := by ring
      _ ≤ 2 * (1.1025e-4 * 3.1416 * 289) * lam ^ 2 := by
          have a : x ^ 2 * π ≤ 1.1025e-4 * 3.1416 := mul_le_mul hx2 hpi pi_pos.le (by norm_num)
          have b : x ^ 2 * π * T ^ 2 ≤ 1.1025e-4 * 3.1416 * 289 :=
            mul_le_mul a hTT (sq_nonneg _) (by norm_num)
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg lam)
      _ ≤ 0.21 * lam ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg lam)
  have hL2 : nU * (π * r ^ 2) ≤ 0.33 * lam ^ 2 := by
    have hnr : nU * r ≤ 0.21 * lam := by
      have := mul_le_mul_of_nonneg_right hℓ.2 hlam.le
      linarith
    calc nU * (π * r ^ 2) = π * (nU * r) * r := by ring
      _ ≤ 3.1416 * (0.21 * lam) * (lam / 2) :=
          mul_le_mul (mul_le_mul hpi hnr (by positivity) (by norm_num)) hr1 hr (by positivity)
      _ ≤ 0.33 * lam ^ 2 := by nlinarith [sq_nonneg lam]
  -- clear the denominators in `hcov`
  clear_value x c T E
  have hcc : 0 < c ^ 2 := by positivity
  have hcov' : c ^ 4 * (π * (lam * T) ^ 2) ≤ E ^ 2 * S + nU * (π * r ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hcov (by positivity : (0 : ℝ) ≤ c ^ 4)
    have e1 : c ^ 4 * ((E / c ^ 2) ^ 2 * S + nU * (π * (r / c ^ 2) ^ 2)) =
        E ^ 2 * S + nU * (π * r ^ 2) := by
      have hc2 : c ^ 2 ≠ 0 := hcc.ne'
      rw [div_pow, div_pow]
      field_simp
    linarith
  have key : lam ^ 2 * (π * T ^ 2 - 0.86) ≤ E ^ 2 * S := by
    have : lam ^ 2 * (π * T ^ 2 - 0.86) =
        c ^ 4 * (π * (lam * T) ^ 2) + (1 - c ^ 4) * (π * (lam * T) ^ 2) - 0.86 * lam ^ 2 := by
      ring
    rw [this]
    have h3 : (0 : ℝ) ≤ lam ^ 2 := sq_nonneg lam
    linarith
  calc lam ^ 2 * (exp (-(2 * 0.011)) * (π * T ^ 2 - 0.86))
        = exp (-(2 * 0.011)) * (lam ^ 2 * (π * T ^ 2 - 0.86)) := by ring
    _ ≤ exp (-(2 * 0.011)) * (E ^ 2 * S) := mul_le_mul_of_nonneg_left key (exp_pos _).le
    _ = S := by rw [← mul_assoc, hE, one_mul]

section Lower

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {W : Finset (Fin N)} {hW : W.Nonempty}
  {oW : Fin N → NNReal}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)

include hZ hinj hpos hN hs

open Classical in
/-- **Brick (m4e): the area lower bound.** With `x₀ = Z_{a₀}` (`a₀ ∈ W`), `λ ≤ 5·10⁻⁴`, the
bad radius `r ≤ λ/2` and the budgets `2s n_U < 0.01ℓλ`, `2r n_U ≤ 0.02ℓλ`, the sublevel set
`{F < 17λ}` has area at least `λ² e^{−0.022}(π T′² − 0.86)`, `T′ = e^{−0.011}(17 − 0.01ℓ)`:
the hypothesis `harea` of `inner_sweep_dom` for `η = 0.011`. -/
theorem area_lower (hs1 : s ≤ 0.02) (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    {lam ℓ : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 5e-4) (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ lam / 2)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {a₀ : Fin N} (ha₀ : a₀ ∈ W)
    (hWx : ∀ a ∈ W, angle (Z a₀) (Z a) ≤ lam)
    (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle (Z a₀) p < ℓ * lam)).card ≤ nU)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam)
    (hbud : 2 * s * nU < 0.01 * ℓ * lam) :
    ENNReal.ofReal (lam ^ 2 * (exp (-(2 * 0.011)) *
        (π * (exp (-0.011) * (17 - 0.01 * ℓ)) ^ 2 - 0.86))) ≤
      ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ Ftri Z s (Src.self Z) W hW oW T z < 17 * lam} := by
  obtain ⟨e₁, e₂, h1, h2, h01, h02, h12⟩ := exists_frame (hZ a₀)
  set c := cos (ℓ * lam) with hcd
  have hx0 : 0 ≤ ℓ * lam := mul_nonneg (by linarith) hlam.le
  have hx1 : ℓ * lam ≤ 0.0105 := by
    have := mul_le_mul hℓ.2 hlam1 hlam.le (by norm_num); linarith
  have hc : 0 < c := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have hcang : ∀ y : Space, ‖y‖ = 1 → angle (Z a₀) y < ℓ * lam → c ≤ ⟪Z a₀, y⟫ := by
    intro y hy hay
    have e := cos_angle (Z a₀) y
    rw [hZ a₀, hy, mul_one, div_one] at e
    rw [← e]
    exact cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith [pi_gt_three]) hay.le
  have homega : ∀ y : Space, ‖y‖ = 1 → fW Z s (Src.self Z) W hW oW y < 17 * lam →
      angle (Z a₀) y < ℓ * lam := fun y hy hfy =>
    omega_sub_U hZ hinj hpos hN hs hs1 badV hgood r hr hrad hact (Z a₀) hlam hℓ.1 hWx nU hnU
      hbudget hy hfy.le
  set ρ := lam * (exp (-0.011) * (17 - 0.01 * ℓ)) with hρd
  have hρ0 : 0 ≤ ρ := mul_nonneg hlam.le (mul_nonneg (exp_pos _).le (by linarith))
  have hρr : ρ + r ≤ ℓ * lam := by
    have : exp (-0.011) * (17 - 0.01 * ℓ) ≤ 17 := by
      have : exp (-0.011) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
      nlinarith
    have := mul_le_mul_of_nonneg_left this hlam.le
    have := mul_le_mul_of_nonneg_right hℓ.1 hlam.le
    linarith
  have hlt : ρ < ℓ * lam := by
    have : exp (-0.011) * (17 - 0.01 * ℓ) < ℓ := by
      have : exp (-0.011) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
      nlinarith
    exact mul_lt_mul_of_pos_left this hlam |>.trans_eq (mul_comm _ _)
  have hcov := disc_area_cover hZ hinj hpos hN hs (hW := hW) hs1 badV hgood r hr hrad hact ha₀
    h1 h2 h01 h02 h12 hc hlt nU hnU hbud le_rfl hρr hcang homega nU hnU
  set S := ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ Ftri Z s (Src.self Z) W hW oW T z < 17 * lam}
  by_cases hS : S = ⊤
  · rw [hS]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hS]
  apply area_arith nU hlam hlam1 hℓ hr hr1 hbudget
  -- `hcov` in real numbers
  rw [Complex.volume_ball, Complex.volume_closedBall, ← ENNReal.ofReal_toReal hS,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_pow hρ0,
    ← ENNReal.ofReal_pow (div_nonneg hr (by positivity)), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcov
  rw [mul_comm (ρ ^ 2), mul_comm ((r / c ^ 2) ^ 2)] at hcov
  exact hcov

open Classical in
/-- **Inner sweep of `R_F`, assembled ((m1)–(m4)).** Point sources `W` with zero offsets, all
within `λ` of `x₀ = Z_{a₀}` and connected at scale `2v`; total charge `Q(W) ≥ 1`; the other
charged points near the sweep are covered by charge-zero groups `G`; the numerical budget
`hnum` for `η = 0.011`; the mesh hypotheses (`λ ≤ 5·10⁻⁴`, bad radius `r ≤ λ/2`, budgets for
`n_B`, `n_U`). Then contradiction: the case `Q ≥ 1` of `R_F` is impossible. -/
theorem inner_sweep_final (hs1 : s ≤ 0.02) {ℓ lam R : ℝ} (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21)
    (hlam : 0 < lam) (hlam1 : lam ≤ 5e-4) (hR : 17 * lam + 2 ≤ R)
    (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {a₀ : Fin N} (ha₀ : a₀ ∈ W)
    (hWx : ∀ a ∈ W, angle (Z a₀) (Z a) ≤ lam)
    -- bad triangles
    (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ lam / 2)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle (Z a₀) p < ℓ * lam)).card ≤ nU)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam)
    (hbud : 2 * s * nU < 0.01 * ℓ * lam)
    -- groups
    {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ)
    (hconn : ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen
      (fun a b => a ∈ W ∧ b ∈ W ∧ dL Z (surfTri Z) s (Z a) (Z b) ≤ 2 * v) a b)
    (G : Finset (Finset (Fin N)))
    (hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hGW : ∀ g ∈ G, Disjoint g W)
    (hdiam : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, dL Z (surfTri Z) s (Z j) (Z k) ≤ δ)
    (hzero : ∀ g ∈ G, ∑ j ∈ g, qR Z j = 0) (hQ : 1 ≤ ∑ j ∈ W, qR Z j)
    (hcover : ∀ u ∈ Ioo 0 (17 * lam), ∀ j, j ∉ W → fW Z s (Src.self Z) W hW oW (Z j) < u → qR Z j ≠
        0 →
      ∃ g ∈ G, j ∈ g)
    (hnum : 2 * π * ((W.card : ℝ) - 1) * v + π / 3 * δ * ∑ g ∈ G, AG Z g ≤
      (π * exp 0.011 + 0.07 + 0.99) * lam) :
    False := by
  have hℓπ : ℓ * lam ≤ π / 2 := by
    have := mul_le_mul hℓ.2 hlam1 hlam.le (by norm_num)
    linarith [pi_gt_three]
  have harea := area_lower hZ hinj hpos hN hs (hW := hW) hs1 badV hgood hlam hlam1 hℓ r hr hr1
    hrad hact ha₀ hWx nU hnU hbudget hbud
  exact inner_sweep_dom hZ hinj hpos hN hs hs1 (η := 0.011) ⟨by norm_num, le_rfl⟩ hℓ hlam hR
    hact badV hgood r hr hrad (hZ a₀) hℓπ hWx nU hnU hbudget hv hδ hconn G hdisj hGW hdiam
    hzero hQ hcover hnum harea

end Lower

end RouteAGL
end RSZ
