import Mathlib

/-!
# Route A, gap (v): box-good ⇒ η-good, and the factor 13 (missing item 6, arithmetic and
counting core)

Chandler's `localBox` is `d ∈ [0.5372, 0.5374]`, `|m| ≤ 0.0003`, `w ∈ [0.5232, 0.5239]`
(`d` = half the distance to the neighbour, `m` = facet mid-angle offset, `w` = facet
angular half-width, all in his unit-density chart where the lattice spacing is
`a = √(2/√3) ≈ 1.07457`).

Formalized here:

1. `angle_range` : if two consecutive facets of a cell are in `localBox`, the angle between
   the two neighbour directions, `θ = (m₁ + w₁) + g + (w₂ − m₂)` with clip gap
   `0 ≤ g ≤ 2π − 12·0.5232`, lies in `[1.0458, 1.0532]`.
2. `cos_range` : then `cos θ ∈ [0.4947, 0.5053]`.
3. `box_distortion` : the linear map `L` sending the reference pair `(a, 0)`,
   `(a/2, a√3/2)` to `(b, 0)`, `(c cos θ, c sin θ)` with `b, c ∈ [1.0744, 1.0748]` satisfies
   `e^{−0.02}|u|² ≤ |Lu|² ≤ e^{0.02}|u|²`; i.e. its singular values are in
   `[e^{−0.01}, e^{0.01}]`. So every triangle of a box-good cell is `0.01`-good
   (up to the `O(1/N)` chart error, which is a geometric input).
   The floating-point worst case is `0.00538`; the formal value `0.01` keeps a wide margin,
   and Lemma R_F's numerical margins are still positive at `η = 0.01`.
4. `card_bad_le_thirteen` : if every box-good but η-bad cell is adjacent to a box-bad cell,
   and each box-bad cell has at most 12 adjacent cells, then `#η-bad ≤ 13·#box-bad`.

The geometric relations (consecutive facets, the chart, adjacency, the neighbour bound)
are hypotheses.
-/

open Real Finset

namespace RSZ
namespace RouteABox

/-! ## 1–2. Angle and cosine ranges -/

theorem angle_range {m₁ w₁ m₂ w₂ g : ℝ}
    (hm₁ : |m₁| ≤ 0.0003) (hw₁ : 0.5232 ≤ w₁ ∧ w₁ ≤ 0.5239)
    (hm₂ : |m₂| ≤ 0.0003) (hw₂ : 0.5232 ≤ w₂ ∧ w₂ ≤ 0.5239)
    (hg : 0 ≤ g ∧ g ≤ 2 * π - 12 * 0.5232) :
    1.0458 ≤ (m₁ + w₁) + g + (w₂ - m₂) ∧ (m₁ + w₁) + g + (w₂ - m₂) ≤ 1.0532 := by
  have hpi := pi_lt_d6
  rw [abs_le] at hm₁ hm₂
  constructor <;> linarith [hm₁.1, hm₁.2, hm₂.1, hm₂.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, hg.1, hg.2]

theorem cos_range {θ : ℝ} (h : 1.0458 ≤ θ ∧ θ ≤ 1.0532) :
    0.4947 ≤ cos θ ∧ cos θ ≤ 0.5053 := by
  have hp1 := pi_gt_d6
  have hp2 := pi_lt_d6
  set t := θ - π / 3 with ht
  have htb : |t| ≤ 0.0061 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hθ : θ = π / 3 + t := by rw [ht]; ring
  have hcos : cos θ = 1 / 2 * cos t - √3 / 2 * sin t := by
    rw [hθ, cos_add, cos_pi_div_three, sin_pi_div_three]
  have hsin : |sin t| ≤ 0.0061 := (abs_sin_le_abs).trans htb
  have hct1 : cos t ≤ 1 := cos_le_one t
  have hct0 : 1 - t ^ 2 / 2 ≤ cos t := one_sub_sq_div_two_le_cos
  have ht2 : t ^ 2 ≤ 0.0061 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) htb 2
  have hs3 : √3 ≤ 1.7321 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  have hs3' : 0 ≤ √3 := sqrt_nonneg 3
  rw [abs_le] at hsin
  rw [hcos]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hsin.2 hs3',
    mul_le_mul_of_nonneg_left (neg_le.mp hsin.1) hs3']

/-! ## 3. Distortion of a box-good triangle -/

/-- Reference lattice spacing `a = √(2/√3)` in Chandler's unit-density chart. -/
noncomputable def aRef : ℝ := √(2 / √3)

theorem aRef_sq : aRef ^ 2 = 2 / √3 := by
  unfold aRef; rw [sq_sqrt (by positivity)]

/-- The linear map sending `(a, 0) ↦ (b, 0)` and `(a/2, a√3/2) ↦ (c cos θ, c sin θ)`. -/
noncomputable def Lmap (b c θ : ℝ) (x y : ℝ) : ℝ × ℝ :=
  ((b * x + (2 * c * cos θ - b) * y / √3) / aRef, (2 * c * sin θ * y / √3) / aRef)

theorem Lmap_ref₁ (b c θ : ℝ) : Lmap b c θ aRef 0 = (b, 0) := by
  have ha : aRef ≠ 0 := by unfold aRef; positivity
  simp [Lmap, ha]

theorem Lmap_ref₂ (b c θ : ℝ) :
    Lmap b c θ (aRef / 2) (aRef * √3 / 2) = (c * cos θ, c * sin θ) := by
  have ha : aRef ≠ 0 := by unfold aRef; positivity
  have h3 : √3 ≠ 0 := by positivity
  simp only [Lmap, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- `|L(x,y)|² = (√3/2) b² x² + b(2c cos θ − b) x y + (√3/6)(4c² − 4bc cos θ + b²) y²`. -/
theorem Lmap_normSq (b c θ x y : ℝ) :
    (Lmap b c θ x y).1 ^ 2 + (Lmap b c θ x y).2 ^ 2 =
      √3 / 2 * b ^ 2 * x ^ 2 + b * (2 * c * cos θ - b) * x * y
        + √3 / 6 * (4 * c ^ 2 - 4 * b * c * cos θ + b ^ 2) * y ^ 2 := by
  have hs : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
  have hs0 : √3 ≠ 0 := by positivity
  have hSC : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  simp only [Lmap]
  rw [div_pow, div_pow, aRef_sq]
  field_simp
  rw [hSC]
  linear_combination (8 * b * c * cos θ * y ^ 2 - 2 * b ^ 2 * y ^ 2 - 8 * c ^ 2 * y ^ 2) * hs

/-- A `2×2` quadratic form `p x² + 2q x y + r y²` is `≥ 0` if `p, r ≥ 0` and `q² ≤ p r`. -/
theorem quad_nonneg {p q r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hq : q ^ 2 ≤ p * r) (x y : ℝ) :
    0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  rcases eq_or_lt_of_le hp with h0 | hp'
  · subst h0
    have : q = 0 := by nlinarith [sq_nonneg q]
    subst this; nlinarith [sq_nonneg y]
  · have h : 0 ≤ p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) := by
      nlinarith [sq_nonneg (p * x + q * y), sq_nonneg y, mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg y)]
    by_contra hc
    rw [not_le] at hc
    have := mul_neg_of_pos_of_neg hp' hc
    linarith

/-- Quadratic-form bounds from entry bounds. -/
theorem quad_bounds {G11 G12 G22 : ℝ} (h11 : 0.9996 ≤ G11 ∧ G11 ≤ 1.0005)
    (h22 : 0.9918 ≤ G22 ∧ G22 ≤ 1.0083) (h12 : G12 ^ 2 ≤ 0.00005) (x y : ℝ) :
    0.981 * (x ^ 2 + y ^ 2) ≤ G11 * x ^ 2 + 2 * G12 * x * y + G22 * y ^ 2 ∧
      G11 * x ^ 2 + 2 * G12 * x * y + G22 * y ^ 2 ≤ 1.02 * (x ^ 2 + y ^ 2) := by
  obtain ⟨h11a, h11b⟩ := h11
  obtain ⟨h22a, h22b⟩ := h22
  constructor
  · have hdet : G12 ^ 2 ≤ (G11 - 0.981) * (G22 - 0.981) := by
      have := mul_le_mul (show (0.0186 : ℝ) ≤ G11 - 0.981 by linarith)
        (show (0.0108 : ℝ) ≤ G22 - 0.981 by linarith) (by norm_num) (by linarith)
      linarith
    have hq := quad_nonneg (p := G11 - 0.981) (q := G12) (r := G22 - 0.981)
      (by linarith) (by linarith) hdet x y
    linarith
  · have hdet : (-G12) ^ 2 ≤ (1.02 - G11) * (1.02 - G22) := by
      have := mul_le_mul (show (0.0195 : ℝ) ≤ 1.02 - G11 by linarith)
        (show (0.0117 : ℝ) ≤ 1.02 - G22 by linarith) (by norm_num) (by linarith)
      rw [neg_sq]; linarith
    have hq := quad_nonneg (p := 1.02 - G11) (q := -G12) (r := 1.02 - G22)
      (by linarith) (by linarith) hdet x y
    linarith

/-- Entry bounds for a box-good pair of neighbours. -/
theorem entry_bounds {b c C : ℝ} (hb : 1.0744 ≤ b ∧ b ≤ 1.0748) (hc : 1.0744 ≤ c ∧ c ≤ 1.0748)
    (hC1 : 0.4947 ≤ C) (hC2 : C ≤ 0.5053) :
    (0.9996 ≤ √3 / 2 * b ^ 2 ∧ √3 / 2 * b ^ 2 ≤ 1.0005) ∧
    (0.9918 ≤ √3 / 6 * (4 * c ^ 2 - 4 * b * c * C + b ^ 2) ∧
      √3 / 6 * (4 * c ^ 2 - 4 * b * c * C + b ^ 2) ≤ 1.0083) ∧
    (b * (2 * c * C - b) / 2) ^ 2 ≤ 0.00005 := by
  have hs3a : 1.7320 ≤ √3 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs3b : √3 ≤ 1.7321 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hs0 : (0 : ℝ) ≤ √3 := sqrt_nonneg 3
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hb2a : 1.0744 ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb.1 2
  have hb2b : b ^ 2 ≤ 1.0748 ^ 2 := pow_le_pow_left₀ hb0 hb.2 2
  have hc2a : 1.0744 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc.1 2
  have hc2b : c ^ 2 ≤ 1.0748 ^ 2 := pow_le_pow_left₀ hc0 hc.2 2
  have hbca : 1.0744 * 1.0744 ≤ b * c := mul_le_mul hb.1 hc.1 (by norm_num) hb0
  have hbcb : b * c ≤ 1.0748 * 1.0748 := mul_le_mul hb.2 hc.2 hc0 (by norm_num)
  have hbcCa : 1.0744 * 1.0744 * 0.4947 ≤ b * c * C :=
    mul_le_mul hbca hC1 (by norm_num) (by positivity)
  have hbcCb : b * c * C ≤ 1.0748 * 1.0748 * 0.5053 :=
    mul_le_mul hbcb hC2 (by linarith) (by norm_num)
  have hcCa : 1.0744 * 0.4947 ≤ c * C := mul_le_mul hc.1 hC1 (by norm_num) hc0
  have hcCb : c * C ≤ 1.0748 * 0.5053 := mul_le_mul hc.2 hC2 (by linarith) (by norm_num)
  have hT1 : 3.436 ≤ 4 * c ^ 2 - 4 * b * c * C + b ^ 2 := by linarith
  have hT2 : 4 * c ^ 2 - 4 * b * c * C + b ^ 2 ≤ 3.4925 := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · have := mul_le_mul hs3a hb2a (by norm_num) hs0; linarith
  · have := mul_le_mul hs3b hb2b (by positivity) (by norm_num); linarith
  · have := mul_le_mul hs3a hT1 (by norm_num) hs0; linarith
  · have := mul_le_mul hs3b hT2 (by linarith) (by norm_num); linarith
  · have hU1 : -0.0119 ≤ 2 * c * C - b := by linarith
    have hU2 : 2 * c * C - b ≤ 0.0119 := by linarith
    have hU : (2 * c * C - b) ^ 2 ≤ 0.0119 ^ 2 := by
      exact sq_le_sq' hU1 hU2
    have hprod : (b * (2 * c * C - b)) ^ 2 ≤ 1.0748 ^ 2 * 0.0119 ^ 2 := by
      rw [mul_pow]; exact mul_le_mul hb2b hU (sq_nonneg _) (by positivity)
    rw [div_pow]; linarith

/-- **Box ⇒ 0.01-good (arithmetic core).** -/
theorem box_distortion {b c θ : ℝ} (hb : 1.0744 ≤ b ∧ b ≤ 1.0748) (hc : 1.0744 ≤ c ∧ c ≤ 1.0748)
    (hθ : 1.0458 ≤ θ ∧ θ ≤ 1.0532) (x y : ℝ) :
    exp (-0.02) * (x ^ 2 + y ^ 2) ≤ (Lmap b c θ x y).1 ^ 2 + (Lmap b c θ x y).2 ^ 2 ∧
      (Lmap b c θ x y).1 ^ 2 + (Lmap b c θ x y).2 ^ 2 ≤ exp 0.02 * (x ^ 2 + y ^ 2) := by
  obtain ⟨hC1, hC2⟩ := cos_range hθ
  obtain ⟨h11, h22, h12⟩ := entry_bounds hb hc hC1 hC2
  obtain ⟨hlo, hhi⟩ := quad_bounds h11 h22 h12 x y
  have he1 : (1.02 : ℝ) ≤ exp 0.02 := by
    have := add_one_le_exp (0.02 : ℝ); linarith
  have he2 : exp (-0.02) ≤ 0.981 := by
    have h := add_one_le_exp (0.02 : ℝ)
    have hpos := exp_pos (-0.02 : ℝ)
    have hmul : exp (-0.02) * exp 0.02 = 1 := by rw [← exp_add]; norm_num
    nlinarith
  have hxy : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hform : (Lmap b c θ x y).1 ^ 2 + (Lmap b c θ x y).2 ^ 2 =
      √3 / 2 * b ^ 2 * x ^ 2 + 2 * (b * (2 * c * cos θ - b) / 2) * x * y
        + √3 / 6 * (4 * c ^ 2 - 4 * b * c * cos θ + b ^ 2) * y ^ 2 := by
    rw [Lmap_normSq]; ring
  rw [hform]
  have e1 := mul_le_mul_of_nonneg_right he1 hxy
  have e2 := mul_le_mul_of_nonneg_right he2 hxy
  constructor <;> linarith

/-! ## 4. The factor 13 -/

/-- If every η-bad cell is box-bad or adjacent to a box-bad cell, and every box-bad cell
has at most 12 neighbours, then `#η-bad ≤ 13·#box-bad`. -/
theorem card_bad_le_thirteen {ι : Type*} [DecidableEq ι] (bad boxBad : Finset ι)
    (nbr : ι → Finset ι) (hnbr : ∀ i ∈ boxBad, (nbr i).card ≤ 12)
    (hcov : ∀ i ∈ bad, i ∈ boxBad ∨ ∃ j ∈ boxBad, i ∈ nbr j) :
    bad.card ≤ 13 * boxBad.card := by
  have hsub : bad ⊆ boxBad ∪ boxBad.biUnion nbr := by
    intro i hi
    rcases hcov i hi with h | ⟨j, hj, hij⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hij⟩)
  calc bad.card ≤ (boxBad ∪ boxBad.biUnion nbr).card := card_le_card hsub
    _ ≤ boxBad.card + (boxBad.biUnion nbr).card := card_union_le _ _
    _ ≤ boxBad.card + ∑ j ∈ boxBad, (nbr j).card := by
        gcongr; exact card_biUnion_le
    _ ≤ boxBad.card + ∑ j ∈ boxBad, 12 := by gcongr with j hj; exact hnbr j hj
    _ = 13 * boxBad.card := by rw [sum_const, smul_eq_mul]; ring

end RouteABox
end RSZ
