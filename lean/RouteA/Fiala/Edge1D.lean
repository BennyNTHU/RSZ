import Mathlib
import RouteA.Fiala.Hadwiger

/-!
# Route A, item 8, brick (h2c): counting intervals on an edge

For finitely many compact intervals `I i ⊆ ℝ` with union `U`, the slice formula
`χN = Σ_{x ∈ E} ([x ∈ U] − [x + ε ∈ U])` shows that `χN` is at most the number of points of `U`
that are not *right-solid* (`[x, x + δ] ⊆ U` for some `δ > 0`). Reflecting gives the same bound
with left-solid points. If every point of `U` is solid on at least one side, the two sets of
bad points are disjoint, so `2 χN ≤ #(points of P in U)` for any finite `P` containing all bad
points.

* `chiN_le_right`, `chiN_le_left`, `two_chiN_le`.
-/

namespace RSZ
namespace RouteAGL

open Set Filter Topology

/-- `x` is right-solid in `U`. -/
def RS (U : Set ℝ) (x : ℝ) : Prop := ∃ δ > 0, Icc x (x + δ) ⊆ U

/-- `x` is left-solid in `U`. -/
def LS (U : Set ℝ) (x : ℝ) : Prop := ∃ δ > 0, Icc (x - δ) x ⊆ U

section OneD

variable {ι : Type*} [Fintype ι]

open Classical in
/-- **Right endpoints.** `χN ≤ #{x ∈ P : x ∈ U, x not right-solid}` when `P` contains all such
points. -/
theorem chiN_le_right (I : ι → Set ℝ) (hc : ∀ i, IsCompact (I i)) (hv : ∀ i, Convex ℝ (I i))
    (P : Finset ℝ) (hP : ∀ x ∈ ⋃ i, I i, ¬RS (⋃ i, I i) x → x ∈ P) :
    chiN I ≤ ((P.filter fun x => x ∈ ⋃ i, I i ∧ ¬RS (⋃ i, I i) x).card : ℤ) := by
  set U := ⋃ i, I i with hU
  set E := grid id I ∪ P with hE
  obtain ⟨ε₀, hε₀, hgap₀⟩ := exists_gap E
  have hev : ∀ x ∈ E, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (x ∈ U ∧ RS U x → x + ε ∈ U) := by
    intro x _
    by_cases h : x ∈ U ∧ RS U x
    · obtain ⟨δ, hδ, hsub⟩ := h.2
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact fun _ => hsub ⟨by linarith [hε.1], by linarith [hε.2]⟩
    · exact Eventually.of_forall fun ε h' => absurd h' h
  have hall := (Finset.eventually_all E).mpr hev
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hε.2
  have hev3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  obtain ⟨ε, hεall, hεle, hεpos⟩ := (hall.and (hev2.and hev3)).exists
  have hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → a + ε < b := fun a ha b hb hab =>
    by linarith [hgap₀ a ha b hb hab, hεle.le]
  rw [chiN_real_sum I hc hv E Finset.subset_union_left hεpos hgap]
  have hterm : ∀ x ∈ E, ((if x ∈ U then (1 : ℤ) else 0) - (if x + ε ∈ U then 1 else 0)) ≤
      if x ∈ U ∧ ¬RS U x then 1 else 0 := by
    intro x hx
    by_cases h1 : x ∈ U
    · by_cases h2 : RS U x
      · rw [if_pos h1, if_pos (hεall x hx ⟨h1, h2⟩),
          if_neg (show ¬(x ∈ U ∧ ¬RS U x) from fun h => h.2 h2)]
        norm_num
      · rw [if_pos h1, if_pos (show x ∈ U ∧ ¬RS U x from ⟨h1, h2⟩)]
        split_ifs <;> norm_num
    · rw [if_neg h1, if_neg (show ¬(x ∈ U ∧ ¬RS U x) from fun h => h1 h.1)]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_boole, Nat.cast_inj]
  congr 1
  ext x
  simp only [Finset.mem_filter, hE, Finset.mem_union]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨hP x h.1 h.2, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨Or.inr hx, h⟩

open Classical in
/-- **Left endpoints**, by reflection. -/
theorem chiN_le_left (I : ι → Set ℝ) (hc : ∀ i, IsCompact (I i)) (hv : ∀ i, Convex ℝ (I i))
    (P : Finset ℝ) (hP : ∀ x ∈ ⋃ i, I i, ¬LS (⋃ i, I i) x → x ∈ P) :
    chiN I ≤ ((P.filter fun x => x ∈ ⋃ i, I i ∧ ¬LS (⋃ i, I i) x).card : ℤ) := by
  set U := ⋃ i, I i with hU
  set I' : ι → Set ℝ := fun i => Neg.neg '' I i with hI'
  have hU' : ⋃ i, I' i = Neg.neg '' U := by rw [hU, image_iUnion]
  have hmem : ∀ y, y ∈ ⋃ i, I' i ↔ -y ∈ U := by
    intro y
    rw [hU']
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-y, h, neg_neg y⟩
  have hRS : ∀ y, RS (⋃ i, I' i) y ↔ LS U (-y) := by
    intro y
    constructor
    · rintro ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun t ht => ?_⟩
      have := (hmem (-t)).mp (h ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      rwa [neg_neg] at this
    · rintro ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun t ht => (hmem t).mpr (h ⟨by linarith [ht.2], by linarith [ht.1]⟩)⟩
  have hc' : ∀ i, IsCompact (I' i) := fun i => (hc i).image continuous_neg
  have hv' : ∀ i, Convex ℝ (I' i) := fun i => (hv i).linear_image (-LinearMap.id)
  have h1 : chiN I' = chiN I := chiN_image I Neg.neg (L := univ) neg_injective.injOn
    (fun _ => subset_univ _)
  have h2 := chiN_le_right I' hc' hv' (P.image Neg.neg) (by
    intro y hy hns
    rw [hRS] at hns
    exact Finset.mem_image.mpr ⟨-y, hP (-y) ((hmem y).mp hy) hns, neg_neg y⟩)
  rw [h1] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Nat.cast_inj]
  have : (P.image Neg.neg).filter (fun y => y ∈ ⋃ i, I' i ∧ ¬RS (⋃ i, I' i) y) =
      (P.filter fun x => x ∈ U ∧ ¬LS U x).image Neg.neg := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, hmem, hRS]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨x, ⟨hx, by simpa using h⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by simpa using h⟩
  rw [this, Finset.card_image_of_injective _ neg_injective]

open Classical in
/-- **`2χN ≤ #(P ∩ U)`** when every point of `U` is solid on some side and `P` contains all
points of `U` that fail on one side. -/
theorem two_chiN_le (I : ι → Set ℝ) (hc : ∀ i, IsCompact (I i)) (hv : ∀ i, Convex ℝ (I i))
    (P : Finset ℝ) (hR : ∀ x ∈ ⋃ i, I i, ¬RS (⋃ i, I i) x → x ∈ P)
    (hL : ∀ x ∈ ⋃ i, I i, ¬LS (⋃ i, I i) x → x ∈ P)
    (hRL : ∀ x ∈ ⋃ i, I i, RS (⋃ i, I i) x ∨ LS (⋃ i, I i) x) :
    2 * chiN I ≤ ((P.filter fun x => x ∈ ⋃ i, I i).card : ℤ) := by
  set U := ⋃ i, I i
  have a := chiN_le_right I hc hv P hR
  have b := chiN_le_left I hc hv P hL
  have hdisj : Disjoint (P.filter fun x => x ∈ U ∧ ¬RS U x)
      (P.filter fun x => x ∈ U ∧ ¬LS U x) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases hRL x (Finset.mem_filter.mp h1).2.1 with h | h
    · exact (Finset.mem_filter.mp h1).2.2 h
    · exact (Finset.mem_filter.mp h2).2.2 h
  have hsub : (P.filter fun x => x ∈ U ∧ ¬RS U x) ∪ (P.filter fun x => x ∈ U ∧ ¬LS U x) ⊆
      P.filter fun x => x ∈ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h <;>
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  have : ((P.filter fun x => x ∈ U ∧ ¬RS U x).card : ℤ) +
      (P.filter fun x => x ∈ U ∧ ¬LS U x).card ≤ (P.filter fun x => x ∈ U).card := by
    exact_mod_cast this
  linarith

end OneD

end RouteAGL
end RSZ
