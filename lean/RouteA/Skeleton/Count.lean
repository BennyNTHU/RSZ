import Mathlib

/-!
# Route A: counting lemmas on an abstract triangulation (missing item 10)

Abstract data (no geometry): a finite vertex type `ι`, a finite triangle type `τ`,
`vert t` the vertex set of triangle `t` (three vertices), `z i` the degree of vertex `i`
(number of incident triangles; equal to the number of edges in a closed triangulation),
Euler's inequality `∑ (6 − zᵢ) ≥ 12` (equality for a closed triangulation; the inequality
`∑ zᵢ ≤ 6N − 12` is what is proved for the strict Delaunay graph), and a set `B` of *bad* triangles. A cell `i` is *bad* if `zᵢ ≠ 6`
or some incident triangle is bad; `M` is the number of bad cells.

Formalized here (counting and Lemma B′):

* `three_mul_card_B_add_twelve_le` : `3·n_T + 12 ≤ 6M`, so `n_T ≤ 2M` (eq. (nT)).
* `card_S_le` and `sum_S_charge` : cone points `S = {zᵢ ≠ 6}` satisfy `|S| ≤ M` and
  `∑_{i∈S} (6 − zᵢ) ≥ 12` (the hypotheses `hSM`, `hq` of `routeA_rate_groups`).
* `good_card_le_six_of_angles` and `degree_lemma` : if at each vertex the incident
  angles sum to `≤ 2π` and good triangles have angle `> 2π/7`, then
  `zᵢ − 6 ≤ #(bad triangles at i)` (Lemma "angle count").
* `sum_excess_le` : `∑ᵢ (zᵢ − 6)⁺ ≤ 3·n_T`.
* `bprime_failure` : failure of (b′) on any vertex set `U`, i.e.
  `6K ≤ ∑_{i∈U} |6 − zᵢ|`, forces `2K ≤ 3M`.
* `c_failure` : failure of (c), i.e. `2K ≤ n_T`, forces `K ≤ M`.

The geometric inputs (angles of good triangles `> 2π/7` for `η_box = 0.0054`, angle sum
`≤ 2π` at a hull vertex, degree `≥ 3`) are hypotheses here.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RSZ
namespace RouteACount

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
variable (vert : τ → Finset ι) (z : ι → ℕ) (B : Finset τ)

/-- Triangles incident to vertex `i`. -/
def inc (i : ι) : Finset τ := univ.filter (fun t => i ∈ vert t)

/-- Bad triangles incident to vertex `i`. -/
def incB (i : ι) : Finset τ := B.filter (fun t => i ∈ vert t)

/-- Bad cells. -/
def badCells : Finset ι := univ.filter (fun i => z i ≠ 6 ∨ ∃ t ∈ B, i ∈ vert t)

/-- Cone points. -/
def S : Finset ι := univ.filter (fun i => z i ≠ 6)

/-- Double counting: `∑ᵢ #(bad triangles at i) = 3·n_T`. -/
theorem sum_incB (hv : ∀ t, (vert t).card = 3) :
    ∑ i, (incB vert B i).card = 3 * B.card := by
  unfold incB
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, hv,
    sum_const, smul_eq_mul, mul_comm]

theorem card_S_le : (S z).card ≤ (badCells vert z B).card := by
  apply card_le_card
  intro i hi
  simp only [S, badCells, mem_filter, mem_univ, true_and] at hi ⊢
  exact Or.inl hi

theorem sum_S_charge (heul : 12 ≤ ∑ i, (6 - (z i : ℤ))) :
    12 ≤ ∑ i ∈ S z, (6 - (z i : ℤ)) := by
  have hS : ∑ i ∈ S z, (6 - (z i : ℤ)) = ∑ i, (6 - (z i : ℤ)) := by
    rw [S, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push_cast [not_not.mp h]
  rw [hS]
  exact heul

/-- `∑_{i bad} zᵢ ≤ 6M − 12` (equality under Euler's formula). -/
theorem sum_badCells_z (heul : 12 ≤ ∑ i, (6 - (z i : ℤ))) :
    ∑ i ∈ badCells vert z B, (z i : ℤ) ≤ 6 * (badCells vert z B).card - 12 := by
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset ι)
    (fun i => z i ≠ 6 ∨ ∃ t ∈ B, i ∈ vert t) (fun i => (6 - (z i : ℤ)))
  have hgood : ∑ i ∈ univ.filter (fun i => ¬ (z i ≠ 6 ∨ ∃ t ∈ B, i ∈ vert t)),
      (6 - (z i : ℤ)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and, not_or, not_not] at hi
    simp [hi.1]
  rw [hgood, add_zero, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsplit
  unfold badCells
  linarith

/-- **Eq. (nT).** `3·n_T + 12 ≤ 6M`. In particular `n_T ≤ 2M`. -/
theorem three_mul_card_B_add_twelve_le (hv : ∀ t, (vert t).card = 3)
    (hz : ∀ i, z i = (inc vert i).card) (heul : 12 ≤ ∑ i, (6 - (z i : ℤ))) :
    3 * B.card + 12 ≤ 6 * (badCells vert z B).card := by
  have h1 : 3 * B.card ≤ ∑ i ∈ badCells vert z B, z i := by
    rw [← sum_incB vert B hv, ← sum_subset (subset_univ (badCells vert z B))]
    · refine sum_le_sum fun i _ => ?_
      rw [hz]
      exact card_le_card (filter_subset_filter _ (subset_univ B))
    · intro i _ hi
      simp only [badCells, mem_filter, mem_univ, true_and, not_or, not_exists,
        not_and] at hi
      rw [card_eq_zero, incB, filter_eq_empty_iff]
      intro t ht hit
      exact hi.2 t ht hit
  have h2 := sum_badCells_z vert z B heul
  have h3 : ((∑ i ∈ badCells vert z B, z i : ℕ) : ℤ) = ∑ i ∈ badCells vert z B, (z i : ℤ) := by
    push_cast; rfl
  zify at h1 ⊢
  linarith

theorem card_B_le_two_mul (hv : ∀ t, (vert t).card = 3)
    (hz : ∀ i, z i = (inc vert i).card) (heul : 12 ≤ ∑ i, (6 - (z i : ℤ))) :
    B.card ≤ 2 * (badCells vert z B).card := by
  have := three_mul_card_B_add_twelve_le vert z B hv hz heul
  omega

/-- Angle count, abstract form: at most six good triangles meet at a vertex if their
angles there exceed `2π/7` and all incident angles (positive) sum to at most `2π`. -/
theorem good_card_le_six_of_angles (i : ι) (θ : τ → ℝ)
    (hpos : ∀ t ∈ inc vert i, 0 ≤ θ t)
    (hsum : ∑ t ∈ inc vert i, θ t ≤ 2 * Real.pi)
    (hgood : ∀ t ∈ inc vert i, t ∉ B → 2 * Real.pi / 7 < θ t) :
    ((inc vert i).filter (fun t => t ∉ B)).card ≤ 6 := by
  by_contra hc
  rw [not_le] at hc
  set G := (inc vert i).filter (fun t => t ∉ B)
  have hG : (G.card : ℝ) * (2 * Real.pi / 7) < ∑ t ∈ G, θ t := by
    have hne : G.Nonempty := card_pos.mp (by omega)
    have := sum_lt_sum_of_nonempty hne (f := fun _ => 2 * Real.pi / 7) (g := θ)
      (fun t ht => by
        simp only [G, mem_filter] at ht
        exact hgood t ht.1 ht.2)
    rwa [sum_const, nsmul_eq_mul] at this
  have hsub : ∑ t ∈ G, θ t ≤ ∑ t ∈ inc vert i, θ t :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t ht _ => hpos t ht
  have h7 : (7 : ℝ) ≤ G.card := by exact_mod_cast hc
  have hpi := Real.pi_pos
  nlinarith

/-- **Lemma (angle count).** `zᵢ − 6 ≤ #(bad triangles at i)` (natural subtraction). -/
theorem degree_lemma (i : ι) (hz : z i = (inc vert i).card)
    (h6 : ((inc vert i).filter (fun t => t ∉ B)).card ≤ 6) :
    z i - 6 ≤ (incB vert B i).card := by
  have hsplit := card_filter_add_card_filter_not (s := inc vert i) (fun t => t ∉ B)
  have hbad : (inc vert i).filter (fun t => ¬ t ∉ B) = incB vert B i := by
    ext t; simp [inc, incB, and_comm]
  rw [hbad] at hsplit
  omega

/-- `∑ᵢ (zᵢ − 6)⁺ ≤ 3·n_T`. -/
theorem sum_excess_le (hv : ∀ t, (vert t).card = 3)
    (hdeg : ∀ i, z i - 6 ≤ (incB vert B i).card) :
    ∑ i, (z i - 6) ≤ 3 * B.card := by
  rw [← sum_incB vert B hv]
  exact sum_le_sum fun i _ => hdeg i

/-- **Failure of (b′).** If `6K ≤ ∑_{i∈U} |6 − zᵢ|` then `2K ≤ 3M`. -/
theorem bprime_failure (hv : ∀ t, (vert t).card = 3)
    (hz : ∀ i, z i = (inc vert i).card) (heul : 12 ≤ ∑ i, (6 - (z i : ℤ)))
    (h3 : ∀ i, 3 ≤ z i) (hdeg : ∀ i, z i - 6 ≤ (incB vert B i).card)
    (U : Finset ι) (K : ℕ) (hU : (6 * K : ℤ) ≤ ∑ i ∈ U, |6 - (z i : ℤ)|) :
    2 * K ≤ 3 * (badCells vert z B).card := by
  -- pointwise: |6 − z| ≤ 3·[z ≠ 6] + (z − 6)⁺ with the first term only for z < 6
  have hpt : ∀ i, |6 - (z i : ℤ)| ≤ 3 * (if z i ≠ 6 then 1 else 0) + ((z i - 6 : ℕ) : ℤ) := by
    intro i
    have := h3 i
    by_cases h : z i ≤ 6
    · have : z i - 6 = 0 := by omega
      rw [this]
      split_ifs with h'
      · rw [abs_le]; constructor <;> push_cast <;> omega
      · have : z i = 6 := by omega
        simp [this]
    · have hz6 : z i ≠ 6 := by omega
      rw [if_pos hz6, abs_le]
      push_cast [Nat.cast_sub (show 6 ≤ z i by omega)]
      constructor <;> omega
  have hS : ∑ i ∈ U, (if z i ≠ 6 then (1 : ℤ) else 0) ≤ (S z).card := by
    rw [← sum_filter]
    calc ∑ i ∈ U.filter (fun i => z i ≠ 6), (1 : ℤ) = (U.filter (fun i => z i ≠ 6)).card := by
          simp
      _ ≤ (S z).card := by
          exact_mod_cast card_le_card (fun i hi => by
            simp only [mem_filter, S, mem_univ, true_and] at hi ⊢; exact hi.2)
  have hE : ∑ i ∈ U, ((z i - 6 : ℕ) : ℤ) ≤ 3 * B.card := by
    have h1 : ∑ i ∈ U, (z i - 6) ≤ ∑ i, (z i - 6) :=
      sum_le_sum_of_subset (subset_univ U)
    have h2 := sum_excess_le vert z B hv hdeg
    exact_mod_cast h1.trans h2
  have hsum : ∑ i ∈ U, |6 - (z i : ℤ)| ≤
      3 * ∑ i ∈ U, (if z i ≠ 6 then (1 : ℤ) else 0) + ∑ i ∈ U, ((z i - 6 : ℕ) : ℤ) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => hpt i
  have hSM : ((S z).card : ℤ) ≤ (badCells vert z B).card := by
    exact_mod_cast card_S_le vert z B
  have hnT : (B.card : ℤ) ≤ 2 * (badCells vert z B).card := by
    exact_mod_cast card_B_le_two_mul vert z B hv hz heul
  have : (6 * K : ℤ) ≤ 9 * (badCells vert z B).card := by linarith
  omega

/-- **Failure of (c).** If `2K ≤ n_T` then `K ≤ M`. -/
theorem c_failure (hv : ∀ t, (vert t).card = 3)
    (hz : ∀ i, z i = (inc vert i).card) (heul : 12 ≤ ∑ i, (6 - (z i : ℤ)))
    (K : ℕ) (hc : 2 * K ≤ B.card) :
    K ≤ (badCells vert z B).card := by
  have := card_B_le_two_mul vert z B hv hz heul
  omega

end RouteACount
end RSZ
