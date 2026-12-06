/-
Route A, item 4 (Euler's inequality for the strict Delaunay graph), proved against Chandler's
Lean development `spherical-log-energy` (same Lean v4.32.0 / Mathlib).

It is compiled in this project together with Chandler's code in `Chandler/`.

No hypotheses (Chandler's polyhedral counting is unconditional).

* `delaunayDeg Z i` : the number of `j` with `strictExposedPair Z i j`, i.e. `x_i` and `x_j`
  are the only maximisers of some linear functional `⟪u, ·⟫` on `{x_k}`. For points on `S²`
  this is the strict Delaunay graph (an empty spherical cap has both points on its boundary).
* `delaunay_euler` : `Σ_i delaunayDeg Z i ≤ 6N − 12` for `N ≥ 3`, i.e. `Σ (6 − z_i) ≥ 12`.
  The proof follows Chandler's `physical_facet_count`: exposed pairs map into the two-contact
  pairs of a generic dual simple polytope, which has at most `2N − 4` vertices and hence at
  most `3N − 6` edges.
-/
import SphericalFacetCount

noncomputable section
open Set Finset Module
open scoped Classical InnerProductSpace

namespace SphericalLogEnergy
namespace RouteAExt

/-- Strict Delaunay degree. -/
def delaunayDeg {N : ℕ} (Z : Fin N → Space) (i : Fin N) : ℕ :=
  (univ.filter fun j => strictExposedPair Z i j).card

theorem delaunay_deg_sum_on_pairs {N : ℕ} (Z : Fin N → Space) (P : Finset (Finset (Fin N)))
    (hc : ∀ T ∈ P, T.card = 2) (hp : ∀ i j, strictExposedPair Z i j → {i, j} ∈ P) :
    ∑ i, delaunayDeg Z i ≤ 2 * P.card := by
  classical
  let r (i : Fin N) (T : Finset (Fin N)) := i ∈ T
  have hsite (i : Fin N) : delaunayDeg Z i ≤ (P.bipartiteAbove r i).card := by
    unfold delaunayDeg
    refine Finset.card_le_card_of_injOn (fun j => ({i, j} : Finset (Fin N))) ?_ ?_
    · intro j hj
      have hj' : strictExposedPair Z i j := by simpa using hj
      simp [bipartiteAbove, r, hp i j hj']
    · intro j hj j' hj' h
      have hj1 : strictExposedPair Z i j := by simpa using hj
      have hj2 : strictExposedPair Z i j' := by simpa using hj'
      have hmem : j ∈ ({i, j'} : Finset (Fin N)) := by
        have : j ∈ ({i, j} : Finset (Fin N)) := mem_insert_of_mem (mem_singleton_self _)
        simpa [show ({i, j} : Finset (Fin N)) = {i, j'} from h] using this
      rcases mem_insert.mp hmem with h1 | h1
      · exact absurd h1.symm hj1.1
      · exact mem_singleton.mp h1
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin N))) (t := P) r
  have hreverse (T : Finset (Fin N)) : (univ : Finset (Fin N)).bipartiteBelow r T = T := by
    ext i; simp [bipartiteBelow, r]
  calc
    _ ≤ ∑ i, (P.bipartiteAbove r i).card := sum_le_sum fun i _ => hsite i
    _ = ∑ T ∈ P, T.card := by simpa only [hreverse] using hsum
    _ = _ := by rw [sum_congr rfl (fun T h => hc T h), sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- **Euler's inequality for the strict Delaunay graph.** -/
theorem delaunay_euler {N : ℕ} (hN : 3 ≤ N) (Z : Fin N → Space) :
    ∑ i, delaunayDeg Z i ≤ 6 * N - 12 := by
  classical
  by_cases he : N = 3
  · subst N
    let P := (univ : Finset (Fin 3)).powersetCard 2
    have hp (i j : Fin 3) (h : strictExposedPair Z i j) : {i, j} ∈ P :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair h.1⟩
    have hh := delaunay_deg_sum_on_pairs Z P (fun _ ht => (mem_powersetCard.mp ht).2) hp
    simpa [P, card_powersetCard] using hh
  have ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ N)
  have heq : N = k + 4 := by omega
  clear hk
  subst N
  let B : Fin 4 ↪ Fin (k + 4) := ⟨Fin.natAdd k, fun i j h => Fin.ext (by
    have e := congrArg Fin.val h; dsimp at e; omega)⟩
  obtain ⟨Y, hpres, hy⟩ := expose_with_spanning_tetra Z B
  let Y₀ := Y ∘ B
  let o := tetraCenter Y₀
  let A (i : Fin (k + 4)) := siteSupport o (Y i)
  obtain ⟨b, hi, hkeep⟩ := generic_offsets_preserve_pairs A
  have hB := support_body_bounded (A := fun j => A (B j))
    (fun v hv => tetra_positive_direction (Y := Y₀) hy hv) (fun j => b (B j))
  have hfull : Bornology.IsBounded (halfspaceBody A b) := hB.subset fun _ hx j => hx (B j)
  have hdim : finrank ℝ Space = 3 := finrank_euclideanSpace_fin
  have hcount := support_vertex_bound k A b hdim hi hB
  have hedge := two_contact_count hdim (fun x _ => hi x) hfull
  let P := twoContactPairs A b
  have hp (i j : Fin (k + 4)) (h : strictExposedPair Z i j) : {i, j} ∈ P :=
    hkeep i j (exposed_pair_normalized Y B (hpres i j h))
  have hf := delaunay_deg_sum_on_pairs Z P
    (fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2) hp
  change (∑ i, delaunayDeg Z i) ≤ 2 * (twoContactPairs A b).card at hf
  omega

end RouteAExt
end SphericalLogEnergy
