import Mathlib
import RouteA.Surface.GLMetric
import RouteA.Surface.Taut

/-!
# Route A, item 8, milestone M3: strips and the last source


A *strip* is a sequence of triangles `0, …, n` placed in the plane, consecutive ones glued along
the segment `[u k, v k]` (`k < n`).  It is described abstractly by a placement relation
`plc k z q` (the point `z ∈ ℂ` of the placed triangle `k` is the point `q` of the sphere) with
the properties used by the taut-string argument:

* two placed points of one triangle are joined by a chain step of the planar length;
* every point of `[u k, v k]` is placed by both triangles `k` and `k + 1`, as the same point;
* triangle `k` lies on the closed side `cross ≤ 0` of the line `u k v k`, triangle `k + 1` on
  `cross ≥ 0`;
* consecutive edges meet at most in common end points (no backtracking);
* the end points `u k`, `v k` are vertices.

Main result:

* `Strip.taut` : **the last source.**  For a strip from `a` (placed at `A` in triangle `0`) to
  `b` (placed at `B` in triangle `n`), there are a point `w`, equal to `a` or a vertex, placed
  at `W` in triangle `J`, and chains `a → w`, `w → b` such that the second has cost `|B − W|`
  (the segment `[W, B]` crosses the remaining edges in their relative interiors), and the total
  cost is at most the length of *every* path through the strip.  So the length of any chain
  that unfolds into the strip is at least `d_L(a, w) + |B − W|`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec

/-- A strip of triangles placed in the plane. -/
structure Strip {ι : Type*} (V : ι → Space) (Tri : Finset (ι × ι × ι)) (s : ℝ) where
  /-- The number of glued edges; the triangles are `0, …, n`. -/
  n : ℕ
  /-- `plc k z q` : the point `z` of the placed triangle `k` is the sphere point `q`. -/
  plc : ℕ → ℂ → Space → Prop
  /-- End points of the `k`-th glued edge. -/
  u : ℕ → ℂ
  v : ℕ → ℂ
  step : ∀ k ≤ n, ∀ z q z' q', plc k z q → plc k z' q' → ∃ t ∈ Tri, Step V s t q q' ‖z - z'‖
  edge : ∀ k < n, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
    ∃ q, plc k (u k + (l : ℂ) * (v k - u k)) q ∧ plc (k + 1) (u k + (l : ℂ) * (v k - u k)) q
  side_le : ∀ k < n, ∀ z q, plc k z q → cross (u k) (v k) z ≤ 0
  side_ge : ∀ k < n, ∀ z q, plc (k + 1) z q → 0 ≤ cross (u k) (v k) z
  ne : ∀ k < n, u k ≠ v k
  adj : ∀ k, k + 1 < n → ∀ l l' : ℝ, 0 ≤ l → l ≤ 1 → 0 ≤ l' → l' ≤ 1 →
    u k + (l : ℂ) * (v k - u k) = u (k + 1) + (l' : ℂ) * (v (k + 1) - u (k + 1)) →
    (l = 0 ∨ l = 1) ∧ (l' = 0 ∨ l' = 1)
  vtx : ∀ k < n, ∀ l : ℝ, (l = 0 ∨ l = 1) → ∀ q, plc k (u k + (l : ℂ) * (v k - u k)) q →
    ∃ i, q = V i

section Strip

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ} (S : Strip V Tri s)

theorem tautPt_zero {m : ℕ} (A B : ℂ) (u v : ℕ → ℂ) (lam : Fin m → ℝ) :
    tautPt A B u v lam 0 = A := by simp [tautPt]

theorem tautPt_last {m : ℕ} (A B : ℂ) (u v : ℕ → ℂ) (lam : Fin m → ℝ) :
    tautPt A B u v lam (m + 1) = B := by simp [tautPt]

/-- The path points are placed: point `j` by triangle `j` (it lies on the edge `j - 1`), and
point `j + 1` also by triangle `j`. -/
theorem Strip.plc_pt {A B : ℂ} {a b : Space} (ha : S.plc 0 A a) (hb : S.plc S.n B b)
    {lam : Fin S.n → ℝ} (hlam : lam ∈ cube S.n) :
    (∀ j ≤ S.n, ∃ q, S.plc j (tautPt A B S.u S.v lam j) q) ∧
    (∀ j ≤ S.n, ∃ q, S.plc j (tautPt A B S.u S.v lam (j + 1)) q) := by
  constructor
  · intro j hj
    rcases j with _ | j
    · exact ⟨a, by rwa [tautPt_zero]⟩
    · have hjn : j < S.n := by omega
      rw [tautPt_succ lam hjn]
      obtain ⟨l0, l1⟩ := hlam ⟨j, hjn⟩ (mem_univ _)
      obtain ⟨q, -, hq⟩ := S.edge j hjn _ l0 l1
      exact ⟨q, hq⟩
  · intro j hj
    rcases lt_or_eq_of_le hj with hjn | rfl
    · rw [tautPt_succ lam hjn]
      obtain ⟨l0, l1⟩ := hlam ⟨j, hjn⟩ (mem_univ _)
      obtain ⟨q, hq, -⟩ := S.edge j hjn _ l0 l1
      exact ⟨q, hq⟩
    · exact ⟨b, by rwa [tautPt_last]⟩

/-- A chain from placed pieces: consecutive points placed by a common triangle. -/
theorem Strip.chain_pieces (P : ℕ → ℂ) (q : ℕ → Space) (j₀ L : ℕ) {x y : Space}
    (hx : q j₀ = x) (hy : q (j₀ + L) = y) (t₀ : ι × ι × ι)
    (h : ∀ k < L, j₀ + k ≤ S.n ∧ S.plc (j₀ + k) (P (j₀ + k)) (q (j₀ + k)) ∧
      S.plc (j₀ + k) (P (j₀ + k + 1)) (q (j₀ + k + 1))) :
    ∃ c : Chain V Tri s x y,
      c.cost = ∑ k ∈ Finset.range L, ‖P (j₀ + k) - P (j₀ + k + 1)‖ := by
  classical
  have hs : ∀ k < L, ∃ t ∈ Tri,
      Step V s t (q (j₀ + k)) (q (j₀ + k + 1)) ‖P (j₀ + k) - P (j₀ + k + 1)‖ :=
    fun k hk => S.step _ (h k hk).1 _ _ _ _ (h k hk).2.1 (h k hk).2.2
  exact ⟨{ m := L
           pt := fun k => q (j₀ + k)
           tri := fun k => if hk : k < L then (hs k hk).choose else t₀
           len := fun k => ‖P (j₀ + k) - P (j₀ + k + 1)‖
           start := hx
           stop := hy
           mem := fun k hk => by simp only [dif_pos hk]; exact (hs k hk).choose_spec.1
           step := fun k hk => by simp only [dif_pos hk]; exact (hs k hk).choose_spec.2 }, rfl⟩

/-- **The last source.** See the module docstring. -/
theorem Strip.taut {A B : ℂ} {a b : Space} (ha : S.plc 0 A a) (hb : S.plc S.n B b) :
    ∃ J ≤ S.n, ∃ (w : Space) (W : ℂ), S.plc J W w ∧ (J = 0 ∧ w = a ∨ ∃ i, w = V i) ∧
      (∀ k, J ≤ k → k < S.n → ∃ l : ℝ, 0 < l ∧ l < 1 ∧
        Wbtw ℝ W (S.u k + (l : ℂ) * (S.v k - S.u k)) B) ∧
      ∃ (c₁ : Chain V Tri s a w) (c₂ : Chain V Tri s w b), c₂.cost = ‖B - W‖ ∧
        ∀ lam₀ ∈ cube S.n, c₁.cost + c₂.cost ≤ tautLen A B S.u S.v lam₀ := by
  classical
  obtain ⟨t₀, -, -⟩ := S.step 0 (Nat.zero_le _) _ _ _ _ ha ha
  obtain ⟨lam, hlam, hmin, hstr⟩ := taut_string (A := A) (B := B) S.ne (fun lam hl k hk => by
    obtain ⟨q1, h1⟩ := (S.plc_pt ha hb hl).1 k hk.le
    obtain ⟨q2, h2⟩ := (S.plc_pt ha hb hl).2 (k + 1) hk
    exact ⟨S.side_le k hk _ _ h1, S.side_ge k hk _ _ h2⟩)
  set P := tautPt A B S.u S.v lam with hP
  have hcr : ∀ j (hj : j < S.n), ∃ q, S.plc j (P (j + 1)) q ∧ S.plc (j + 1) (P (j + 1)) q := by
    intro j hj
    obtain ⟨l0, l1⟩ := hlam ⟨j, hj⟩ (mem_univ _)
    rw [hP, tautPt_succ lam hj]
    exact S.edge j hj _ l0 l1
  let q : ℕ → Space := fun j => match j with
    | 0 => a
    | j + 1 => if hj : j < S.n then (hcr j hj).choose else b
  have hq0 : q 0 = a := rfl
  have hqs : ∀ j (hj : j < S.n), q (j + 1) = (hcr j hj).choose := fun j hj => dif_pos hj
  have hqe : q (S.n + 1) = b := dif_neg (lt_irrefl S.n)
  have hL : ∀ j ≤ S.n, S.plc j (P j) (q j) := by
    intro j hj
    rcases j with _ | j
    · rw [hq0, hP, tautPt_zero]; exact ha
    · rw [hqs j (by omega)]; exact (hcr j (by omega)).choose_spec.2
  have hR : ∀ j ≤ S.n, S.plc j (P (j + 1)) (q (j + 1)) := by
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · rw [hqs j hj]; exact (hcr j hj).choose_spec.1
    · rw [hqe, hP, tautPt_last]; exact hb
  -- the last crossing at a vertex
  let p : ℕ → Prop := fun j =>
    j = 0 ∨ ∃ k, ∃ hk : k < S.n, j = k + 1 ∧ (lam ⟨k, hk⟩ = 0 ∨ lam ⟨k, hk⟩ = 1)
  set J := Nat.findGreatest p S.n with hJ
  have hJn : J ≤ S.n := Nat.findGreatest_le S.n
  have hpJ : p J := Nat.findGreatest_spec (P := p) (Nat.zero_le S.n) (Or.inl rfl)
  have hgt : ∀ k (hk : k < S.n), J ≤ k → 0 < lam ⟨k, hk⟩ ∧ lam ⟨k, hk⟩ < 1 := by
    intro k hk hJk
    obtain ⟨l0, l1⟩ := hlam ⟨k, hk⟩ (mem_univ _)
    have hnot : ¬ p (k + 1) :=
      Nat.findGreatest_is_greatest (P := p) (n := S.n) (k := k + 1) (by omega) (by omega)
    refine ⟨lt_of_le_of_ne l0 ?_, lt_of_le_of_ne l1 ?_⟩
    · intro h; exact hnot (Or.inr ⟨k, hk, rfl, Or.inl h.symm⟩)
    · intro h; exact hnot (Or.inr ⟨k, hk, rfl, Or.inr h⟩)
  have hst : ∀ j, J ≤ j → j < S.n →
      dist (P j) (P (j + 1)) + dist (P (j + 1)) (P (j + 2)) = dist (P j) (P (j + 2)) := by
    intro j hJj hj
    obtain ⟨g0, g1⟩ := hgt j hj hJj
    rcases hstr j hj with h | h | h
    · exact absurd h g0.ne'
    · exact absurd h g1.ne
    · simpa [dist_eq_norm] using h
  have hne : ∀ j, J < j → j < S.n → P j ≠ P (j + 1) := by
    intro j hJj hj heq
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi : i < S.n := by omega
    obtain ⟨l0, l1⟩ := hlam ⟨i, hi⟩ (mem_univ _)
    obtain ⟨l0', l1'⟩ := hlam ⟨i + 1, hj⟩ (mem_univ _)
    rw [hP, tautPt_succ lam hi, tautPt_succ lam hj] at heq
    obtain ⟨g0, g1⟩ := hgt (i + 1) hj hJj.le
    rcases (S.adj i hj _ _ l0 l1 l0' l1' heq).2 with h | h
    · exact g0.ne' h
    · exact g1.ne h
  obtain ⟨hsum, -⟩ := merge_straight P J (S.n + 1 - J) (by omega)
    (fun j h1 h2 => hst j h1 (by omega)) (fun j h1 h2 => hne j h1 (by omega))
  rw [show J + (S.n + 1 - J) = S.n + 1 by omega] at hsum
  -- the chains
  obtain ⟨c₁, hc₁⟩ := S.chain_pieces P q 0 J hq0 (by rw [zero_add]) t₀ (fun k hk => by
    simp only [zero_add]; exact ⟨by omega, hL k (by omega), hR k (by omega)⟩)
  obtain ⟨c₂, hc₂⟩ := S.chain_pieces P q J (S.n + 1 - J) rfl
    (by rw [show J + (S.n + 1 - J) = S.n + 1 by omega, hqe]) t₀ (fun k hk =>
      ⟨by omega, hL _ (by omega), hR _ (by omega)⟩)
  have hc₂' : c₂.cost = ∑ j ∈ Finset.Ico J (S.n + 1), dist (P j) (P (j + 1)) := by
    rw [hc₂, Finset.sum_Ico_eq_sum_range, show S.n + 1 - J = S.n + 1 - J from rfl]
    simp only [dist_eq_norm]
  have hB : P (S.n + 1) = B := by rw [hP, tautPt_last]
  refine ⟨J, hJn, q J, P J, hL J hJn, ?_, ?_, c₁, c₂, ?_, ?_⟩
  · rcases hpJ with h | ⟨k, hk, hJk, h⟩
    · exact Or.inl ⟨h, by rw [h]⟩
    · right
      have hq := (hcr k hk).choose_spec.1
      rw [← hqs k hk, hP, tautPt_succ lam hk] at hq
      rw [hJk]
      exact S.vtx k hk _ h _ hq
  · intro k hJk hk
    obtain ⟨g0, g1⟩ := hgt k hk hJk
    refine ⟨lam ⟨k, hk⟩, g0, g1, ?_⟩
    rw [← tautPt_succ lam hk, ← hP, ← hB, ← dist_add_dist_eq_iff]
    apply le_antisymm _ (dist_triangle _ _ _)
    have e1 := dist_le_Ico_sum_dist P (show J ≤ k + 1 by omega)
    have e2 := dist_le_Ico_sum_dist P (show k + 1 ≤ S.n + 1 by omega)
    rw [← hsum, ← Finset.sum_Ico_consecutive _ (show J ≤ k + 1 by omega)
      (show k + 1 ≤ S.n + 1 by omega)]
    linarith
  · rw [hc₂', hsum, hB, dist_eq_norm, norm_sub_rev]
  · intro lam₀ hlam₀
    refine le_trans (le_of_eq ?_) (hmin lam₀ hlam₀)
    rw [hc₁, hc₂', tautLen, ← Finset.sum_range_add_sum_Ico _ (show J ≤ S.n + 1 by omega)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [zero_add, norm_sub_rev]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [dist_eq_norm, norm_sub_rev]

end Strip

end RouteAGL
end RSZ
