import Mathlib
import RouteA.Surface.Unfold

/-!
# Route A, item 8, milestone M3: the last source of an arbitrary chain


Every chain of `𝒯` is reduced to a *normal* one (`unfold_normal`) without increasing its cost:

* cut at the last junction that is a vertex (`Chain.drop`);
* merge two consecutive steps in the same triangle (`merge2`);
* remove a backtrack `T, T', T` through a common edge (`merge3`).

A chain with the fewest steps among all reductions is normal (`normalize`).

Main result:

* `last_source` : for every chain from `p` to `x` there are a point `w`, equal to `p` or a
  vertex, and chains `p → w`, `w → x` of total cost at most the cost of the given chain, such
  that `w = x`, or `w → x` is a straight segment `[W, B]` visible in a strip and its cost is
  `|B − W|`.  Hence `d_L(p, x) ≥ d_L(p, w) + |B − W|`: the *final piece* of the paper's Step 1,
  obtained without the existence of shortest paths.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec
open scoped RealInnerProductSpace

section Surgery

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}

/-- The steps of a chain from index `k` on. -/
def Chain.drop {x y : Space} (c : Chain V Tri s x y) (k : ℕ) (hk : k ≤ c.m) :
    Chain V Tri s (c.pt k) y where
  m := c.m - k
  pt := fun j => c.pt (k + j)
  tri := fun j => c.tri (k + j)
  len := fun j => c.len (k + j)
  start := rfl
  stop := by rw [show k + (c.m - k) = c.m by omega, c.stop]
  mem := fun j hj => c.mem _ (by omega)
  step := fun j hj => c.step _ (by omega)

theorem Chain.cost_split {x y : Space} (c : Chain V Tri s x y) (k r : ℕ) (h : k + r ≤ c.m) :
    c.cost = (c.prefix k (by omega)).cost + ∑ j ∈ Finset.range r, c.len (k + j) +
      (c.drop (k + r) h).cost := by
  have e : c.m = k + (r + (c.m - (k + r))) := by omega
  unfold Chain.cost
  simp only [Chain.prefix, Chain.drop]
  conv_lhs => rw [e, Finset.sum_range_add, Finset.sum_range_add]
  simp only [add_assoc]

theorem Chain.cost_split0 {x y : Space} (c : Chain V Tri s x y) (k : ℕ) (h : k ≤ c.m) :
    c.cost = (c.prefix k h).cost + (c.drop k h).cost := by
  have e : c.m = k + (c.m - k) := by omega
  unfold Chain.cost
  simp only [Chain.prefix, Chain.drop]
  conv_lhs => rw [e, Finset.sum_range_add]

/-- Replace the steps `k, …, k + r − 1` by one step. -/
def Chain.splice {x y : Space} (c : Chain V Tri s x y) (k r : ℕ) (h : k + r ≤ c.m)
    {t : ι × ι × ι} (ht : t ∈ Tri) {ℓ : ℝ} (hst : Step V s t (c.pt k) (c.pt (k + r)) ℓ) :
    Chain V Tri s x y :=
  (c.prefix k (by omega)).append ((Chain.single ht hst).append (c.drop (k + r) h))

theorem Chain.splice_m {x y : Space} (c : Chain V Tri s x y) (k r : ℕ) (h : k + r ≤ c.m)
    {t : ι × ι × ι} (ht : t ∈ Tri) {ℓ : ℝ} (hst : Step V s t (c.pt k) (c.pt (k + r)) ℓ) :
    (c.splice k r h ht hst).m = c.m + 1 - r := by
  simp only [Chain.splice, Chain.append, Chain.single, Chain.cons, Chain.nil, Chain.prefix,
    Chain.drop]
  omega

theorem Chain.splice_cost {x y : Space} (c : Chain V Tri s x y) (k r : ℕ) (h : k + r ≤ c.m)
    {t : ι × ι × ι} (ht : t ∈ Tri) {ℓ : ℝ} (hst : Step V s t (c.pt k) (c.pt (k + r)) ℓ)
    (hℓ : ℓ ≤ ∑ j ∈ Finset.range r, c.len (k + j)) :
    (c.splice k r h ht hst).cost ≤ c.cost := by
  rw [c.cost_split k r h, Chain.splice, Chain.append_cost, Chain.append_cost,
    Chain.single_cost]
  linarith

end Surgery

/-! ## Steps in any vertex order -/

section StepPerm

variable {ι : Type*} {V : ι → Space}

/-- Standard positions of a triangle: `0`, `s`, `s ω`. -/
def stdPos [DecidableEq ι] (s : ℝ) (t : ι × ι × ι) : ι → ℂ := fun x =>
  if x = t.1 then 0 else if x = t.2.1 then (s : ℂ) else (s : ℂ) * omega6

theorem equi_std [DecidableEq ι] {s : ℝ} (hs : 0 < s) {t : ι × ι × ι}
    (ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) : Equi s (stdPos s t) t := by
  have hn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  obtain ⟨d1, d2, d3⟩ := ht
  have e1 : stdPos s t t.1 = 0 := by simp [stdPos]
  have e2 : stdPos s t t.2.1 = s := by simp [stdPos, d1.symm]
  have e3 : stdPos s t t.2.2 = s * omega6 := by simp [stdPos, d2.symm, d3.symm]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, sub_zero, hn]
  · rw [e1, e3, sub_zero, norm_mul, norm_omega6, mul_one, hn]
  · rw [e2, e3, show (s : ℂ) * omega6 - s = s * (omega6 - 1) by ring, norm_mul,
      norm_omega6_sub_one, mul_one, hn]

/-- A step does not depend on the vertex order. -/
theorem step_perm3 [DecidableEq ι] {s : ℝ} (hs : 0 < s) {t t' : ι × ι × ι}
    (ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) (h : Perm3 t t') {q q' : Space} {ℓ : ℝ}
    (hst : Step V s t q q' ℓ) : Step V s t' q q' ℓ := by
  obtain ⟨a, b, a', b', h1, h2, rfl⟩ := hst
  obtain ⟨α, β, k1, e1⟩ := permRel_of_perm3 h q a b h1
  obtain ⟨α', β', k2, e2⟩ := permRel_of_perm3 h q' a' b' h2
  have hE := equi_std hs ht
  refine ⟨α, β, α', β', k1, k2, ?_⟩
  rw [← norm_placeOf_sub hE, ← norm_placeOf_sub (equi_of_perm3 h hE), e1, e2]

end StepPerm

/-! ## Reductions -/

section Reduce

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN

omit hZ hinj hpos hN in
theorem flat_tri (s a b a' b' a'' b'' : ℝ) :
    √(refSq s (a - a'') (b - b'')) ≤ √(refSq s (a - a') (b - b')) + √(refSq s (a' - a'') (b' - b'')) := by
  rw [← norm_flatPos_sub, ← norm_flatPos_sub, ← norm_flatPos_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Two steps in the same triangle merge. -/
theorem merge2 {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {q₀ q₁ q₂ : Space}
    {ℓ₀ ℓ₁ : ℝ} (s0 : Step Z s T q₀ q₁ ℓ₀) (s1 : Step Z s T q₁ q₂ ℓ₁) :
    ∃ ℓ ≤ ℓ₀ + ℓ₁, Step Z s T q₀ q₂ ℓ := by
  obtain ⟨a, b, a', b', h0, h1, rfl⟩ := s0
  obtain ⟨c, d, c', d', h1', h2, rfl⟩ := s1
  obtain ⟨rfl, rfl⟩ := surfTri_uniq hZ hinj hpos hN hT h1 h1'
  exact ⟨_, flat_tri s a b a' b' c' d', a, b, c', d', h0, h2, rfl⟩

include hs in
/-- A backtrack `T, T', T` across a common edge merges into one step of `T`. -/
theorem merge3 {T T' : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (hT' : T' ∈ surfTri Z)
    (hne : T ≠ T') {q₀ q₁ q₂ q₃ : Space} (hv : ∀ i, q₁ ≠ Z i) {ℓ₀ ℓ₁ ℓ₂ : ℝ}
    (s0 : Step Z s T q₀ q₁ ℓ₀) (s1 : Step Z s T' q₁ q₂ ℓ₁) (s2 : Step Z s T q₂ q₃ ℓ₂) :
    ∃ ℓ ≤ ℓ₀ + ℓ₁ + ℓ₂, Step Z s T q₀ q₃ ℓ := by
  have h4 := has4_fin hN
  obtain ⟨-, -, a₁, b₁, -, k1, -⟩ := id s0
  obtain ⟨c₁, d₁, -, -, k1', -, -⟩ := id s1
  obtain ⟨i, j, o, o', l, hs1, hs2, hoo, P, P', -, -, hq₁⟩ :=
    surf_junction hZ hinj hpos hN hT hT' hne k1 k1' hv
  have dT := JunData.dist3' hT
  have dT' := JunData.dist3' hT'
  have d1 := JunData.dist3 hs1
  have d2 := JunData.dist3 hs2
  obtain ⟨α₀, β₀, α₁, β₁, g0, g1, rfl⟩ := step_perm3 hs dT P s0
  obtain ⟨γ₁, δ₁, γ₂, δ₂, f1, f2, rfl⟩ := step_perm3 hs dT' P' s1
  obtain ⟨α₂, β₂, α₃, β₃, g2, g3, rfl⟩ := step_perm3 hs dT P s2
  obtain ⟨rfl, rfl⟩ := generic_uniq hZ hinj hpos h4 hs1 g1 hq₁
  obtain ⟨rfl, rfl⟩ := generic_uniq hZ hinj hpos h4 hs2 f1 (onTri_edge_swap hq₁)
  have hβ₂ : β₂ = 0 := generic_edge_meet hZ hinj hpos h4 hs1 hs2 hoo g2 f2
  have hδ₂ : δ₂ = 0 := generic_edge_meet hZ hinj hpos h4 hs2 hs1 hoo.symm f2 g2
  subst hβ₂ hδ₂
  obtain ⟨rfl, -⟩ := generic_uniq hZ hinj hpos h4 hs2 f2 (onTri_edge_swap g2)
  refine ⟨√(refSq s (α₀ - α₃) (β₀ - β₃)), ?_,
    step_perm3 hs d1 (perm3_symm dT P) ⟨α₀, β₀, α₃, β₃, g0, g3, rfl⟩⟩
  have e1 := flat_tri s α₀ β₀ γ₁ 0 α₃ β₃
  have e2 := flat_tri s γ₁ 0 γ₂ 0 α₃ β₃
  linarith

end Reduce

/-! ## Normal form and the last source -/

section Last

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

/-- **Normal form.** Every chain splits, at no extra cost, into a chain to a point `w` (`p` or a
vertex) followed by an empty or normal chain. -/
theorem normalize {p x : Space} (c : Chain Z (surfTri Z) s p x) :
    ∃ w, (w = p ∨ ∃ i, w = Z i) ∧ ∃ (c₁ : Chain Z (surfTri Z) s p w)
      (c₂ : Chain Z (surfTri Z) s w x), c₁.cost + c₂.cost ≤ c.cost ∧
      (c₂.m = 0 ∨ (0 < c₂.m ∧ (∀ k, 0 < k → k < c₂.m → ∀ i, c₂.pt k ≠ Z i) ∧
        (∀ k, k + 1 < c₂.m → c₂.tri k ≠ c₂.tri (k + 1)) ∧
        (∀ k, k + 2 < c₂.m → c₂.tri k ≠ c₂.tri (k + 2)))) := by
  classical
  have t₀ : Fin N × Fin N × Fin N := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  let P : ℕ → Prop := fun k => ∃ w, (w = p ∨ ∃ i, w = Z i) ∧ ∃ (c₁ : Chain Z (surfTri Z) s p w)
    (c₂ : Chain Z (surfTri Z) s w x), c₁.cost + c₂.cost ≤ c.cost ∧ c₂.m = k
  have hP : ∃ k, P k := ⟨c.m, p, Or.inl rfl, Chain.nil t₀ p, c, by
    rw [Chain.nil_cost, zero_add], rfl⟩
  obtain ⟨w, hw, c₁, c₂, hcost, hm⟩ := Nat.find_spec hP
  have hmin : ∀ k < Nat.find hP, ¬ P k := fun k hk => Nat.find_min hP hk
  refine ⟨w, hw, c₁, c₂, hcost, ?_⟩
  rcases Nat.eq_zero_or_pos c₂.m with h0 | hm0
  · exact Or.inl h0
  right
  have H1 : ∀ k, 0 < k → k < c₂.m → ∀ i, c₂.pt k ≠ Z i := by
    intro k hk0 hkm i hi
    refine hmin (c₂.m - k) (by omega) ⟨c₂.pt k, Or.inr ⟨i, hi⟩,
      c₁.append (c₂.prefix k hkm.le), c₂.drop k hkm.le, ?_, rfl⟩
    have := c₂.cost_split0 k hkm.le
    rw [Chain.append_cost]
    linarith
  have H2 : ∀ k, k + 1 < c₂.m → c₂.tri k ≠ c₂.tri (k + 1) := by
    intro k hk heq
    have s0 := c₂.step k (by omega)
    have s1 := c₂.step (k + 1) hk
    rw [← heq] at s1
    obtain ⟨ℓ, hℓ, hst⟩ := merge2 hZ hinj hpos hN (c₂.mem k (by omega)) s0 s1
    have hst' : Step Z s (c₂.tri k) (c₂.pt k) (c₂.pt (k + 2)) ℓ := hst
    refine hmin (c₂.m - 1) (by omega) ⟨w, hw, c₁, c₂.splice k 2 (by omega)
      (c₂.mem k (by omega)) hst', ?_, by rw [Chain.splice_m]; omega⟩
    have := c₂.splice_cost k 2 (by omega) (c₂.mem k (by omega)) hst' (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]; exact hℓ)
    linarith
  have H3 : ∀ k, k + 2 < c₂.m → c₂.tri k ≠ c₂.tri (k + 2) := by
    intro k hk heq
    have s0 := c₂.step k (by omega)
    have s1 := c₂.step (k + 1) (by omega)
    have s2 := c₂.step (k + 2) hk
    rw [← heq] at s2
    obtain ⟨ℓ, hℓ, hst⟩ := merge3 hZ hinj hpos hN hs (c₂.mem k (by omega))
      (c₂.mem (k + 1) (by omega)) (H2 k (by omega)) (H1 (k + 1) (by omega) (by omega)) s0 s1 s2
    have hst' : Step Z s (c₂.tri k) (c₂.pt k) (c₂.pt (k + 3)) ℓ := hst
    refine hmin (c₂.m - 2) (by omega) ⟨w, hw, c₁, c₂.splice k 3 (by omega)
      (c₂.mem k (by omega)) hst', ?_, by rw [Chain.splice_m]; omega⟩
    have := c₂.splice_cost k 3 (by omega) (c₂.mem k (by omega)) hst' (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      linarith)
    linarith
  exact ⟨hm0, H1, H2, H3⟩

/-- **The last source** (paper, Step 1, final piece). See the module docstring. -/
theorem last_source {p x : Space} (c : Chain Z (surfTri Z) s p x) :
    ∃ w, (w = p ∨ ∃ i, w = Z i) ∧ ∃ (c₁ : Chain Z (surfTri Z) s p w)
      (c₂ : Chain Z (surfTri Z) s w x), c₁.cost + c₂.cost ≤ c.cost ∧
      (w = x ∧ c₂.cost = 0 ∨
        ∃ (S : Strip Z (surfTri Z) s),
          (∃ (D : JunData N) (hD : D.Valid Z), S = D.toStrip hD hZ hs) ∧
          ∃ (J : ℕ) (W B : ℂ), J ≤ S.n ∧ S.plc J W w ∧
          S.plc S.n B x ∧ (∀ k, J ≤ k → k < S.n → ∃ l : ℝ, 0 < l ∧ l < 1 ∧
            Wbtw ℝ W (S.u k + (l : ℂ) * (S.v k - S.u k)) B) ∧ c₂.cost = ‖B - W‖) := by
  obtain ⟨w, hw, c₁, c₂, hcost, h⟩ := normalize hZ hinj hpos hN hs c
  rcases h with h0 | ⟨hm, H1, H2, H3⟩
  · refine ⟨w, hw, c₁, c₂, hcost, Or.inl ⟨?_, ?_⟩⟩
    · have e := c₂.stop
      rw [h0, c₂.start] at e
      exact e
    · simp [Chain.cost, h0]
  obtain ⟨S, hSD, J, w', W, B, hJ, hW, hB, hw', hrun, c₁', c₂', hc₂', hle⟩ :=
    unfold_normal hZ hinj hpos hN hs c₂ hm H1 H2 H3
  refine ⟨w', ?_, c₁.append c₁', c₂', ?_, Or.inr ⟨S, hSD, J, W, B, hJ, hW, hB, hrun, hc₂'⟩⟩
  · rcases hw' with ⟨-, rfl⟩ | h
    · exact hw
    · exact Or.inr h
  · rw [Chain.append_cost]; linarith

end Last

end RouteAGL
end RSZ
