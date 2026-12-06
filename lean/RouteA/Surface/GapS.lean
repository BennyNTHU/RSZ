import Mathlib
import RouteA.RF.RFDist

/-!
# Route A, gap S: `lem:dist` on the weakly exposed triangles, counted by bad vertices

`ChandlerSpec.badTri` counts only *strictly* exposed triangles.  When four or more points are
cocircular, a hull face is a polygon and its triangles are only weakly exposed.  The Chandler-side
fix is in `ChandlerExt/RouteAHcov.lean` (`weak_strict`, `weak_triangle_good`): a weakly
exposed triple at a core-good cell is strict and `0.01`-good, so `ChandlerSpec.GapVStatement`
now also covers every vertex of a weak bad triangle (`ChandlerSpec.weakBadTri`).

A face with `k` cocircular points has `C(k,3)` weakly exposed triples, so the number of bad
*triangles* is no longer linear in the number of bad *cells*.  This file therefore counts the
error terms of `lem:dist` by bad vertices:

* `Chain.append`, `dL_triangle` : concatenation; `d_L` satisfies the triangle inequality.
* `chain_lower_v` : `∠(x,y) ≤ e^{0.011} cost + 2r · #(bad first vertices used)`, if every
  triangle with a bad first vertex `v` lies within round distance `r` of `v` (surgery keyed by
  the first vertex).
* `dL_upper_v` : `d_L(z,w) ≤ e^{0.011} ∠(z,w) + 2s · #(bad first vertices meeting the arc)`
  (surgery through the vertex `v`, two flat steps of length `≤ s`).
* `triGood_swap12`, `triGood_swap23`, `triGood_perm` : `0.01`-goodness does not depend on the
  vertex order.
* `rotate_face`, `hull_cover_distinct` : the *distinct* weakly exposed triples cover the sphere.
* `dist_weak` : `lem:dist` on `weakTri Z` with vertex counts (`r = 2ρ`).
* `good_of_not_weakBad` : a weakly exposed triple outside `weakBadTri` is `0.01`-good in its
  own vertex order.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

/-! ## Concatenation and the triangle inequality -/

section Append

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}

/-- Concatenation of chains. -/
def Chain.append {x y z : Space} (c₁ : Chain V Tri s x y) (c₂ : Chain V Tri s y z) :
    Chain V Tri s x z where
  m := c₁.m + c₂.m
  pt := fun k => if k ≤ c₁.m then c₁.pt k else c₂.pt (k - c₁.m)
  tri := fun k => if k < c₁.m then c₁.tri k else c₂.tri (k - c₁.m)
  len := fun k => if k < c₁.m then c₁.len k else c₂.len (k - c₁.m)
  start := by simp [c₁.start]
  stop := by
    by_cases h : c₂.m = 0
    · simp only [h, add_zero, le_refl, if_true, c₁.stop]
      rw [← c₂.stop, h, c₂.start]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left, c₂.stop]
  mem := fun k hk => by
    by_cases h : k < c₁.m
    · simp only [if_pos h]; exact c₁.mem k h
    · simp only [if_neg h]; exact c₂.mem _ (by omega)
  step := fun k hk => by
    by_cases h : k < c₁.m
    · simp only [if_pos h, if_pos h.le, if_pos (show k + 1 ≤ c₁.m by omega)]
      exact c₁.step k h
    · simp only [if_neg h, if_neg (show ¬ (k + 1 ≤ c₁.m) by omega)]
      have e : k + 1 - c₁.m = k - c₁.m + 1 := by omega
      rw [e]
      by_cases h' : k = c₁.m
      · subst h'
        simp only [le_refl, if_true, Nat.sub_self, c₁.stop]
        simpa [c₂.start] using c₂.step 0 (by omega)
      · rw [if_neg (by omega)]; exact c₂.step _ (by omega)

theorem Chain.append_cost {x y z : Space} (c₁ : Chain V Tri s x y) (c₂ : Chain V Tri s y z) :
    (c₁.append c₂).cost = c₁.cost + c₂.cost := by
  simp only [Chain.cost, Chain.append]
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
  · exact Finset.sum_congr rfl fun k _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- A one-step chain. -/
def Chain.single {t : ι × ι × ι} (ht : t ∈ Tri) {p q : Space} {ℓ : ℝ}
    (h : Step V s t p q ℓ) : Chain V Tri s p q :=
  Chain.cons ht h (Chain.nil t q)

theorem Chain.single_cost {t : ι × ι × ι} (ht : t ∈ Tri) {p q : Space} {ℓ : ℝ}
    (h : Step V s t p q ℓ) : (Chain.single ht h).cost = ℓ := by
  rw [Chain.single, Chain.cons_cost, Chain.nil_cost, add_zero]

theorem dL_le_step {t : ι × ι × ι} (ht : t ∈ Tri) {p q : Space} {ℓ : ℝ}
    (h : Step V s t p q ℓ) : dL V Tri s p q ≤ ℓ :=
  (dL_le (Chain.single ht h)).trans_eq (Chain.single_cost ht h)

theorem dL_nonneg (x y : Space) : 0 ≤ dL V Tri s x y :=
  Real.sInf_nonneg (by rintro _ ⟨c, rfl⟩; exact c.cost_nonneg)

theorem dL_self (t₀ : ι × ι × ι) (x : Space) : dL V Tri s x x = 0 :=
  le_antisymm ((dL_le (Chain.nil t₀ x)).trans_eq (Chain.nil_cost t₀ x)) (dL_nonneg x x)

theorem dL_triangle {x y z : Space} (h₁ : Nonempty (Chain V Tri s x y))
    (h₂ : Nonempty (Chain V Tri s y z)) :
    dL V Tri s x z ≤ dL V Tri s x y + dL V Tri s y z := by
  have key : ∀ c₁ : Chain V Tri s x y, ∀ c₂ : Chain V Tri s y z,
      dL V Tri s x z ≤ c₁.cost + c₂.cost := fun c₁ c₂ =>
    (dL_le (c₁.append c₂)).trans_eq (Chain.append_cost c₁ c₂)
  have h3 : ∀ c₁ : Chain V Tri s x y, dL V Tri s x z - c₁.cost ≤ dL V Tri s y z := fun c₁ =>
    le_csInf (Set.range_nonempty_iff_nonempty.mpr h₂)
      (by rintro _ ⟨c₂, rfl⟩; linarith [key c₁ c₂])
  have h4 : dL V Tri s x z - dL V Tri s y z ≤ dL V Tri s x y :=
    le_csInf (Set.range_nonempty_iff_nonempty.mpr h₁)
      (by rintro _ ⟨c₁, rfl⟩; linarith [h3 c₁])
  linarith

variable (hV : ∀ i, ‖V i‖ = 1)
include hV

theorem vertex_onTri (t : ι × ι × ι) : OnTri V t (V t.1) 0 0 := by
  refine ⟨le_rfl, le_rfl, by norm_num, ?_⟩
  have e : Bary V t 0 0 = V t.1 := by simp [Bary, bary]
  rw [e, hV, inv_one, one_smul]

theorem vertex_mem_region (t : ι × ι × ι) : V t.1 ∈ region V t := ⟨0, 0, vertex_onTri hV t⟩

theorem step_to_vertex (hs : 0 < s) {t : ι × ι × ι} {p : Space} (hp : p ∈ region V t) :
    ∃ ℓ, Step V s t p (V t.1) ℓ ∧ ℓ ≤ s := by
  obtain ⟨a, b, hab⟩ := hp
  refine ⟨_, ⟨a, b, 0, 0, hab, vertex_onTri hV t, rfl⟩, ?_⟩
  calc √(refSq s (a - 0) (b - 0)) ≤ √(s ^ 2) :=
        Real.sqrt_le_sqrt (ref_diam hab.1 hab.2.1 hab.2.2.1 le_rfl le_rfl (by norm_num))
    _ = s := Real.sqrt_sq hs.le

theorem step_from_vertex (hs : 0 < s) {t : ι × ι × ι} {q : Space} (hq : q ∈ region V t) :
    ∃ ℓ, Step V s t (V t.1) q ℓ ∧ ℓ ≤ s := by
  obtain ⟨a, b, hab⟩ := hq
  refine ⟨_, ⟨0, 0, a, b, vertex_onTri hV t, hab, rfl⟩, ?_⟩
  calc √(refSq s (0 - a) (0 - b)) ≤ √(s ^ 2) :=
        Real.sqrt_le_sqrt (ref_diam le_rfl le_rfl (by norm_num) hab.1 hab.2.1 hab.2.2.1)
    _ = s := Real.sqrt_sq hs.le

end Append

/-! ## Lower bound keyed by the first vertex -/

section Vertex

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}
variable (hV : ∀ i, ‖V i‖ = 1)
include hV

/-- **Lower bound, vertex count.**  If every triangle whose first vertex `v` is bad lies within
round distance `r` of `v`, then for every chain
`∠(x, y) ≤ e^{0.011} · cost + 2r · #(bad first vertices used)`. -/
theorem chain_lower_v (hs : 0 < s) (hs1 : s ≤ 0.02) (badV : ι → Prop) [DecidablePred badV]
    [DecidableEq ι] (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ badV t.1 → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ Tri, badV t.1 → ∀ p ∈ region V t, angle (V t.1) p ≤ r)
    {x y : Space} (hx : ‖x‖ = 1) (c : Chain V Tri s x y) :
    angle x y ≤ exp 0.011 * c.cost +
      2 * r * (badSet (fun k => (c.tri k).1) badV 0 c.m).card := by
  have hu := c.pt_unit hx hnd
  set P : ℕ → Space := fun i => c.pt (min i c.m) with hP
  have hPk : ∀ k ≤ c.m, P k = c.pt k := fun k hk => by simp [hP, min_eq_left hk]
  have hreg : ∀ k < c.m, c.pt k ∈ region V (c.tri k) ∧ c.pt (k + 1) ∈ region V (c.tri k) :=
    fun k hk => by
      obtain ⟨a, b, a', b', hp, hq, -⟩ := c.step k hk
      exact ⟨⟨a, b, hp⟩, ⟨a', b', hq⟩⟩
  have h := chain_surgery (α := ℕ) id (fun k => (c.tri k).1) badV
    (fun i j => angle (P i) (P j))
    (fun i j => if j = i + 1 then c.len i else 0) c.m (exp 0.011) (2 * r) (exp_pos _).le
    (by linarith)
    (fun i => by
      have : P i ≠ 0 := by
        rw [hP]; exact norm_ne_zero_iff.mp (by rw [hu _ (min_le_right _ _)]; norm_num)
      simp [angle_self this])
    (fun i j k => angle_le_angle_add_angle _ _ _)
    (fun k hk => by simpa using (c.step k hk).len_nonneg)
    (fun k hk hb => by
      simp only [id]
      rw [if_pos trivial, hPk k hk.le, hPk (k + 1) hk]
      exact (step_good hV hs hs1 (hgood _ (c.mem k hk) hb) (c.step k hk)).2)
    (fun k l hkl hlm hT hb => by
      simp only [id] at hT hb ⊢
      rw [hPk k (by omega), hPk (l + 1) hlm]
      have h1 := hrad _ (c.mem k (by omega)) hb _ (hreg k (by omega)).1
      have h2 := hrad _ (c.mem l hlm) (hT ▸ hb) _ (hreg l hlm).2
      rw [hT] at h2
      calc angle (c.pt k) (c.pt (l + 1))
          ≤ angle (c.pt k) (V (c.tri k).1) + angle (V (c.tri k).1) (c.pt (l + 1)) :=
            angle_le_angle_add_angle _ _ _
        _ ≤ r + r := by rw [angle_comm]; exact add_le_add h1 h2
        _ = 2 * r := by ring)
    0 (Nat.zero_le _)
  simp only [id] at h
  rw [hPk 0 (Nat.zero_le _), hPk c.m le_rfl, c.start, c.stop] at h
  have e : ∑ k ∈ Finset.Ico 0 c.m, (if True then c.len k else 0) = c.cost := by
    rw [← Finset.range_eq_Ico]; unfold Chain.cost
    exact Finset.sum_congr rfl fun k _ => if_pos trivial
  rw [e] at h
  exact h

/-- The great-circle chain of `chain_upper`, with its per-step data. -/
theorem arc_chain (hs : 0 < s) (hs1 : s ≤ 0.02) (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hcover : ∀ p : Space, ‖p‖ = 1 → ∃ t ∈ Tri, p ∈ region V t)
    {z w : Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∃ (c : Chain V Tri s z w) (φ : ℕ → ℝ), φ 0 = 0 ∧ φ c.m = angle z w ∧
      (∀ k < c.m, φ k ≤ φ (k + 1)) ∧
      (∀ k < c.m, triGood s (V (c.tri k).1) (V (c.tri k).2.1) (V (c.tri k).2.2) →
        c.len k ≤ exp 0.011 * (φ (k + 1) - φ k)) ∧
      (∀ k ≤ c.m, angle z (c.pt k) + angle (c.pt k) w = angle z w) := by
  obtain ⟨e, he, hze, hwe⟩ := great_circle hz hw
  set θ := angle z w with hθ
  have hθ0 : 0 ≤ θ := angle_nonneg _ _
  have hθπ : θ ≤ π := angle_le_pi _ _
  have hσ0 : arc z e 0 = z := by simp [arc]
  have hσθ : arc z e θ = w := hwe.symm
  let I : ι × ι × ι → Set ℝ := fun t => arc z e ⁻¹' region V t
  have hI : ∀ t ∈ Tri, IsClosed (I t) := fun t ht =>
    (region_closed V t (hnd t ht)).preimage (arc_continuous z e)
  obtain ⟨m, φ, T, h0, hm, hk⟩ := greedy_chain Tri I hI θ
    (fun φ _ => hcover _ (arc_norm hz he hze φ)) 0 ⟨le_rfl, hθ0⟩
  have hmono := mono_of_steps (fun k hk' => (hk k hk').1.le)
  have hφ : ∀ k ≤ m, 0 ≤ φ k ∧ φ k ≤ θ := fun k hkm =>
    ⟨h0 ▸ hmono k hkm 0 (Nat.zero_le _), hm ▸ hmono m le_rfl k hkm⟩
  have hex : ∀ k, k < m → ∃ ℓ, Step V s (T k) (arc z e (φ k)) (arc z e (φ (k + 1))) ℓ ∧
      (triGood s (V (T k).1) (V (T k).2.1) (V (T k).2.2) →
        ℓ ≤ exp 0.011 * (φ (k + 1) - φ k)) := by
    intro k hkm
    obtain ⟨hlt, hT, ⟨a, b, hp⟩, ⟨a', b', hq⟩, -⟩ := hk k hkm
    refine ⟨_, ⟨a, b, a', b', hp, hq, rfl⟩, fun hg => ?_⟩
    have hst := (step_good hV hs hs1 hg ⟨a, b, a', b', hp, hq, rfl⟩).1
    have hk1 := hφ (k + 1) hkm
    have hk0 := hφ k hkm.le
    rw [arc_angle hz he hze hlt.le (by linarith)] at hst
    calc √(refSq s (a - a') (b - b'))
        = exp 0.011 * (exp (-0.011) * √(refSq s (a - a') (b - b'))) := by
          rw [← mul_assoc, ← exp_add]; norm_num
      _ ≤ exp 0.011 * (φ (k + 1) - φ k) := mul_le_mul_of_nonneg_left hst (exp_pos _).le
  choose! len hlen using hex
  let c : Chain V Tri s z w :=
    { m := m, pt := fun k => arc z e (φ k), tri := T, len := len,
      start := by simp only [h0, hσ0], stop := by simp only [hm, hσθ],
      mem := fun k hk' => (hk k hk').2.1, step := fun k hk' => (hlen k hk').1 }
  refine ⟨c, φ, h0, hm, fun k hk' => (hk k hk').1.le, fun k hk' => (hlen k hk').2, ?_⟩
  intro k hkm
  have hb := hφ k hkm
  have ha1 := arc_angle hz he hze hb.1 (by linarith)
  have ha2 := arc_angle hz he hze hb.2 (by linarith)
  rw [hσ0] at ha1; rw [hσθ] at ha2
  show angle z (arc z e (φ k)) + angle (arc z e (φ k)) w = θ
  rw [ha1, ha2]; ring

open Classical in
/-- **Upper bound, vertex count.**  `d_L(z,w) ≤ e^{0.011} ∠(z,w) + 2s · #(bad first vertices of
triangles meeting the minor arc)`: the chain along the arc is cut at the first and last steps
through triangles with the same bad first vertex `v`, and rerouted through `v`. -/
theorem dL_upper_v [Fintype ι] (hs : 0 < s) (hs1 : s ≤ 0.02) (badV : ι → Prop)
    [DecidablePred badV] [DecidableEq ι] (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ badV t.1 → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (hcover : ∀ p : Space, ‖p‖ = 1 → ∃ t ∈ Tri, p ∈ region V t)
    {z w : Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    dL V Tri s z w ≤ exp 0.011 * angle z w + 2 * s *
      (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ Tri, t.1 = v ∧
        ∃ p ∈ region V t, angle z p + angle p w = angle z w)).card := by
  classical
  obtain ⟨c, φ, h0, hm, hmono, hlenφ, harc⟩ := arc_chain hV hs hs1 hnd hcover hz hw
  have hu := c.pt_unit hz hnd
  obtain ⟨t₀, -, -⟩ := hcover z hz
  set P : ℕ → Space := fun i => c.pt (min i c.m) with hP
  have hPk : ∀ k ≤ c.m, P k = c.pt k := fun k hk => by simp [hP, min_eq_left hk]
  have hPu : ∀ i, ‖P i‖ = 1 := fun i => hu _ (min_le_right _ _)
  have hne : ∀ {x y : Space}, ‖x‖ = 1 → ‖y‖ = 1 → Nonempty (Chain V Tri s x y) :=
    fun hx hy => chain_nonempty hV hs hs1 hnd hcover hx hy
  have hreg : ∀ k < c.m, c.pt k ∈ region V (c.tri k) ∧ c.pt (k + 1) ∈ region V (c.tri k) :=
    fun k hk => by
      obtain ⟨a, b, a', b', hp, hq, -⟩ := c.step k hk
      exact ⟨⟨a, b, hp⟩, ⟨a', b', hq⟩⟩
  have h := chain_surgery (α := ℕ) id (fun k => (c.tri k).1) badV
    (fun i j => dL V Tri s (P i) (P j))
    (fun i j => if j = i + 1 then (if badV (c.tri i).1 then 0 else
      exp 0.011 * (φ (i + 1) - φ i)) else 0) c.m 1 (2 * s) zero_le_one (by linarith)
    (fun i => by rw [dL_self t₀])
    (fun i j k => dL_triangle (hne (hPu i) (hPu j)) (hne (hPu j) (hPu k)))
    (fun k hk => by
      simp only [id, if_pos trivial]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hmono k hk)))
    (fun k hk hb => by
      simp only [id] at hb ⊢
      rw [if_pos trivial, if_neg hb, one_mul, hPk k hk.le, hPk (k + 1) hk]
      exact (dL_le_step (c.mem k hk) (c.step k hk)).trans
        (hlenφ k hk (hgood _ (c.mem k hk) hb)))
    (fun k l hkl hlm hT hb => by
      simp only [id] at hT hb ⊢
      rw [hPk k (by omega), hPk (l + 1) hlm]
      have hvu : ‖V (c.tri k).1‖ = 1 := hV _
      obtain ⟨ℓ₁, hs₁, hl₁⟩ := step_to_vertex hV hs (hreg k (by omega)).1
      obtain ⟨ℓ₂, hs₂, hl₂⟩ := step_from_vertex hV hs (hreg l hlm).2
      rw [hT] at hs₂
      have d1 := dL_le_step (c.mem k (by omega)) hs₁
      have d2 := dL_le_step (c.mem l hlm) hs₂
      have htr := dL_triangle (V := V) (Tri := Tri) (s := s)
        (hne (hu k (by omega)) hvu) (hne hvu (hu (l + 1) hlm))
      linarith)
    0 (Nat.zero_le _)
  simp only [id] at h
  rw [hPk 0 (Nat.zero_le _), hPk c.m le_rfl, c.start, c.stop] at h
  have hsum : ∑ k ∈ Finset.Ico 0 c.m, (if True then (if badV (c.tri k).1 then 0 else
      exp 0.011 * (φ (k + 1) - φ k)) else 0) ≤ exp 0.011 * angle z w := by
    calc ∑ k ∈ Finset.Ico 0 c.m, (if True then (if badV (c.tri k).1 then 0 else
          exp 0.011 * (φ (k + 1) - φ k)) else 0)
        ≤ ∑ k ∈ Finset.range c.m, exp 0.011 * (φ (k + 1) - φ k) := by
          rw [← Finset.range_eq_Ico]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [if_pos trivial]
          split_ifs
          · exact mul_nonneg (exp_pos _).le
              (sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk)))
          · exact le_rfl
      _ = exp 0.011 * angle z w := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => φ k), hm, h0, sub_zero]
  have hcard : (badSet (fun k => (c.tri k).1) badV 0 c.m).card ≤
      (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ Tri, t.1 = v ∧
        ∃ p ∈ region V t, angle z p + angle p w = angle z w)).card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
    have hkm := (Finset.mem_Ico.mp hk1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2, c.tri k, c.mem k hkm, rfl,
      c.pt k, (hreg k hkm).1, harc k hkm.le⟩
  have h2 : 2 * s * ((badSet (fun k => (c.tri k).1) badV 0 c.m).card : ℝ) ≤ 2 * s *
      (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ Tri, t.1 = v ∧
        ∃ p ∈ region V t, angle z p + angle p w = angle z w)).card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by linarith)
  linarith

end Vertex

/-! ## `0.01`-goodness does not depend on the vertex order -/

section Perm

variable {s : ℝ} {xi xj xk : Space}

theorem triGood_of_bary (hs : s ≠ 0)
    (h : ∀ da db : ℝ, exp (-0.02) * refSq s da db ≤ ‖da • (xj - xi) + db • (xk - xi)‖ ^ 2 ∧
      ‖da • (xj - xi) + db • (xk - xi)‖ ^ 2 ≤ exp 0.02 * refSq s da db) :
    triGood s xi xj xk := by
  intro x y
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (√3 : ℝ) ≠ 0 := by positivity
  set α := (x - y / √3) / s with hα
  set β := 2 * y / √3 / s with hβ
  have hsα : s * α = x - y / √3 := by rw [hα]; field_simp
  have hsβ : s * β = 2 * y / √3 := by rw [hβ]; field_simp
  have e : refSq s α β = x ^ 2 + y ^ 2 := by
    calc refSq s α β = (s * α) ^ 2 + (s * α) * (s * β) + (s * β) ^ 2 := by unfold refSq; ring
      _ = (x - y / √3) ^ 2 + (x - y / √3) * (2 * y / √3) + (2 * y / √3) ^ 2 := by
          rw [hsα, hsβ]
      _ = x ^ 2 + 3 * y ^ 2 / √3 ^ 2 := by field_simp; ring
      _ = x ^ 2 + y ^ 2 := by rw [h3]; field_simp
  have := h α β
  unfold triForm
  rw [e] at this
  exact this

variable (hs : s ≠ 0)
include hs

theorem triGood_swap23 (hg : triGood s xi xj xk) : triGood s xi xk xj :=
  triGood_of_bary hs fun da db => by
    have := triGood_bary hs hg db da
    rw [show db • (xj - xi) + da • (xk - xi) = da • (xk - xi) + db • (xj - xi) from
      add_comm _ _] at this
    rwa [show refSq s db da = refSq s da db by unfold refSq; ring] at this

theorem triGood_swap12 (hg : triGood s xi xj xk) : triGood s xj xi xk :=
  triGood_of_bary hs fun da db => by
    have := triGood_bary hs hg (-(da + db)) db
    have e1 : (-(da + db)) • (xj - xi) + db • (xk - xi) = da • (xi - xj) + db • (xk - xj) := by
      simp only [smul_sub, neg_smul, add_smul]; abel
    have e2 : refSq s (-(da + db)) db = refSq s da db := by unfold refSq; ring
    rw [e1, e2] at this; exact this

omit hs in
theorem triGood_perm {ι : Type*} [DecidableEq ι] {Z : ι → Space} (hs : s ≠ 0) {a b c i j k : ι}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hset : ({a, b, c} : Finset ι) = {i, j, k}) (hg : triGood s (Z a) (Z b) (Z c)) :
    triGood s (Z i) (Z j) (Z k) := by
  have hi : i ∈ ({a, b, c} : Finset ι) := by rw [hset]; simp
  have hj : j ∈ ({a, b, c} : Finset ι) := by rw [hset]; simp
  have hk : k ∈ ({a, b, c} : Finset ι) := by rw [hset]; simp
  have hcard : ({i, j, k} : Finset ι).card = 3 := by
    rw [← hset, Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_pair hbc]
  have hij : i ≠ j := by rintro rfl; have := Finset.card_le_two (a := i) (b := k); simp_all
  have hjk : j ≠ k := by rintro rfl; have := Finset.card_le_two (a := i) (b := j); simp_all
  have hik : i ≠ k := by rintro rfl; have := Finset.card_le_two (a := i) (b := j); simp_all
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
  have s12 := fun {x y z : Space} (h : triGood s x y z) => triGood_swap12 hs h
  have s23 := fun {x y z : Space} (h : triGood s x y z) => triGood_swap23 hs h
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;>
    first
    | exact hg | exact s12 hg | exact s23 hg | exact s12 (s23 hg) | exact s23 (s12 hg)
    | exact s12 (s23 (s12 hg)) | exact (hij rfl).elim | exact (hjk rfl).elim
    | exact (hik rfl).elim

end Perm

/-! ## Covering by distinct weakly exposed triples -/

section Distinct

variable {ι : Type*} [Fintype ι] {Z : ι → Space}

/-- Rotation of a supporting plane through `Z i`, `Z j` (possibly equal) about the line
`Z i Z j`, given a direction `v ⊥ u, Z j − Z i` in which some point rises. -/
theorem rotate_core {i j : ι} {u v : Space} (hu : u ≠ 0) (hij : ⟪u, Z j⟫ = ⟪u, Z i⟫)
    (hmax : ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z i⟫) (hvu : ⟪v, u⟫ = 0) (hvj : ⟪v, Z j⟫ = ⟪v, Z i⟫)
    (hrise : ∃ m, ⟪v, Z i⟫ < ⟪v, Z m⟫) :
    ∃ (u' : Space) (k : ι), u' ≠ 0 ∧ Z k ≠ Z i ∧ Z k ≠ Z j ∧ ⟪u', Z j⟫ = ⟪u', Z i⟫ ∧
      ⟪u', Z k⟫ = ⟪u', Z i⟫ ∧ ∀ m, ⟪u', Z m⟫ ≤ ⟪u', Z i⟫ := by
  classical
  set S := Finset.univ.filter (fun m => ⟪v, Z i⟫ < ⟪v, Z m⟫) with hS
  have hSne : S.Nonempty := by
    obtain ⟨m, hm⟩ := hrise; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  let r : ι → ℝ := fun m => (⟪u, Z i⟫ - ⟪u, Z m⟫) / (⟪v, Z m⟫ - ⟪v, Z i⟫)
  obtain ⟨k, hkS, hkmin⟩ := S.exists_min_image r hSne
  have hk := (Finset.mem_filter.mp hkS).2
  have hdk : 0 < ⟪v, Z k⟫ - ⟪v, Z i⟫ := by linarith
  set t := r k with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hmax k)) hdk.le
  have hin : ∀ x, ⟪u + t • v, x⟫ = ⟪u, x⟫ + t * ⟪v, x⟫ := fun x => by
    rw [inner_add_left, real_inner_smul_left]
  refine ⟨u + t • v, k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := hin u
    rw [h0, inner_zero_left, hvu, mul_zero, add_zero] at this
    exact hu (inner_self_eq_zero.mp this.symm)
  · intro h; rw [h] at hk; exact lt_irrefl _ hk
  · intro h; rw [h, hvj] at hk; exact lt_irrefl _ hk
  · rw [hin, hin, hij, hvj]
  · rw [hin, hin]
    have : t * (⟪v, Z k⟫ - ⟪v, Z i⟫) = ⟪u, Z i⟫ - ⟪u, Z k⟫ := by
      rw [ht]; exact div_mul_cancel₀ _ hdk.ne'
    linarith
  · intro m
    rw [hin, hin]
    by_cases hm : ⟪v, Z i⟫ < ⟪v, Z m⟫
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      have hle : t ≤ r m := hkmin m hmS
      have hdm : 0 < ⟪v, Z m⟫ - ⟪v, Z i⟫ := by linarith
      have := (le_div_iff₀ hdm).mp hle
      linarith
    · push Not at hm
      have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hm) ht0
      linarith [hmax m]

variable (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫)
include hpos

/-- A supporting plane through `Z i`, `Z j` (possibly equal) can be rotated about the line
`Z i Z j` until it also passes through a third point `Z k ∉ {Z i, Z j}`. -/
theorem rotate_face {i j : ι} {u : Space} (hu : u ≠ 0) (hij : ⟪u, Z j⟫ = ⟪u, Z i⟫)
    (hmax : ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z i⟫) :
    ∃ (u' : Space) (k : ι), Z k ≠ Z i ∧ Z k ≠ Z j ∧ ⟪u', Z j⟫ = ⟪u', Z i⟫ ∧
      ⟪u', Z k⟫ = ⟪u', Z i⟫ ∧ 0 < ⟪u', Z i⟫ ∧ ∀ m, ⟪u', Z m⟫ ≤ ⟪u', Z i⟫ := by
  classical
  -- a direction orthogonal to `u` and to `Z j − Z i`
  set K := Submodule.span ℝ ({u, Z j - Z i} : Set Space) with hK
  have hKtop : K ≠ ⊤ := by
    intro htop
    have h2 : ({u, Z j - Z i} : Set Space).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    have h1 : Module.finrank ℝ K ≤ 2 :=
      (finrank_span_le_card (R := ℝ) ({u, Z j - Z i} : Set Space)).trans h2
    rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  have hort : Kᗮ ≠ ⊥ := by rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hort
  have hvu : ⟪v, u⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hv
  have hvd : ⟪v, Z j - Z i⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hv
  have hvj : ⟪v, Z j⟫ = ⟪v, Z i⟫ := by rw [inner_sub_right] at hvd; linarith
  have finish : ∀ v' : Space, ⟪v', u⟫ = 0 → ⟪v', Z j⟫ = ⟪v', Z i⟫ →
      (∃ m, ⟪v', Z i⟫ < ⟪v', Z m⟫) → ∃ (u' : Space) (k : ι), Z k ≠ Z i ∧ Z k ≠ Z j ∧
        ⟪u', Z j⟫ = ⟪u', Z i⟫ ∧ ⟪u', Z k⟫ = ⟪u', Z i⟫ ∧ 0 < ⟪u', Z i⟫ ∧
          ∀ m, ⟪u', Z m⟫ ≤ ⟪u', Z i⟫ := by
    intro v' h1 h2 h3
    obtain ⟨u', k, hu', hki, hkj, e1, e2, hle⟩ := rotate_core hu hij hmax h1 h2 h3
    obtain ⟨m, hm⟩ := hpos u' hu'
    exact ⟨u', k, hki, hkj, e1, e2, lt_of_lt_of_le hm (hle m), hle⟩
  by_cases hr : ∃ m, ⟪v, Z i⟫ < ⟪v, Z m⟫
  · exact finish v hvu hvj hr
  · apply finish (-v) (by rw [inner_neg_left, hvu, neg_zero])
      (by rw [inner_neg_left, inner_neg_left, hvj])
    by_contra hr'
    push Not at hr hr'
    obtain ⟨m1, hm1⟩ := hpos v hv0
    obtain ⟨m2, hm2⟩ := hpos (-v) (neg_ne_zero.mpr hv0)
    have a1 := hr m1
    have a2 := hr' m2
    have b1 := hr m2
    have b2 := hr' m1
    rw [inner_neg_left, inner_neg_left] at a2 b2
    rw [inner_neg_left] at hm2
    linarith

/-- From a supporting plane through `Z i`, `Z j` and a point `Z i + β(Z j − Z i)`, a distinct
weakly exposed triple whose spherical triangle contains its radial projection. -/
theorem cover_from_segment {i j : ι} {u : Space} (hu : u ≠ 0) (hij : ⟪u, Z j⟫ = ⟪u, Z i⟫)
    (hmax : ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z i⟫) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ k₁ k₂ k₃ : ι, weakExposedTriple Z k₁ k₂ k₃ ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      Bary Z (k₁, k₂, k₃) a b = Z i + β • (Z j - Z i) := by
  by_cases hZ : Z j = Z i
  · obtain ⟨u₁, k₁, hk₁, -, -, e₁, h₁, hle₁⟩ := rotate_face hpos hu hij hmax
    have hu₁ : u₁ ≠ 0 := by rintro rfl; simp at h₁
    obtain ⟨u₂, k₂, hk₂i, hk₂1, e₂, e₂', h₂, hle₂⟩ := rotate_face hpos hu₁ e₁ hle₁
    refine ⟨i, k₁, k₂, ⟨fun h => hk₁ (by rw [h]), fun h => hk₂1 (by rw [h]),
      fun h => hk₂i (by rw [h]), u₂, e₂, e₂', h₂, hle₂⟩, 0, 0, le_rfl, le_rfl, by norm_num, ?_⟩
    simp [Bary, bary, hZ]
  · obtain ⟨u', k, hki, hkj, e1, e2, h0, hle⟩ := rotate_face hpos hu hij hmax
    refine ⟨i, j, k, ⟨fun h => hZ (by rw [h]), fun h => hkj (by rw [h]),
      fun h => hki (by rw [h]), u', e1, e2, h0, hle⟩, β, 0, hβ0, le_rfl, by linarith, ?_⟩
    simp [Bary, bary]

/-- **Covering by distinct weakly exposed triples.** -/
theorem hull_cover_distinct_R {R : ℝ} (hZ : ∀ i, ‖Z i‖ ≤ R) {p : Space} (hp : ‖p‖ = 1) :
    ∃ k₁ k₂ k₃ : ι, weakExposedTriple Z k₁ k₂ k₃ ∧ p ∈ region Z (k₁, k₂, k₃) := by
  obtain ⟨t, ⟨u, h1, h2, h0, hmax⟩, a, b, ha, hb, hab, hpB⟩ := hull_cover_R hZ hpos hp
  have hu : u ≠ 0 := by rintro rfl; simp at h0
  -- reduce to a segment `Z i + β (Z j − Z i)` on the face
  have key : ∃ i j : ι, ∃ β : ℝ, ⟪u, Z j⟫ = ⟪u, Z i⟫ ∧ (∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z i⟫) ∧
      0 ≤ β ∧ β ≤ 1 ∧ Bary Z t a b = Z i + β • (Z j - Z i) ∨
      weakExposedTriple Z t.1 t.2.1 t.2.2 := by
    by_cases d12 : Z t.2.1 = Z t.1
    · refine ⟨t.1, t.2.2, b, Or.inl ⟨h2, hmax, hb, by linarith, ?_⟩⟩
      simp [Bary, bary, d12]
    by_cases d13 : Z t.2.2 = Z t.1
    · refine ⟨t.1, t.2.1, a, Or.inl ⟨h1, hmax, ha, by linarith, ?_⟩⟩
      simp [Bary, bary, d13]
    by_cases d23 : Z t.2.2 = Z t.2.1
    · refine ⟨t.1, t.2.1, a + b, Or.inl ⟨h1, hmax, by linarith, hab, ?_⟩⟩
      simp only [Bary, bary, d23, add_smul]; abel
    · exact ⟨t.1, t.1, 0, Or.inr ⟨fun h => d12 (by rw [h]), fun h => d23 (by rw [h]),
        fun h => d13 (by rw [h]), u, h1, h2, h0, hmax⟩⟩
  obtain ⟨i, j, β, hcase | hweak⟩ := key
  · obtain ⟨hij, hmx, hβ0, hβ1, hB⟩ := hcase
    obtain ⟨k₁, k₂, k₃, hw, a', b', ha', hb', hab', hB'⟩ :=
      cover_from_segment hpos hu hij hmx hβ0 hβ1
    refine ⟨k₁, k₂, k₃, hw, a', b', ha', hb', hab', ?_⟩
    rw [hB', ← hB]; exact hpB
  · exact ⟨t.1, t.2.1, t.2.2, hweak, a, b, ha, hb, hab, hpB⟩

/-- **Covering by distinct weakly exposed triples** (unit points). -/
theorem hull_cover_distinct (hZ : ∀ i, ‖Z i‖ = 1) {p : Space} (hp : ‖p‖ = 1) :
    ∃ k₁ k₂ k₃ : ι, weakExposedTriple Z k₁ k₂ k₃ ∧ p ∈ region Z (k₁, k₂, k₃) :=
  hull_cover_distinct_R hpos (R := 1) (fun i => (hZ i).le) hp

end Distinct

/-! ## `lem:dist` on the distinct weakly exposed triangles -/

section Weak

variable {ι : Type*} [Fintype ι] {Z : ι → Space}

/-- The triangles of the weak hull triangulation (all vertex orders). -/
def weakTri (Z : ι → Space) : Finset (ι × ι × ι) := by
  classical exact Finset.univ.filter fun t => weakExposedTriple Z t.1 t.2.1 t.2.2

theorem mem_weakTri {t : ι × ι × ι} : t ∈ weakTri Z ↔ weakExposedTriple Z t.1 t.2.1 t.2.2 := by
  classical
  unfold weakTri
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype ι] in
theorem weakExposed_of_triple {t : ι × ι × ι} (h : weakExposedTriple Z t.1 t.2.1 t.2.2) :
    WeakExposed Z t := by
  obtain ⟨-, -, -, u, h1, h2, h0, hle⟩ := h
  exact ⟨u, h1, h2, h0, hle⟩

open Classical in
/-- **`lem:dist` on the weak hull triangulation, counted by bad vertices.**  `Z` has covering
radius `ρ < π/2`, `0 < s ≤ 0.02`, and every weakly exposed triangle whose first vertex is not
bad is `0.01`-good.  Then, with `r = 2ρ`:
* every chain satisfies `∠(z,w) ≤ e^{0.011} cost + 4ρ · #(bad first vertices used)`;
* `∠(z,w) ≤ e^{0.011} d_L(z,w) + 4ρ · #(bad vertices)`;
* `d_L(z,w) ≤ e^{0.011} ∠(z,w) + 2s · #(bad vertices of triangles meeting the arc)`. -/
theorem dist_weak (hZ : ∀ i, ‖Z i‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < π / 2)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ m, angle y (Z m) ≤ ρ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 0.02)
    (badV : ι → Prop)
    (hgood : ∀ t ∈ weakTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    {z w : Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (∀ c : Chain Z (weakTri Z) s z w, angle z w ≤ exp 0.011 * c.cost +
      2 * (2 * ρ) * (badSet (fun k => (c.tri k).1) badV 0 c.m).card) ∧
    angle z w ≤ exp 0.011 * dL Z (weakTri Z) s z w +
      2 * (2 * ρ) * (Finset.univ.filter badV).card ∧
    dL Z (weakTri Z) s z w ≤ exp 0.011 * angle z w + 2 * s *
      (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ weakTri Z, t.1 = v ∧
        ∃ p ∈ region Z t, angle z p + angle p w = angle z w)).card := by
  have hpos := hpos_of_cov hZ hρ hcov
  have hnd : ∀ t ∈ weakTri Z, NonDeg Z t := fun t ht =>
    (weakExposed_of_triple (mem_weakTri.mp ht)).nonDeg
  have hcover : ∀ p : Space, ‖p‖ = 1 → ∃ t ∈ weakTri Z, p ∈ region Z t := by
    intro p hp
    obtain ⟨k₁, k₂, k₃, hw', hp'⟩ := hull_cover_distinct hpos hZ hp
    exact ⟨(k₁, k₂, k₃), mem_weakTri.mpr hw', hp'⟩
  have hrad : ∀ t ∈ weakTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ 2 * ρ :=
    fun t ht _ p hp => (weakExposed_of_triple (mem_weakTri.mp ht)).diam_le hZ hρ0 hρ hcov
      (vertex_mem_region hZ t) hp
  have hlow := fun c : Chain Z (weakTri Z) s z w =>
    chain_lower_v hZ hs hs1 badV hnd hgood (2 * ρ) (by linarith) hrad hz c
  refine ⟨hlow, ?_, dL_upper_v hZ hs hs1 badV hnd hgood hcover hz hw⟩
  -- pass to the infimum
  have hne := chain_nonempty hZ hs hs1 hnd hcover hz hw
  have hpe := exp_pos (0.011 : ℝ)
  have hD : 0 ≤ 2 * (2 * ρ) := by linarith
  have key : (angle z w - 2 * (2 * ρ) * (Finset.univ.filter badV).card) / exp 0.011 ≤
      dL Z (weakTri Z) s z w := by
    apply le_csInf (Set.range_nonempty_iff_nonempty.mpr hne)
    rintro _ ⟨c, rfl⟩
    have h1 := hlow c
    have hsub : badSet (fun k => (c.tri k).1) badV 0 c.m ⊆ Finset.univ.filter badV := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    have h2 : 2 * (2 * ρ) * ((badSet (fun k => (c.tri k).1) badV 0 c.m).card : ℝ) ≤
        2 * (2 * ρ) * (Finset.univ.filter badV).card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub) hD
    rw [div_le_iff₀ hpe]; linarith
  rw [div_le_iff₀ hpe] at key; linarith

/-- A weakly exposed triple outside `weakBadTri` is `0.01`-good in its own vertex order. -/
theorem good_of_not_weakBad {N : ℕ} {Y : Fin N → Space} {s : ℝ} (hs : s ≠ 0) {i j k : Fin N}
    (ht : weakExposedTriple Y i j k) (hnb : ({i, j, k} : Finset (Fin N)) ∉ weakBadTri Y s) :
    triGood s (Y i) (Y j) (Y k) := by
  classical
  unfold weakBadTri at hnb
  rw [Finset.mem_filter] at hnb
  push Not at hnb
  obtain ⟨a, b, c, hset, hstr, hg⟩ := hnb (Finset.mem_univ _) ⟨i, j, k, rfl, ht⟩
  obtain ⟨hab, hbc, hac, -⟩ := hstr
  exact triGood_perm hs hab hbc hac hset.symm hg

end Weak

/-- With `badV v :↔ v` lies in a weak bad triangle, every weakly exposed triple whose first vertex
is not bad is `0.01`-good: the `hgood` input of `dist_weak` for the point set `Y N`. -/
theorem hgood_weak {N : ℕ} {Y : Fin N → Space} {s : ℝ} (hs : s ≠ 0) :
    ∀ t ∈ weakTri Y, ¬ (∃ T ∈ weakBadTri Y s, t.1 ∈ T) →
      triGood s (Y t.1) (Y t.2.1) (Y t.2.2) := by
  intro t ht hnb
  refine good_of_not_weakBad hs (mem_weakTri.mp ht) fun hmem => hnb ⟨_, hmem, by simp⟩

/-! ## Localized versions for Lemma R_F -/

section LocalV

variable {ι : Type*} [Fintype ι] {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}
variable (hV : ∀ i, ‖V i‖ = 1)
include hV

open Classical in
/-- **Localized lower bound, vertex count.**  Let `B = {p | ∠(x₀, p) < R}` and let `n_U` bound the
number of bad vertices of triangles meeting `B`.  A chain starting at `x` with `∠(x₀, x) ≤ r₀`
and `r₀ + e^{0.011} cost + 2r n_U < R` stays in `B`. -/
theorem chain_local_v (hs : 0 < s) (hs1 : s ≤ 0.02) (badV : ι → Prop)
    (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ badV t.1 → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ Tri, badV t.1 → ∀ p ∈ region V t, angle (V t.1) p ≤ r)
    {x y : Space} (hx : ‖x‖ = 1) (c : Chain V Tri s x y) (x₀ : Space) (R r₀ : ℝ)
    (hx₀ : angle x₀ x ≤ r₀) (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ Tri, t.1 = v ∧
      ∃ p ∈ region V t, angle x₀ p < R)).card ≤ nU)
    (hcost : r₀ + exp 0.011 * c.cost + 2 * r * nU < R) :
    ∀ k ≤ c.m, angle x₀ (c.pt k) < R := by
  have hc0 := c.cost_nonneg
  have hE : 0 ≤ exp 0.011 * c.cost := mul_nonneg (exp_pos _).le hc0
  have hDn : 0 ≤ 2 * r * nU := by positivity
  suffices H : ∀ k ≤ c.m, ∀ j ≤ k, angle x₀ (c.pt j) < R from fun k hk => H k hk k le_rfl
  intro k
  induction k with
  | zero =>
    intro _ j hj
    rw [Nat.le_zero.mp hj, c.start]; linarith
  | succ k ih =>
    intro hk j hj
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · exact ih (by omega) j (by omega)
    have hjeq : j = k + 1 := le_antisymm hj hjk
    subst hjeq
    let P := c.prefix (k + 1) hk
    have hlow := chain_lower_v hV hs hs1 badV hnd hgood r hr hrad hx P
    have hbad : (badSet (fun k => (P.tri k).1) badV 0 P.m).card ≤ nU := by
      refine le_trans (Finset.card_le_card ?_) hnU
      intro v hv
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
      have hlm : l < k + 1 := (Finset.mem_Ico.mp hl1).2
      obtain ⟨a, b, a', b', hp, -, -⟩ := c.step l (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl2, c.tri l, c.mem l (by omega), rfl,
        c.pt l, ⟨a, b, hp⟩, ih (by omega) l (by omega)⟩
    have hPc : P.cost ≤ c.cost := c.prefix_cost (k + 1) hk
    have h1 : exp 0.011 * P.cost ≤ exp 0.011 * c.cost :=
      mul_le_mul_of_nonneg_left hPc (exp_pos _).le
    have h2 : 2 * r * ((badSet (fun k => (P.tri k).1) badV 0 P.m).card : ℝ) ≤ 2 * r * nU :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hbad) (by linarith)
    have htri := angle_le_angle_add_angle x₀ x (c.pt (k + 1))
    linarith

open Classical in
/-- **Containment `Ω_T ⊂ U` for Lemma R_F, vertex count** (`T = 17`, `ℓ ≥ 20`, unit `λ`). -/
theorem rf_contain_v (hs : 0 < s) (hs1 : s ≤ 0.02) (badV : ι → Prop)
    (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ badV t.1 → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ Tri, badV t.1 → ∀ p ∈ region V t, angle (V t.1) p ≤ r)
    {x y : Space} (hx : ‖x‖ = 1) (c : Chain V Tri s x y) (x₀ : Space) {lam ℓ : ℝ}
    (hlam : 0 < lam) (hℓ : 20 ≤ ℓ) (hx₀ : angle x₀ x ≤ lam) (hcost : c.cost ≤ 17 * lam)
    (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ Tri, t.1 = v ∧
      ∃ p ∈ region V t, angle x₀ p < ℓ * lam)).card ≤ nU)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam) :
    ∀ k ≤ c.m, angle x₀ (c.pt k) < ℓ * lam := by
  refine chain_local_v hV hs hs1 badV hnd hgood r hr hrad hx c x₀ (ℓ * lam) lam hx₀ nU hnU ?_
  have he := RouteARF.exp_eta_le (η := 0.011) le_rfl
  have h1 : exp 0.011 * c.cost ≤ 1.0112 * (17 * lam) :=
    mul_le_mul he hcost c.cost_nonneg (by norm_num)
  nlinarith

end LocalV

open Classical in
/-- **Disc `B(x₀, T') ⊂ Ω_T` for Lemma R_F, weak triangulation, vertex count.** -/
theorem rf_disc_v {ι : Type*} [Fintype ι] {Z : ι → Space} (hZ : ∀ i, ‖Z i‖ = 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < π / 2)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ m, angle y (Z m) ≤ ρ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 0.02)
    (badV : ι → Prop)
    (hgood : ∀ t ∈ weakTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    {x₀ x : Space} (hx₀ : ‖x₀‖ = 1) (hx : ‖x‖ = 1) {lam ℓ : ℝ}
    (hbudget : 2 * s * (Finset.univ.filter badV).card ≤ 0.01 * ℓ * lam)
    (hT' : angle x₀ x ≤ lam * (exp (-0.011) * (17 - 0.01 * ℓ))) :
    dL Z (weakTri Z) s x₀ x ≤ 17 * lam := by
  obtain ⟨-, -, hup⟩ := dist_weak hZ hρ0 hρ hcov hs hs1 badV hgood hx₀ hx
  have hcard : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ weakTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p + angle p x = angle x₀ x)).card ≤
      (Finset.univ.filter badV).card :=
    Finset.card_le_card fun v hv => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
  have hc : 2 * s * ((Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ weakTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p + angle p x = angle x₀ x)).card : ℝ) ≤
      2 * s * (Finset.univ.filter badV).card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by linarith)
  have he : exp 0.011 * exp (-0.011) = 1 := by rw [← exp_add]; norm_num
  have h1 : exp 0.011 * angle x₀ x ≤ lam * (17 - 0.01 * ℓ) := by
    calc exp 0.011 * angle x₀ x ≤ exp 0.011 * (lam * (exp (-0.011) * (17 - 0.01 * ℓ))) :=
          mul_le_mul_of_nonneg_left hT' (exp_pos _).le
      _ = lam * (17 - 0.01 * ℓ) := by
          rw [show exp 0.011 * (lam * (exp (-0.011) * (17 - 0.01 * ℓ)))
            = (exp 0.011 * exp (-0.011)) * (lam * (17 - 0.01 * ℓ)) by ring, he, one_mul]
  linarith

end RouteAGL
end RSZ
