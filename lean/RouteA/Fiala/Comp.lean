import Mathlib
import RouteA.Fiala.GlobEdge
import RouteA.Fiala.Ibp
import RouteA.Surface.Last
import RouteA.Surface.GapS

/-!
# Route A, item 8, brick (h3): components of `𝒦_u` versus source classes

`b₀(𝒦_u) ≤ c(u)`, where `c(u)` is the number of classes of `W` under the chained relation
`d_L(Z a, Z b) < 2u`. The map sends the class of `a` to the class of a member containing `Z a`.

* Well defined: a chain of cost `< 2u` from `Z a` to `Z b` stays in `Ω̄_u`, since every point
  is within `u` of one end. Each step is a connected arc covered by the closed members, so it
  stays in one class (`cls_eq_of_connected`, `chain_cls`, `pair_cls`).
* Onto: a point with `f < u` is joined to its source the same way (`src_cls`). A point with
  `f = u` is a limit of points with `f < u`: cut a near-optimal chain at remaining cost `ε`.
  The rest of the chain is short on the sphere, since each step moves by at most `C · length`
  (`step_lip`, `chain_lip`, `near_sub`). Finitely many closed members then give a member through
  the point that also contains a point with `f < u`.

Main result: `b0_le_cls`.
-/

namespace RSZ
namespace RouteAGL

open Set Filter Topology ChandlerSpec
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ### Elementary estimates -/

theorem norm_normalize_sub_le {a b : Space} (ha : a ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  by_cases hb : b = 0
  · subst hb
    rw [norm_zero, inv_zero, zero_smul, sub_zero, sub_zero, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hna.ne', mul_div_assoc, div_self hna.ne']
    norm_num
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by module
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hna hnb)]
    field_simp
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    have := abs_norm_sub_norm_le b a
    rwa [norm_sub_rev] at this
  rw [e]
  calc _ ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ = (‖a - b‖ + |‖b‖ - ‖a‖|) / ‖a‖ := by rw [h1, h2, add_div]
    _ ≤ 2 * ‖a - b‖ / ‖a‖ := div_le_div_of_nonneg_right (by linarith) hna.le

theorem refSq_smul (s c x y : ℝ) : refSq s (c * x) (c * y) = c ^ 2 * refSq s x y := by
  unfold refSq; ring

theorem sqrt_refSq_smul {s c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    √(refSq s (c * x) (c * y)) = c * √(refSq s x y) := by
  rw [refSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem abs_add_abs_le_refSq {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    s * (|x| + |y|) ≤ 2 * √(refSq s x y) := by
  have key : (s * (|x| + |y|)) ^ 2 ≤ (2 * √(refSq s x y)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (refSq_nonneg s x y)]
    unfold refSq
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] <;>
      nlinarith [mul_nonneg hs2 (sq_nonneg (x + y)), mul_nonneg hs2 (sq_nonneg (x - y)),
        mul_nonneg hs2 (sq_nonneg x),
        mul_nonneg hs2 (sq_nonneg y)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp key

/-- The coordinates at fraction `l` of a step stay in the triangle. -/
theorem mid_mem {a b a' b' l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (hab' : a' + b' ≤ 1) (hl : l ∈ Icc (0 : ℝ) 1) :
    0 ≤ a + l * (a' - a) ∧ 0 ≤ b + l * (b' - b) ∧ a + l * (a' - a) + (b + l * (b' - b)) ≤ 1 := by
  have h1 : 0 ≤ 1 - l := by linarith [hl.2]
  refine ⟨by nlinarith [mul_nonneg h1 ha, mul_nonneg hl.1 ha'],
    by nlinarith [mul_nonneg h1 hb, mul_nonneg hl.1 hb'], ?_⟩
  nlinarith [mul_nonneg h1 (sub_nonneg.mpr hab), mul_nonneg hl.1 (sub_nonneg.mpr hab')]

/-! ### Classes of a finite closed family -/

section Classes

variable {ι X : Type*} [Finite ι] [TopologicalSpace X]

/-- The relation whose classes `b₀` counts. -/
abbrev MRel (K : ι → Set X) : {i // (K i ∩ K i).Nonempty} → {i // (K i ∩ K i).Nonempty} → Prop :=
  fun a b => (K a.1 ∩ K b.1).Nonempty

theorem b0_eq_card (K : ι → Set X) : b0 K = Nat.card (Quot (MRel K)) := rfl

/-- **A connected set covered by finitely many closed members lies in one class.** -/
theorem cls_eq_of_connected (K : ι → Set X) (hK : ∀ i, IsClosed (K i)) {S : Set X}
    (hS : IsPreconnected S) (hcov : S ⊆ ⋃ i, K i) (i j : {i // (K i ∩ K i).Nonempty})
    (hi : (K i.1 ∩ S).Nonempty) (hj : (K j.1 ∩ S).Nonempty) :
    Quot.mk (MRel K) i = Quot.mk (MRel K) j := by
  classical
  set q := Quot.mk (MRel K) i with hq
  set A := ⋃ k : {k : {i // (K i ∩ K i).Nonempty} // Quot.mk (MRel K) k = q}, K k.1.1
  set B := ⋃ k : {k : {i // (K i ∩ K i).Nonempty} // Quot.mk (MRel K) k ≠ q}, K k.1.1
  have hA : IsClosed A := isClosed_iUnion_of_finite fun k => hK _
  have hB : IsClosed B := isClosed_iUnion_of_finite fun k => hK _
  have hsub : S ⊆ A ∪ B := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hx)
    have hkk : (K k ∩ K k).Nonempty := ⟨x, hk, hk⟩
    by_cases h : Quot.mk (MRel K) ⟨k, hkk⟩ = q
    · exact Or.inl (mem_iUnion.mpr ⟨⟨⟨k, hkk⟩, h⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨⟨k, hkk⟩, h⟩, hk⟩)
  by_contra hne
  obtain ⟨x, hxi, hxS⟩ := hi
  obtain ⟨y, hyj, hyS⟩ := hj
  have hSA : (S ∩ A).Nonempty := ⟨x, hxS, mem_iUnion.mpr ⟨⟨i, rfl⟩, hxi⟩⟩
  have hSB : (S ∩ B).Nonempty := ⟨y, hyS, mem_iUnion.mpr ⟨⟨j, fun h => hne h.symm⟩, hyj⟩⟩
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.mp hS A B hA hB hsub hSA hSB
  obtain ⟨⟨k, hk⟩, hzk⟩ := mem_iUnion.mp hzA
  obtain ⟨⟨k', hk'⟩, hzk'⟩ := mem_iUnion.mp hzB
  exact hk' ((Quot.sound (show MRel K k k' from ⟨z, hzk, hzk'⟩)).symm.trans hk)

end Classes

/-! ### Steps and chains on `𝒯` -/

section Steps

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

include hZ hinj hpos hN in
theorem bary_lower {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) :
    ∃ m > 0, ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → m ≤ ‖Bary Z T a b‖ := by
  have hnd := (surfTri_weak hZ hinj hpos hN hT).nonDeg
  set D := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} with hDd
  have hD : IsCompact D := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      exact ⟨⟨ha, by simp only at *; linarith⟩, ⟨hb, by simp only at *; linarith⟩⟩
  have hne : D.Nonempty := ⟨(0, 0), by simp [hDd]⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => ‖Bary Z T p.1 p.2‖) D := by
    apply Continuous.continuousOn
    unfold Bary bary
    fun_prop
  obtain ⟨p0, hp0, hmin⟩ := hD.exists_isMinOn hne hc
  refine ⟨‖Bary Z T p0.1 p0.2‖, norm_pos_iff.mpr (hnd _ _ hp0.1 hp0.2.1 hp0.2.2),
    fun a b ha hb hab => ?_⟩
  exact (isMinOn_iff.mp hmin) (a, b) ⟨ha, hb, hab⟩

include hZ hinj hpos hN hs in
/-- **One step moves by at most `C · length` on the sphere.** -/
theorem step_lip {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) :
    ∃ C > 0, ∀ p q ℓ, Step Z s T p q ℓ → ‖p - q‖ ≤ C * ℓ := by
  obtain ⟨m, hm, hlow⟩ := bary_lower hZ hinj hpos hN hT
  refine ⟨8 / (s * m), by positivity, ?_⟩
  rintro p q ℓ ⟨a, b, a', b', hp, hq, rfl⟩
  rw [hp.2.2.2, hq.2.2.2]
  have hB := hlow a b hp.1 hp.2.1 hp.2.2.1
  have hBp : 0 < ‖Bary Z T a b‖ := hm.trans_le hB
  refine (norm_normalize_sub_le (norm_pos_iff.mp hBp)).trans ?_
  have hdiff : ‖Bary Z T a b - Bary Z T a' b'‖ ≤ 2 * (|a - a'| + |b - b'|) := by
    have e : Bary Z T a b - Bary Z T a' b' =
        (a - a') • (Z T.2.1 - Z T.1) + (b - b') • (Z T.2.2 - Z T.1) := by
      simp only [Bary, bary]; module
    have h1 : ‖Z T.2.1 - Z T.1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hZ, hZ]; norm_num)
    have h2 : ‖Z T.2.2 - Z T.1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hZ, hZ]; norm_num)
    rw [e]
    calc _ ≤ ‖(a - a') • (Z T.2.1 - Z T.1)‖ + ‖(b - b') • (Z T.2.2 - Z T.1)‖ := norm_add_le _ _
      _ = |a - a'| * ‖Z T.2.1 - Z T.1‖ + |b - b'| * ‖Z T.2.2 - Z T.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |a - a'| * 2 + |b - b'| * 2 := by gcongr
      _ = _ := by ring
  have hr := abs_add_abs_le_refSq hs (a - a') (b - b')
  have hR := Real.sqrt_nonneg (refSq s (a - a') (b - b'))
  rw [div_le_iff₀ hBp]
  have key : 2 * ‖Bary Z T a b - Bary Z T a' b'‖ * s ≤ 8 * √(refSq s (a - a') (b - b')) := by
    nlinarith
  have e8 : 8 / (s * m) * √(refSq s (a - a') (b - b')) * m =
      8 * √(refSq s (a - a') (b - b')) / s := by
    field_simp
  calc 2 * ‖Bary Z T a b - Bary Z T a' b'‖
      ≤ 8 * √(refSq s (a - a') (b - b')) / s := by rw [le_div_iff₀ hs]; exact key
    _ = 8 / (s * m) * √(refSq s (a - a') (b - b')) * m := e8.symm
    _ ≤ 8 / (s * m) * √(refSq s (a - a') (b - b')) * ‖Bary Z T a b‖ := by gcongr

include hZ hinj hpos hN hs in
/-- A uniform step constant. -/
theorem lip_const : ∃ C > 0, ∀ T ∈ surfTri Z, ∀ p q ℓ, Step Z s T p q ℓ → ‖p - q‖ ≤ C * ℓ := by
  classical
  choose! C hC hlip using fun T (hT : T ∈ surfTri Z) => step_lip hZ hinj hpos hN hs hT
  refine ⟨1 + ∑ T ∈ surfTri Z, C T, by
    have := Finset.sum_nonneg fun T hT => (hC T hT).le; linarith, fun T hT p q ℓ h => ?_⟩
  have hle : C T ≤ 1 + ∑ T ∈ surfTri Z, C T := by
    have := Finset.single_le_sum (f := C) (fun T hT => (hC T hT).le) hT; linarith
  exact (hlip T hT p q ℓ h).trans (mul_le_mul_of_nonneg_right hle h.len_nonneg)

omit hZ hinj hpos hN in
/-- **A chain moves by at most `C · cost` on the sphere.** -/
theorem chain_lip {C : ℝ} (hC : ∀ T ∈ surfTri Z, ∀ p q ℓ, Step Z s T p q ℓ → ‖p - q‖ ≤ C * ℓ)
    {x y : Space} (c : Chain Z (surfTri Z) s x y) : ‖x - y‖ ≤ C * c.cost := by
  have key : ∀ j ≤ c.m, ‖c.pt 0 - c.pt j‖ ≤ C * c.pcost j := by
    intro j hj
    induction j with
    | zero => simp [Chain.pcost]
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hC _ (c.mem j (by omega)) _ _ _ (c.step j (by omega))
      calc ‖c.pt 0 - c.pt (j + 1)‖ ≤ ‖c.pt 0 - c.pt j‖ + ‖c.pt j - c.pt (j + 1)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * c.pcost j + C * c.len j := add_le_add h1 h2
        _ = C * c.pcost (j + 1) := by rw [Chain.pcost, Chain.pcost, Finset.sum_range_succ]; ring
  have := key c.m le_rfl
  rw [c.start, c.stop] at this
  exact this

omit hZ hinj hpos hN in
/-- The first part of a step. -/
theorem step_part1 {T : Fin N × Fin N × Fin N} {p q : Space} {a b a' b' : ℝ}
    (hp : OnTri Z T p a b) (hq : OnTri Z T q a' b') {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    Step Z s T p (ptT Z T (a + l * (a' - a)) (b + l * (b' - b)))
      (l * √(refSq s (a - a') (b - b'))) := by
  obtain ⟨h1, h2, h3⟩ := mid_mem hp.1 hp.2.1 hp.2.2.1 hq.1 hq.2.1 hq.2.2.1 hl
  refine ⟨a, b, _, _, hp, onTri_ptT h1 h2 h3, ?_⟩
  rw [← sqrt_refSq_smul hl.1, show a - (a + l * (a' - a)) = l * (a - a') by ring,
    show b - (b + l * (b' - b)) = l * (b - b') by ring]

omit hZ hinj hpos hN in
/-- The second part of a step. -/
theorem step_part2 {T : Fin N × Fin N × Fin N} {p q : Space} {a b a' b' : ℝ}
    (hp : OnTri Z T p a b) (hq : OnTri Z T q a' b') {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    Step Z s T (ptT Z T (a + l * (a' - a)) (b + l * (b' - b))) q
      ((1 - l) * √(refSq s (a - a') (b - b'))) := by
  obtain ⟨h1, h2, h3⟩ := mid_mem hp.1 hp.2.1 hp.2.2.1 hq.1 hq.2.1 hq.2.2.1 hl
  refine ⟨_, _, a', b', onTri_ptT h1 h2 h3, hq, ?_⟩
  rw [← sqrt_refSq_smul (by linarith [hl.2] : (0 : ℝ) ≤ 1 - l),
    show a + l * (a' - a) - a' = (1 - l) * (a - a') by ring,
    show b + l * (b' - b) - b' = (1 - l) * (b - b') by ring]

omit hZ hinj hpos hN in
/-- **Distances from a point inside a step to the two ends of the chain.** -/
theorem part_dist {y y' : Space} (c : Chain Z (surfTri Z) s y y') {k : ℕ} (hk : k < c.m)
    {a b a' b' : ℝ} (hp : OnTri Z (c.tri k) (c.pt k) a b)
    (hq : OnTri Z (c.tri k) (c.pt (k + 1)) a' b')
    (hlen : c.len k = √(refSq s (a - a') (b - b'))) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    dL Z (surfTri Z) s y (ptT Z (c.tri k) (a + l * (a' - a)) (b + l * (b' - b))) ≤
        c.pcost k + l * c.len k ∧
      dL Z (surfTri Z) s y' (ptT Z (c.tri k) (a + l * (a' - a)) (b + l * (b' - b))) ≤
        c.cost - c.pcost k - l * c.len k := by
  have hmem := c.mem k hk
  have hpre : (c.prefix k hk.le).cost = c.pcost k := rfl
  refine ⟨?_, ?_⟩
  · have := dL_le ((c.prefix k hk.le).append (Chain.single hmem (step_part1 hp hq hl)))
    rwa [Chain.append_cost, Chain.single_cost, hpre, ← hlen] at this
  · have := dL_le ((Chain.single hmem (step_part2 hp hq hl)).append (c.drop (k + 1) hk)).reverse
    rw [Chain.reverse_cost, Chain.append_cost, Chain.single_cost, ← hlen] at this
    have hd := c.cost_drop (k + 1) hk
    have hs1 : c.pcost (k + 1) = c.pcost k + c.len k := by
      rw [Chain.pcost, Chain.pcost, Finset.sum_range_succ]
    linarith

include hZ hinj hpos hN in
/-- A point inside a step lies on the sphere. -/
theorem mid_unit {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {p q : Space} {a b a' b' : ℝ}
    (hp : OnTri Z T p a b) (hq : OnTri Z T q a' b') {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ‖ptT Z T (a + l * (a' - a)) (b + l * (b' - b))‖ = 1 := by
  obtain ⟨h1, h2, h3⟩ := mid_mem hp.1 hp.2.1 hp.2.2.1 hq.1 hq.2.1 hq.2.2.1 hl
  exact (onTri_ptT h1 h2 h3).norm_eq_one ((surfTri_weak hZ hinj hpos hN hT).nonDeg _ _ h1 h2 h3)

include hZ hinj hpos hN in
/-- The points of a step form a continuous arc. -/
theorem cont_mid {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {p q : Space}
    {a b a' b' : ℝ} (hp : OnTri Z T p a b) (hq : OnTri Z T q a' b') :
    ContinuousOn (fun l : ℝ => ptT Z T (a + l * (a' - a)) (b + l * (b' - b))) (Icc 0 1) := by
  have hB : Continuous fun l : ℝ => Bary Z T (a + l * (a' - a)) (b + l * (b' - b)) := by
    unfold Bary bary; fun_prop
  unfold ptT
  refine ContinuousOn.smul (ContinuousOn.inv₀ hB.norm.continuousOn fun l hl => ?_)
    hB.continuousOn
  obtain ⟨h1, h2, h3⟩ := mid_mem hp.1 hp.2.1 hp.2.2.1 hq.1 hq.2.1 hq.2.2.1 hl
  exact norm_ne_zero_iff.mpr ((surfTri_weak hZ hinj hpos hN hT).nonDeg _ _ h1 h2 h3)

omit hZ hinj hpos hN in
theorem mid_zero {T : Fin N × Fin N × Fin N} {p : Space} {a b a' b' : ℝ}
    (hp : OnTri Z T p a b) : ptT Z T (a + 0 * (a' - a)) (b + 0 * (b' - b)) = p := by
  rw [zero_mul, zero_mul, add_zero, add_zero]; exact hp.2.2.2.symm

omit hZ hinj hpos hN in
theorem mid_one {T : Fin N × Fin N × Fin N} {q : Space} {a b a' b' : ℝ}
    (hq : OnTri Z T q a' b') : ptT Z T (a + 1 * (a' - a)) (b + 1 * (b' - b)) = q := by
  rw [one_mul, one_mul, add_sub_cancel, add_sub_cancel]; exact hq.2.2.2.symm

end Steps

/-! ### The members of `𝒦_u` and the classes -/

section Comp

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty}
    {oW : Fin Sr.M → NNReal} {u : ℝ}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

theorem continuousOn_ptT {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) :
    ContinuousOn (fun z => ptT Z T (coA s z) (coB s z)) (Tcl s) := by
  have hB : Continuous fun z => Bary Z T (coA s z) (coB s z) := by
    have := continuous_coA s
    have := continuous_coB s
    unfold Bary bary; fun_prop
  unfold ptT
  refine ContinuousOn.smul (ContinuousOn.inv₀ hB.norm.continuousOn fun z hz => ?_)
    hB.continuousOn
  exact norm_ne_zero_iff.mpr ((surfTri_weak hZ hinj hpos hN hT).nonDeg _ _ hz.1 hz.2.1 hz.2.2)

theorem isClosed_Kg (p : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u) :
    IsClosed (Kg Z s Sr W hW oW u p) := by
  classical
  unfold Kg Cg
  split_ifs with hT
  · refine ((isCompact_piece hs Sr W hW oW p.1 u p.2.1).image_of_continuousOn
      ((continuousOn_ptT hZ hinj hpos hN hs hT).mono fun z hz =>
        (piece_sub hZ hinj hpos hN hs Sr W hW oW hT u p.2.1 hz).1)).isClosed
  · rw [image_empty]; exact isClosed_empty

theorem unit_of_Kg {p : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u} {x : Space}
    (hx : x ∈ Kg Z s Sr W hW oW u p) : ‖x‖ = 1 := by
  obtain ⟨hT, z, -, hz, -, rfl⟩ := mem_Kg hZ hinj hpos hN hs hx
  exact ptT_unit hZ hinj hpos hN hT hz

/-- **`Ω̄_u` is covered by `𝒦_u`.** -/
theorem mem_some_Kg {x : Space} (hx : ‖x‖ = 1) (hf : fW Z s Sr W hW oW x ≤ u) :
    ∃ p, x ∈ Kg Z s Sr W hW oW u p := by
  classical
  obtain ⟨T, hT, a, b, hab⟩ := surf_cover hZ hinj hpos hN hx
  have hzT : flatPos s a b ∈ Tcl s := flatPos_mem_Tcl hs hab.1 hab.2.1 hab.2.2.1
  have hpt : ptT Z T (coA s (flatPos s a b)) (coB s (flatPos s a b)) = x := by
    rw [coA_flatPos hs.ne', coB_flatPos hs.ne']; exact hab.2.2.2.symm
  have hm : flatPos s a b ∈ ⋃ i : PI Sr.M s Sr.k u, piece Z s Sr W hW oW T u i.1 := by
    rw [iUnion_piece hZ hinj hpos hN hs Sr W hW oW hT u]
    exact ⟨hzT, by simp only [Fcl, hpt]; exact hf⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  refine ⟨(T, i), flatPos s a b, ?_, hpt⟩
  show flatPos s a b ∈ Cg Z s Sr W hW oW u T i
  simp only [Cg, if_pos hT]
  exact hi

/-- The member index of a point, as a nonempty member. -/
theorem nonempty_of_mem {p : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u} {x : Space}
    (hx : x ∈ Kg Z s Sr W hW oW u p) : (Kg Z s Sr W hW oW u p ∩ Kg Z s Sr W hW oW u p).Nonempty :=
        ⟨x, hx,
        hx⟩

/-- **A chain whose steps stay in `Ω̄_u` stays in one class.** -/
theorem chain_cls {y y' : Space} (c : Chain Z (surfTri Z) s y y')
    (hseg : ∀ k < c.m, ∀ a b a' b', OnTri Z (c.tri k) (c.pt k) a b →
      OnTri Z (c.tri k) (c.pt (k + 1)) a' b' → c.len k = √(refSq s (a - a') (b - b')) →
      ∀ l ∈ Icc (0 : ℝ) 1,
        fW Z s Sr W hW oW (ptT Z (c.tri k) (a + l * (a' - a)) (b + l * (b' - b))) ≤ u)
    (i j : {p // (Kg Z s Sr W hW oW u p ∩ Kg Z s Sr W hW oW u p).Nonempty})
    (hi : y ∈ Kg Z s Sr W hW oW u i.1) (hj : y' ∈ Kg Z s Sr W hW oW u j.1) :
    Quot.mk (MRel (Kg Z s Sr W hW oW u)) i = Quot.mk (MRel (Kg Z s Sr W hW oW u)) j := by
  have key : ∀ k ≤ c.m, ∀ j' : {p // (Kg Z s Sr W hW oW u p ∩ Kg Z s Sr W hW oW u p).Nonempty},
      c.pt k ∈ Kg Z s Sr W hW oW u j'.1 →
      Quot.mk (MRel (Kg Z s Sr W hW oW u)) i = Quot.mk (MRel (Kg Z s Sr W hW oW u)) j' := by
    intro k hk
    induction k with
    | zero =>
      intro j' hj'
      rw [c.start] at hj'
      exact Quot.sound ⟨y, hi, hj'⟩
    | succ k ih =>
      intro j' hj'
      have hkm : k < c.m := by omega
      obtain ⟨a, b, a', b', hp, hq, hlen⟩ := c.step k hkm
      have hT := c.mem k hkm
      have hunit := fun l (hl : l ∈ Icc (0 : ℝ) 1) => mid_unit hZ hinj hpos hN hT hp hq hl
      have hf := hseg k hkm a b a' b' hp hq hlen
      obtain ⟨p0, hp0⟩ := mem_some_Kg hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) (u := u)
        (hunit 0 ⟨le_rfl, zero_le_one⟩) (hf 0 ⟨le_rfl, zero_le_one⟩)
      rw [mid_zero hp] at hp0
      have e1 := ih (by omega) ⟨p0, nonempty_of_mem hZ hinj hpos hN hs hp0⟩ hp0
      rw [e1]
      refine cls_eq_of_connected _ (isClosed_Kg hZ hinj hpos hN hs)
        (isPreconnected_Icc.image _ (cont_mid hZ hinj hpos hN hT hp hq)) ?_ _ _
        ⟨c.pt k, hp0, 0, ⟨le_rfl, zero_le_one⟩, mid_zero hp⟩
        ⟨c.pt (k + 1), hj', 1, ⟨zero_le_one, le_rfl⟩, mid_one hq⟩
      rintro _ ⟨l, hl, rfl⟩
      obtain ⟨p', hp'⟩ := mem_some_Kg hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) (u := u)
        (hunit l hl) (hf l hl)
      exact mem_iUnion.mpr ⟨p', hp'⟩
  have := key c.m le_rfl j (by rw [c.stop]; exact hj)
  exact this

/-- A chain exists from `Z w` to any point of the sphere. -/
theorem chain_ne {y y' : Space} (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) :
    (Set.range fun c : Chain Z (surfTri Z) s y y' => c.cost).Nonempty :=
  Set.range_nonempty_iff_nonempty.mpr (surf_chain_nonempty hZ hinj hpos hN hs hy hy')

/-- **A point below the level is in the class of an active source.** -/
theorem src_cls {x : Space} (hx : ‖x‖ = 1) (hfx : fW Z s Sr W hW oW x < u)
    (j : {p // (Kg Z s Sr W hW oW u p ∩ Kg Z s Sr W hW oW u p).Nonempty})
    (hj : x ∈ Kg Z s Sr W hW oW u j.1) :
    ∃ w ∈ W, (oW w : ℝ) < u ∧ ∀ i : {p // (Kg Z s Sr W hW oW u p ∩ Kg Z s Sr W hW oW u p).Nonempty},
      Sr.Y w ∈ Kg Z s Sr W hW oW u i.1 →
      Quot.mk (MRel (Kg Z s Sr W hW oW u)) i = Quot.mk (MRel (Kg Z s Sr W hW oW u)) j := by
  obtain ⟨w, hw, e⟩ := Finset.exists_mem_eq_inf' hW
    fun j => (oW j : ℝ) + dL Z (surfTri Z) s (Sr.Y j) x
  have hfe : fW Z s Sr W hW oW x = (oW w : ℝ) + dL Z (surfTri Z) s (Sr.Y w) x := by
      unfold fW; rw [e]
  have hd : dL Z (surfTri Z) s (Sr.Y w) x < u - oW w := by linarith
  have hwu : (oW w : ℝ) < u := by
      linarith [dL_nonneg (V := Z) (Tri := surfTri Z) (s := s) (Sr.Y w) x]
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (chain_ne hZ hinj hpos hN hs (Sr.unit hZ w) hx)
      hd
  refine ⟨w, hw, hwu, fun i hi => chain_cls hZ hinj hpos hN hs c ?_ i j hi hj⟩
  intro k hk a b a' b' hp hq hlen l hl
  have h1 := (part_dist c hk hp hq hlen hl).1
  have hpc : c.pcost (k + 1) ≤ c.cost := c.prefix_cost (k + 1) hk
  have hs1 : c.pcost (k + 1) = c.pcost k + c.len k := by
    rw [Chain.pcost, Chain.pcost, Finset.sum_range_succ]
  have hlk : l * c.len k ≤ c.len k := by
    have := (c.step k hk).len_nonneg
    nlinarith [hl.2]
  refine (Finset.inf'_le _ hw).trans ?_
  show (oW w : ℝ) + dL Z (surfTri Z) s (Sr.Y w) _ ≤ u
  linarith

/-- **Sources with `o_a + o_b + d_L < 2u` are in one class.** -/
theorem pair_cls {a b : Fin Sr.M} (ha : a ∈ W) (hb : b ∈ W)
    (hab : (oW a : ℝ) + oW b + dL Z (surfTri Z) s (Sr.Y a) (Sr.Y b) < 2 * u)
    (i j : {p // (Kg Z s Sr W hW oW u p ∩ Kg Z s Sr W hW oW u p).Nonempty})
    (hi : Sr.Y a ∈ Kg Z s Sr W hW oW u i.1) (hj : Sr.Y b ∈ Kg Z s Sr W hW oW u j.1) :
    Quot.mk (MRel (Kg Z s Sr W hW oW u)) i = Quot.mk (MRel (Kg Z s Sr W hW oW u)) j := by
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ :=
    exists_lt_of_csInf_lt (chain_ne hZ hinj hpos hN hs (Sr.unit hZ a) (Sr.unit hZ b))
      (show dL Z (surfTri Z) s (Sr.Y a) (Sr.Y b) < 2 * u - oW a - oW b by linarith)
  refine chain_cls hZ hinj hpos hN hs c ?_ i j hi hj
  intro k hk a₁ b₁ a₁' b₁' hp hq hlen l hl
  obtain ⟨h1, h2⟩ := part_dist c hk hp hq hlen hl
  have f1 := Finset.inf'_le (fun j => (oW j : ℝ) + dL Z (surfTri Z) s (Sr.Y j)
    (ptT Z (c.tri k) (a₁ + l * (a₁' - a₁)) (b₁ + l * (b₁' - b₁)))) ha
  have f2 := Finset.inf'_le (fun j => (oW j : ℝ) + dL Z (surfTri Z) s (Sr.Y j)
    (ptT Z (c.tri k) (a₁ + l * (a₁' - a₁)) (b₁ + l * (b₁' - b₁)))) hb
  show fW Z s Sr W hW oW _ ≤ u
  unfold fW
  by_contra hcon
  push Not at hcon
  linarith

/-- **Points at a non-vertex level are limits of points below it.** -/
theorem near_sub (hv : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) {x : Space} (hx : ‖x‖ = 1)
    (hfx : fW Z s Sr W hW oW x = u) {δ : ℝ}
    (hδ : 0 < δ) : ∃ q, ‖q‖ = 1 ∧ fW Z s Sr W hW oW q < u ∧ ‖q - x‖ < δ := by
  obtain ⟨C, hC0, hC⟩ := lip_const hZ hinj hpos hN hs
  obtain ⟨w, hw, e⟩ := Finset.exists_mem_eq_inf' hW
    fun j => (oW j : ℝ) + dL Z (surfTri Z) s (Sr.Y j) x
  have hdw : dL Z (surfTri Z) s (Sr.Y w) x = u - oW w := by
    have : fW Z s Sr W hW oW x = (oW w : ℝ) + dL Z (surfTri Z) s (Sr.Y w) x := by unfold fW; rw [e]
    linarith
  set u' := u - (oW w : ℝ) with hu'd
  have hu0 : 0 < u' := by
    rcases (dL_nonneg (V := Z) (Tri := surfTri Z) (s := s) (Sr.Y w) x).lt_or_eq with h | h
    · linarith
    · exfalso
      have h1 : fW Z s Sr W hW oW (Sr.Y w) ≤ oW w := by
        refine (Finset.inf'_le _ hw).trans ?_
        show (oW w : ℝ) + dL Z (surfTri Z) s (Sr.Y w) (Sr.Y w) ≤ oW w
        rw [dL_self (V := Z) (Tri := surfTri Z) (s := s) ((⟨0, by
            omega⟩ : Fin N), (⟨0, by omega⟩ : Fin N),
        (⟨0, by omega⟩ : Fin N))]
        linarith
      have h2 := fW_le hZ hinj hpos hN hs Sr W hW oW (Sr.unit hZ w) hx
      have h3 : fW Z s Sr W hW oW x ≤ fW Z s Sr W hW oW (Sr.Y w) + dL Z (surfTri Z) s (Sr.Y w) x :=
        fW_le hZ hinj hpos hN hs Sr W hW oW (Sr.unit hZ w) hx
      exact hv w (le_antisymm (by linarith) (by linarith))
  set ε := min (u' / 2) (δ / (2 * C)) with hεd
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεu : ε < u' := (min_le_left _ _).trans_lt (by linarith)
  have hεδ : C * ε < δ := by
    have h1 : ε ≤ δ / (2 * C) := min_le_right _ _
    have h2 : C * (δ / (2 * C)) = δ / 2 := by field_simp
    nlinarith
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (chain_ne hZ hinj hpos hN hs (Sr.unit hZ w) hx)
    (show dL Z (surfTri Z) s (Sr.Y w) x < u' + ε by rw [hdw]; linarith)
  have hcu : u' ≤ c.cost := hdw ▸ dL_le c
  set τ := c.cost - ε with hτd
  have hm : 1 ≤ c.m := by
    by_contra h
    have : c.m = 0 := by omega
    have : c.cost = 0 := by simp [Chain.cost, this]
    linarith
  have hpm : c.pcost c.m = c.cost := rfl
  have hex : ∃ j, τ < c.pcost (j + 1) := ⟨c.m - 1, by rw [Nat.sub_add_cancel hm]; linarith⟩
  classical
  set j := Nat.find hex with hjd
  have hj : τ < c.pcost (j + 1) := Nat.find_spec hex
  have hjm : j < c.m := by
    by_contra h
    have := Nat.find_min hex (show c.m - 1 < j by omega)
    rw [Nat.sub_add_cancel hm] at this
    exact this (by linarith)
  have hjτ : c.pcost j ≤ τ := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos'
    · rw [h0]; simp only [Chain.pcost, Finset.range_zero, Finset.sum_empty]; linarith
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [Nat.sub_add_cancel hpos'] at this
      exact not_lt.mp this
  have hs1 : c.pcost (j + 1) = c.pcost j + c.len j := by
    rw [Chain.pcost, Chain.pcost, Finset.sum_range_succ]
  have hlen0 : 0 < c.len j := by linarith
  set l := (τ - c.pcost j) / c.len j with hld
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hlen0.le,
    (div_le_one hlen0).mpr (by linarith)⟩
  have hll : l * c.len j = τ - c.pcost j := by rw [hld]; field_simp
  obtain ⟨a, b, a', b', hp, hq, hlen⟩ := c.step j hjm
  have hT := c.mem j hjm
  refine ⟨ptT Z (c.tri j) (a + l * (a' - a)) (b + l * (b' - b)),
    mid_unit hZ hinj hpos hN hT hp hq hl, ?_, ?_⟩
  · have h1 := (part_dist c hjm hp hq hlen hl).1
    refine lt_of_le_of_lt (Finset.inf'_le _ hw) ?_
    show (oW w : ℝ) + dL Z (surfTri Z) s (Sr.Y w) _ < u
    linarith
  · have h2 := hC _ hT _ _ _ (step_part2 (s := s) hp hq hl)
    rw [← hlen] at h2
    have h3 := chain_lip hC (c.drop (j + 1) hjm)
    have hd := c.cost_drop (j + 1) hjm
    calc ‖ptT Z (c.tri j) (a + l * (a' - a)) (b + l * (b' - b)) - x‖
        ≤ ‖ptT Z (c.tri j) (a + l * (a' - a)) (b + l * (b' - b)) - c.pt (j + 1)‖ +
          ‖c.pt (j + 1) - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ C * ((1 - l) * c.len j) + C * (c.drop (j + 1) hjm).cost := add_le_add h2 h3
      _ = C * ε := by rw [hτd] at hll; nlinarith
      _ < δ := hεδ

/-- **A member through a level point meets a member with a point below the level.** -/
theorem level_cls (hv : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) {x : Space} (hx : ‖x‖ = 1)
    (hfx : fW Z s Sr W hW oW x = u) :
    ∃ p, x ∈ Kg Z s Sr W hW oW u p ∧ ∃ q ∈ Kg Z s Sr W hW oW u p, ‖q‖ = 1 ∧ fW Z s Sr W hW oW q <
        u := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ p : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u,
      x ∉ Kg Z s Sr W hW oW u p → y ∉ Kg Z s Sr W hW oW u p := by
    rw [Filter.eventually_all]
    intro p
    by_cases hp : x ∈ Kg Z s Sr W hW oW u p
    · exact Eventually.of_forall fun y h => absurd hp h
    · filter_upwards [(isClosed_Kg hZ hinj hpos hN hs p).isOpen_compl.mem_nhds hp] with y hy
      exact fun _ => hy
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨q, hq1, hqf, hqx⟩ := near_sub hZ hinj hpos hN hs hv hx hfx hδ
  obtain ⟨p, hp⟩ := mem_some_Kg hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) (u := u)
    hq1 hqf.le
  refine ⟨p, ?_, q, hp, hq1, hqf⟩
  by_contra hxp
  exact hball (by rw [dist_eq_norm]; exact hqx) p hxp hp

/-- The source relation `o_a + o_b + d_L(Z_a, Z_b) < 2u`. Its reflexive part says that the
source `a` is active (`o_a < u`). -/
def SrcRel (Z : Fin N → Space) (s : ℝ) (Sr : Src Z) (W : Finset (Fin Sr.M)) (oW : Fin Sr.M →
    NNReal) (u : ℝ) :
    {a // a ∈ W} → {a // a ∈ W} → Prop :=
  fun a b => (oW a.1 : ℝ) + oW b.1 + dL Z (surfTri Z) s (Sr.Y a.1) (Sr.Y b.1) < 2 * u

/-- **(h3)** `b₀(𝒦_u) ≤ c(u)`: at most the number of classes of active sources. -/
theorem b0_le_cls (hv : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) :
    b0 (Kg Z s Sr W hW oW u) ≤ b0P (SrcRel Z s Sr W oW u) := by
  classical
  have hrefl : ∀ a : {a // a ∈ W}, SrcRel Z s Sr W oW u a a ↔ (oW a.1 : ℝ) < u := by
    intro a
    unfold SrcRel
    rw [dL_self (V := Z) (Tri := surfTri Z) (s := s) ((⟨0, by
        omega⟩ : Fin N), (⟨0, by omega⟩ : Fin N),
        (⟨0, by omega⟩ : Fin N))]
    constructor <;> intro h <;> linarith
  have hsrc : ∀ a : {a // a ∈ W}, SrcRel Z s Sr W oW u a a → ∃ p, Sr.Y a.1 ∈ Kg Z s Sr W hW oW u
      p := by
    intro a ha
    refine mem_some_Kg hZ hinj hpos hN hs (Sr.unit hZ a.1) ?_
    have h0 : fW Z s Sr W hW oW (Sr.Y a.1) ≤ oW a.1 := by
      refine (Finset.inf'_le _ a.2).trans ?_
      show (oW a.1 : ℝ) + dL Z (surfTri Z) s (Sr.Y a.1) (Sr.Y a.1) ≤ oW a.1
      rw [dL_self (V := Z) (Tri := surfTri Z) (s := s) ((⟨0, by
          omega⟩ : Fin N), (⟨0, by omega⟩ : Fin N),
        (⟨0, by omega⟩ : Fin N))]
      linarith
    linarith [(hrefl a).mp ha]
  obtain ⟨F, hF⟩ : ∃ F : {a // SrcRel Z s Sr W oW u a a} → Quot (MRel (Kg Z s Sr W hW oW u)), ∀ a,
      F a = Quot.mk _ ⟨Classical.choose (hsrc a.1 a.2),
        nonempty_of_mem hZ hinj hpos hN hs (Classical.choose_spec (hsrc a.1 a.2))⟩ :=
    ⟨_, fun _ => rfl⟩
  have hresp : ∀ a b : {a // SrcRel Z s Sr W oW u a a}, SrcRel Z s Sr W oW u a.1 b.1 → F a = F b :=
    fun a b hab => by
      rw [hF, hF]
      exact pair_cls hZ hinj hpos hN hs a.1.2 b.1.2 hab _ _
        (Classical.choose_spec (hsrc a.1 a.2)) (Classical.choose_spec (hsrc b.1 b.2))
  have hsurj : Function.Surjective (Quot.lift F hresp) := by
    intro Q
    induction Q using Quot.ind with
    | mk j =>
      obtain ⟨x, hx, -⟩ := j.2
      have hx1 := unit_of_Kg hZ hinj hpos hN hs hx
      have hxf := (onTri_of_Kg hZ hinj hpos hN hs (T := j.1.1) (i := j.1.2) hx).2.2
      have key : ∀ (p : {p // (Kg Z s Sr W hW oW u p ∩ Kg Z s Sr W hW oW u p).Nonempty}) (q :
          Space),
          q ∈ Kg Z s Sr W hW oW u p.1 → ‖q‖ = 1 → fW Z s Sr W hW oW q < u →
          ∃ a, Quot.lift F hresp (Quot.mk _ a) = Quot.mk _ p := by
        intro p q hqp hq1 hqf
        obtain ⟨w, hw, hwu, hcls⟩ := src_cls hZ hinj hpos hN hs hq1 hqf p hqp
        have hw' : SrcRel Z s Sr W oW u ⟨w, hw⟩ ⟨w, hw⟩ := (hrefl ⟨w, hw⟩).mpr hwu
        refine ⟨⟨⟨w, hw⟩, hw'⟩, ?_⟩
        show F ⟨⟨w, hw⟩, hw'⟩ = _
        rw [hF]
        exact hcls ⟨_, nonempty_of_mem hZ hinj hpos hN hs (Classical.choose_spec (hsrc _ hw'))⟩
          (Classical.choose_spec (hsrc _ hw'))
      rcases lt_or_eq_of_le hxf with hlt | heq
      · obtain ⟨a, ha⟩ := key j x hx hx1 hlt
        exact ⟨Quot.mk _ a, by convert ha⟩
      · obtain ⟨p, hxp, q, hqp, hq1, hqf⟩ := level_cls hZ hinj hpos hN hs hv hx1 heq
        have e1 : Quot.mk (MRel (Kg Z s Sr W hW oW u)) ⟨p, nonempty_of_mem hZ hinj hpos hN hs hxp⟩ =
            Quot.mk _ j := Quot.sound ⟨x, hxp, hx⟩
        obtain ⟨a, ha⟩ := key ⟨p, nonempty_of_mem hZ hinj hpos hN hs hxp⟩ q hqp hq1 hqf
        exact ⟨Quot.mk _ a, by convert ha.trans e1⟩
  rw [b0_eq_card]
  exact Nat.card_le_card_of_surjective _ hsurj

end Comp

end RouteAGL
end RSZ
