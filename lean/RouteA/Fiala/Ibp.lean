import Mathlib
import RouteA.Fiala.PlaneCls
import RouteA.Surface.Edge

/-!
# Route A, item 8, M6 brick (d), (D3): the inner ball at a level point


At a point `y` of the open chart triangle with `f(y) = u`, there is a closed disc of any small
radius `ρ` inside `{f ≤ u}` with `y` on its boundary. This is the dynamic-programming principle
of the distance function `f`: a near-optimal chain from the source to `y` crosses the chart
circle of radius `ρ` around `y` at a point `w` with `f(w) ≤ u − ρ + ε`, and compactness of the
circle removes `ε`.

* `Chain.reverse`, `Chain.drop`: reversed chains and suffixes.
* `chart_cross`: **crossing lemma** for any chart satisfying the hypothesis of `chart_lower`.
* `triPos`, `int_ext`: the flat chart of a triangle of `𝒯` near an interior point.
* `inner_ball`: the inner ball in the chart of `T`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real ChandlerSpec
open scoped RealInnerProductSpace

/-! ### Reversed chains and suffixes -/

section ChainTools

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}

theorem Step.symm {t : ι × ι × ι} {p q : Space} {ℓ : ℝ} (h : Step V s t p q ℓ) :
    Step V s t q p ℓ := by
  obtain ⟨a, b, a', b', h1, h2, rfl⟩ := h
  exact ⟨a', b', a, b, h2, h1, by congr 1; unfold refSq; ring⟩

/-- The reversed chain. -/
def Chain.reverse {x y : Space} (c : Chain V Tri s x y) : Chain V Tri s y x where
  m := c.m
  pt := fun k => c.pt (c.m - k)
  tri := fun k => c.tri (c.m - 1 - k)
  len := fun k => c.len (c.m - 1 - k)
  start := by simp [c.stop]
  stop := by simp [c.start]
  mem := fun k hk => c.mem _ (by omega)
  step := fun k hk => by
    have h := (c.step (c.m - 1 - k) (by omega)).symm
    have e1 : c.m - 1 - k + 1 = c.m - k := by omega
    have e2 : c.m - (k + 1) = c.m - 1 - k := by omega
    rw [e1] at h
    rw [e2]
    exact h

theorem Chain.reverse_cost {x y : Space} (c : Chain V Tri s x y) : c.reverse.cost = c.cost := by
  simp only [Chain.cost, Chain.reverse]
  exact Finset.sum_range_reflect c.len c.m

theorem Chain.cost_drop {x y : Space} (c : Chain V Tri s x y) (k : ℕ) (hk : k ≤ c.m) :
    c.cost = c.pcost k + (c.drop k hk).cost := by
  simp only [Chain.cost, Chain.pcost, Chain.drop]
  conv_lhs => rw [show c.m = k + (c.m - k) by omega]
  rw [Finset.sum_range_add]

theorem flatPos_lerp (s a b a' b' l : ℝ) :
    flatPos s (a + l * (a' - a)) (b + l * (b' - b)) =
      flatPos s a b + (l : ℂ) * (flatPos s a' b' - flatPos s a b) := by
  simp only [flatPos, flatVec]; push_cast; ring

/-- **Crossing a chart circle.** In a chart satisfying the hypothesis of `chart_lower` up to
radius `D`, a chain from `p₀` to a point outside the chart circle of radius `ρ ≤ D` crosses
that circle at a point `w`, with the remaining cost at most the total cost minus `ρ`. -/
theorem chart_cross {Dom : Set Space} {pos : Space → ℂ} {D : ℝ} {p₀ : Space}
    (hext : ∀ p ∈ Dom, ‖pos p - pos p₀‖ < D → ∀ t ∈ Tri, ∀ a b, OnTri V t p a b →
      ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧
        ∀ q a' b', OnTri V t q a' b' → q ∈ Dom ∧ pos q = φ (flatPos s a' b'))
    (hp₀ : p₀ ∈ Dom) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ ≤ D) {q : Space} (c : Chain V Tri s p₀ q)
    (hq : q ∈ Dom → ρ ≤ ‖pos q - pos p₀‖) :
    ∃ w ∈ Dom, ‖pos w - pos p₀‖ = ρ ∧ ∃ c' : Chain V Tri s w q, ρ + c'.cost ≤ c.cost := by
  by_contra hne
  push Not at hne
  have H : ∀ k ≤ c.m, c.pt k ∈ Dom ∧ ‖pos (c.pt k) - pos p₀‖ < ρ ∧
      ‖pos (c.pt k) - pos p₀‖ ≤ c.pcost k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [c.start]
      exact ⟨hp₀, by simpa using hρ, by simp [Chain.pcost]⟩
    | succ k ih =>
      intro hk
      have hkm : k < c.m := by omega
      obtain ⟨hdom, hin, hcost⟩ := ih hkm.le
      obtain ⟨a, b, a', b', h1, h2, hlen⟩ := c.step k hkm
      obtain ⟨φ, hφ, hpos⟩ := hext _ hdom (hin.trans_le hρD) _ (c.mem k hkm) a b h1
      obtain ⟨-, e1⟩ := hpos _ a b h1
      obtain ⟨hdom', e2⟩ := hpos _ a' b' h2
      have hlen' : c.len k = ‖flatPos s a' b' - flatPos s a b‖ := by
        rw [hlen, norm_sub_rev, norm_flatPos_sub]
      have hstep : ‖pos (c.pt (k + 1)) - pos (c.pt k)‖ = c.len k := by
        rw [e1, e2, hφ, hlen']
      have hc1 : c.pcost (k + 1) = c.pcost k + c.len k := by
        unfold Chain.pcost; rw [Finset.sum_range_succ]
      have tri := norm_sub_le_norm_sub_add_norm_sub (pos (c.pt (k + 1))) (pos (c.pt k))
        (pos p₀)
      refine ⟨hdom', ?_, by linarith⟩
      by_contra hout
      push Not at hout
      set F0 := flatPos s a b with hF0
      set F1 := flatPos s a' b' with hF1
      have hφc : Continuous φ :=
        (Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, hφ]).continuous
      set g : ℝ → ℝ := fun l => ‖φ (F0 + (l : ℂ) * (F1 - F0)) - pos p₀‖ with hg
      have hgc : ContinuousOn g (Icc 0 1) :=
        (continuous_norm.comp ((hφc.comp (by fun_prop :
          Continuous fun l : ℝ => F0 + (l : ℂ) * (F1 - F0))).sub continuous_const)).continuousOn
      have hg0 : g 0 = ‖pos (c.pt k) - pos p₀‖ := by simp [hg, e1]
      have hg1 : g 1 = ‖pos (c.pt (k + 1)) - pos p₀‖ := by simp [hg, e2]
      obtain ⟨l, ⟨hl0, hl1⟩, hgl⟩ := intermediate_value_Icc zero_le_one hgc
        (show ρ ∈ Icc (g 0) (g 1) from ⟨by rw [hg0]; exact hin.le, by rw [hg1]; exact hout⟩)
      obtain ⟨ha, hb, hab, -⟩ := h1
      set al := a + l * (a' - a)
      set bl := b + l * (b' - b)
      have hw : OnTri V (c.tri k) (‖Bary V (c.tri k) al bl‖⁻¹ • Bary V (c.tri k) al bl) al bl :=
        ⟨by nlinarith [h2.1], by nlinarith [h2.2.1], by nlinarith [h2.2.2.1], rfl⟩
      set w := ‖Bary V (c.tri k) al bl‖⁻¹ • Bary V (c.tri k) al bl
      obtain ⟨hwD, ew⟩ := hpos w al bl hw
      have hFl : flatPos s al bl = F0 + (l : ℂ) * (F1 - F0) := flatPos_lerp s a b a' b' l
      have hwρ : ‖pos w - pos p₀‖ = ρ := by rw [ew, hFl]; exact hgl
      have hst : Step V s (c.tri k) w (c.pt (k + 1)) ‖F1 - flatPos s al bl‖ :=
        ⟨al, bl, a', b', hw, h2, by rw [hF1, norm_sub_rev, norm_flatPos_sub]⟩
      let c' : Chain V Tri s w q := Chain.cons (c.mem k hkm) hst (c.drop (k + 1) hk)
      have hcost := hne w hwD hwρ c'
      have hc' : c'.cost = ‖F1 - flatPos s al bl‖ + (c.drop (k + 1) hk).cost :=
        Chain.cons_cost _ _ _
      have hcd := c.cost_drop (k + 1) hk
      have hd1 : ‖flatPos s al bl - F0‖ = l * ‖F1 - F0‖ := by
        rw [hFl, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hl0]
      have hd2 : ‖F1 - flatPos s al bl‖ = (1 - l) * ‖F1 - F0‖ := by
        rw [hFl, show F1 - (F0 + (l : ℂ) * (F1 - F0)) = ((1 - l : ℝ) : ℂ) * (F1 - F0) by
          push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
      have hρle : ρ ≤ ‖flatPos s al bl - F0‖ + ‖pos (c.pt k) - pos p₀‖ := by
        rw [← hwρ, ew, e1, ← hφ (flatPos s al bl) F0]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hlk : c.len k = ‖F1 - F0‖ := hlen'
      nlinarith
  obtain ⟨hdom, hin, -⟩ := H c.m le_rfl
  rw [c.stop] at hdom hin
  exact absurd (hq hdom) (not_le.mpr hin)

end ChainTools

/-! ### The flat chart near an interior point -/

/-- The inradius bound at the coordinates `(a, b)`. -/
def inrad (s a b : ℝ) : ℝ := s * (√3 / 2) * min a (min b (1 - a - b))

theorem near_int {s : ℝ} (hs : 0 < s) {a b a₀ b₀ : ℝ}
    (h : ‖flatPos s a b - flatPos s a₀ b₀‖ < inrad s a₀ b₀) : 0 < a ∧ 0 < b ∧ a + b < 1 := by
  rw [norm_flatPos_sub] at h
  have h1 := flat_ge_a s (a - a₀) (b - b₀)
  have h2 := flat_ge_b s (a - a₀) (b - b₀)
  have h3 := flat_ge_ab s (a - a₀) (b - b₀)
  rw [abs_of_pos hs] at h1 h2 h3
  have hc : 0 ≤ s * (√3 / 2) := by positivity
  have m1 : min a₀ (min b₀ (1 - a₀ - b₀)) ≤ a₀ := min_le_left _ _
  have m2 : min a₀ (min b₀ (1 - a₀ - b₀)) ≤ b₀ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min a₀ (min b₀ (1 - a₀ - b₀)) ≤ 1 - a₀ - b₀ :=
    (min_le_right _ _).trans (min_le_right _ _)
  unfold inrad at h
  refine ⟨?_, ?_, ?_⟩
  · by_contra ha; push Not at ha
    have : min a₀ (min b₀ (1 - a₀ - b₀)) ≤ |a - a₀| := by
      rw [abs_sub_comm]; exact (m1.trans (by linarith)).trans (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  · by_contra hb; push Not at hb
    have : min a₀ (min b₀ (1 - a₀ - b₀)) ≤ |b - b₀| := by
      rw [abs_sub_comm]; exact (m2.trans (by linarith)).trans (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  · by_contra hab; push Not at hab
    have : min a₀ (min b₀ (1 - a₀ - b₀)) ≤ |a - a₀ + (b - b₀)| :=
      (m3.trans (by linarith)).trans (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left this hc]

theorem mem_Topen_of_near {s : ℝ} (hs : 0 < s) {y z : ℂ}
    (h : ‖z - y‖ < inrad s (coA s y) (coB s y)) : z ∈ Topen s := by
  exact near_int (a₀ := coA s y) (b₀ := coB s y) hs
    (by rw [flatPos_co hs.ne', flatPos_co hs.ne']; exact h)

section IntChart

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

open Classical in
variable (Z s) in
/-- The flat chart of a triangle. -/
def triPos (T : Fin N × Fin N × Fin N) (q : Space) : ℂ :=
  if h : ∃ ab : ℝ × ℝ, OnTri Z T q ab.1 ab.2 then flatPos s h.choose.1 h.choose.2 else 0

include hZ hinj hpos hN

theorem triPos_eq {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {q : Space} {a b : ℝ}
    (hq : OnTri Z T q a b) : triPos Z s T q = flatPos s a b := by
  have h : ∃ ab : ℝ × ℝ, OnTri Z T q ab.1 ab.2 := ⟨(a, b), hq⟩
  rw [triPos, dif_pos h]
  obtain ⟨e1, e2⟩ := surfTri_uniq hZ hinj hpos hN hT h.choose_spec hq
  rw [e1, e2]

include hs in
/-- **The interior chart extends across every triangle near an interior point.** -/
theorem int_ext {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {a₀ b₀ : ℝ} {p₀ : Space}
    (hp₀ : OnTri Z T p₀ a₀ b₀) :
    ∀ p ∈ region Z T, ‖triPos Z s T p - triPos Z s T p₀‖ < inrad s a₀ b₀ →
      ∀ t ∈ surfTri Z, ∀ a b, OnTri Z t p a b →
        ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧
          ∀ q a' b', OnTri Z t q a' b' → q ∈ region Z T ∧ triPos Z s T q = φ (flatPos s a' b') := by
  rintro p ⟨α, β, hp⟩ hD t ht a b hpt
  rw [triPos_eq hZ hinj hpos hN hT hp, triPos_eq hZ hinj hpos hN hT hp₀] at hD
  obtain ⟨hα, hβ, hαβ⟩ := near_int hs hD
  have htT := surfTri_int hZ hinj hpos hN hT t ht hp hα hβ hαβ hpt
  subst htT
  exact ⟨id, fun _ _ => rfl, fun q a' b' hq =>
    ⟨⟨a', b', hq⟩, triPos_eq hZ hinj hpos hN ht hq⟩⟩

include hs in
/-- **(D3) The inner ball.** At a point `y` of the open chart triangle of `T ∈ 𝒯` and for
`0 < ρ < inrad(y)`, if no source in `T` is closer than `ρ` to `y`, some point `w` at distance `ρ`
from `y` has `f(w) ≤ f(y) − ρ`. -/
theorem inner_ball (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {y : ℂ} (hy : y ∈ Topen s) {ρ : ℝ} (hρ : 0 < ρ)
    (hρD : ρ < inrad s (coA s y) (coB s y))
    (hρS : ∀ a a' b', OnTri Z T (S.Y a) a' b' → ρ ≤ ‖flatPos s a' b' - y‖) :
    ∃ w, ‖w - y‖ = ρ ∧ w ∈ Topen s ∧ Fcl Z s S W hW oW T w ≤ Fcl Z s S W hW oW T y - ρ := by
  classical
  obtain ⟨ha₀, hb₀, hab₀⟩ := hy
  set a₀ := coA s y with ha₀def
  set b₀ := coB s y with hb₀def
  set x := ptT Z T a₀ b₀ with hxdef
  have hx : OnTri Z T x a₀ b₀ := onTri_ptT ha₀.le hb₀.le hab₀.le
  have hxu : ‖x‖ = 1 := ptT_unit hZ hinj hpos hN hT (Topen_sub_Tcl s ⟨ha₀, hb₀, hab₀⟩)
  have hy0 : triPos Z s T x = y := by
    rw [triPos_eq hZ hinj hpos hN hT hx, ha₀def, hb₀def, flatPos_co hs.ne']
  set C := Metric.sphere y ρ with hCdef
  have hCT : C ⊆ Topen s := fun z hz => mem_Topen_of_near hs (by
    rw [mem_sphere_iff_norm] at hz; rw [hz]; exact hρD)
  have hCne : C.Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
  obtain ⟨z, hzC, hzmin⟩ := (isCompact_sphere y ρ).exists_isMinOn hCne
    ((fcl_lip hZ hinj hpos hN hs S W hW oW hT).continuousOn.mono
      (fun z hz => Topen_sub_Tcl s (hCT hz)))
  refine ⟨z, by rw [mem_sphere_iff_norm] at hzC; exact hzC, hCT hzC, ?_⟩
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨j₀, hj₀, e₀⟩ := Finset.exists_mem_eq_inf' hW
    fun j => (oW j : ℝ) + dL Z (surfTri Z) s (S.Y j) x
  have hFy : Fcl Z s S W hW oW T y = (oW j₀ : ℝ) + dL Z (surfTri Z) s (S.Y j₀) x := e₀
  obtain ⟨c₀⟩ := surf_chain_nonempty hZ hinj hpos hN hs (S.unit hZ j₀) hxu
  have hne : (range fun c : Chain Z (surfTri Z) s (S.Y j₀) x => c.cost).Nonempty := ⟨_, c₀, rfl⟩
  obtain ⟨_, ⟨c₁, rfl⟩, hc₁⟩ := exists_lt_of_csInf_lt hne
    (show dL Z (surfTri Z) s (S.Y j₀) x < dL Z (surfTri Z) s (S.Y j₀) x + ε by linarith)
  have hq : S.Y j₀ ∈ region Z T → ρ ≤ ‖triPos Z s T (S.Y j₀) - triPos Z s T x‖ := by
    rintro ⟨a', b', h'⟩
    rw [triPos_eq hZ hinj hpos hN hT h', hy0]
    exact hρS j₀ a' b' h'
  obtain ⟨w, ⟨a, b, hw⟩, hwρ, c', hc'⟩ := chart_cross (int_ext hZ hinj hpos hN hs hT hx)
    ⟨a₀, b₀, hx⟩ hρ hρD.le c₁.reverse hq
  rw [triPos_eq hZ hinj hpos hN hT hw, hy0] at hwρ
  have hzw : flatPos s a b ∈ C := by rw [mem_sphere_iff_norm]; exact hwρ
  have hwe : w = ptT Z T a b := hw.2.2.2
  have hFw : Fcl Z s S W hW oW T (flatPos s a b) ≤ (oW j₀ : ℝ) + dL Z (surfTri Z) s (S.Y j₀) w := by
    simp only [Fcl, coA_flatPos hs.ne', coB_flatPos hs.ne']
    rw [← hwe]
    exact Finset.inf'_le _ hj₀
  have h1 : Fcl Z s S W hW oW T z ≤ Fcl Z s S W hW oW T (flatPos s a b) := hzmin hzw
  have h2 := dL_le c'.reverse
  rw [Chain.reverse_cost] at h2
  rw [Chain.reverse_cost] at hc'
  have hc₁' : c₁.cost < dL Z (surfTri Z) s (S.Y j₀) x + ε := hc₁
  linarith

end IntChart

end RouteAGL
end RSZ
