import Mathlib
import RouteA.Surface.Hull
import RouteA.RF.RF

/-!
# Route A, item 9 (Fiala-independent part): the `lem:dist` inputs of Lemma R_F

The two sweeps of Lemma R_F use `lem:dist` in two places (`routeA.tex`, proof of `lem:RF`):

* **containment** `Ω_T ⊂ U`: a `g_L`-path of length `≤ T` starting in `W' ⊂ B(x₀, 1)` stays in
  `U = B(x₀, ℓ)`.  Here the bad triangles must be counted *inside `U` only* (hypothesis (c) of
  R_F bounds only those).  `chain_local` proves this by truncating the chain at its first exit
  from `U`; `rf_contain` is the instance `T = 17`, `ℓ ≥ 20`, `η = 0.011`.
* **disc** `B(x₀, T') ⊂ Ω_T` with `T' = e^{-η}(T − 0.01ℓ)`: `rf_disc` (from `dist_hull`).

Lengths are absolute (radians); `λ` is the unit `Kτ₁`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

section Local

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}

/-- The first `k` steps of a chain. -/
def Chain.prefix {x y : Space} (c : Chain V Tri s x y) (k : ℕ) (hk : k ≤ c.m) :
    Chain V Tri s x (c.pt k) where
  m := k
  pt := c.pt
  tri := c.tri
  len := c.len
  start := c.start
  stop := rfl
  mem := fun j hj => c.mem j (by omega)
  step := fun j hj => c.step j (by omega)

theorem Chain.prefix_cost {x y : Space} (c : Chain V Tri s x y) (k : ℕ) (hk : k ≤ c.m) :
    (c.prefix k hk).cost ≤ c.cost := by
  unfold Chain.cost Chain.prefix
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun j hj _ => (c.step j (Finset.mem_range.mp hj)).len_nonneg

variable (hV : ∀ i, ‖V i‖ = 1)
include hV

open Classical in
/-- **Localized lower bound.**  Let `B = {p | ∠(x₀, p) < R}` and let `n_U` bound the number of
bad triangles meeting `B`.  A chain starting at `x` with `∠(x₀, x) ≤ r₀` and
`r₀ + e^{0.011} cost + D n_U < R` stays in `B`. -/
theorem chain_local (hs : 0 < s) (hs1 : s ≤ 0.02) (bad : ι × ι × ι → Prop) [DecidablePred bad]
    [DecidableEq ι] (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ bad t → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (D : ℝ) (hD : 0 ≤ D)
    (hdiam : ∀ t ∈ Tri, bad t → ∀ p ∈ region V t, ∀ q ∈ region V t, angle p q ≤ D)
    {x y : Space} (hx : ‖x‖ = 1) (c : Chain V Tri s x y) (x₀ : Space) (R r₀ : ℝ)
    (hx₀ : angle x₀ x ≤ r₀) (nU : ℕ)
    (hnU : (Tri.filter (fun t => bad t ∧ ∃ p ∈ region V t, angle x₀ p < R)).card ≤ nU)
    (hcost : r₀ + exp 0.011 * c.cost + D * nU < R) :
    ∀ k ≤ c.m, angle x₀ (c.pt k) < R := by
  have hc0 := c.cost_nonneg
  have hE : 0 ≤ exp 0.011 * c.cost := mul_nonneg (exp_pos _).le hc0
  have hDn : 0 ≤ D * nU := mul_nonneg hD (Nat.cast_nonneg _)
  -- induction: all of `pt 0, …, pt k` lie in `B`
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
    have hlow := chain_lower hV hs hs1 bad hnd hgood D hD hdiam hx P
    have hbad : (badSet P.tri bad 0 P.m).card ≤ nU := by
      refine le_trans (Finset.card_le_card ?_) hnU
      intro t ht
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
      have hlm : l < k + 1 := (Finset.mem_Ico.mp hl1).2
      obtain ⟨a, b, a', b', hp, -, -⟩ := c.step l (by omega)
      exact Finset.mem_filter.mpr ⟨c.mem l (by omega), hl2, c.pt l, ⟨a, b, hp⟩,
        ih (by omega) l (by omega)⟩
    have hPc : P.cost ≤ c.cost := c.prefix_cost (k + 1) hk
    have h1 : exp 0.011 * P.cost ≤ exp 0.011 * c.cost :=
      mul_le_mul_of_nonneg_left hPc (exp_pos _).le
    have h2 : D * ((badSet P.tri bad 0 P.m).card : ℝ) ≤ D * nU :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hbad) hD
    have htri := angle_le_angle_add_angle x₀ x (c.pt (k + 1))
    linarith

open Classical in
/-- **Containment `Ω_T ⊂ U` for Lemma R_F** (`T = 17`, `ℓ ≥ 20`, unit `λ = Kτ₁`): a chain of
cost `≤ 17λ` from a point of `B(x₀, λ)` stays in `B(x₀, ℓλ)`, if the bad triangles meeting
`B(x₀, ℓλ)` have total diameter budget `D n_U ≤ 0.02 ℓ λ`. -/
theorem rf_contain (hs : 0 < s) (hs1 : s ≤ 0.02) (bad : ι × ι × ι → Prop) [DecidablePred bad]
    [DecidableEq ι] (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ bad t → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (D : ℝ) (hD : 0 ≤ D)
    (hdiam : ∀ t ∈ Tri, bad t → ∀ p ∈ region V t, ∀ q ∈ region V t, angle p q ≤ D)
    {x y : Space} (hx : ‖x‖ = 1) (c : Chain V Tri s x y) (x₀ : Space) {lam ℓ : ℝ}
    (hlam : 0 < lam) (hℓ : 20 ≤ ℓ) (hx₀ : angle x₀ x ≤ lam) (hcost : c.cost ≤ 17 * lam)
    (nU : ℕ)
    (hnU : (Tri.filter (fun t => bad t ∧ ∃ p ∈ region V t, angle x₀ p < ℓ * lam)).card ≤ nU)
    (hbudget : D * nU ≤ 0.02 * ℓ * lam) :
    ∀ k ≤ c.m, angle x₀ (c.pt k) < ℓ * lam := by
  refine chain_local hV hs hs1 bad hnd hgood D hD hdiam hx c x₀ (ℓ * lam) lam hx₀ nU hnU ?_
  have he := RouteARF.exp_eta_le (η := 0.011) le_rfl
  have h1 : exp 0.011 * c.cost ≤ 1.0112 * (17 * lam) :=
    mul_le_mul he hcost c.cost_nonneg (by norm_num)
  nlinarith

end Local

section Hull

variable {ι : Type*} [Fintype ι] {Z : ι → Space}

open Classical in
/-- **Disc `B(x₀, T') ⊂ Ω_T` for Lemma R_F** (`T = 17`, `T' = e^{-0.011}(17 − 0.01ℓ)`, unit
`λ`): if the bad triangles of the hull triangulation have budget `s n_T ≤ 0.01 ℓ λ`, then every
point within round distance `λT'` of `x₀` is within `d_L`-distance `17λ`. -/
theorem rf_disc (hZ : ∀ i, ‖Z i‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < π / 2)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ m, angle y (Z m) ≤ ρ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 0.02)
    (bad : ι × ι × ι → Prop)
    (hgood : ∀ t ∈ hullTri Z, ¬ bad t → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    {x₀ x : Space} (hx₀ : ‖x₀‖ = 1) (hx : ‖x‖ = 1) {lam ℓ : ℝ}
    (hbudget : s * ((hullTri Z).filter bad).card ≤ 0.01 * ℓ * lam)
    (hT' : angle x₀ x ≤ lam * (exp (-0.011) * (17 - 0.01 * ℓ))) :
    dL Z (hullTri Z) s x₀ x ≤ 17 * lam := by
  obtain ⟨-, hup, hcard⟩ := dist_hull hZ hρ0 hρ hcov hs hs1 bad hgood hx₀ hx
  have hc : s * ((hullTri Z).filter (fun t => bad t ∧ ∃ p ∈ region Z t,
      angle x₀ p + angle p x = angle x₀ x)).card ≤ s * ((hullTri Z).filter bad).card :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hs.le
  have he : exp 0.011 * exp (-0.011) = 1 := by rw [← exp_add]; norm_num
  have h1 : exp 0.011 * angle x₀ x ≤ lam * (17 - 0.01 * ℓ) := by
    calc exp 0.011 * angle x₀ x ≤ exp 0.011 * (lam * (exp (-0.011) * (17 - 0.01 * ℓ))) :=
          mul_le_mul_of_nonneg_left hT' (exp_pos _).le
      _ = lam * (17 - 0.01 * ℓ) := by
          rw [show exp 0.011 * (lam * (exp (-0.011) * (17 - 0.01 * ℓ)))
            = (exp 0.011 * exp (-0.011)) * (lam * (17 - 0.01 * ℓ)) by ring, he, one_mul]
  linarith

end Hull

end RouteAGL
end RSZ
