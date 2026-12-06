import Mathlib
import RouteA.RF.Inner
import RouteA.Fiala.Comp

/-!
# Route A, item 8, milestone M8, brick (m3): containment `Ω_T ⊂ U` and the hemisphere

In the inner sweep the sources are the points of the group `W′`, all within round distance `λ`
of `x₀`, with zero offsets. The sweep time is `T = 17λ` and `U = B(x₀, ℓλ)`, `ℓ ≥ 20`.

* `omega_sub_U` : every unit vector `y` with `f(y) ≤ 17λ` satisfies `∠(x₀, y) < ℓλ`. A near
  shortest chain from a source to `y` stays in `U` by the localized lower bound `chain_local_v`
  (the bad vertices of triangles meeting `U` have budget `2r n_U ≤ 0.02ℓλ`).
* `inner_hemi` : if moreover `ℓλ ≤ π/2`, then `Ω̄_T` lies in the open hemisphere about `x₀`
  (the hypothesis `hhemi` of `inner_sweep`).

The vertex hypotheses `hgood`, `hrad` on `surfTri` are those of `rf_contain_v`; they are
supplied by the R_F setting in (m7). Non-degeneracy of `surfTri` is proved
(`surfTri_weak`).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty}
  {oW : Fin Sr.M → NNReal}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)

include hZ hinj hpos hN hs

open Classical in
/-- **Brick (m3): `Ω̄_T ⊂ U`.** -/
theorem omega_sub_U (hs1 : s ≤ 0.02) (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    (hact : ∀ a ∈ W, (oW a : ℝ) = 0) (x₀ : Space) {lam ℓ : ℝ} (hlam : 0 < lam)
    (hℓ : 20 ≤ ℓ) (hWx : ∀ a ∈ W, angle x₀ (Sr.Y a) ≤ lam) (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < ℓ * lam)).card ≤ nU)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam)
    {y : Space} (hy : ‖y‖ = 1) (hfy : fW Z s Sr W hW oW y ≤ 17 * lam) :
    angle x₀ y < ℓ * lam := by
  obtain ⟨a, ha, hfa⟩ := Finset.exists_mem_eq_inf' hW
    (fun j => (oW j : ℝ) + dL Z (surfTri Z) s (Sr.Y j) y)
  have hfa' : dL Z (surfTri Z) s (Sr.Y a) y ≤ 17 * lam := by
    have : fW Z s Sr W hW oW y = (oW a : ℝ) + dL Z (surfTri Z) s (Sr.Y a) y := hfa
    rw [hact a ha, zero_add] at this
    linarith
  -- a near shortest chain
  have hne : (Set.range fun c : Chain Z (surfTri Z) s (Sr.Y a) y => c.cost).Nonempty :=
    Set.range_nonempty_iff_nonempty.mpr (surf_chain_nonempty hZ hinj hpos hN hs (Sr.unit hZ a) hy)
  have hlt : sInf (Set.range fun c : Chain Z (surfTri Z) s (Sr.Y a) y => c.cost) <
      17 * lam + 0.1 * lam := by
    have : dL Z (surfTri Z) s (Sr.Y a) y < 17 * lam + 0.1 * lam := by linarith
    exact this
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hne hlt
  have hnd : ∀ t ∈ surfTri Z, NonDeg Z t := fun t ht => (surfTri_weak hZ hinj hpos hN ht).nonDeg
  have he := RouteARF.exp_eta_le (η := 0.011) le_rfl
  have hc0 := c.cost_nonneg
  have h1 : exp 0.011 * c.cost ≤ 1.0112 * (17.1 * lam) :=
    mul_le_mul he (by linarith) hc0 (by norm_num)
  have hl20 : 20 * lam ≤ ℓ * lam := mul_le_mul_of_nonneg_right hℓ hlam.le
  have hb : 2 * r * nU ≤ 0.02 * (ℓ * lam) := by rw [← mul_assoc]; exact hbudget
  have hsum : lam + exp 0.011 * c.cost + 2 * r * nU < ℓ * lam := by linarith
  have key := chain_local_v hZ hs hs1 badV hnd hgood r hr hrad (Sr.unit hZ a) c x₀ (ℓ * lam) lam
    (hWx a ha) nU (by convert hnU) hsum
  have := key c.m le_rfl
  rwa [c.stop] at this

open Classical in
/-- **The hemisphere hypothesis of `inner_sweep`.** If also `ℓλ ≤ π/2` and `x₀` is a unit
vector, then `{f ≤ 17λ}` lies in the open hemisphere `⟪x₀, ·⟫ > 0`. -/
theorem inner_hemi (hs1 : s ≤ 0.02) (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {x₀ : Space} (hx₀ : ‖x₀‖ = 1) {lam ℓ : ℝ}
    (hlam : 0 < lam) (hℓ : 20 ≤ ℓ) (hℓπ : ℓ * lam ≤ π / 2)
    (hWx : ∀ a ∈ W, angle x₀ (Sr.Y a) ≤ lam) (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < ℓ * lam)).card ≤ nU)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam) :
    ∀ y : Space, ‖y‖ = 1 → fW Z s Sr W hW oW y ≤ 17 * lam → 0 < ⟪x₀, y⟫ := by
  intro y hy hfy
  have hang := omega_sub_U hZ hinj hpos hN hs hs1 badV hgood r hr hrad hact x₀ hlam hℓ hWx nU
    hnU hbudget hy hfy
  have hcos : 0 < cos (angle x₀ y) :=
    cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg x₀ y, pi_pos], by linarith⟩
  have := cos_angle_mul_norm_mul_norm x₀ y
  rw [hx₀, hy, mul_one, mul_one] at this
  rw [← this]
  exact hcos

end RouteAGL
end RSZ
