import Mathlib
import RouteA.RF.Poly
import RouteA.RF.Avg
import RouteA.RF.AreaLow

/-!
# Route A, item 8, milestone M8, brick (m5d): the band area

The polygon `P` of (m5b) is a convex spherical polygon inscribed in `∂U`. Its inside is
`I = {p | ⟪N_θ, p⟫ < 0 for every side θ}`, where `N_θ` is the normal of the plane of side `θ`,
oriented so that the far arc of `∂U` is negative.

* §1 the circle: zeros in a window, signs of `⟪N_θ, cpt φ⟫` on the near and far arcs.
* §2 the inside `I`, and the arc lemma: a point of `closure I` on the plane of side `θ` lies on
  the flat side `S_θ`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec
open scoped ENNReal RealInnerProductSpace ComplexConjugate

/-! ## 1. The circle -/

theorem cpt_add_two_pi (x₀ e₁ e₂ : Space) (ρ θ : ℝ) :
    cpt x₀ e₁ e₂ ρ (θ + 2 * π) = cpt x₀ e₁ e₂ ρ θ := by
  simp [cpt, cos_add_two_pi, sin_add_two_pi]

theorem cpt_two_pi (x₀ e₁ e₂ : Space) (ρ : ℝ) :
    cpt x₀ e₁ e₂ ρ (2 * π) = cpt x₀ e₁ e₂ ρ 0 := by
  simpa using cpt_add_two_pi x₀ e₁ e₂ ρ 0

section Circle

variable {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2)
include hx₀ h1 h2 h01 h02 h12 hρ0 hρ

/-- A plane through `0` meets `∂U` in at most two points of any window of length `2π`. -/
theorem zeros_win (c : ℝ) {n : Space} (hn : n ≠ 0) :
    {θ | θ ∈ Ico c (c + 2 * π) ∧ ⟪n, cpt x₀ e₁ e₂ ρ θ⟫ = 0}.Finite ∧
      {θ | θ ∈ Ico c (c + 2 * π) ∧ ⟪n, cpt x₀ e₁ e₂ ρ θ⟫ = 0}.ncard ≤ 2 := by
  classical
  set α := cos ρ * ⟪n, x₀⟫
  set β := sin ρ * ⟪n, e₁⟫
  set γ := sin ρ * ⟪n, e₂⟫
  have hsρ : sin ρ ≠ 0 := (sin_pos_of_pos_of_lt_pi hρ0 (by linarith [pi_pos])).ne'
  have hcρ : cos ρ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hρ⟩).ne'
  set c2 : ℂ := (β : ℂ) - γ * Complex.I with hc2
  set c1 : ℂ := 2 * (α : ℂ) with hc1
  set c0 : ℂ := (β : ℂ) + γ * Complex.I with hc0
  set p : Polynomial ℂ := Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X +
    Polynomial.C c0 with hp
  have hp0 : p ≠ 0 := by
    intro h
    have k1 : p.coeff 1 = c1 := by
      rw [hp]; simp [Polynomial.coeff_C, Polynomial.coeff_X_pow]
    have k0 : p.coeff 0 = c0 := by
      rw [hp]; simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    rw [h, Polynomial.coeff_zero] at k1 k0
    have hα : α = 0 := by
      have : (α : ℂ) = 0 := by rw [hc1] at k1; linear_combination (-1 / 2 : ℂ) * k1
      exact_mod_cast this
    have hβ : β = 0 := by simpa [hc0] using (congrArg Complex.re k0).symm
    have hγ : γ = 0 := by simpa [hc0] using (congrArg Complex.im k0).symm
    apply hn
    apply frame_complete hx₀ h1 h2 h01 h02 h12
    · rcases mul_eq_zero.mp hα with h' | h'
      · exact absurd h' hcρ
      · exact h'
    · rcases mul_eq_zero.mp hβ with h' | h'
      · exact absurd h' hsρ
      · exact h'
    · rcases mul_eq_zero.mp hγ with h' | h'
      · exact absurd h' hsρ
      · exact h'
  have hdeg : p.natDegree ≤ 2 := Polynomial.natDegree_quadratic_le
  set Sθ := {θ | θ ∈ Ico c (c + 2 * π) ∧ ⟪n, cpt x₀ e₁ e₂ ρ θ⟫ = 0}
  have hinj : InjOn (circleMap 0 1) Sθ :=
    (injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)).mono (fun θ h => h.1)
  have himg : circleMap 0 1 '' Sθ ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨θ, ⟨-, hθ⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot]
    rw [inner_cpt] at hθ
    have h' : α + β * cos θ + γ * sin θ = 0 := by
      simp only [α, β, γ]; linear_combination hθ
    have hz : circleMap 0 1 θ = (cos θ : ℂ) + (sin θ : ℂ) * Complex.I := by
      simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hpy := sin_sq_add_cos_sq θ
    have hH : (α : ℂ) + β * (cos θ : ℂ) + γ * (sin θ : ℂ) = 0 := by exact_mod_cast h'
    have hpyC : (sin θ : ℂ) ^ 2 + (cos θ : ℂ) ^ 2 = 1 := by exact_mod_cast hpy
    rw [hz, hp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, hc2, hc1, hc0]
    linear_combination (2 * ((cos θ : ℂ) + (sin θ : ℂ) * Complex.I)) * hH -
      ((β : ℂ) + γ * Complex.I) * hpyC +
      (((β : ℂ) - γ * Complex.I) * (sin θ : ℂ) ^ 2 - 2 * γ * (cos θ : ℂ) * (sin θ : ℂ)) *
        Complex.I_sq
  have hfin : (circleMap 0 1 '' Sθ).Finite := (p.roots.toFinset.finite_toSet).subset himg
  refine ⟨hfin.of_finite_image hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (circleMap 0 1 '' Sθ).ncard ≤ (p.roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard himg (Finset.finite_toSet _)
    _ = p.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 2 := hdeg

/-- No plane through `0` meets `∂U` at three angles of a window of length `2π`. -/
theorem no_three_zeros {n : Space} (hn : n ≠ 0) {c φ₁ φ₂ φ₃ : ℝ} (hc : c ≤ φ₁) (h12' : φ₁ < φ₂)
    (h23 : φ₂ < φ₃) (h3 : φ₃ < c + 2 * π) (z1 : ⟪n, cpt x₀ e₁ e₂ ρ φ₁⟫ = 0)
    (z2 : ⟪n, cpt x₀ e₁ e₂ ρ φ₂⟫ = 0) (z3 : ⟪n, cpt x₀ e₁ e₂ ρ φ₃⟫ = 0) : False := by
  obtain ⟨hfin, hle⟩ := zeros_win hx₀ h1 h2 h01 h02 h12 hρ0 hρ c hn
  have hsub : ({φ₁, φ₂, φ₃} : Set ℝ) ⊆
      {θ | θ ∈ Ico c (c + 2 * π) ∧ ⟪n, cpt x₀ e₁ e₂ ρ θ⟫ = 0} := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨hc, by linarith⟩, z1⟩
    · exact ⟨⟨by linarith, by linarith⟩, z2⟩
    · exact ⟨⟨by linarith, h3⟩, z3⟩
  have h3c : ({φ₁, φ₂, φ₃} : Set ℝ).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨φ₁, φ₂, φ₃, h12'.ne, (h12'.trans h23).ne, h23.ne, rfl⟩
  have := Set.ncard_le_ncard hsub hfin
  omega

omit hx₀ h01 h02 in
/-- Distinct angles in a window of length `< 2π` give distinct points of `∂U`. -/
theorem cpt_ne {θ θ' : ℝ} (h : θ < θ') (h' : θ' < θ + 2 * π) :
    cpt x₀ e₁ e₂ ρ θ ≠ cpt x₀ e₁ e₂ ρ θ' := by
  intro he
  have hsq := norm_sub_cpt_sq (x₀ := x₀) h1 h2 h12 ρ θ θ'
  rw [he, sub_self, norm_zero] at hsq
  have hsρ : 0 < sin ρ := sin_pos_of_pos_of_lt_pi hρ0 (by linarith [pi_pos])
  have hs : sin ((θ - θ') / 2) < 0 := by
    have : sin ((θ' - θ) / 2) > 0 := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show (θ - θ') / 2 = -((θ' - θ) / 2) by ring, sin_neg]
    linarith
  have : (2 * sin ρ * sin ((θ - θ') / 2)) ^ 2 > 0 := by
    have hx : 2 * sin ρ * sin ((θ - θ') / 2) < 0 := by nlinarith
    nlinarith
  linarith

/-- **Signs on the two arcs.** Let the plane `n` pass through `cpt α`, `cpt β` (`α < β < α + 2π`).
If `n` is negative somewhere on the far arc `(β, α + 2π)`, it is negative on the whole far arc and
positive on the whole near arc `(α, β)`. -/
theorem arc_signs {n : Space} (hn : n ≠ 0) {α β : ℝ} (hαβ : α < β) (hβα : β < α + 2 * π)
    (zα : ⟪n, cpt x₀ e₁ e₂ ρ α⟫ = 0) (zβ : ⟪n, cpt x₀ e₁ e₂ ρ β⟫ = 0) {m : ℝ}
    (hm : m ∈ Ioo β (α + 2 * π)) (hneg : ⟪n, cpt x₀ e₁ e₂ ρ m⟫ < 0) :
    (∀ φ ∈ Ioo β (α + 2 * π), ⟪n, cpt x₀ e₁ e₂ ρ φ⟫ < 0) ∧
      (∀ φ ∈ Ioo α β, 0 < ⟪n, cpt x₀ e₁ e₂ ρ φ⟫) := by
  set g : ℝ → ℝ := fun φ => ⟪n, cpt x₀ e₁ e₂ ρ φ⟫ with hg
  have hgc : Continuous g := continuous_const.inner (continuous_cpt x₀ e₁ e₂ ρ)
  have noz : ∀ φ, g φ = 0 → φ ∈ Ioo α β ∪ Ioo β (α + 2 * π) → False := by
    intro φ hφ hφm
    rcases hφm with h | h
    · exact no_three_zeros hx₀ h1 h2 h01 h02 h12 hρ0 hρ hn le_rfl h.1 h.2 hβα zα hφ zβ
    · exact no_three_zeros hx₀ h1 h2 h01 h02 h12 hρ0 hρ hn le_rfl hαβ h.1 h.2 zα zβ hφ
  -- constant sign on an interval without zeros
  have const : ∀ {a b : ℝ}, (Ioo a b ⊆ Ioo α β ∪ Ioo β (α + 2 * π)) → ∀ x ∈ Ioo a b,
      g x < 0 → ∀ y ∈ Ioo a b, g y < 0 := by
    intro a b hab x hx hgx y hy
    by_contra hgy
    push Not at hgy
    have hmem : (0 : ℝ) ∈ uIcc (g x) (g y) := by
      rw [mem_uIcc]; left; exact ⟨hgx.le, hgy⟩
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hgc.continuousOn hmem
    have hwI : w ∈ Ioo a b := by
      rw [mem_uIcc] at hw
      rcases hw with hw | hw
      · exact ⟨by linarith [hx.1, hw.1], by linarith [hy.2, hw.2]⟩
      · exact ⟨by linarith [hy.1, hw.1], by linarith [hx.2, hw.2]⟩
    exact noz w hw0 (hab hwI)
  have far : ∀ φ ∈ Ioo β (α + 2 * π), g φ < 0 :=
    const subset_union_right m hm hneg
  refine ⟨far, ?_⟩
  intro φ hφ
  by_contra hle
  push Not at hle
  have hlt : g φ < 0 := lt_of_le_of_ne hle fun h => noz φ h (Or.inl hφ)
  have near : ∀ ψ ∈ Ioo α β, g ψ < 0 := const subset_union_left φ hφ hlt
  -- `α` is a local maximum of `g`
  have hmax : IsLocalMax g α := by
    have hnb : Ioo (β - 2 * π) β ∈ nhds α := Ioo_mem_nhds (by linarith) hαβ
    filter_upwards [hnb] with ψ hψ
    show g ψ ≤ g α
    rw [show g α = 0 from zα]
    rcases lt_trichotomy ψ α with h | h | h
    · have hp : g ψ = g (ψ + 2 * π) := by
        simp only [hg, cpt_add_two_pi]
      rw [hp]
      exact (far _ ⟨by linarith [hψ.1], by linarith⟩).le
    · rw [h, show g α = 0 from zα]
    · exact (near ψ ⟨h, hψ.2⟩).le
  set A₀ := cos ρ * ⟪n, x₀⟫
  set B₀ := sin ρ * ⟪n, e₁⟫
  set C₀ := sin ρ * ⟪n, e₂⟫
  have hgf : ∀ ψ, g ψ = A₀ + B₀ * cos ψ + C₀ * sin ψ := by
    intro ψ; simp only [hg, inner_cpt, A₀, B₀, C₀]; ring
  have hder : HasDerivAt g (-B₀ * sin α + C₀ * cos α) α := by
    have e : g = fun ψ => A₀ + B₀ * cos ψ + C₀ * sin ψ := funext hgf
    rw [e]
    exact (((hasDerivAt_const α A₀).add ((hasDerivAt_cos α).const_mul B₀)).add
      ((hasDerivAt_sin α).const_mul C₀)).congr_deriv (by ring)
  have hd0 : -B₀ * sin α + C₀ * cos α = 0 := hmax.hasDerivAt_eq_zero hder
  have hA : A₀ = -(B₀ * cos α + C₀ * sin α) := by
    have := hgf α; rw [show g α = 0 from zα] at this; linarith
  have hgβ : g β = (B₀ * cos α + C₀ * sin α) * (cos (β - α) - 1) := by
    have e1 : cos β = cos α * cos (β - α) - sin α * sin (β - α) := by
      rw [← cos_add]; congr 1; ring
    have e2 : sin β = sin α * cos (β - α) + cos α * sin (β - α) := by
      rw [← sin_add]; congr 1; ring
    rw [hgf β, e1, e2, hA]
    linear_combination (sin (β - α)) * hd0
  rw [show g β = 0 from zβ] at hgβ
  rcases mul_eq_zero.mp hgβ.symm with hκ | hc
  · -- `g ≡ 0`, so `n = 0`
    have hsρ : sin ρ ≠ 0 := (sin_pos_of_pos_of_lt_pi hρ0 (by linarith [pi_pos])).ne'
    have hcρ : cos ρ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hρ⟩).ne'
    have hB : B₀ = 0 := by
      linear_combination cos α * hκ - sin α * hd0 - B₀ * (sin_sq_add_cos_sq α)
    have hC : C₀ = 0 := by
      linear_combination sin α * hκ + cos α * hd0 - C₀ * (sin_sq_add_cos_sq α)
    have hA0 : A₀ = 0 := by rw [hA, hκ, neg_zero]
    apply hn
    apply frame_complete hx₀ h1 h2 h01 h02 h12
    · exact (mul_eq_zero.mp hA0).resolve_left hcρ
    · exact (mul_eq_zero.mp hB).resolve_left hsρ
    · exact (mul_eq_zero.mp hC).resolve_left hsρ
  · have h1' : cos (β - α) = 1 := by linarith
    obtain ⟨k, hk⟩ := (cos_eq_one_iff (β - α)).mp h1'
    have hk0 : (0 : ℝ) < k := by
      by_contra hk'
      push Not at hk'
      have := mul_nonpos_of_nonpos_of_nonneg hk' (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith
    have hk1 : (k : ℝ) < 1 := by
      have : k * (2 * π) < 1 * (2 * π) := by rw [hk]; linarith
      exact lt_of_mul_lt_mul_right this (by positivity)
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < (1 : ℤ) := by exact_mod_cast hk1
    omega

end Circle

/-! ## 2. The inside of `P` -/

variable {N : ℕ}

/-- A normal of the plane of side `θ`. -/
def sideN0 {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (θ : ℝ) :
    Space :=
  nrm (cpt x₀ e₁ e₂ ρ θ) (cpt x₀ e₁ e₂ ρ (nxt P.Θ θ))

open Classical in
/-- **The side normal `N_θ`**, oriented so that the middle of the far arc is negative. -/
def sideN {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (θ : ℝ) :
    Space :=
  if ⟪sideN0 P θ, cpt x₀ e₁ e₂ ρ ((nxt P.Θ θ + θ + 2 * π) / 2)⟫ < 0 then sideN0 P θ
  else -sideN0 P θ

/-- **The inside of `P`**: negative for every side normal. -/
def Inside {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) :
    Set Space :=
  {p | ∀ θ ∈ P.Θ, ⟪sideN P θ, p⟫ < 0}

/-- First coordinate of the point `τ` of side `θ`. -/
def sa {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (θ τ : ℝ) :
    ℝ :=
  (1 - τ) * P.a₀ θ + τ * P.a₁ θ

/-- Second coordinate of the point `τ` of side `θ`. -/
def sb {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (θ τ : ℝ) :
    ℝ :=
  (1 - τ) * P.b₀ θ + τ * P.b₁ θ

/-- A side lying along an edge of its triangle `T_θ`. -/
def Along {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
    (θ : ℝ) : Prop :=
  (P.b₀ θ = 0 ∧ P.b₁ θ = 0) ∨ (P.a₀ θ = 0 ∧ P.a₁ θ = 0) ∨
    (P.a₀ θ + P.b₀ θ = 1 ∧ P.a₁ θ + P.b₁ θ = 1)

section Side

variable {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)

theorem sideN_A (θ : ℝ) : ⟪sideN P θ, cpt x₀ e₁ e₂ ρ θ⟫ = 0 := by
  unfold sideN sideN0; split_ifs
  · exact nrm_u _ _
  · rw [inner_neg_left, nrm_u, neg_zero]

theorem sideN_B (θ : ℝ) : ⟪sideN P θ, cpt x₀ e₁ e₂ ρ (nxt P.Θ θ)⟫ = 0 := by
  unfold sideN sideN0; split_ifs
  · exact nrm_v _ _
  · rw [inner_neg_left, nrm_v, neg_zero]

theorem sideN_ne (θ : ℝ) : sideN P θ ≠ 0 := by
  unfold sideN sideN0; split_ifs
  · exact nrm_ne _ _
  · exact neg_ne_zero.mpr (nrm_ne _ _)

theorem nxt_mem_or (θ : ℝ) : nxt P.Θ θ ∈ P.Θ ∨ nxt P.Θ θ = 2 * π := by
  classical
  unfold nxt
  split_ifs with h
  · exact Or.inl (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact Or.inr rfl

theorem card_le_two_of_sub {x y : ℝ} (h : P.Θ ⊆ {x, y}) : P.Θ.card ≤ 2 :=
  (Finset.card_le_card h).trans (Finset.card_le_two)

theorem nxt_lt_two_pi_add (h2 : 2 ≤ P.Θ.card) {θ : ℝ} (hθ : θ ∈ P.Θ) :
    nxt P.Θ θ < θ + 2 * π := by
  have hn := nxt_spec P.sub hθ
  by_cases h0 : θ = 0
  · subst h0
    obtain ⟨ψ, hψ, hψ0⟩ := Finset.exists_mem_ne (by omega : 1 < P.Θ.card) 0
    have hψpos : 0 < ψ := lt_of_le_of_ne (P.sub ψ hψ).1 (Ne.symm hψ0)
    have := hn.2.2 ψ hψ hψpos
    linarith [(P.sub ψ hψ).2]
  · have : 0 < θ := lt_of_le_of_ne (P.sub θ hθ).1 (Ne.symm h0)
    linarith [hn.2.1]

end Side

section Signs

variable {Z : Fin N → Space} {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (P : PolyData Z x₀ e₁ e₂ ρ) (h3 : 3 ≤ P.Θ.card)
include hx₀ h1 h2 h01 h02 h12 hρ0 hρ h3

/-- **Signs of `N_θ` on `∂U`**: negative on the far arc, positive on the near arc. -/
theorem side_signs {θ : ℝ} (hθ : θ ∈ P.Θ) :
    (∀ φ ∈ Ioo (nxt P.Θ θ) (θ + 2 * π), ⟪sideN P θ, cpt x₀ e₁ e₂ ρ φ⟫ < 0) ∧
      (∀ φ ∈ Ioo θ (nxt P.Θ θ), 0 < ⟪sideN P θ, cpt x₀ e₁ e₂ ρ φ⟫) := by
  have hn := nxt_spec P.sub hθ
  have hlt := nxt_lt_two_pi_add P (by omega) hθ
  set m := (nxt P.Θ θ + θ + 2 * π) / 2
  have hm : m ∈ Ioo (nxt P.Θ θ) (θ + 2 * π) := ⟨by simp only [m]; linarith,
    by simp only [m]; linarith⟩
  have hneg : ⟪sideN P θ, cpt x₀ e₁ e₂ ρ m⟫ < 0 := by
    unfold sideN
    split_ifs with h
    · exact h
    · push Not at h
      rw [inner_neg_left, neg_neg_iff_pos]
      refine lt_of_le_of_ne h fun h0 => ?_
      exact no_three_zeros hx₀ h1 h2 h01 h02 h12 hρ0 hρ (nrm_ne _ _) le_rfl hn.1 hm.1 hm.2
        (nrm_u _ _) (nrm_v _ _) h0.symm
  exact arc_signs hx₀ h1 h2 h01 h02 h12 hρ0 hρ (sideN_ne P θ) hn.1 hlt (sideN_A P θ)
    (sideN_B P θ) hm hneg

/-- **Other corners are strictly inside the half-space of a side.** -/
theorem corner_neg {θ ψ : ℝ} (hθ : θ ∈ P.Θ) (hψ : ψ ∈ P.Θ) (h1' : ψ ≠ θ) (h2' : ψ ≠ nxt P.Θ θ)
    (h3' : ψ + 2 * π ≠ nxt P.Θ θ) : ⟪sideN P θ, cpt x₀ e₁ e₂ ρ ψ⟫ < 0 := by
  have hn := nxt_spec P.sub hθ
  have far := (side_signs hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ).1
  have hψs := P.sub ψ hψ
  rcases lt_or_gt_of_ne h1' with h | h
  · rw [← cpt_add_two_pi]
    refine far _ ⟨lt_of_le_of_ne (by linarith [hn.2.1, hψs.1]) (Ne.symm h3'), by linarith⟩
  · have := hn.2.2 ψ hψ h
    refine far _ ⟨lt_of_le_of_ne this (Ne.symm h2'), by linarith [hψs.2, (P.sub θ hθ).1]⟩

/-- The side after `θ`: it starts at `cpt (nxt θ)` and has `cpt θ` strictly inside. -/
theorem exists_next {θ : ℝ} (hθ : θ ∈ P.Θ) :
    ∃ θn ∈ P.Θ, cpt x₀ e₁ e₂ ρ θn = cpt x₀ e₁ e₂ ρ (nxt P.Θ θ) ∧
      ⟪sideN P θn, cpt x₀ e₁ e₂ ρ θ⟫ < 0 := by
  have hn := nxt_spec P.sub hθ
  have hlt := nxt_lt_two_pi_add P (by omega) hθ
  have hθs := P.sub θ hθ
  by_cases hb : nxt P.Θ θ < 2 * π
  · have hmem : nxt P.Θ θ ∈ P.Θ := (nxt_mem_or P θ).resolve_right hb.ne
    have hn' := nxt_spec P.sub hmem
    refine ⟨_, hmem, rfl, corner_neg hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hmem hθ hn.1.ne
      (by linarith [hn'.1]) fun he => ?_⟩
    -- `θ = 0` and the corners are `0, nxt 0`
    have hθ0 : θ = 0 := by linarith [hn'.2.1, hθs.1]
    subst hθ0
    refine absurd (card_le_two_of_sub P (x := 0) (y := nxt P.Θ 0) fun ψ hψ => ?_) (by omega)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (P.sub ψ hψ).1.lt_or_eq with hp | hp
    · right
      have := hn.2.2 ψ hψ hp
      rcases this.lt_or_eq with hq | hq
      · have := hn'.2.2 ψ hψ hq
        linarith [(P.sub ψ hψ).2]
      · exact hq.symm
    · left; exact hp.symm
  · have hb2 : nxt P.Θ θ = 2 * π := le_antisymm hn.2.1 (not_lt.mp hb)
    have hθ0 : θ ≠ 0 := by rintro rfl; linarith
    have hn0 := nxt_spec P.sub P.zero_mem
    refine ⟨0, P.zero_mem, by rw [hb2, cpt_two_pi], ?_⟩
    refine corner_neg hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 P.zero_mem hθ hθ0 (fun he => ?_)
      (by linarith [nxt_lt_two_pi_add P (by omega) P.zero_mem])
    refine absurd (card_le_two_of_sub P (x := 0) (y := θ) fun ψ hψ => ?_) (by omega)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (P.sub ψ hψ).1.lt_or_eq with hp | hp
    · right
      have := hn0.2.2 ψ hψ hp
      rw [← he] at this
      rcases this.lt_or_eq with hq | hq
      · have := hn.2.2 ψ hψ hq
        linarith [(P.sub ψ hψ).2]
      · exact hq.symm
    · left; exact hp.symm

/-- The side before `θ`: it ends at `cpt θ` and has `cpt (nxt θ)` strictly inside. -/
theorem exists_prev {θ : ℝ} (hθ : θ ∈ P.Θ) :
    ∃ θp ∈ P.Θ, cpt x₀ e₁ e₂ ρ (nxt P.Θ θp) = cpt x₀ e₁ e₂ ρ θ ∧
      ⟪sideN P θp, cpt x₀ e₁ e₂ ρ (nxt P.Θ θ)⟫ < 0 := by
  classical
  have hn := nxt_spec P.sub hθ
  have hθs := P.sub θ hθ
  have hn0 := nxt_spec P.sub P.zero_mem
  have hlt0 := nxt_lt_two_pi_add P (by omega) P.zero_mem
  by_cases hθ0 : θ = 0
  · subst hθ0
    set M := P.Θ.max' ⟨0, P.zero_mem⟩
    have hM : M ∈ P.Θ := Finset.max'_mem _ _
    have hMn : nxt P.Θ M = 2 * π := by
      have := nxt_spec P.sub hM
      rcases (nxt_mem_or P M) with h | h
      · exact absurd (Finset.le_max' _ _ h) (not_le.mpr this.1)
      · exact h
    have hmem : nxt P.Θ 0 ∈ P.Θ := (nxt_mem_or P 0).resolve_right (by linarith)
    refine ⟨M, hM, by rw [hMn, cpt_two_pi], ?_⟩
    refine corner_neg hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hM hmem (fun he => ?_)
      (by rw [hMn]; linarith) (by rw [hMn]; linarith [hn0.1])
    refine absurd (card_le_two_of_sub P (x := 0) (y := M) fun ψ hψ => ?_) (by omega)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (P.sub ψ hψ).1.lt_or_eq with hp | hp
    · right
      have := hn0.2.2 ψ hψ hp
      rw [he] at this
      exact le_antisymm (Finset.le_max' _ _ hψ) this
    · left; exact hp.symm
  · have hpos : 0 < θ := lt_of_le_of_ne hθs.1 (Ne.symm hθ0)
    have hne : (P.Θ.filter (· < θ)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨P.zero_mem, hpos⟩⟩
    set θp := (P.Θ.filter (· < θ)).max' hne
    have hθpm := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    have hθp : θp ∈ P.Θ := hθpm.1
    have hθplt : θp < θ := hθpm.2
    have hmax : ∀ ψ ∈ P.Θ, ψ < θ → ψ ≤ θp := fun ψ hψ h =>
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hψ, h⟩)
    have hnp := nxt_spec P.sub hθp
    have hnpθ : nxt P.Θ θp = θ := by
      have hle := hnp.2.2 θ hθ hθplt
      rcases hle.lt_or_eq with h | h
      · rcases nxt_mem_or P θp with hm | hm
        · exact absurd (hmax _ hm h) (not_le.mpr hnp.1)
        · linarith [hθs.2]
      · exact h
    refine ⟨θp, hθp, by rw [hnpθ], ?_⟩
    by_cases hb : nxt P.Θ θ < 2 * π
    · have hmem : nxt P.Θ θ ∈ P.Θ := (nxt_mem_or P θ).resolve_right hb.ne
      exact corner_neg hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθp hmem (by linarith [hn.1])
        (by rw [hnpθ]; exact hn.1.ne') (by rw [hnpθ]; linarith [hn.1])
    · have hb2 : nxt P.Θ θ = 2 * π := le_antisymm hn.2.1 (not_lt.mp hb)
      rw [hb2, cpt_two_pi]
      refine corner_neg hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθp P.zero_mem (fun he => ?_)
        (by rw [hnpθ]; exact hθ0 ∘ Eq.symm) (by rw [hnpθ]; linarith [hθs.2])
      refine absurd (card_le_two_of_sub P (x := 0) (y := θ) fun ψ hψ => ?_) (by omega)
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases lt_trichotomy ψ θ with h | h | h
      · left; exact le_antisymm (by rw [he]; exact hmax ψ hψ h) (P.sub ψ hψ).1
      · right; exact h
      · have := hn.2.2 ψ hψ h
        linarith [(P.sub ψ hψ).2]

/-- **Arc lemma.** A point of `closure I` on the plane of side `θ` is a nonnegative combination
of the two corners of side `θ`. -/
theorem on_side {θ : ℝ} (hθ : θ ∈ P.Θ) {p : Space} (hp0 : ⟪sideN P θ, p⟫ = 0)
    (hp : ∀ ψ ∈ P.Θ, ⟪sideN P ψ, p⟫ ≤ 0) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      p = α • cpt x₀ e₁ e₂ ρ θ + β • cpt x₀ e₁ e₂ ρ (nxt P.Θ θ) := by
  set A := cpt x₀ e₁ e₂ ρ θ
  set B := cpt x₀ e₁ e₂ ρ (nxt P.Θ θ)
  set n := sideN P θ
  have hn := nxt_spec P.sub hθ
  have hAB : A ≠ B := cpt_ne h1 h2 h12 hρ0 hρ hn.1 (nxt_lt_two_pi_add P (by omega) hθ)
  have hcρ : cos ρ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hρ⟩).ne'
  have hx₀c : ∀ φ, ⟪x₀, cpt x₀ e₁ e₂ ρ φ⟫ = cos ρ := by
    intro φ
    rw [inner_cpt, real_inner_self_eq_norm_sq, hx₀, h01, h02]; ring
  have nA : ⟪n, A⟫ = 0 := sideN_A P θ
  have nB : ⟪n, B⟫ = 0 := sideN_B P θ
  have hind : LinearIndependent ℝ ![A, B, n] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
    have hg2 : g 2 = 0 := by
      have := congrArg (fun v => ⟪n, v⟫) hg
      simp only [inner_add_right, inner_smul_right, inner_zero_right, nA, nB] at this
      have hnn : ⟪n, n⟫ ≠ 0 := inner_self_ne_zero.mpr (sideN_ne P θ)
      have : g 2 * ⟪n, n⟫ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hnn
    rw [hg2, zero_smul, add_zero] at hg
    have hg1 : g 1 = -g 0 := by
      have := congrArg (fun v => ⟪x₀, v⟫) hg
      simp only [inner_add_right, inner_smul_right, inner_zero_right, A, B, hx₀c] at this
      have : (g 0 + g 1) * cos ρ = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hcρ]
    rw [hg1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hg
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hAB)
    intro i
    fin_cases i
    · exact hg0
    · show g 1 = 0; rw [hg1, hg0, neg_zero]
    · exact hg2
  have htop := hind.span_eq_top_of_card_eq_finrank' (by simp)
  have hpm : p ∈ Submodule.span ℝ (Set.range ![A, B, n]) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hpm
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
  have hc2 : c 2 = 0 := by
    have := congrArg (fun v => ⟪n, v⟫) hc
    simp only [inner_add_right, inner_smul_right, nA, nB, hp0] at this
    have hnn : ⟪n, n⟫ ≠ 0 := inner_self_ne_zero.mpr (sideN_ne P θ)
    have : c 2 * ⟪n, n⟫ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hnn
  rw [hc2, zero_smul, add_zero] at hc
  obtain ⟨θp, hθp, eA, hpB⟩ := exists_prev hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ
  obtain ⟨θn, hθn, eB, hnA⟩ := exists_next hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ
  have hβ : 0 ≤ c 1 := by
    have h := hp θp hθp
    rw [← hc, inner_add_right, inner_smul_right, inner_smul_right, show A =
      cpt x₀ e₁ e₂ ρ (nxt P.Θ θp) from eA.symm, sideN_B, mul_zero, zero_add] at h
    by_contra hneg
    push Not at hneg
    have : 0 < c 1 * ⟪sideN P θp, B⟫ := mul_pos_of_neg_of_neg hneg hpB
    linarith
  have hα : 0 ≤ c 0 := by
    have h := hp θn hθn
    rw [← hc, inner_add_right, inner_smul_right, inner_smul_right, show B =
      cpt x₀ e₁ e₂ ρ θn from eB.symm, sideN_A, mul_zero, add_zero] at h
    by_contra hneg
    push Not at hneg
    have : 0 < c 0 * ⟪sideN P θn, A⟫ := mul_pos_of_neg_of_neg hneg hnA
    linarith
  exact ⟨c 0, c 1, hα, hβ, hc.symm⟩

/-- **The side point.** A unit point of `closure I` on the plane of side `θ` is the point `τ` of
the flat side `S_θ`, for some `τ ∈ [0, 1]`. -/
theorem on_side_coords {θ : ℝ} (hθ : θ ∈ P.Θ) {p : Space} (hpu : ‖p‖ = 1)
    (hp0 : ⟪sideN P θ, p⟫ = 0) (hp : ∀ ψ ∈ P.Θ, ⟪sideN P ψ, p⟫ ≤ 0) :
    ∃ τ ∈ Icc (0 : ℝ) 1, OnTri Z (P.T θ) p (sa P θ τ) (sb P θ τ) := by
  obtain ⟨α, β, hα, hβ, hpe⟩ := on_side hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ hp0 hp
  obtain ⟨a0, b0, ab0, e0⟩ := P.on₀ θ hθ
  obtain ⟨a1, b1, ab1, e1⟩ := P.on₁ θ hθ
  set B0 := Bary Z (P.T θ) (P.a₀ θ) (P.b₀ θ)
  set B1 := Bary Z (P.T θ) (P.a₁ θ) (P.b₁ θ)
  set u := α * ‖B0‖⁻¹
  set v := β * ‖B1‖⁻¹
  have hu : 0 ≤ u := mul_nonneg hα (inv_nonneg.mpr (norm_nonneg _))
  have hv : 0 ≤ v := mul_nonneg hβ (inv_nonneg.mpr (norm_nonneg _))
  have hp' : p = u • B0 + v • B1 := by
    rw [hpe, e0, e1, smul_smul, smul_smul]
  have huv : 0 < u + v := by
    rcases (add_nonneg hu hv).lt_or_eq with h | h
    · exact h
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      rw [hp', hu0, hv0, zero_smul, zero_smul, add_zero, norm_zero] at hpu
      exact absurd hpu zero_ne_one
  set τ := v / (u + v)
  have hτ0 : 0 ≤ τ := div_nonneg hv huv.le
  have hτ1 : τ ≤ 1 := (div_le_one huv).mpr (by linarith)
  have hB : Bary Z (P.T θ) (sa P θ τ) (sb P θ τ) = (1 - τ) • B0 + τ • B1 := by
    simp only [B0, B1, Bary, bary, sa, sb]
    module
  have hpB : p = (u + v) • Bary Z (P.T θ) (sa P θ τ) (sb P θ τ) := by
    rw [hB, hp', smul_add, smul_smul, smul_smul]
    congr 2
    · simp only [τ]; field_simp; ring
    · simp only [τ]; field_simp
  have hn : ‖Bary Z (P.T θ) (sa P θ τ) (sb P θ τ)‖ = (u + v)⁻¹ := by
    have := congrArg norm hpB
    rw [hpu, norm_smul, Real.norm_eq_abs, abs_of_pos huv] at this
    field_simp
    linarith
  refine ⟨τ, ⟨hτ0, hτ1⟩, ?_, ?_, ?_, ?_⟩
  · simp only [sa]; nlinarith
  · simp only [sb]; nlinarith
  · simp only [sa, sb]; nlinarith
  · rw [hn, inv_inv]; exact hpB

/-- The middle of the near arc of side `θ` is interior to `T_θ`, and positive for `N_θ`. -/
theorem arc_mid_interior {θ : ℝ} (hθ : θ ∈ P.Θ) :
    ∃ a b, 0 < a ∧ 0 < b ∧ a + b < 1 ∧
      OnTri Z (P.T θ) (cpt x₀ e₁ e₂ ρ ((θ + nxt P.Θ θ) / 2)) a b ∧
      0 < ⟪sideN P θ, cpt x₀ e₁ e₂ ρ ((θ + nxt P.Θ θ) / 2)⟫ := by
  have hn := nxt_spec P.sub hθ
  have hθs := P.sub θ hθ
  set φ := (θ + nxt P.Θ θ) / 2
  have hφ : φ ∈ Ioo θ (nxt P.Θ θ) := ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩
  obtain ⟨a, b, hab⟩ := P.arc θ hθ φ ⟨hφ.1.le, hφ.2.le⟩
  have hne : ¬ (a = 0 ∨ b = 0 ∨ a + b = 1) := by
    intro he
    have hc : φ ∈ crossSet Z x₀ e₁ e₂ ρ :=
      ⟨⟨by linarith [hφ.1, hθs.1], by linarith [hφ.2, hn.2.1]⟩,
        ⟨P.T θ, P.T_mem θ hθ, a, b, hab, he⟩⟩
    have := hn.2.2 φ (P.cross hc) hφ.1
    linarith [hφ.2]
  push Not at hne
  refine ⟨a, b, lt_of_le_of_ne hab.1 (Ne.symm hne.1), lt_of_le_of_ne hab.2.1 (Ne.symm hne.2.1),
    lt_of_le_of_ne hab.2.2.1 hne.2.2, hab, ?_⟩
  exact (side_signs hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ).2 φ hφ

/-- **A side along an edge has its triangle outside `I`.** -/
theorem along_pos {θ : ℝ} (hθ : θ ∈ P.Θ) (hal : Along P θ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < 1) : 0 < ⟪sideN P θ, Bary Z (P.T θ) a b⟫ := by
  set n := sideN P θ
  have hL : ∀ a b, ⟪n, Bary Z (P.T θ) a b⟫ = ⟪n, Z (P.T θ).1⟫ +
      a * (⟪n, Z (P.T θ).2.1⟫ - ⟪n, Z (P.T θ).1⟫) +
        b * (⟪n, Z (P.T θ).2.2⟫ - ⟪n, Z (P.T θ).1⟫) := by
    intro a b
    simp only [Bary, bary, inner_add_right, inner_smul_right, inner_sub_right]
  set nx := ⟪n, Z (P.T θ).1⟫
  set ny := ⟪n, Z (P.T θ).2.1⟫
  set nw := ⟪n, Z (P.T θ).2.2⟫
  have zero_of : ∀ {φ a b}, OnTri Z (P.T θ) (cpt x₀ e₁ e₂ ρ φ) a b →
      ⟪n, cpt x₀ e₁ e₂ ρ φ⟫ = 0 → ⟪n, Bary Z (P.T θ) a b⟫ = 0 := by
    intro φ a b h hz
    have hu := norm_cpt hx₀ h1 h2 h01 h02 h12 ρ φ
    rw [h.2.2.2, inner_smul_right] at hz
    have hB : Bary Z (P.T θ) a b ≠ 0 := by
      intro h0
      rw [h.2.2.2, h0, smul_zero, norm_zero] at hu
      exact zero_ne_one hu
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hB))
  have L0 := zero_of (P.on₀ θ hθ) (sideN_A P θ)
  have L1 := zero_of (P.on₁ θ hθ) (sideN_B P θ)
  rw [hL] at L0 L1
  have hdist : ¬ (P.a₀ θ = P.a₁ θ ∧ P.b₀ θ = P.b₁ θ) := by
    rintro ⟨ea, eb⟩
    have hn := nxt_spec P.sub hθ
    apply cpt_ne h1 h2 h12 hρ0 hρ hn.1 (nxt_lt_two_pi_add P (by omega) hθ)
    rw [(P.on₀ θ hθ).2.2.2, (P.on₁ θ hθ).2.2.2, ea, eb]
  obtain ⟨am, bm, ham, hbm, habm, hm, hpos⟩ := arc_mid_interior hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ
  have Lm : 0 < ⟪n, Bary Z (P.T θ) am bm⟫ := by
    rw [hm.2.2.2, inner_smul_right] at hpos
    exact pos_of_mul_pos_right hpos (inv_nonneg.mpr (norm_nonneg _))
  rw [hL] at Lm ⊢
  rcases hal with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0] at L0; rw [e1] at L1
    have hne : P.a₀ θ - P.a₁ θ ≠ 0 := fun h => hdist ⟨by linarith, by rw [e0, e1]⟩
    have hyx : ny - nx = 0 := (mul_eq_zero.mp (by linear_combination L0 - L1 :
      (P.a₀ θ - P.a₁ θ) * (ny - nx) = 0)).resolve_left hne
    have hx : nx = 0 := by linear_combination L0 - P.a₀ θ * hyx
    have hy : ny = 0 := by linarith
    have hw : 0 < nw := by
      rw [hx, hy] at Lm
      have : 0 < bm * nw := by linarith
      exact pos_of_mul_pos_right this hbm.le
    rw [hx, hy]; nlinarith
  · rw [e0] at L0; rw [e1] at L1
    have hne : P.b₀ θ - P.b₁ θ ≠ 0 := fun h => hdist ⟨by rw [e0, e1], by linarith⟩
    have hwx : nw - nx = 0 := (mul_eq_zero.mp (by linear_combination L0 - L1 :
      (P.b₀ θ - P.b₁ θ) * (nw - nx) = 0)).resolve_left hne
    have hx : nx = 0 := by linear_combination L0 - P.b₀ θ * hwx
    have hw : nw = 0 := by linarith
    have hy : 0 < ny := by
      rw [hx, hw] at Lm
      have : 0 < am * ny := by linarith
      exact pos_of_mul_pos_right this ham.le
    rw [hx, hw]; nlinarith
  · have hne : P.a₀ θ - P.a₁ θ ≠ 0 := fun h => hdist ⟨by linarith, by linarith⟩
    have L0' : nw + P.a₀ θ * (ny - nw) = 0 := by
      linear_combination L0 - (nw - nx) * e0
    have L1' : nw + P.a₁ θ * (ny - nw) = 0 := by
      linear_combination L1 - (nw - nx) * e1
    have hyw : ny - nw = 0 := (mul_eq_zero.mp (by linear_combination L0' - L1' :
      (P.a₀ θ - P.a₁ θ) * (ny - nw) = 0)).resolve_left hne
    have hw : nw = 0 := by linear_combination L0' - P.a₀ θ * hyw
    have hy : ny = 0 := by linarith
    have hx : 0 < nx := by
      rw [hw, hy, show nx + am * (0 - nx) + bm * (0 - nx) = (1 - am - bm) * nx by ring] at Lm
      exact pos_of_mul_pos_right Lm (by linarith)
    rw [hw, hy]; nlinarith

end Signs

/-! ## 3. Planar areas -/

/-- **One-sided strip.** The points on the negative side of an affine function `L` vanishing at
`σ₀ ≠ σ₁` and within `b` of the segment `[σ₀, σ₁]` have area at most `b (|σ₁ − σ₀| + 2b)`. -/
theorem strip_vol {σ₀ σ₁ : ℂ} (hσ : σ₀ ≠ σ₁) {L : ℂ → ℝ} {pL qL rL : ℝ}
    (hL : ∀ z, L z = pL * z.re + qL * z.im + rL) (h0 : L σ₀ = 0) (h1 : L σ₁ = 0) {b : ℝ}
    (hb : 0 ≤ b) :
    volume {z | L z < 0 ∧ ∃ τ ∈ Icc (0 : ℝ) 1, ‖z - (σ₀ + (τ : ℂ) * (σ₁ - σ₀))‖ < b} ≤
      ENNReal.ofReal (b * (‖σ₁ - σ₀‖ + 2 * b)) := by
  set d := σ₁ - σ₀
  set ℓ := ‖d‖
  have hℓ : 0 < ℓ := norm_pos_iff.mpr (sub_ne_zero.mpr hσ.symm)
  set u : ℂ := d / (ℓ : ℂ)
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hdu : d = (ℓ : ℂ) * u := by simp only [u]; field_simp
  have hu1 : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ, ℓ]
    exact div_self hℓ.ne'
  have huc : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]; norm_num
  -- `L` along the frame `σ₀ + u w`
  set Q := -pL * u.im + qL * u.re
  have hM : ∀ w : ℂ, L (σ₀ + u * w) = (pL * u.re + qL * u.im) * w.re + Q * w.im := by
    intro w
    have e := hL (σ₀ + u * w)
    have e0 := hL σ₀
    rw [h0] at e0
    rw [e]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Q]
    linear_combination (-1 : ℝ) * e0
  have hP : pL * u.re + qL * u.im = 0 := by
    have e := hM (ℓ : ℂ)
    rw [mul_comm u, ← hdu, show σ₀ + d = σ₁ by simp [d], h1] at e
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right hℓ.ne'
  set J : Set ℝ := if 0 ≤ Q then Ioo (-b) 0 else Ioo 0 b
  have hJ : volume J = ENNReal.ofReal b := by
    simp only [J]; split_ifs <;> simp [Real.volume_Ioo]
  set Box : Set ℂ := {w | w.re ∈ Ioo (-b) (ℓ + b) ∧ w.im ∈ J}
  have hBox : volume Box = ENNReal.ofReal (ℓ + 2 * b) * ENNReal.ofReal b := by
    have hm : MeasurableSet (Ioo (-b) (ℓ + b) ×ˢ J) := by
      simp only [J]; split_ifs <;> exact measurableSet_Ioo.prod measurableSet_Ioo
    have e : Box = Complex.measurableEquivRealProd ⁻¹' (Ioo (-b) (ℓ + b) ×ˢ J) := by
      ext w; simp [Box]
    rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, hJ]
    congr 2; ring
  set f : ℂ → ℂ := fun w => σ₀ + u * w
  have hf : LipschitzOnWith 1 f Box := by
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_)
    simp only [f, dist_eq_norm, NNReal.coe_one, one_mul]
    rw [show σ₀ + u * x - (σ₀ + u * y) = u * (x - y) by ring, norm_mul, hu1, one_mul]
  have hsub : {z | L z < 0 ∧ ∃ τ ∈ Icc (0 : ℝ) 1, ‖z - (σ₀ + (τ : ℂ) * (σ₁ - σ₀))‖ < b} ⊆
      f '' Box := by
    rintro z ⟨hLz, τ, hτ, hzτ⟩
    set w := conj u * (z - σ₀)
    have hfw : f w = z := by
      simp only [f, w]
      rw [← mul_assoc, huc, one_mul]; ring
    refine ⟨w, ?_, hfw⟩
    have hz : z = σ₀ + u * w := hfw.symm
    have hn : ‖w - ((τ * ℓ : ℝ) : ℂ)‖ < b := by
      have : z - (σ₀ + (τ : ℂ) * (σ₁ - σ₀)) = u * (w - ((τ * ℓ : ℝ) : ℂ)) := by
        rw [show σ₁ - σ₀ = d from rfl, hdu, hz]; push_cast; ring
      rw [this, norm_mul, hu1, one_mul] at hzτ
      exact hzτ
    have hre := (Complex.abs_re_le_norm (w - ((τ * ℓ : ℝ) : ℂ))).trans_lt hn
    have him := (Complex.abs_im_le_norm (w - ((τ * ℓ : ℝ) : ℂ))).trans_lt hn
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at hre him
    rw [abs_lt] at hre him
    have hLw : Q * w.im < 0 := by
      have := hM w; rw [hP, zero_mul, zero_add, ← hz] at this; linarith
    refine ⟨⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩, ?_⟩
    simp only [J]
    split_ifs with hQ
    · have : w.im < 0 := by
        by_contra hc; push Not at hc; nlinarith
      exact ⟨him.1, this⟩
    · have : 0 < w.im := by
        by_contra hc; push Not at hc; push Not at hQ; nlinarith
      exact ⟨this, him.2⟩
  calc volume _ ≤ volume (f '' Box) := measure_mono hsub
    _ ≤ ((1 : NNReal) : ENNReal) ^ 2 * volume Box := vol_image_le_lip hf
    _ = ENNReal.ofReal (b * (ℓ + 2 * b)) := by
        rw [ENNReal.coe_one, one_pow, one_mul, hBox, ← ENNReal.ofReal_mul (by positivity),
          mul_comm]

/-! ## 4. Edges of a triangle in coordinates -/

/-- The three edge functions of the coordinate triangle: `b`, `a`, `1 − a − b`. -/
def lam (ℓ : Fin 3) (a b : ℝ) : ℝ := (![b, a, 1 - a - b] : Fin 3 → ℝ) ℓ

/-- The coordinate along edge `ℓ` in the reordered triangle `ptri ℓ t`. -/
def mu (ℓ : Fin 3) (a b : ℝ) : ℝ := (![a, b, b] : Fin 3 → ℝ) ℓ

/-- The reordering of `t` putting the two vertices of edge `ℓ` first. -/
def ptri {ι : Type*} (ℓ : Fin 3) (t : ι × ι × ι) : ι × ι × ι :=
  (![(t.1, t.2.1, t.2.2), (t.1, t.2.2, t.2.1), (t.2.1, t.2.2, t.1)] : Fin 3 → ι × ι × ι) ℓ

theorem lam_nonneg (ℓ : Fin 3) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    0 ≤ lam ℓ a b := by
  fin_cases ℓ <;> simp [lam] <;> linarith

theorem lam_affine (ℓ : Fin 3) (a b a' b' τ : ℝ) :
    lam ℓ ((1 - τ) * a + τ * a') ((1 - τ) * b + τ * b') =
      (1 - τ) * lam ℓ a b + τ * lam ℓ a' b' := by
  fin_cases ℓ <;> (simp [lam]; try ring)

theorem exists_lam_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : ¬ (0 < a ∧ 0 < b ∧ a + b < 1)) : ∃ ℓ : Fin 3, lam ℓ a b = 0 := by
  by_cases h0 : b = 0
  · exact ⟨0, by simp [lam, h0]⟩
  by_cases h1 : a = 0
  · exact ⟨1, by simp [lam, h1]⟩
  refine ⟨2, ?_⟩
  simp only [lam, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  by_contra h2
  exact h ⟨lt_of_le_of_ne ha (Ne.symm h1), lt_of_le_of_ne hb (Ne.symm h0),
    lt_of_le_of_ne hab (fun e => h2 (by linarith))⟩

theorem flat_ge_lam (ℓ : Fin 3) {s : ℝ} (hs : 0 < s) (a b a' b' : ℝ) :
    s * (√3 / 2) * |lam ℓ a b - lam ℓ a' b'| ≤ ‖flatPos s a b - flatPos s a' b'‖ := by
  rw [norm_flatPos_sub]
  fin_cases ℓ
  · have := flat_ge_b s (a - a') (b - b'); rw [abs_of_pos hs] at this
    simpa [lam] using this
  · have := flat_ge_a s (a - a') (b - b'); rw [abs_of_pos hs] at this
    simpa [lam] using this
  · have := flat_ge_ab s (a - a') (b - b'); rw [abs_of_pos hs] at this
    simp only [lam, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show 1 - a - b - (1 - a' - b') = -((a - a') + (b - b')) by ring, abs_neg]
    exact this

theorem onTri_ptri {ι : Type*} {V : ι → Space} (ℓ : Fin 3) {t : ι × ι × ι} {q : Space} {a b : ℝ}
    (h : OnTri V t q a b) : OnTri V (ptri ℓ t) q (mu ℓ a b) (lam ℓ a b) := by
  obtain ⟨x, y, w⟩ := t
  fin_cases ℓ
  · simpa [ptri, mu, lam] using h
  · simpa [ptri, mu, lam] using onTri_swap23 h
  · simpa [ptri, mu, lam] using onTri_swap23 (onTri_swap12 h)

theorem region_of_ptri {ι : Type*} {V : ι → Space} (ℓ : Fin 3) {t : ι × ι × ι} {q : Space}
    {a b : ℝ} (h : OnTri V (ptri ℓ t) q a b) : q ∈ region V t := by
  obtain ⟨x, y, w⟩ := t
  fin_cases ℓ
  · exact ⟨a, b, by simpa [ptri] using h⟩
  · exact ⟨b, a, onTri_swap23 (by simpa [ptri] using h)⟩
  · exact ⟨_, _, onTri_swap12 (onTri_swap23 (by simpa [ptri] using h))⟩

theorem strict_ptri {ι : Type*} {Z : ι → Space} (ℓ : Fin 3) {t : ι × ι × ι}
    (h : strictExposedTriple Z t.1 t.2.1 t.2.2) :
    strictExposedTriple Z (ptri ℓ t).1 (ptri ℓ t).2.1 (ptri ℓ t).2.2 := by
  obtain ⟨x, y, w⟩ := t
  fin_cases ℓ
  · simpa [ptri] using h
  · simpa [ptri] using strict_swap23 h
  · simpa [ptri] using strict_swap23 (strict_swap12 h)

theorem onTri_vertex0 {ι : Type*} {V : ι → Space} (hV : ∀ i, ‖V i‖ = 1) {t : ι × ι × ι}
    {q : Space} (h : OnTri V t q 0 0) : q = V t.1 := by
  rw [h.2.2.2]; simp [Bary, bary, hV]

theorem onTri_vertex1 {ι : Type*} {V : ι → Space} (hV : ∀ i, ‖V i‖ = 1) {t : ι × ι × ι}
    {q : Space} (h : OnTri V t q 1 0) : q = V t.2.1 := by
  rw [h.2.2.2]; simp [Bary, bary, hV]

theorem onTri_vertex2 {ι : Type*} {V : ι → Space} (hV : ∀ i, ‖V i‖ = 1) {t : ι × ι × ι}
    {q : Space} (h : OnTri V t q 0 1) : q = V t.2.2 := by
  rw [h.2.2.2]; simp [Bary, bary, hV]

/-- Reordering of a triangle preserves its region. -/
theorem region_of_perm {ι : Type*} {V : ι → Space} {i j k x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hx : x = i ∨ x = j ∨ x = k) (hy : y = i ∨ y = j ∨ y = k)
    (hz : z = i ∨ z = j ∨ z = k) {q : Space} (h : q ∈ region V (x, y, z)) :
    q ∈ region V (i, j, k) := by
  obtain ⟨ψ, -, hf, -⟩ := permPlaced_of_mem (V := V) 1 hxy hyz hxz hx hy hz
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨a₀, b₀, h0, -⟩ := hf q a b hab
  exact ⟨a₀, b₀, h0⟩

variable {N : ℕ}

/-- The finite set of special points: the vertices and the corners of `P`. -/
def Qpts (Z : Fin N → Space) {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) :
    Finset Space :=
  Finset.univ.image Z ∪ P.Θ.image (cpt x₀ e₁ e₂ ρ) ∪
    P.Θ.image (fun θ => cpt x₀ e₁ e₂ ρ (nxt P.Θ θ))

/-- The point `τ` of side `θ`. -/
def sidePt {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
    (θ τ : ℝ) : Space :=
  ptT Z (P.T θ) (sa P θ τ) (sb P θ τ)

section Edge

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

omit hZ hinj hpos hN in
theorem vertex_mem_Qpts {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (m : Fin N) :
    Z m ∈ Qpts Z P :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

omit hZ hinj hpos hN in
theorem corner0_mem_Qpts {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) {θ : ℝ}
    (hθ : θ ∈ P.Θ) : cpt x₀ e₁ e₂ ρ θ ∈ Qpts Z P :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hθ))

omit hZ hinj hpos hN in
theorem corner1_mem_Qpts {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) {θ : ℝ}
    (hθ : θ ∈ P.Θ) : cpt x₀ e₁ e₂ ρ (nxt P.Θ θ) ∈ Qpts Z P :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem (fun θ => cpt x₀ e₁ e₂ ρ (nxt P.Θ θ)) hθ)

omit hZ hinj hpos hN in
/-- A point of an edge `uv` lies in every triangle of `𝒯` containing `u` and `v`. -/
theorem edge_in_region {u v w : Fin N} {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z)
    (hu : u = T.1 ∨ u = T.2.1 ∨ u = T.2.2) (hv : v = T.1 ∨ v = T.2.1 ∨ v = T.2.2) (huv : u ≠ v)
    {q : Space} {c : ℝ} (hq : OnTri Z (u, v, w) q c 0) : q ∈ region Z T := by
  obtain ⟨x, y, z⟩ := T
  obtain ⟨hxy, hyz, -⟩ := mem_surfTri.mp hT
  have hxy' : x ≠ y := hxy.ne
  have hyz' : y ≠ z := hyz.ne
  have hxz' : x ≠ z := (hxy.trans hyz).ne
  simp only at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact region_of_perm hxy' hyz' hxz' (by simp) (by simp) (by simp) ⟨c, 0, onTri_edge_swap hq⟩
  · exact region_of_perm hxz' hyz'.symm hxy' (by simp) (by simp) (by simp)
      ⟨c, 0, onTri_edge_swap hq⟩
  · exact region_of_perm hxy'.symm hxz' hyz' (by simp) (by simp) (by simp)
      ⟨c, 0, onTri_edge_swap hq⟩
  · exact absurd rfl huv
  · exact region_of_perm hyz' hxz'.symm hxy'.symm (by simp) (by simp) (by simp)
      ⟨c, 0, onTri_edge_swap hq⟩
  · exact region_of_perm hxz'.symm hxy' hyz'.symm (by simp) (by simp) (by simp)
      ⟨c, 0, onTri_edge_swap hq⟩
  · exact region_of_perm hyz'.symm hxy'.symm hxz'.symm (by simp) (by simp) (by simp)
      ⟨c, 0, onTri_edge_swap hq⟩
  · exact absurd rfl huv

omit hZ hinj hpos hN in
theorem onTri_sidePt {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) {θ : ℝ}
    (hθ : θ ∈ P.Θ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    OnTri Z (P.T θ) (sidePt P θ τ) (sa P θ τ) (sb P θ τ) := by
  obtain ⟨a0, b0, ab0, -⟩ := P.on₀ θ hθ
  obtain ⟨a1, b1, ab1, -⟩ := P.on₁ θ hθ
  have := hτ.1; have := hτ.2
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp only [sa]; nlinarith
  · simp only [sb]; nlinarith
  · simp only [sa, sb]; nlinarith

omit hZ hinj hpos hN in
theorem sidePt_zero {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) {θ : ℝ}
    (hθ : θ ∈ P.Θ) : sidePt P θ 0 = cpt x₀ e₁ e₂ ρ θ := by
  rw [(P.on₀ θ hθ).2.2.2]; simp [sidePt, ptT, sa, sb]

omit hZ hinj hpos hN in
theorem sidePt_one {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) {θ : ℝ}
    (hθ : θ ∈ P.Θ) : sidePt P θ 1 = cpt x₀ e₁ e₂ ρ (nxt P.Θ θ) := by
  rw [(P.on₁ θ hθ).2.2.2]; simp [sidePt, ptT, sa, sb]

omit hZ hinj hpos hN in
theorem along_of_lam {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) {θ : ℝ} (ℓ : Fin 3)
    (h0 : lam ℓ (P.a₀ θ) (P.b₀ θ) = 0) (h1 : lam ℓ (P.a₁ θ) (P.b₁ θ) = 0) : Along P θ := by
  fin_cases ℓ
  · exact Or.inl ⟨by simpa [lam] using h0, by simpa [lam] using h1⟩
  · exact Or.inr (Or.inl ⟨by simpa [lam] using h0, by simpa [lam] using h1⟩)
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · have := h0; simp [lam] at this; linarith
    · have := h1; simp [lam] at this; linarith

/-- A point of an edge `ℓ` of `t`, in the reordered triangle `ptri ℓ t`, is a vertex or lies on
the open edge. Then every triangle of `𝒯` through it contains the whole edge. -/
theorem edge_point_cases {t T : Fin N × Fin N × Fin N} (ht : t ∈ surfTri Z) (hT : T ∈ surfTri Z)
    (ℓ : Fin 3) {q : Space} {a b : ℝ} (hq : OnTri Z t q a b) (hl : lam ℓ a b = 0)
    (hqT : q ∈ region Z T) :
    (∃ m, q = Z m) ∨ ∀ q' a' b', OnTri Z t q' a' b' → lam ℓ a' b' = 0 → q' ∈ region Z T := by
  have hst := strict_ptri ℓ (mem_surfTri.mp ht).2.2
  have hq' := onTri_ptri ℓ hq
  rw [hl] at hq'
  generalize hpt : ptri ℓ t = t' at hst hq'
  obtain ⟨u, v, w⟩ := t'
  have hc0 := hq'.1
  have hc1 : mu ℓ a b ≤ 1 := by have := hq'.2.2.1; linarith
  rcases hc0.lt_or_eq with hc0 | hc0
  · rcases hc1.lt_or_eq with hc1 | hc1
    · right
      obtain ⟨a', b', hab'⟩ := hqT
      obtain ⟨hu, hv⟩ := generic_edge_int hZ hinj hpos (has4_fin hN) hst
        (mem_surfTri.mp hT).2.2 hq' hc0 hc1 hab'
      intro q' a'' b'' hq'' hl''
      have h2 := onTri_ptri ℓ hq''
      rw [hl'', hpt] at h2
      exact edge_in_region hT (by simpa using hu) (by simpa using hv) hst.1 h2
    · left; exact ⟨v, by rw [hc1] at hq'; exact onTri_vertex1 hZ hq'⟩
  · left; exact ⟨u, by rw [← hc0] at hq'; exact onTri_vertex0 hZ hq'⟩

/-- **A side point in another triangle** is a special point, or the side lies along an edge
contained in that triangle. -/
theorem side_meet {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) {θ : ℝ} (hθ : θ ∈ P.Θ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z)
    (hne : P.T θ ≠ T) (hq : sidePt P θ τ ∈ region Z T) :
    sidePt P θ τ ∈ Qpts Z P ∨ (Along P θ ∧ ∀ τ' ∈ Icc (0 : ℝ) 1, sidePt P θ τ' ∈ region Z T) := by
  have hon := onTri_sidePt P hθ hτ
  have hTθ := P.T_mem θ hθ
  have hni : ¬ (0 < sa P θ τ ∧ 0 < sb P θ τ ∧ sa P θ τ + sb P θ τ < 1) := by
    rintro ⟨h1, h2, h3⟩
    obtain ⟨a', b', hab'⟩ := hq
    exact hne (surfTri_int hZ hinj hpos hN hTθ T hT hon h1 h2 h3 hab').symm
  obtain ⟨ℓ, hl⟩ := exists_lam_zero hon.1 hon.2.1 hon.2.2.1 hni
  rcases hτ.1.lt_or_eq with hτ0 | hτ0
  · rcases hτ.2.lt_or_eq with hτ1 | hτ1
    · obtain ⟨a0, b0, ab0, -⟩ := P.on₀ θ hθ
      obtain ⟨a1, b1, ab1, -⟩ := P.on₁ θ hθ
      have l0 := lam_nonneg ℓ a0 b0 ab0
      have l1 := lam_nonneg ℓ a1 b1 ab1
      have hl' := hl
      simp only [sa, sb] at hl'
      rw [lam_affine] at hl'
      have e0 : lam ℓ (P.a₀ θ) (P.b₀ θ) = 0 := by nlinarith
      have e1 : lam ℓ (P.a₁ θ) (P.b₁ θ) = 0 := by nlinarith
      have hal := along_of_lam P ℓ e0 e1
      rcases edge_point_cases hZ hinj hpos hN hTθ hT ℓ hon hl hq with ⟨m, hm⟩ | hall
      · left; rw [hm]; exact vertex_mem_Qpts P m
      · right
        refine ⟨hal, fun τ' hτ' => hall _ _ _ (onTri_sidePt P hθ hτ') ?_⟩
        simp only [sa, sb]; rw [lam_affine, e0, e1]; ring
    · left; rw [hτ1, sidePt_one P hθ]; exact corner1_mem_Qpts P hθ
  · left; rw [← hτ0, sidePt_zero P hθ]; exact corner0_mem_Qpts P hθ

end Edge

/-! ## 5. Exit through a side, in a chart -/

section Exit

variable {Z : Fin N → Space} {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (P : PolyData Z x₀ e₁ e₂ ρ) (h3 : 3 ≤ P.Θ.card)
include hx₀ h1 h2 h01 h02 h12 hρ0 hρ h3

/-- **Exit lemma.** In a chart `pos` with a continuous lift `U` (`U w` is a positive multiple of
the point at chart position `w`), the chart segment from `z ∈ I` to `Y ∉ I` leaves `I` through
a point of a side, no farther from `z` than `Y`. -/
theorem exit_chart {Dom : Set Space} {pos : Space → ℂ} {D : ℝ} {z Y : Space} (U : ℂ → Space)
    (hUc : Continuous U)
    (hU : ∀ w, ‖w - pos z‖ < D → U w ≠ 0 ∧ ‖U w‖⁻¹ • U w ∈ Dom ∧ pos (‖U w‖⁻¹ • U w) = w)
    {cz cY : ℝ} (hcz : 0 < cz) (hUz : U (pos z) = cz • z) (hcY : 0 < cY)
    (hUY : U (pos Y) = cY • Y) (hz : z ∈ Inside P) (hY : Y ∉ Inside P)
    (hYD : ‖pos Y - pos z‖ < D) :
    ∃ θ ∈ P.Θ, ∃ τ ∈ Icc (0 : ℝ) 1, ∃ q ∈ Dom, OnTri Z (P.T θ) q (sa P θ τ) (sb P θ τ) ∧
      ‖pos q - pos z‖ ≤ ‖pos Y - pos z‖ := by
  have hne : P.Θ.Nonempty := ⟨0, P.zero_mem⟩
  set γ : ℝ → ℂ := fun t => pos z + (t : ℂ) * (pos Y - pos z)
  have hγc : Continuous γ := by fun_prop
  set g : ℝ → ℝ := fun t => P.Θ.sup' hne (fun θ => ⟪sideN P θ, U (γ t)⟫)
  have hg : Continuous g :=
    Continuous.finset_sup'_apply hne fun θ _ => continuous_const.inner (hUc.comp hγc)
  have hγ0 : γ 0 = pos z := by simp [γ]
  have hγ1 : γ 1 = pos Y := by simp [γ]
  have g0 : g 0 < 0 := by
    simp only [g, hγ0, hUz]
    refine (Finset.sup'_lt_iff hne).mpr fun θ hθ => ?_
    rw [inner_smul_right]
    exact mul_neg_of_pos_of_neg hcz (hz θ hθ)
  have g1 : 0 ≤ g 1 := by
    simp only [g, hγ1, hUY]
    simp only [Inside, Set.mem_setOf_eq, not_forall, not_lt] at hY
    obtain ⟨θ, hθ, hle⟩ := hY
    refine Finset.le_sup'_of_le _ hθ ?_
    rw [inner_smul_right]
    exact mul_nonneg hcY.le hle
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg.continuousOn ⟨g0.le, g1⟩
  have hγt : ‖γ t - pos z‖ = t * ‖pos Y - pos z‖ := by
    simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
  have hle : ‖γ t - pos z‖ ≤ ‖pos Y - pos z‖ := by
    rw [hγt]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  obtain ⟨hU0, hdom, hposq⟩ := hU (γ t) (hle.trans_lt hYD)
  set q := ‖U (γ t)‖⁻¹ • U (γ t)
  have hqu : ‖q‖ = 1 := norm_smul_inv_norm hU0
  have hinner : ∀ θ, ⟪sideN P θ, q⟫ = ‖U (γ t)‖⁻¹ * ⟪sideN P θ, U (γ t)⟫ := fun θ =>
    inner_smul_right _ _ _
  have hall : ∀ ψ ∈ P.Θ, ⟪sideN P ψ, q⟫ ≤ 0 := by
    intro ψ hψ
    rw [hinner]
    have : ⟪sideN P ψ, U (γ t)⟫ ≤ g t := Finset.le_sup' (fun θ => ⟪sideN P θ, U (γ t)⟫) hψ
    rw [hgt] at this
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) this
  obtain ⟨θ, hθ, hθe⟩ := Finset.exists_mem_eq_sup' hne (fun θ => ⟪sideN P θ, U (γ t)⟫)
  have hq0 : ⟪sideN P θ, q⟫ = 0 := by
    rw [hinner]
    have : ⟪sideN P θ, U (γ t)⟫ = 0 := by rw [← hθe]; exact hgt
    rw [this, mul_zero]
  obtain ⟨τ, hτ, hon⟩ := on_side_coords hx₀ h1 h2 h01 h02 h12 hρ0 hρ P h3 hθ hqu hq0 hall
  exact ⟨θ, hθ, τ, hτ, q, hdom, hon, by rw [hposq]; exact hle⟩

end Exit

/-! ## 6. Charts at a point of a triangle -/

/-- Balls of radius `r` about the special points, in the chart of `T`. -/
def CB (Z : Fin N → Space) {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (s : ℝ)
    (T : Fin N × Fin N × Fin N) (r : ℝ) : Set ℂ :=
  {ζ | ∃ q ∈ Qpts Z P, ∃ c d, OnTri Z T q c d ∧ ‖ζ - flatPos s c d‖ < r}

/-- The inner one-sided `b`-collar of side `θ`, in its own triangle `T = T_θ`. -/
def A1 {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (s θ : ℝ)
    (T : Fin N × Fin N × Fin N) (b : ℝ) : Set ℂ :=
  {ζ | ζ ∈ Topen s ∧ P.T θ = T ∧ ptT Z T (coA s ζ) (coB s ζ) ∈ Inside P ∧
    ∃ τ ∈ Icc (0 : ℝ) 1, ‖ζ - flatPos s (sa P θ τ) (sb P θ τ)‖ < b}

/-- The `b`-collar of a side lying along an edge, in the other triangle `T` of that edge. -/
def A2 {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (s θ : ℝ)
    (T : Fin N × Fin N × Fin N) (b : ℝ) : Set ℂ :=
  {ζ | ζ ∈ Topen s ∧ P.T θ ≠ T ∧ Along P θ ∧ (∀ τ ∈ Icc (0 : ℝ) 1, sidePt P θ τ ∈ region Z T) ∧
    ∃ τ ∈ Icc (0 : ℝ) 1, ∃ c d, OnTri Z T (sidePt P θ τ) c d ∧ ‖ζ - flatPos s c d‖ < b}

/-- **Configuration constants** `K`, `b₀`: a side point within `b ≤ b₀` of an edge line is within
`K b` of a corner on that line, or the side lies along the line. -/
def Cfg {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (s K b₀ : ℝ) :
    Prop :=
  ∀ θ ∈ P.Θ, ∀ ℓ : Fin 3, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ b, b ≤ b₀ →
    s * (√3 / 2) * lam ℓ (sa P θ τ) (sb P θ τ) < b →
    (lam ℓ (P.a₀ θ) (P.b₀ θ) = 0 ∧ lam ℓ (P.a₁ θ) (P.b₁ θ) = 0) ∨
    (lam ℓ (P.a₀ θ) (P.b₀ θ) = 0 ∧
      ‖flatPos s (sa P θ τ) (sb P θ τ) - flatPos s (P.a₀ θ) (P.b₀ θ)‖ < K * b) ∨
    (lam ℓ (P.a₁ θ) (P.b₁ θ) = 0 ∧
      ‖flatPos s (sa P θ τ) (sb P θ τ) - flatPos s (P.a₁ θ) (P.b₁ θ)‖ < K * b)

/-- The lift of the rhombus chart: unnormalized points of `t₁` (upper half) and `t₂` (lower). -/
def rhLift (Z : Fin N → Space) (s : ℝ) (t₁ t₂ : Fin N × Fin N × Fin N) (w : ℂ) : Space :=
  if 0 ≤ w.im then Bary Z t₁ (coA s w) (coB s w) else Bary Z t₂ (coA s (conj w)) (coB s (conj w))

theorem im_flatPos (s a b : ℝ) : (flatPos s a b).im = s * (√3 / 2) * b := by
  simp [flatPos, flatVec]; ring

theorem norm_flatPos_sq (s a b : ℝ) :
    ‖flatPos s a b‖ ^ 2 = (s * (a + b / 2)) ^ 2 + (s * (√3 / 2) * b) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [flatPos, flatVec, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im]
  ring

theorem mem3_of_sub {ι : Type*} {i j k x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : x = i ∨ x = j ∨ x = k) (hy : y = i ∨ y = j ∨ y = k) (hz : z = i ∨ z = j ∨ z = k) :
    (i = x ∨ i = y ∨ i = z) ∧ (j = x ∨ j = y ∨ j = z) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> simp_all

section Chart

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

omit hs in
theorem nondeg_strict {i j k : Fin N} (h : strictExposedTriple (genericRescale Z) i j k) :
    NonDeg Z (i, j, k) :=
  (weakExposed_of_triple ((generic_props hZ hinj hpos).2.2.2.2 _ _ _
    (weak_of_strict (generic_props hZ hinj hpos).2.2.1 (has4_fin hN) h))).nonDeg

omit hZ hinj hpos hN in
theorem int_of_near {α β D a b : ℝ} (hmar : ∀ ℓ : Fin 3, D ≤ s * (√3 / 2) * lam ℓ α β)
    (h : ‖flatPos s a b - flatPos s α β‖ < D) : 0 < a ∧ 0 < b ∧ a + b < 1 := by
  have hc : 0 < s * (√3 / 2) := by positivity
  have key : ∀ ℓ : Fin 3, 0 < lam ℓ a b := by
    intro ℓ
    have h1 := flat_ge_lam ℓ hs a b α β
    have h2 := hmar ℓ
    have : |lam ℓ a b - lam ℓ α β| < lam ℓ α β :=
      lt_of_mul_lt_mul_left (h1.trans_lt (h.trans_le h2)) hc.le
    linarith [neg_abs_le (lam ℓ a b - lam ℓ α β)]
  have k0 := key 0; have k1 := key 1; have k2 := key 2
  simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at k0 k1 k2
  exact ⟨k1, k0, by linarith⟩

/-- **The rhombus lift.** -/
theorem rhLift_spec {i j k₁ k₂ : Fin N} (h1 : strictExposedTriple (genericRescale Z) i j k₁)
    (h2 : strictExposedTriple (genericRescale Z) i j k₂) (hk : k₁ ≠ k₂) {a₀ : ℝ} :
    Continuous (rhLift Z s (i, j, k₁) (i, j, k₂)) ∧
    (∀ w, ‖w - flatPos s a₀ 0‖ < s * (√3 / 2) * min a₀ (1 - a₀) →
      rhLift Z s (i, j, k₁) (i, j, k₂) w ≠ 0 ∧
      ‖rhLift Z s (i, j, k₁) (i, j, k₂) w‖⁻¹ • rhLift Z s (i, j, k₁) (i, j, k₂) w ∈
        region Z (i, j, k₁) ∪ region Z (i, j, k₂) ∧
      rhombusPos Z s (i, j, k₁) (i, j, k₂)
        (‖rhLift Z s (i, j, k₁) (i, j, k₂) w‖⁻¹ • rhLift Z s (i, j, k₁) (i, j, k₂) w) = w) ∧
    (∀ q ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂), ∃ c : ℝ, 0 < c ∧
      rhLift Z s (i, j, k₁) (i, j, k₂) (rhombusPos Z s (i, j, k₁) (i, j, k₂) q) = c • q) := by
  have h4 := has4_fin hN
  have hs0 : s ≠ 0 := hs.ne'
  have nd1 := nondeg_strict hZ hinj hpos hN h1
  have nd2 := nondeg_strict hZ hinj hpos hN h2
  have hcB : Continuous fun w : ℂ => coB s w := continuous_coB s
  have hcA : Continuous fun w : ℂ => coA s w := continuous_coA s
  have cB : ∀ (t : Fin N × Fin N × Fin N) (f : ℂ → ℂ), Continuous f →
      Continuous fun w => Bary Z t (coA s (f w)) (coB s (f w)) := by
    intro t f hf
    simp only [Bary, bary]
    exact (continuous_const.add ((hcA.comp hf).smul continuous_const)).add
      ((hcB.comp hf).smul continuous_const)
  have unit_of : ∀ {t : Fin N × Fin N × Fin N}, NonDeg Z t → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      a + b ≤ 1 → Bary Z t a b ≠ 0 ∧ OnTri Z t (‖Bary Z t a b‖⁻¹ • Bary Z t a b) a b :=
    fun hnd a b ha hb hab => ⟨hnd a b ha hb hab, ha, hb, hab, rfl⟩
  have pos_mul : ∀ {t : Fin N × Fin N × Fin N}, NonDeg Z t → ∀ {q : Space} {a b : ℝ},
      OnTri Z t q a b → ∃ c : ℝ, 0 < c ∧ Bary Z t a b = c • q := by
    intro t hnd q a b hq
    have hB := hnd a b hq.1 hq.2.1 hq.2.2.1
    refine ⟨‖Bary Z t a b‖, norm_pos_iff.mpr hB, ?_⟩
    rw [hq.2.2.2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hB), one_smul]
  refine ⟨?_, ?_, ?_⟩
  · unfold rhLift
    refine Continuous.if_le (cB _ id continuous_id) (cB _ _ Complex.continuous_conj)
      continuous_const Complex.continuous_im fun w hw => ?_
    have hc : conj w = w := Complex.conj_eq_iff_im.mpr hw.symm
    have hb0 : coB s w = 0 := by simp [coB, ← hw]
    rw [hc, hb0]
    simp [Bary, bary]
  · intro w hw
    unfold rhLift
    split_ifs with him
    · set a := coA s w; set b := coB s w
      have hfw : flatPos s a b = w := flatPos_co hs0 w
      have hb : 0 ≤ b := by
        simp only [b, coB]; exact div_nonneg (by linarith) (by positivity)
      rw [← hfw] at hw
      obtain ⟨ha, hab⟩ := near_edge hs hw
      obtain ⟨hB, hon⟩ := unit_of nd1 (by linarith) hb hab.le
      refine ⟨hB, Or.inl ⟨a, b, hon⟩, ?_⟩
      rw [rhombusPos_eq1 hZ hinj hpos h4 h1 s hon, hfw]
    · push Not at him
      set a := coA s (conj w); set b := coB s (conj w)
      have hfw : flatPos s a b = conj w := flatPos_co hs0 _
      have hb : 0 ≤ b := by
        simp only [b, coB, Complex.conj_im]; exact div_nonneg (by linarith) (by positivity)
      have hw' : ‖flatPos s a b - flatPos s a₀ 0‖ < s * (√3 / 2) * min a₀ (1 - a₀) := by
        rw [hfw, ← conj_flatPos_real, ← map_sub, Complex.norm_conj]; exact hw
      obtain ⟨ha, hab⟩ := near_edge hs hw'
      obtain ⟨hB, hon⟩ := unit_of nd2 (by linarith) hb hab.le
      refine ⟨hB, Or.inr ⟨a, b, hon⟩, ?_⟩
      rw [rhombusPos_eq2 hZ hinj hpos h4 h1 h2 hk s hon, hfw, Complex.conj_conj]
  · intro q hq
    have up : ∀ {a b : ℝ}, OnTri Z (i, j, k₁) q a b →
        ∃ c : ℝ, 0 < c ∧
          rhLift Z s (i, j, k₁) (i, j, k₂) (rhombusPos Z s (i, j, k₁) (i, j, k₂) q) =
          c • q := by
      intro a b hab
      rw [rhombusPos_eq1 hZ hinj hpos h4 h1 s hab]
      have him : 0 ≤ (flatPos s a b).im := by rw [im_flatPos]; have := hab.2.1; positivity
      simp only [rhLift, if_pos him, coA_flatPos hs0, coB_flatPos hs0]
      exact pos_mul nd1 hab
    rcases hq with ⟨a, b, hab⟩ | ⟨a, b, hab⟩
    · exact up hab
    · rcases hab.2.1.lt_or_eq with hb | hb
      · rw [rhombusPos_eq2 hZ hinj hpos h4 h1 h2 hk s hab]
        have him : ¬ 0 ≤ (conj (flatPos s a b)).im := by
          rw [Complex.conj_im, im_flatPos]; push Not
          have : 0 < s * (√3 / 2) * b := by positivity
          linarith
        simp only [rhLift, if_neg him, Complex.conj_conj, coA_flatPos hs0, coB_flatPos hs0]
        exact pos_mul nd2 hab
      · rw [← hb] at hab
        exact up (onTri_edge_swap hab)

end Chart

/-! ## 7. Helpers: reorderings, vertex coordinates, partners, strips -/

theorem flat_ptri (ℓ : Fin 3) (s a b a' b' : ℝ) :
    ‖flatPos s (mu ℓ a b) (lam ℓ a b) - flatPos s (mu ℓ a' b') (lam ℓ a' b')‖ =
      ‖flatPos s a b - flatPos s a' b'‖ := by
  rw [norm_flatPos_sub, norm_flatPos_sub]
  congr 1
  fin_cases ℓ <;> simp [mu, lam] <;> simp only [refSq] <;> ring

/-- Edge coordinate in `(i, j, k)` of a point of `t` with `ptri ℓ t = (i, j, k)` (`o = true`) or
`(j, i, k)` (`o = false`). -/
def ecoord (o : Bool) (ℓ : Fin 3) (a b : ℝ) : ℝ :=
  if o then mu ℓ a b else 1 - mu ℓ a b - lam ℓ a b

theorem flat_ecoord (o : Bool) (ℓ : Fin 3) (s a b a' b' : ℝ) :
    ‖flatPos s (ecoord o ℓ a b) (lam ℓ a b) - flatPos s (ecoord o ℓ a' b') (lam ℓ a' b')‖ =
      ‖flatPos s a b - flatPos s a' b'‖ := by
  rw [← flat_ptri ℓ s a b a' b']
  cases o
  · simp only [ecoord, Bool.false_eq_true, if_false]
    rw [norm_flatPos_sub, norm_flatPos_sub]
    congr 1; simp only [refSq]; ring
  · simp [ecoord]

theorem onTri_orient {ι : Type*} {V : ι → Space} {ℓ : Fin 3} {t : ι × ι × ι} {i j k : ι}
    (h : ptri ℓ t = (i, j, k) ∨ ptri ℓ t = (j, i, k)) :
    ∃ o : Bool, ∀ p a b, OnTri V t p a b → OnTri V (i, j, k) p (ecoord o ℓ a b) (lam ℓ a b) := by
  rcases h with h | h
  · refine ⟨true, fun p a b hp => ?_⟩
    have := onTri_ptri ℓ hp; rw [h] at this; simpa [ecoord] using this
  · refine ⟨false, fun p a b hp => ?_⟩
    have := onTri_ptri ℓ hp; rw [h] at this
    simpa [ecoord] using onTri_swap12 this

theorem ptri_of_mem2 {ι : Type*} {x y w i j : ι} (hxy : x ≠ y) (hyw : y ≠ w) (hxw : x ≠ w)
    (hij : i ≠ j) (hi : i = x ∨ i = y ∨ i = w) (hj : j = x ∨ j = y ∨ j = w) :
    ∃ ℓ : Fin 3, ∃ k, (ptri ℓ (x, y, w) = (i, j, k) ∨ ptri ℓ (x, y, w) = (j, i, k)) ∧
      (k = x ∨ k = y ∨ k = w) ∧ k ≠ i ∧ k ≠ j := by
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact ⟨0, w, Or.inl rfl, by simp, hxw.symm, hyw.symm⟩
  · exact ⟨1, y, Or.inl rfl, by simp, hxy.symm, hyw⟩
  · exact ⟨0, w, Or.inr rfl, by simp, hyw.symm, hxw.symm⟩
  · exact absurd rfl hij
  · exact ⟨2, x, Or.inl rfl, by simp, hxy, hxw⟩
  · exact ⟨1, y, Or.inr rfl, by simp, hyw, hxy.symm⟩
  · exact ⟨2, x, Or.inr rfl, by simp, hxw, hxy⟩
  · exact absurd rfl hij

theorem onTri_v0 {ι : Type*} {V : ι → Space} (hV : ∀ i, ‖V i‖ = 1) (t : ι × ι × ι) :
    OnTri V t (V t.1) 0 0 :=
  ⟨le_rfl, le_rfl, by norm_num, by simp [Bary, bary, hV]⟩

theorem onTri_v1 {ι : Type*} {V : ι → Space} (hV : ∀ i, ‖V i‖ = 1) (t : ι × ι × ι) :
    OnTri V t (V t.2.1) 1 0 :=
  ⟨zero_le_one, le_rfl, by norm_num, by simp [Bary, bary, hV]⟩

theorem onTri_v2 {ι : Type*} {V : ι → Space} (hV : ∀ i, ‖V i‖ = 1) (t : ι × ι × ι) :
    OnTri V t (V t.2.2) 0 1 :=
  ⟨le_rfl, zero_le_one, by norm_num, by simp [Bary, bary, hV]⟩

theorem ptri_v0 {ι : Type*} {V : ι → Space} (hV : ∀ i, ‖V i‖ = 1) (ℓ : Fin 3) (t : ι × ι × ι) :
    ∃ c d, OnTri V t (V (ptri ℓ t).1) c d ∧ mu ℓ c d = 0 ∧ lam ℓ c d = 0 := by
  fin_cases ℓ
  · exact ⟨0, 0, by simpa [ptri] using onTri_v0 hV t, by simp [mu], by simp [lam]⟩
  · exact ⟨0, 0, by simpa [ptri] using onTri_v0 hV t, by simp [mu], by simp [lam]⟩
  · exact ⟨1, 0, by simpa [ptri] using onTri_v1 hV t, by simp [mu], by simp [lam]⟩

theorem ptri_v1 {ι : Type*} {V : ι → Space} (hV : ∀ i, ‖V i‖ = 1) (ℓ : Fin 3) (t : ι × ι × ι) :
    ∃ c d, OnTri V t (V (ptri ℓ t).2.1) c d ∧ mu ℓ c d = 1 ∧ lam ℓ c d = 0 := by
  fin_cases ℓ
  · exact ⟨1, 0, by simpa [ptri] using onTri_v1 hV t, by simp [mu], by simp [lam]⟩
  · exact ⟨0, 1, by simpa [ptri] using onTri_v2 hV t, by simp [mu], by simp [lam]⟩
  · exact ⟨0, 1, by simpa [ptri] using onTri_v2 hV t, by simp [mu], by simp [lam]⟩

/-- The edge of least barycentric coordinate. -/
theorem exists_lam_min (a b : ℝ) :
    ∃ ℓ : Fin 3, lam ℓ a b ≤ mu ℓ a b ∧ lam ℓ a b ≤ 1 - mu ℓ a b - lam ℓ a b := by
  by_cases h0 : b ≤ a ∧ b ≤ 1 - a - b
  · exact ⟨0, by simp [lam, mu]; exact h0.1, by simp [lam, mu]; linarith [h0.2]⟩
  by_cases h1 : a ≤ b ∧ a ≤ 1 - a - b
  · exact ⟨1, by simp [lam, mu]; exact h1.1, by simp [lam, mu]; linarith [h1.2]⟩
  refine ⟨2, ?_, ?_⟩ <;> simp only [lam, mu, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] <;> by_contra hc <;> push Not at hc h0 h1
  · by_cases hba : b ≤ a
    · linarith [h0 hba]
    · push Not at hba; linarith [h1 hba.le]
  · by_cases hba : b ≤ a
    · linarith [h0 hba]
    · push Not at hba; linarith [h1 hba.le]

theorem flatPos_lerp' (s a b a' b' τ : ℝ) :
    flatPos s ((1 - τ) * a + τ * a') ((1 - τ) * b + τ * b') =
      flatPos s a b + (τ : ℂ) * (flatPos s a' b' - flatPos s a b) := by
  simp only [flatPos, flatVec]; push_cast; ring

theorem vol_ball_le (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball a r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_le_four, sq_nonneg r])

/-- `strip_vol`, allowing a degenerate segment. -/
theorem strip_vol' (σ₀ σ₁ : ℂ) {L : ℂ → ℝ} {pL qL rL : ℝ}
    (hL : ∀ z, L z = pL * z.re + qL * z.im + rL) (h0 : σ₀ ≠ σ₁ → L σ₀ = 0)
    (h1 : σ₀ ≠ σ₁ → L σ₁ = 0) {b : ℝ} (hb : 0 ≤ b) :
    volume {z | L z < 0 ∧ ∃ τ ∈ Icc (0 : ℝ) 1, ‖z - (σ₀ + (τ : ℂ) * (σ₁ - σ₀))‖ < b} ≤
      ENNReal.ofReal (b * (‖σ₁ - σ₀‖ + 4 * b)) := by
  by_cases hσ : σ₀ = σ₁
  · subst hσ
    refine (measure_mono fun z hz => ?_).trans ((vol_ball_le σ₀ hb).trans
      (ENNReal.ofReal_le_ofReal (by simp; nlinarith)))
    obtain ⟨-, τ, -, h⟩ := hz
    simpa [Metric.mem_ball, dist_eq_norm] using h
  · exact (strip_vol hσ hL (h0 hσ) (h1 hσ) hb).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (σ₁ - σ₀)]))

theorem exists_partner {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1)
    (hinj : Function.Injective Z) (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
    {i j k₁ : Fin N} (h : strictExposedTriple (genericRescale Z) i j k₁) :
    ∃ k₂, k₂ ≠ k₁ ∧ strictExposedTriple (genericRescale Z) i j k₂ ∧
      ∀ k, strictExposedTriple (genericRescale Z) i j k → k = k₁ ∨ k = k₂ := by
  obtain ⟨κ₁, κ₂, hne, hs1, hs2, hall⟩ := generic_edge_two_tri hZ hinj hpos (has4_fin hN)
    (generic_tri_edge hZ hinj hpos (has4_fin hN) h)
  rcases hall k₁ h with rfl | rfl
  · exact ⟨κ₂, hne.symm, hs2, hall⟩
  · exact ⟨κ₁, hne, hs1, fun k hk => (hall k hk).symm⟩

theorem sub_flat (s a b a' b' : ℝ) :
    flatPos s a b - flatPos s a' b' = flatPos s (a - a') (b - b') := flatPos_sub s a b a' b'

/-- Numeric core of the rhombus chart radius. -/
theorem side_bound {s b x r d y : ℝ} (hs : 0 < s) (hb : 0 < b) (hx : x = s * (√3 / 2) * d)
    (hd : 0 ≤ d) (hrb : 6 * b ≤ r) (hy : 0 ≤ y) (hdy : d ≤ y - d / 2)
    (hry : r ^ 2 ≤ (s * y) ^ 2 + x ^ 2) : b + x ≤ s * (√3 / 2) * y := by
  have hsq3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hc : 0 < s * (√3 / 2) := by positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  by_cases hx2 : 2 * b ≤ x
  · have : s * (√3 / 2) * (3 / 2 * d) ≤ s * (√3 / 2) * y :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have e : s * (√3 / 2) * (3 / 2 * d) = 3 / 2 * x := by rw [hx]; ring
    linarith
  · push Not at hx2
    have hA : 0 ≤ s * (√3 / 2) * y := by positivity
    have e : (s * (√3 / 2) * y) ^ 2 = 3 / 4 * (s * y) ^ 2 := by
      rw [show (s * (√3 / 2) * y) ^ 2 = (√3 * √3) / 4 * (s * y) ^ 2 by ring, hsq3]
    have h36 : 36 * b ^ 2 ≤ r ^ 2 := by nlinarith
    have hx4 : x ^ 2 ≤ 4 * b ^ 2 := by nlinarith
    have hA2 : 24 * b ^ 2 ≤ (s * (√3 / 2) * y) ^ 2 := by rw [e]; linarith
    by_contra hcon; push Not at hcon
    have hA3 : s * (√3 / 2) * y < 3 * b := by linarith
    nlinarith

/-! ## 8. Classification of band points -/

section Band

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
  {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (P : PolyData Z x₀ e₁ e₂ ρ) (h3 : 3 ≤ P.Θ.card)
  {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}
include hZ hinj hpos hN

/-- A side point in `T`, within `b` of `ζ` in the chart of `T`, puts `ζ` in a special ball, in
the inner collar `A1`, or in the along-edge collar `A2`. -/
theorem attrib_inT {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {ζ : ℂ} (hζ : ζ ∈ Topen s)
    (hzI : ptT Z T (coA s ζ) (coB s ζ) ∈ Inside P) {θ : ℝ} (hθ : θ ∈ P.Θ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {c d : ℝ} (hq : OnTri Z T (sidePt P θ τ) c d) {r b : ℝ}
    (hbr : b ≤ r) (hd : ‖ζ - flatPos s c d‖ < b) :
    ζ ∈ CB Z P s T r ∨ ζ ∈ A1 P s θ T b ∨ ζ ∈ A2 P s θ T b := by
  by_cases hTθ : P.T θ = T
  · right; left
    have hon := onTri_sidePt P hθ hτ
    rw [hTθ] at hon
    obtain ⟨e1, e2⟩ := surfTri_uniq hZ hinj hpos hN hT hq hon
    exact ⟨hζ, hTθ, hzI, τ, hτ, by rw [← e1, ← e2]; exact hd⟩
  · rcases side_meet hZ hinj hpos hN P hθ hτ hT hTθ ⟨c, d, hq⟩ with hQ | ⟨hal, hall⟩
    · left; exact ⟨_, hQ, c, d, hq, hd.trans_le hbr⟩
    · right; right; exact ⟨hζ, hTθ, hal, hall, τ, hτ, c, d, hq, hd⟩

include hs hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ h3

/-- **Classification of band points.** Let `ζ` be a point of the open triangle `T` whose point
`z` lies in `I` with `f(z) < b ≤ b₀`, the active sources lying off `I`. Then `ζ` lies in a ball
of radius `(K + 6) b` about a special point, or in a collar `A1`/`A2` of some side. -/
theorem band_classify {K b b₀ : ℝ} (hK : 0 ≤ K) (hb : 0 < b) (hbb : b ≤ b₀)
    (hcfg : Cfg P s K b₀) (hsrc : ∀ a ∈ W, Sr.Y a ∉ Inside P) {T : Fin N × Fin N × Fin N}
    (hT : T ∈ surfTri Z) {ζ : ℂ} (hζ : ζ ∈ Topen s)
    (hzI : ptT Z T (coA s ζ) (coB s ζ) ∈ Inside P)
    (hf : fW Z s Sr W hW oW (ptT Z T (coA s ζ) (coB s ζ)) < b) :
    ζ ∈ CB Z P s T ((K + 6) * b) ∨ ∃ θ ∈ P.Θ, ζ ∈ A1 P s θ T b ∨ ζ ∈ A2 P s θ T b := by
  obtain ⟨r, hr⟩ : ∃ r, r = (K + 6) * b := ⟨_, rfl⟩
  rw [← hr]
  by_cases hCB : ζ ∈ CB Z P s T r
  · exact Or.inl hCB
  right
  have h4 := has4_fin hN
  have hs0 : s ≠ 0 := hs.ne'
  have hzI₀ := hzI
  obtain ⟨hα, hβ, hαβ⟩ := hζ
  have hzT : OnTri Z T (ptT Z T (coA s ζ) (coB s ζ)) (coA s ζ) (coB s ζ) :=
    onTri_ptT hα.le hβ.le hαβ.le
  have hζe := flatPos_co hs0 ζ
  have hζ : ζ ∈ Topen s := ⟨hα, hβ, hαβ⟩
  generalize ptT Z T (coA s ζ) (coB s ζ) = z at hzT hzI hf
  generalize coA s ζ = α at hα hαβ hzT hζe
  generalize coB s ζ = β at hβ hαβ hzT hζe
  have hzu : ‖z‖ = 1 := region_unit (surfTri_weak hZ hinj hpos hN hT).nonDeg ⟨_, _, hzT⟩
  obtain ⟨ℓ, hlm1, hlm2⟩ := exists_lam_min α β
  have hd₁0 : 0 ≤ lam ℓ α β := lam_nonneg ℓ hα.le hβ.le hαβ.le
  have hst₁ := strict_ptri ℓ (mem_surfTri.mp hT).2.2
  have hz₁ := onTri_ptri ℓ hzT
  have hv0 := ptri_v0 hZ ℓ T
  have hv1 := ptri_v1 hZ ℓ T
  have hreg₁ : ∀ {q : Space} {c d : ℝ}, OnTri Z (ptri ℓ T) q c d → q ∈ region Z T :=
    fun h => region_of_ptri ℓ h
  have hpt : ∀ {q : Space} {c d : ℝ}, OnTri Z T q c d →
      OnTri Z (ptri ℓ T) q (mu ℓ c d) (lam ℓ c d) := fun h => onTri_ptri ℓ h
  have hdist : ∀ c d, ‖ζ - flatPos s c d‖ =
      ‖flatPos s (mu ℓ α β) (lam ℓ α β) - flatPos s (mu ℓ c d) (lam ℓ c d)‖ := by
    intro c d; rw [flat_ptri, hζe]
  generalize mu ℓ α β = c₁ at hlm1 hlm2 hz₁ hdist
  generalize lam ℓ α β = d₁ at hlm1 hlm2 hz₁ hdist hd₁0
  generalize ht₁ : ptri ℓ T = t₁ at hst₁ hz₁ hv0 hv1 hreg₁ hpt
  obtain ⟨i, j, k₁⟩ := t₁
  simp only at hst₁ hv0 hv1
  obtain ⟨cv, dv, hcv, hmv, hlv⟩ := hv0
  obtain ⟨cw, dw, hcw, hmw, hlw⟩ := hv1
  -- the numbers of the rhombus chart
  obtain ⟨a₀, ha₀⟩ : ∃ a, a = c₁ + d₁ / 2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = s * (√3 / 2) * d₁ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hvi : r ^ 2 ≤ (s * a₀) ^ 2 + x ^ 2 := by
    have : r ≤ ‖flatPos s c₁ d₁ - flatPos s 0 0‖ := by
      by_contra hc; push Not at hc
      exact hCB ⟨_, vertex_mem_Qpts P i, cv, dv, hcv, by rw [hdist, hmv, hlv]; exact hc⟩
    have h2 := pow_le_pow_left₀ hr0 this 2
    rw [sub_flat, norm_flatPos_sq] at h2
    simp only [sub_zero] at h2
    rw [ha₀, hx]; exact h2
  have hvj : r ^ 2 ≤ (s * (1 - a₀)) ^ 2 + x ^ 2 := by
    have : r ≤ ‖flatPos s c₁ d₁ - flatPos s 1 0‖ := by
      by_contra hc; push Not at hc
      exact hCB ⟨_, vertex_mem_Qpts P j, cw, dw, hcw, by rw [hdist, hmw, hlw]; exact hc⟩
    have h2 := pow_le_pow_left₀ hr0 this 2
    rw [sub_flat, norm_flatPos_sq] at h2
    simp only [sub_zero] at h2
    have e : (s * (1 - (c₁ + d₁ / 2))) ^ 2 = (s * (c₁ - 1 + d₁ / 2)) ^ 2 := by ring
    rw [ha₀, hx, e]; exact h2
  have hrb : 6 * b ≤ r := by rw [hr]; nlinarith
  have hR : b + x ≤ s * (√3 / 2) * min a₀ (1 - a₀) := by
    rcases min_cases a₀ (1 - a₀) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact side_bound hs hb hx hd₁0 hrb (by linarith) (by linarith) hvi
    · exact side_bound hs hb hx hd₁0 hrb (by linarith) (by linarith) hvj
  -- the rhombus chart
  have hp₀ : OnTri Z (i, j, k₁) (ptT Z (i, j, k₁) a₀ 0) a₀ 0 :=
    onTri_ptT (by linarith) le_rfl (by linarith)
  obtain ⟨k₂, hk₂, hst₂, -⟩ := exists_partner hZ hinj hpos hN hst₁
  have hk : k₁ ≠ k₂ := hk₂.symm
  set pos := rhombusPos Z s (i, j, k₁) (i, j, k₂)
  have e1 : ∀ {q : Space} {c d : ℝ}, OnTri Z (i, j, k₁) q c d → pos q = flatPos s c d :=
    fun h => rhombusPos_eq1 hZ hinj hpos h4 hst₁ s h
  have e2 : ∀ {q : Space} {c d : ℝ}, OnTri Z (i, j, k₂) q c d → pos q = conj (flatPos s c d) :=
    fun h => rhombusPos_eq2 hZ hinj hpos h4 hst₁ hst₂ hk s h
  have hposz : pos z = flatPos s c₁ d₁ := e1 hz₁
  have hzp₀ : ‖pos z - flatPos s a₀ 0‖ = x := by
    have : ‖pos z - flatPos s a₀ 0‖ ^ 2 = x ^ 2 := by
      rw [hposz, sub_flat, norm_flatPos_sq, ha₀, hx]; ring
    exact (pow_left_inj₀ (norm_nonneg _) hx0 two_ne_zero).mp this
  -- a source in the chart
  obtain ⟨a, ha, hYreg, hYb⟩ : ∃ a ∈ W, Sr.Y a ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂) ∧
      (oW a : ℝ) + ‖pos (Sr.Y a) - pos z‖ < b := by
    by_contra hc
    push Not at hc
    have := fW_ge_rhombus hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hst₁ hst₂ hk hp₀
      (Or.inl ⟨_, _, hz₁⟩) hzu (m := b)
      (by rw [show rhombusPos Z s (i, j, k₁) (i, j, k₂) = pos from rfl, e1 hp₀, hzp₀]; exact hR) hc
    linarith
  have hYb' : ‖pos (Sr.Y a) - pos z‖ < b := by linarith [(oW a).2]
  obtain ⟨hUc, hU, hUq⟩ := rhLift_spec hZ hinj hpos hN hs hst₁ hst₂ hk (a₀ := a₀)
  obtain ⟨cz, hcz, hUz⟩ := hUq z (Or.inl ⟨_, _, hz₁⟩)
  obtain ⟨cY, hcY, hUY⟩ := hUq _ hYreg
  obtain ⟨θ, hθ, τ, hτ, q, hqD, hon, hqz⟩ := exit_chart hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3
    (Dom := region Z (i, j, k₁) ∪ region Z (i, j, k₂)) (pos := pos)
    (D := s * (√3 / 2) * min a₀ (1 - a₀) - x) _ hUc
    (fun w hw => hU w (by
      have := norm_sub_le_norm_sub_add_norm_sub w (pos z) (flatPos s a₀ 0)
      linarith))
    hcz hUz hcY hUY hzI (hsrc a ha) (by linarith)
  have hqb : ‖pos q - pos z‖ < b := hqz.trans_lt hYb'
  have hqs : q = sidePt P θ τ := hon.2.2.2
  refine ⟨θ, hθ, ?_⟩
  by_cases hq₁ : q ∈ region Z (i, j, k₁)
  · -- the exit point lies in `T`
    obtain ⟨c', d', hc'⟩ := hq₁
    obtain ⟨c, d, hcT⟩ := hreg₁ hc'
    have hposq : pos q = flatPos s (mu ℓ c d) (lam ℓ c d) := e1 (hpt hcT)
    rw [hqs] at hcT
    rcases attrib_inT hZ hinj hpos hN P hT hζ hzI₀ hθ hτ hcT (r := r) (b := b) (by linarith)
      (by rw [hdist, ← hposz, ← hposq, norm_sub_rev]; exact hqb) with h | h | h
    · exact absurd h hCB
    · exact Or.inl h
    · exact Or.inr h
  · -- the exit point lies in the partner triangle: impossible off the special balls
    exfalso
    apply hCB
    obtain ⟨c₂, d₂, hc₂⟩ := hqD.resolve_left hq₁
    have hd₂ : 0 < d₂ := by
      rcases hc₂.2.1.lt_or_eq with h | h
      · exact h
      · rw [← h] at hc₂; exact absurd ⟨_, _, onTri_edge_swap hc₂⟩ hq₁
    have hposq : pos q = conj (flatPos s c₂ d₂) := e2 hc₂
    have hsmall : s * (√3 / 2) * d₂ < b := by
      have him := Complex.abs_im_le_norm (pos q - pos z)
      have e : (pos q - pos z).im = -(s * (√3 / 2) * d₂) - s * (√3 / 2) * d₁ := by
        rw [Complex.sub_im, hposq, hposz, Complex.conj_im, im_flatPos, im_flatPos]
      rw [e] at him
      have := neg_le_abs (-(s * (√3 / 2) * d₂) - s * (√3 / 2) * d₁)
      linarith
    have hnear : ‖flatPos s c₂ d₂ - flatPos s a₀ 0‖ < s * (√3 / 2) * min a₀ (1 - a₀) := by
      have e : ‖flatPos s c₂ d₂ - flatPos s a₀ 0‖ = ‖pos q - flatPos s a₀ 0‖ := by
        rw [hposq, ← conj_flatPos_real, ← map_sub, Complex.norm_conj, conj_flatPos_real]
      have := norm_sub_le_norm_sub_add_norm_sub (pos q) (pos z) (flatPos s a₀ 0)
      linarith
    obtain ⟨hc₂0, hc₂1⟩ := near_edge hs hnear
    have hc₂p : 0 < c₂ := by linarith
    have hc0 := P.on₀ θ hθ
    have hc1 := P.on₁ θ hθ
    have hTm := P.T_mem θ hθ
    generalize P.T θ = Tθ at hon hc0 hc1 hTm
    obtain ⟨u, v, w⟩ := Tθ
    obtain ⟨huv, hvw, hstθ⟩ := mem_surfTri.mp hTm
    simp only at huv hvw hstθ
    have hvert := generic_interior hZ hinj hpos h4 hst₂ hstθ hc₂ hc₂p hd₂ hc₂1 hon
    obtain ⟨hi, hj⟩ := mem3_of_sub huv.ne hvw.ne (huv.trans hvw).ne (hvert u (by simp))
      (hvert v (by simp)) (hvert w (by simp))
    obtain ⟨ℓ', k', hor, hk'm, hk'i, hk'j⟩ :=
      ptri_of_mem2 huv.ne hvw.ne (huv.trans hvw).ne hst₁.1 hi hj
    have hk'2 : k' = k₂ := by
      have := hvert k' (by rcases hk'm with rfl | rfl | rfl <;> simp)
      rcases this with h | h | h
      · exact absurd h hk'i
      · exact absurd h hk'j
      · exact h
    rw [hk'2] at hor
    obtain ⟨o, horient⟩ := onTri_orient (V := Z) hor
    have hq₂ := horient _ _ _ hon
    obtain ⟨hce, hde⟩ := generic_uniq hZ hinj hpos h4 hst₂ hc₂ hq₂
    have corner : ∀ {c₀ : Space} {a' b' : ℝ}, c₀ ∈ Qpts Z P → OnTri Z (u, v, w) c₀ a' b' →
        lam ℓ' a' b' = 0 →
        ‖flatPos s (sa P θ τ) (sb P θ τ) - flatPos s a' b'‖ < K * b → ζ ∈ CB Z P s T r := by
      intro c₀ a' b' hQ hc hl hKb
      have hc₂' := horient _ _ _ hc
      rw [hl] at hc₂'
      have hc₁' := onTri_edge_swap (k' := k₁) hc₂'
      have hpc : pos c₀ = flatPos s (ecoord o ℓ' a' b') 0 := e1 hc₁'
      have k1 : ‖pos q - pos c₀‖ = ‖flatPos s c₂ d₂ - flatPos s (ecoord o ℓ' a' b') 0‖ := by
        rw [hposq, hpc]
        conv_lhs => rw [← conj_flatPos_real s (ecoord o ℓ' a' b')]
        rw [← map_sub, Complex.norm_conj]
      have k2 := flat_ecoord o ℓ' s (sa P θ τ) (sb P θ τ) a' b'
      rw [hl, ← hce, ← hde] at k2
      have hqc : ‖pos q - pos c₀‖ < K * b := by rw [k1, k2]; exact hKb
      obtain ⟨cc, dd, hccT⟩ := hreg₁ hc₁'
      have hpc' : pos c₀ = flatPos s (mu ℓ cc dd) (lam ℓ cc dd) := e1 (hpt hccT)
      refine ⟨c₀, hQ, cc, dd, hccT, ?_⟩
      rw [hdist, ← hposz, ← hpc']
      have := norm_sub_le_norm_sub_add_norm_sub (pos z) (pos q) (pos c₀)
      rw [norm_sub_rev (pos z) (pos q)] at this
      rw [hr]; linarith
    rcases hcfg θ hθ ℓ' τ hτ b hbb (by rw [← hde]; exact hsmall) with ⟨l0, l1⟩ | ⟨l0, hK0⟩ |
      ⟨l1, hK1⟩
    · have : lam ℓ' (sa P θ τ) (sb P θ τ) = 0 := by
        simp only [sa, sb]; rw [lam_affine, l0, l1]; ring
      linarith
    · exact corner (corner0_mem_Qpts P hθ) hc0 l0 hK0
    · exact corner (corner1_mem_Qpts P hθ) hc1 l1 hK1

end Band

/-! ## 9. Configuration constants and volume tools -/

theorem lam_pos (ℓ : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    0 < lam ℓ a b := by
  fin_cases ℓ <;> simp [lam] <;> linarith

theorem mu_affine (ℓ : Fin 3) (a b a' b' τ : ℝ) :
    mu ℓ ((1 - τ) * a + τ * a') ((1 - τ) * b + τ * b') = (1 - τ) * mu ℓ a b + τ * mu ℓ a' b' := by
  fin_cases ℓ <;> simp [mu]

theorem lam_of_along {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} {P : PolyData Z x₀ e₁ e₂ ρ}
    {θ : ℝ} (hal : Along P θ) :
    ∃ ℓ : Fin 3, lam ℓ (P.a₀ θ) (P.b₀ θ) = 0 ∧ lam ℓ (P.a₁ θ) (P.b₁ θ) = 0 := by
  rcases hal with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exact ⟨0, by simp [lam, e0], by simp [lam, e1]⟩
  · exact ⟨1, by simp [lam, e0], by simp [lam, e1]⟩
  · refine ⟨2, ?_, ?_⟩ <;> simp only [lam, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] <;> linarith

theorem ptri_vert {ι : Type*} {ℓ : Fin 3} {t : ι × ι × ι} {i j k : ι}
    (h : ptri ℓ t = (i, j, k) ∨ ptri ℓ t = (j, i, k)) :
    (∀ m ∈ ({t.1, t.2.1, t.2.2} : Set ι), m = i ∨ m = j ∨ m = k) ∧
      (i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧ (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2) ∧
      (k = t.1 ∨ k = t.2.1 ∨ k = t.2.2) := by
  obtain ⟨x, y, w⟩ := t
  fin_cases ℓ <;> simp only [ptri, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp

/-- **Configuration constants exist.** -/
theorem exists_cfg {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
    {s : ℝ} (hs : 0 < s) : ∃ K, 0 ≤ K ∧ ∃ b₀, 0 < b₀ ∧ Cfg P s K b₀ := by
  classical
  set c := s * (√3 / 2) with hc
  have hc0 : 0 < c := by positivity
  set u0 : ℝ → Fin 3 → ℝ := fun θ ℓ => lam ℓ (P.a₀ θ) (P.b₀ θ)
  set u1 : ℝ → Fin 3 → ℝ := fun θ ℓ => lam ℓ (P.a₁ θ) (P.b₁ θ)
  set L : ℝ → ℝ := fun θ => ‖flatPos s (P.a₁ θ) (P.b₁ θ) - flatPos s (P.a₀ θ) (P.b₀ θ)‖
  set K' : ℝ → Fin 3 → ℝ := fun θ ℓ => L θ / (c * u1 θ ℓ) + L θ / (c * u0 θ ℓ) + 1
  set b' : ℝ × Fin 3 → ℝ := fun p =>
    if 0 < u0 p.1 p.2 ∧ 0 < u1 p.1 p.2 then c * min (u0 p.1 p.2) (u1 p.1 p.2) else 1
  have hu0 : ∀ θ ∈ P.Θ, ∀ ℓ, 0 ≤ u0 θ ℓ := fun θ hθ ℓ => by
    obtain ⟨h1, h2, h3, -⟩ := P.on₀ θ hθ; exact lam_nonneg ℓ h1 h2 h3
  have hu1 : ∀ θ ∈ P.Θ, ∀ ℓ, 0 ≤ u1 θ ℓ := fun θ hθ ℓ => by
    obtain ⟨h1, h2, h3, -⟩ := P.on₁ θ hθ; exact lam_nonneg ℓ h1 h2 h3
  have hK'0 : ∀ θ ∈ P.Θ, ∀ ℓ, 0 ≤ K' θ ℓ := fun θ hθ ℓ => by
    have := hu0 θ hθ ℓ; have := hu1 θ hθ ℓ
    have : 0 ≤ L θ := norm_nonneg _
    simp only [K']; positivity
  set K := ∑ θ ∈ P.Θ, ∑ ℓ : Fin 3, K' θ ℓ
  have hKK : ∀ θ ∈ P.Θ, ∀ ℓ, K' θ ℓ ≤ K := fun θ hθ ℓ =>
    (Finset.single_le_sum (f := fun ℓ => K' θ ℓ) (fun ℓ _ => hK'0 θ hθ ℓ) (Finset.mem_univ ℓ)).trans
      (Finset.single_le_sum (f := fun θ => ∑ ℓ : Fin 3, K' θ ℓ)
        (fun θ hθ => Finset.sum_nonneg fun ℓ _ => hK'0 θ hθ ℓ) hθ)
  have hne : (P.Θ ×ˢ (Finset.univ : Finset (Fin 3))).Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨P.zero_mem, Finset.mem_univ _⟩⟩
  set b₀ := (P.Θ ×ˢ (Finset.univ : Finset (Fin 3))).inf' hne b'
  have hb'0 : ∀ p ∈ P.Θ ×ˢ (Finset.univ : Finset (Fin 3)), 0 < b' p := by
    intro p _
    simp only [b']
    split_ifs with h
    · exact mul_pos hc0 (lt_min h.1 h.2)
    · exact one_pos
  refine ⟨K, Finset.sum_nonneg fun θ hθ => Finset.sum_nonneg fun ℓ _ => hK'0 θ hθ ℓ, b₀,
    (Finset.lt_inf'_iff hne).mpr hb'0, ?_⟩
  intro θ hθ ℓ τ hτ b hb hlt
  have hbb : b₀ ≤ b' (θ, ℓ) :=
    Finset.inf'_le _ (Finset.mem_product.mpr ⟨hθ, Finset.mem_univ _⟩)
  have hlam : lam ℓ (sa P θ τ) (sb P θ τ) = (1 - τ) * u0 θ ℓ + τ * u1 θ ℓ := by
    simp only [sa, sb, u0, u1]; rw [lam_affine]
  rw [hlam, ← hc] at hlt
  have h0 := hu0 θ hθ ℓ
  have h1 := hu1 θ hθ ℓ
  have hτ0 := hτ.1
  have hτ1 := hτ.2
  have hlhs : 0 ≤ c * ((1 - τ) * u0 θ ℓ + τ * u1 θ ℓ) :=
    mul_nonneg hc0.le (add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg hτ0 h1))
  have hb0 : 0 < b := by linarith
  have hd0 : ‖flatPos s (sa P θ τ) (sb P θ τ) - flatPos s (P.a₀ θ) (P.b₀ θ)‖ = τ * L θ := by
    simp only [sa, sb, L]
    rw [flatPos_lerp', add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hτ0]
  have hd1 : ‖flatPos s (sa P θ τ) (sb P θ τ) - flatPos s (P.a₁ θ) (P.b₁ θ)‖ =
      (1 - τ) * L θ := by
    simp only [sa, sb, L]
    rw [flatPos_lerp']
    rw [show flatPos s (P.a₀ θ) (P.b₀ θ) + (τ : ℂ) * (flatPos s (P.a₁ θ) (P.b₁ θ) -
        flatPos s (P.a₀ θ) (P.b₀ θ)) - flatPos s (P.a₁ θ) (P.b₁ θ) =
        ((τ - 1 : ℝ) : ℂ) * (flatPos s (P.a₁ θ) (P.b₁ θ) - flatPos s (P.a₀ θ) (P.b₀ θ)) by
        push_cast; ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  have hL0 : 0 ≤ L θ := norm_nonneg _
  have hK1 := hKK θ hθ ℓ
  rcases h0.eq_or_lt with e0 | p0 <;> rcases h1.eq_or_lt with e1 | p1
  · exact Or.inl ⟨e0.symm, e1.symm⟩
  · -- only the second corner off the line
    right; left
    refine ⟨e0.symm, ?_⟩
    rw [hd0]
    rw [← e0] at hlt
    have hτb : τ * (c * u1 θ ℓ) ≤ b := by nlinarith
    have hq : τ * L θ ≤ b * (L θ / (c * u1 θ ℓ)) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos hc0 p1)]; nlinarith
    have : L θ / (c * u1 θ ℓ) + 1 ≤ K := by
      have : 0 ≤ L θ / (c * u0 θ ℓ) := by positivity
      simp only [K'] at hK1; linarith
    nlinarith
  · right; right
    refine ⟨e1.symm, ?_⟩
    rw [hd1]
    rw [← e1] at hlt
    have hτb : (1 - τ) * (c * u0 θ ℓ) ≤ b := by nlinarith
    have hq : (1 - τ) * L θ ≤ b * (L θ / (c * u0 θ ℓ)) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos hc0 p0)]; nlinarith
    have : L θ / (c * u0 θ ℓ) + 1 ≤ K := by
      have : 0 ≤ L θ / (c * u1 θ ℓ) := by positivity
      simp only [K'] at hK1; linarith
    nlinarith
  · exfalso
    have hbb' : b₀ ≤ c * min (u0 θ ℓ) (u1 θ ℓ) := by
      have := hbb; simp only [b', if_pos (And.intro p0 p1)] at this; exact this
    have hm : min (u0 θ ℓ) (u1 θ ℓ) ≤ (1 - τ) * u0 θ ℓ + τ * u1 θ ℓ := by
      rcases min_cases (u0 θ ℓ) (u1 θ ℓ) with ⟨hm, hle⟩ | ⟨hm, hle⟩ <;> rw [hm] <;> nlinarith
    have : c * min (u0 θ ℓ) (u1 θ ℓ) ≤ c * ((1 - τ) * u0 θ ℓ + τ * u1 θ ℓ) :=
      mul_le_mul_of_nonneg_left hm hc0.le
    linarith

open Classical in
/-- A finite sum of volumes, at most `m` of the sets nonempty, each of volume `≤ c`. -/
theorem sum_vol_card {ι : Type*} (S : Finset ι) (f : ι → Set ℂ) {c : ℝ}
    (hc : ∀ T ∈ S, volume (f T) ≤ ENNReal.ofReal c) {m : ℕ}
    (hm : (S.filter fun T => (f T).Nonempty).card ≤ m) :
    ∑ T ∈ S, volume (f T) ≤ ENNReal.ofReal (m * c) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S (fun T => (f T).Nonempty)]
  have h0 : ∑ T ∈ S.filter (fun T => ¬ (f T).Nonempty), volume (f T) = 0 :=
    Finset.sum_eq_zero fun T hT => by
      rw [Finset.mem_filter, Set.not_nonempty_iff_eq_empty] at hT; rw [hT.2, measure_empty]
  rw [h0, add_zero]
  calc _ ≤ ∑ T ∈ S.filter (fun T => (f T).Nonempty), ENNReal.ofReal c :=
        Finset.sum_le_sum fun T hT => hc T (Finset.mem_filter.mp hT).1
    _ = (S.filter fun T => (f T).Nonempty).card • ENNReal.ofReal c := Finset.sum_const _
    _ ≤ ENNReal.ofReal (m * c) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        gcongr

/-- Volume does not decrease under an isometry of `ℂ`. -/
theorem vol_le_of_iso {Φ : ℂ → ℂ} (hΦ : ∀ x y, ‖Φ x - Φ y‖ = ‖x - y‖) {S S' : Set ℂ}
    (h : Φ '' S ⊆ S') : volume S ≤ volume S' := by
  classical
  have hinj : Function.Injective Φ := fun x y hxy => by
    have := hΦ x y; rw [hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp this.symm)
  set Ψ := Function.invFun Φ
  have hΨ : ∀ x, Ψ (Φ x) = x := Function.leftInverse_invFun hinj
  have hS : Ψ '' (Φ '' S) = S := by
    rw [Set.image_image]; simp only [hΨ, Set.image_id']
  have hlip : LipschitzOnWith 1 Ψ (Φ '' S) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    obtain ⟨x, -, rfl⟩ := hu
    obtain ⟨y, -, rfl⟩ := hv
    simp only [hΨ, dist_eq_norm, hΦ, NNReal.coe_one, one_mul, le_refl]
  calc volume S = volume (Ψ '' (Φ '' S)) := by rw [hS]
    _ ≤ ((1 : NNReal) : ENNReal) ^ 2 * volume (Φ '' S) := vol_image_le_lip hlip
    _ ≤ volume S' := by rw [ENNReal.coe_one, one_pow, one_mul]; exact measure_mono h

theorem L_affine {Z : Fin N → Space} (n : Space) (T : Fin N × Fin N × Fin N) (s : ℝ) :
    ∃ pL qL rL : ℝ, ∀ z : ℂ,
      ⟪n, Bary Z T (coA s z) (coB s z)⟫ = pL * z.re + qL * z.im + rL :=
  ⟨⟪n, Z T.2.1 - Z T.1⟫ / s, 2 / (s * √3) * (⟪n, Z T.2.2 - Z T.1⟫ - ⟪n, Z T.2.1 - Z T.1⟫ / 2),
    ⟪n, Z T.1⟫, fun z => by
      simp only [Bary, bary, coA, coB, inner_add_right, inner_smul_right]; ring⟩

theorem inner_bary_zero {ι : Type*} {V : ι → Space} {t : ι × ι × ι} {p n : Space} {a b : ℝ}
    (h : OnTri V t p a b) (hn : ⟪n, p⟫ = 0) : ⟪n, Bary V t a b⟫ = 0 := by
  rcases eq_or_ne (Bary V t a b) 0 with h0 | h0
  · rw [h0, inner_zero_right]
  · rw [h.2.2.2, inner_smul_right] at hn
    exact (mul_eq_zero.mp hn).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr h0))

theorem inner_bary_neg {ι : Type*} {V : ι → Space} {t : ι × ι × ι} {n : Space} {a b : ℝ}
    (hn : ⟪n, ‖Bary V t a b‖⁻¹ • Bary V t a b⟫ < 0) : ⟪n, Bary V t a b⟫ < 0 := by
  rw [inner_smul_right] at hn
  by_contra hc; push Not at hc
  have := mul_nonneg (inv_nonneg.mpr (norm_nonneg (Bary V t a b))) hc
  linarith

/-- The length of side `θ` in the flat chart. -/
def slen {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ) (s θ : ℝ) :
    ℝ :=
  √(refSq s (P.a₀ θ - P.a₁ θ) (P.b₀ θ - P.b₁ θ))

theorem len_eq_sum {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
    (s : ℝ) : P.len s = ∑ θ ∈ P.Θ, slen P s θ := rfl

theorem side_on_edge {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
    {θ : ℝ} (hθ : θ ∈ P.Θ) {ℓ : Fin 3} (l0 : lam ℓ (P.a₀ θ) (P.b₀ θ) = 0)
    (l1 : lam ℓ (P.a₁ θ) (P.b₁ θ) = 0) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    OnTri Z (ptri ℓ (P.T θ)) (sidePt P θ τ)
      ((1 - τ) * mu ℓ (P.a₀ θ) (P.b₀ θ) + τ * mu ℓ (P.a₁ θ) (P.b₁ θ)) 0 := by
  have := onTri_ptri ℓ (onTri_sidePt P hθ hτ)
  simp only [sa, sb] at this
  rw [lam_affine, mu_affine, l0, l1, mul_zero, mul_zero, add_zero] at this
  exact this

/-! ## 10. Volumes of the special balls and of the collars -/

section Vol

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
  {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
include hZ hinj hpos hN

omit hs in
theorem vol_CB {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {r : ℝ} (hr : 0 ≤ r) :
    volume (CB Z P s T r) ≤ ENNReal.ofReal ((Qpts Z P).card * (4 * r ^ 2)) := by
  classical
  set S : Space → Set ℂ := fun q => {ζ | ∃ c d, OnTri Z T q c d ∧ ‖ζ - flatPos s c d‖ < r}
  have hS : ∀ q ∈ Qpts Z P, volume (S q) ≤ ENNReal.ofReal (4 * r ^ 2) := by
    intro q _
    by_cases h : ∃ c d, OnTri Z T q c d
    · obtain ⟨c, d, hcd⟩ := h
      refine (measure_mono fun ζ hζ => ?_).trans (vol_ball_le (flatPos s c d) hr)
      obtain ⟨c', d', h', hd⟩ := hζ
      obtain ⟨rfl, rfl⟩ := surfTri_uniq hZ hinj hpos hN hT h' hcd
      simpa [Metric.mem_ball, dist_eq_norm] using hd
    · have : S q = ∅ := by
        ext ζ
        simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨c, d, h', -⟩
        exact h ⟨c, d, h'⟩
      rw [this, measure_empty]; exact bot_le
  calc volume (CB Z P s T r) ≤ volume (⋃ q ∈ Qpts Z P, S q) :=
        measure_mono fun ζ ⟨q, hq, c, d, h, hd⟩ => Set.mem_iUnion₂.mpr ⟨q, hq, c, d, h, hd⟩
    _ ≤ ∑ q ∈ Qpts Z P, volume (S q) := measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ Qpts Z P, ENNReal.ofReal (4 * r ^ 2) := Finset.sum_le_sum hS
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

omit hZ hinj hpos hN in
include hs in
theorem vol_A1 {θ : ℝ} (hθ : θ ∈ P.Θ) (T : Fin N × Fin N × Fin N) {b : ℝ} (hb : 0 ≤ b) :
    volume (A1 P s θ T b) ≤ ENNReal.ofReal (b * (slen P s θ + 4 * b)) := by
  by_cases hT : P.T θ = T
  swap
  · have : A1 P s θ T b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ζ hζ => hT hζ.2.1
    rw [this, measure_empty]; exact bot_le
  subst hT
  set n := sideN P θ
  obtain ⟨pL, qL, rL, hL⟩ := L_affine (Z := Z) n (P.T θ) s
  set σ₀ := flatPos s (P.a₀ θ) (P.b₀ θ)
  set σ₁ := flatPos s (P.a₁ θ) (P.b₁ θ)
  have hL0 : ⟪n, Bary Z (P.T θ) (coA s σ₀) (coB s σ₀)⟫ = 0 := by
    rw [coA_flatPos hs.ne', coB_flatPos hs.ne']
    exact inner_bary_zero (P.on₀ θ hθ) (sideN_A P θ)
  have hL1 : ⟪n, Bary Z (P.T θ) (coA s σ₁) (coB s σ₁)⟫ = 0 := by
    rw [coA_flatPos hs.ne', coB_flatPos hs.ne']
    exact inner_bary_zero (P.on₁ θ hθ) (sideN_B P θ)
  have hsub : A1 P s θ (P.T θ) b ⊆ {z | ⟪n, Bary Z (P.T θ) (coA s z) (coB s z)⟫ < 0 ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, ‖z - (σ₀ + (τ : ℂ) * (σ₁ - σ₀))‖ < b} := by
    rintro ζ ⟨-, -, hI, τ, hτ, hd⟩
    refine ⟨inner_bary_neg (hI θ hθ), τ, hτ, ?_⟩
    have e := flatPos_lerp' s (P.a₀ θ) (P.b₀ θ) (P.a₁ θ) (P.b₁ θ) τ
    simp only [sa, sb] at hd
    rw [e] at hd
    exact hd
  refine (measure_mono hsub).trans ((strip_vol' σ₀ σ₁ hL (fun _ => hL0) (fun _ => hL1) hb).trans
    (le_of_eq ?_))
  rw [norm_sub_rev, norm_flatPos_sub, slen]

/-- The third vertex of a triangle of `𝒯` containing a nondegenerate side along the edge `ij`. -/
theorem A2_third {θ : ℝ} (hθ : θ ∈ P.Θ) {ℓ : Fin 3} (l0 : lam ℓ (P.a₀ θ) (P.b₀ θ) = 0)
    (l1 : lam ℓ (P.a₁ θ) (P.b₁ θ) = 0) (hm : mu ℓ (P.a₀ θ) (P.b₀ θ) ≠ mu ℓ (P.a₁ θ) (P.b₁ θ))
    {i j k₁ : Fin N} (ht₁ : ptri ℓ (P.T θ) = (i, j, k₁)) {T : Fin N × Fin N × Fin N}
    (hT : T ∈ surfTri Z) (hall : ∀ τ ∈ Icc (0 : ℝ) 1, sidePt P θ τ ∈ region Z T) :
    ∃ k, strictExposedTriple (genericRescale Z) i j k ∧
      (∀ m ∈ ({T.1, T.2.1, T.2.2} : Set (Fin N)), m = i ∨ m = j ∨ m = k) ∧
      (i = T.1 ∨ i = T.2.1 ∨ i = T.2.2) ∧ (j = T.1 ∨ j = T.2.1 ∨ j = T.2.2) ∧
      (k = T.1 ∨ k = T.2.1 ∨ k = T.2.2) ∧
      ∃ ℓ' : Fin 3, ∃ o : Bool, ∀ p a b, OnTri Z T p a b →
        OnTri Z (i, j, k) p (ecoord o ℓ' a b) (lam ℓ' a b) := by
  have hside := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => side_on_edge P hθ l0 l1 hτ
  have hst₁ := strict_ptri ℓ (mem_surfTri.mp (P.T_mem θ hθ)).2.2
  rw [ht₁] at hside hst₁
  simp only at hst₁
  set m₀ := mu ℓ (P.a₀ θ) (P.b₀ θ)
  set m₁ := mu ℓ (P.a₁ θ) (P.b₁ θ)
  have h0 := hside 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hside 1 ⟨zero_le_one, le_rfl⟩
  have e0 : (1 - 0) * m₀ + 0 * m₁ = m₀ := by ring
  have e1 : (1 - 1) * m₀ + 1 * m₁ = m₁ := by ring
  rw [e0] at h0; rw [e1] at h1
  have hm0 := h0.1; have hm0' := h0.2.2.1
  have hm1 := h1.1; have hm1' := h1.2.2.1
  have hmid := hside (1 / 2) ⟨by norm_num, by norm_num⟩
  have hp : 0 < (1 - 1 / 2) * m₀ + 1 / 2 * m₁ := by
    rcases hm0.lt_or_eq with h | h
    · linarith
    · rcases hm1.lt_or_eq with h' | h'
      · linarith
      · exact absurd (h.symm.trans h') hm
  have hq : (1 - 1 / 2) * m₀ + 1 / 2 * m₁ < 1 := by
    rcases (show m₀ ≤ 1 by linarith).lt_or_eq with h | h
    · linarith
    · rcases (show m₁ ≤ 1 by linarith).lt_or_eq with h' | h'
      · linarith
      · exact absurd (h.trans h'.symm) hm
  obtain ⟨x, y, w⟩ := T
  obtain ⟨hxy, hyw, hstT⟩ := mem_surfTri.mp hT
  simp only at hxy hyw hstT
  obtain ⟨c', d', hp'⟩ := hall (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨hi, hj⟩ := generic_edge_int hZ hinj hpos (has4_fin hN) hst₁ hstT hmid hp hq hp'
  obtain ⟨ℓ', k, hor, -, -, -⟩ := ptri_of_mem2 hxy.ne hyw.ne (hxy.trans hyw).ne hst₁.1 hi hj
  have hstk : strictExposedTriple (genericRescale Z) i j k := by
    have := strict_ptri ℓ' (t := (x, y, w)) hstT
    rcases hor with h | h <;> rw [h] at this
    · exact this
    · exact strict_swap12 this
  obtain ⟨hv, hiv, hjv, hkv⟩ := ptri_vert hor
  obtain ⟨o, horient⟩ := onTri_orient (V := Z) hor
  exact ⟨k, hstk, hv, hiv, hjv, hkv, ℓ', o, horient⟩

include hs in
theorem vol_A2 {θ : ℝ} (hθ : θ ∈ P.Θ) {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {b : ℝ}
    (hb : 0 ≤ b) : volume (A2 P s θ T b) ≤ ENNReal.ofReal (b * (slen P s θ + 4 * b)) := by
  by_cases hne : (A2 P s θ T b).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le
  obtain ⟨-, -, -, hal, hall, -⟩ := hne
  obtain ⟨ℓ, l0, l1⟩ := lam_of_along hal
  have hside := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) => side_on_edge P hθ l0 l1 hτ
  set m₀ := mu ℓ (P.a₀ θ) (P.b₀ θ)
  set m₁ := mu ℓ (P.a₁ θ) (P.b₁ θ)
  have hlen : slen P s θ = ‖flatPos s m₁ 0 - flatPos s m₀ 0‖ := by
    rw [slen, ← norm_flatPos_sub, norm_sub_rev, ← flat_ptri ℓ, l0, l1]
  have hslen0 : 0 ≤ slen P s θ := Real.sqrt_nonneg _
  by_cases hm : m₀ = m₁
  · -- a degenerate side is a single point
    have hpt : ∀ τ ∈ Icc (0 : ℝ) 1, sidePt P θ τ = sidePt P θ 0 := by
      intro τ hτ
      have hx : (1 - τ) * m₀ + τ * m₁ = (1 - 0) * m₀ + 0 * m₁ := by rw [hm]; ring
      rw [(hside τ hτ).2.2.2, (hside 0 ⟨le_rfl, zero_le_one⟩).2.2.2, hx]
    obtain ⟨c, d, hcd⟩ := hall 0 ⟨le_rfl, zero_le_one⟩
    refine (measure_mono fun ζ hζ => ?_).trans ((vol_ball_le (flatPos s c d) hb).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith)))
    obtain ⟨-, -, -, -, τ, hτ, c', d', h', hd⟩ := hζ
    rw [hpt τ hτ] at h'
    obtain ⟨rfl, rfl⟩ := surfTri_uniq hZ hinj hpos hN hT h' hcd
    simpa [Metric.mem_ball, dist_eq_norm] using hd
  · generalize ht₁ : ptri ℓ (P.T θ) = t₁ at hside
    obtain ⟨i, j, k₁⟩ := t₁
    obtain ⟨k, hstk, -, -, -, -, ℓ', o, horient⟩ :=
      A2_third hZ hinj hpos hN P hθ l0 l1 hm ht₁ hT hall
    set Φ : ℂ → ℂ := fun ζ =>
      flatPos s (ecoord o ℓ' (coA s ζ) (coB s ζ)) (lam ℓ' (coA s ζ) (coB s ζ))
    have hΦ : ∀ x y, ‖Φ x - Φ y‖ = ‖x - y‖ := fun x y => by
      simp only [Φ]; rw [flat_ecoord, flatPos_co hs.ne', flatPos_co hs.ne']
    set σ₀ := flatPos s m₀ 0
    set σ₁ := flatPos s m₁ 0
    have him : ∀ m, (flatPos s m 0).im = 0 := fun m => by rw [im_flatPos]; ring
    refine (vol_le_of_iso hΦ (S' := {w | -w.im < 0 ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, ‖w - (σ₀ + (τ : ℂ) * (σ₁ - σ₀))‖ < b}) ?_).trans ?_
    · rintro _ ⟨ζ, ⟨hζ, -, -, -, τ, hτ, c, d, hcd, hd⟩, rfl⟩
      refine ⟨?_, τ, hτ, ?_⟩
      · simp only [Φ, im_flatPos]
        have := lam_pos ℓ' hζ.1 hζ.2.1 hζ.2.2
        have : 0 < s * (√3 / 2) * lam ℓ' (coA s ζ) (coB s ζ) := by positivity
        linarith
      · have h1 := horient _ _ _ hcd
        have h2 := onTri_edge_swap (k' := k) (hside τ hτ)
        obtain ⟨e1, e2⟩ := generic_uniq hZ hinj hpos (has4_fin hN) hstk h1 h2
        have e3 : flatPos s ((1 - τ) * m₀ + τ * m₁) 0 = σ₀ + (τ : ℂ) * (σ₁ - σ₀) := by
          simp only [σ₀, σ₁, flatPos, flatVec]; push_cast; ring
        have e4 : flatPos s ((1 - τ) * m₀ + τ * m₁) 0 =
            flatPos s (ecoord o ℓ' c d) (lam ℓ' c d) := by rw [e1, e2]
        rw [← e3, e4]
        have := flat_ecoord o ℓ' s (coA s ζ) (coB s ζ) c d
        rw [flatPos_co hs.ne'] at this
        simp only [Φ]; rw [this]; exact hd
    · refine (strip_vol' σ₀ σ₁ (L := fun w => -w.im) (pL := 0) (qL := -1) (rL := 0)
        (fun z => by ring) (fun _ => by simp [σ₀, him]) (fun _ => by simp [σ₁, him]) hb).trans
        (le_of_eq ?_)
      rw [hlen]

/-- A nondegenerate side along an edge has its collar in at most one triangle besides `T_θ`. -/
theorem A2_unique {θ : ℝ} (hθ : θ ∈ P.Θ) (hlen : slen P s θ ≠ 0) {b : ℝ}
    {T T' : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (hT' : T' ∈ surfTri Z)
    (h : (A2 P s θ T b).Nonempty) (h' : (A2 P s θ T' b).Nonempty) : T = T' := by
  obtain ⟨-, -, hTne, hal, hall, -⟩ := h
  obtain ⟨-, -, hTne', -, hall', -⟩ := h'
  obtain ⟨ℓ, l0, l1⟩ := lam_of_along hal
  have hm : mu ℓ (P.a₀ θ) (P.b₀ θ) ≠ mu ℓ (P.a₁ θ) (P.b₁ θ) := by
    intro e; apply hlen
    rw [slen, ← norm_flatPos_sub, ← flat_ptri ℓ, l0, l1, e, sub_self, norm_zero]
  have hTθ := P.T_mem θ hθ
  have hst₁ := strict_ptri ℓ (mem_surfTri.mp hTθ).2.2
  generalize ht₁ : ptri ℓ (P.T θ) = t₁ at hst₁
  obtain ⟨i, j, k₁⟩ := t₁
  simp only at hst₁
  obtain ⟨-, hiθ, hjθ, hkθ⟩ := ptri_vert (Or.inl ht₁)
  obtain ⟨k₂, -, -, hall2⟩ := exists_partner hZ hinj hpos hN hst₁
  obtain ⟨k, hk, hvT, hiT, hjT, hkT, -⟩ := A2_third hZ hinj hpos hN P hθ l0 l1 hm ht₁ hT hall
  obtain ⟨k', hk', hvT', hiT', hjT', hkT', -⟩ :=
    A2_third hZ hinj hpos hN P hθ l0 l1 hm ht₁ hT' hall'
  have sort_eq : ∀ {U U' : Fin N × Fin N × Fin N}, U ∈ surfTri Z → U' ∈ surfTri Z →
      (∀ m ∈ ({U'.1, U'.2.1, U'.2.2} : Set (Fin N)), m = U.1 ∨ m = U.2.1 ∨ m = U.2.2) →
      U' = U := by
    intro U U' hU hU' hsub
    obtain ⟨u1, u2, u3⟩ := U
    obtain ⟨v1, v2, v3⟩ := U'
    obtain ⟨a1, a2, -⟩ := mem_surfTri.mp hU
    obtain ⟨b1, b2, -⟩ := mem_surfTri.mp hU'
    exact sorted_eq a1 a2 b1 b2 hsub
  have hk1 : k ≠ k₁ := by
    intro e
    apply hTne
    refine (sort_eq hTθ hT fun m hm => ?_).symm
    rcases hvT m hm with rfl | rfl | rfl
    exacts [hiθ, hjθ, e ▸ hkθ]
  have hk1' : k' ≠ k₁ := by
    intro e
    apply hTne'
    refine (sort_eq hTθ hT' fun m hm => ?_).symm
    rcases hvT' m hm with rfl | rfl | rfl
    exacts [hiθ, hjθ, e ▸ hkθ]
  have hkk : k = k' := by
    rcases hall2 k hk with e | e
    · exact absurd e hk1
    rcases hall2 k' hk' with e' | e'
    · exact absurd e' hk1'
    rw [e, e']
  subst hkk
  exact sort_eq hT' hT fun m hm => by
    rcases hvT m hm with rfl | rfl | rfl
    exacts [hiT', hjT', hkT']

end Vol

theorem slen_nonneg {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
    (s θ : ℝ) : 0 ≤ slen P s θ := Real.sqrt_nonneg _

/-! ## 11. Band area and the averaged front length (brick (m5d)) -/

section Area

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
  {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) (P : PolyData Z x₀ e₁ e₂ ρ) (h3 : 3 ≤ P.Θ.card)
  {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}
include hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ h3

/-- The inner collar of a side along an edge is empty (`T_θ°` lies outside `I`). -/
theorem A1_empty {θ : ℝ} (hθ : θ ∈ P.Θ) (hal : Along P θ) (T : Fin N × Fin N × Fin N) (b : ℝ) :
    A1 P s θ T b = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ζ hζ => ?_
  obtain ⟨hζT, hT, hI, -⟩ := hζ
  subst hT
  have k1 := along_pos hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3 hθ hal hζT.1 hζT.2.1 hζT.2.2
  have k2 := inner_bary_neg (hI θ hθ)
  linarith

include hZ hinj hpos hN hs

/-- **Band area (brick (m5d)).** With the active sources off `I` and `f ≤ a` off `I`, the band
`{a < f < b}` has total flat area at most `b · len(P) + C b²` for `b ≤ b₀`. -/
theorem band_area_le {K b₀ : ℝ} (hK : 0 ≤ K) (hcfg : Cfg P s K b₀)
    (hsrc : ∀ a ∈ W, Sr.Y a ∉ Inside P) {a b : ℝ} (hb : 0 < b) (hbb : b ≤ b₀)
    (hout : ∀ p : Space, ‖p‖ = 1 → p ∉ Inside P → fW Z s Sr W hW oW p ≤ a) :
    ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ a < Ftri Z s Sr W hW oW T z ∧
      Ftri Z s Sr W hW oW T z < b} ≤
      ENNReal.ofReal (b * P.len s + (4 * (surfTri Z).card * (Qpts Z P).card * (K + 6) ^ 2 +
        4 * ((surfTri Z).card + 1) * P.Θ.card) * b ^ 2) := by
  classical
  have hb0 := hb.le
  have hr0 : 0 ≤ (K + 6) * b := by positivity
  have hTb : ∀ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ a < Ftri Z s Sr W hW oW T z ∧
      Ftri Z s Sr W hW oW T z < b} ≤ volume (CB Z P s T ((K + 6) * b)) +
        ∑ θ ∈ P.Θ, volume (A1 P s θ T b ∪ A2 P s θ T b) := by
    intro T hT
    refine (measure_mono (t := CB Z P s T ((K + 6) * b) ∪
      ⋃ θ ∈ P.Θ, (A1 P s θ T b ∪ A2 P s θ T b)) ?_).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    rintro ζ ⟨hζ, ha, hb'⟩
    simp only [Ftri, Set.piecewise_eq_of_mem _ _ _ hζ] at ha hb'
    have hon := onTri_ptT (Z := Z) (T := T) hζ.1.le hζ.2.1.le hζ.2.2.le
    have hu := region_unit (surfTri_weak hZ hinj hpos hN hT).nonDeg ⟨_, _, hon⟩
    have hI : ptT Z T (coA s ζ) (coB s ζ) ∈ Inside P := by
      by_contra hc; have := hout _ hu hc; linarith
    rcases band_classify hZ hinj hpos hN hs hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3 hK hb hbb hcfg
      hsrc hT hζ hI hb' with h | ⟨θ, hθ, h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨θ, hθ, h⟩)
  have hθb : ∀ θ ∈ P.Θ, ∑ T ∈ surfTri Z, volume (A1 P s θ T b ∪ A2 P s θ T b) ≤
      ENNReal.ofReal (b * slen P s θ + 4 * ((surfTri Z).card + 1) * b ^ 2) := by
    intro θ hθ
    have hsl := slen_nonneg P s θ
    have hA2e : ¬ Along P θ → ∀ U, A2 P s θ U b = ∅ := fun hal U =>
      Set.eq_empty_iff_forall_notMem.mpr fun ζ hζ => hal hζ.2.2.1
    have hper : ∀ T ∈ surfTri Z, volume (A1 P s θ T b ∪ A2 P s θ T b) ≤
        ENNReal.ofReal (b * (slen P s θ + 4 * b)) := by
      intro T hT
      by_cases hal : Along P θ
      · rw [A1_empty hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3 hθ hal, Set.empty_union]
        exact vol_A2 hZ hinj hpos hN hs P hθ hT hb0
      · rw [hA2e hal, Set.union_empty]; exact vol_A1 hs P hθ T hb0
    by_cases hl : slen P s θ = 0
    · refine (sum_vol_card _ _ hper (m := (surfTri Z).card)
        (Finset.card_filter_le _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hl]; nlinarith
    · refine (sum_vol_card _ _ hper (m := 1) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · refine Finset.card_le_one.mpr fun T hT T' hT' => ?_
        rw [Finset.mem_filter] at hT hT'
        by_cases hal : Along P θ
        · rw [A1_empty hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3 hθ hal, Set.empty_union] at hT hT'
          exact A2_unique hZ hinj hpos hN P hθ hl hT.1 hT'.1 hT.2 hT'.2
        · rw [hA2e hal, Set.union_empty] at hT hT'
          obtain ⟨ζ, hζ⟩ := hT.2
          obtain ⟨ζ', hζ'⟩ := hT'.2
          exact hζ.2.1.symm.trans hζ'.2.1
      · have : (0 : ℝ) ≤ (surfTri Z).card := Nat.cast_nonneg _
        push_cast; nlinarith
  have hsumT : ∑ T ∈ surfTri Z, volume {z | z ∈ Topen s ∧ a < Ftri Z s Sr W hW oW T z ∧
      Ftri Z s Sr W hW oW T z < b} ≤ ∑ T ∈ surfTri Z, volume (CB Z P s T ((K + 6) * b)) +
        ∑ θ ∈ P.Θ, ∑ T ∈ surfTri Z, volume (A1 P s θ T b ∪ A2 P s θ T b) := by
    calc _ ≤ ∑ T ∈ surfTri Z, (volume (CB Z P s T ((K + 6) * b)) +
          ∑ θ ∈ P.Θ, volume (A1 P s θ T b ∪ A2 P s θ T b)) := Finset.sum_le_sum hTb
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hCBsum : ∑ T ∈ surfTri Z, volume (CB Z P s T ((K + 6) * b)) ≤
      ENNReal.ofReal ((surfTri Z).card * ((Qpts Z P).card * (4 * ((K + 6) * b) ^ 2))) := by
    calc _ ≤ ∑ T ∈ surfTri Z, ENNReal.ofReal ((Qpts Z P).card * (4 * ((K + 6) * b) ^ 2)) :=
          Finset.sum_le_sum fun T hT => vol_CB hZ hinj hpos hN P hT hr0
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg (surfTri Z).card), ENNReal.ofReal_natCast]
  have hnn : ∀ θ ∈ P.Θ, 0 ≤ b * slen P s θ + 4 * ((surfTri Z).card + 1) * b ^ 2 :=
    fun θ _ => add_nonneg (mul_nonneg hb0 (slen_nonneg P s θ)) (by positivity)
  have hAsum : ∑ θ ∈ P.Θ, ∑ T ∈ surfTri Z, volume (A1 P s θ T b ∪ A2 P s θ T b) ≤
      ENNReal.ofReal (∑ θ ∈ P.Θ, (b * slen P s θ + 4 * ((surfTri Z).card + 1) * b ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_le_sum hθb
  refine hsumT.trans ((add_le_add hCBsum hAsum).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg hnn)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← len_eq_sum, Finset.sum_const, nsmul_eq_mul]
  apply le_of_eq
  ring

/-- **Brick (m5d), conclusion.** For every `ε > 0` there are levels `0 < a < b` such that, for any
sources with the active ones off `I` and `f ≤ a` off `I`, some level `u ∈ (a, b)` off any
prescribed null set has front length `Λ(u) ≤ len(P) + ε`. -/
theorem lam_le_len {ε : ℝ} (hε : 0 < ε) : ∃ a b : ℝ, 0 < a ∧ a < b ∧
    ∀ (Sr : Src Z) (W : Finset (Fin Sr.M)) (hW : W.Nonempty) (oW : Fin Sr.M → NNReal),
      (∀ j ∈ W, Sr.Y j ∉ Inside P) →
      (∀ p : Space, ‖p‖ = 1 → p ∉ Inside P → fW Z s Sr W hW oW p ≤ a) →
      ∀ (R : ℝ) (N₀ : Set ℝ), volume N₀ = 0 →
        ∃ u ∈ Ioo a b, u ∉ N₀ ∧ Lam Z s Sr W hW oW R u ≤ P.len s + ε := by
  obtain ⟨K, hK, b₀, hb₀, hcfg⟩ := exists_cfg P hs
  set C : ℝ := 4 * (surfTri Z).card * (Qpts Z P).card * (K + 6) ^ 2 +
    4 * ((surfTri Z).card + 1) * P.Θ.card with hCdef
  have hC : 0 ≤ C := by positivity
  set L := P.len s
  have hL : 0 ≤ L := Finset.sum_nonneg fun θ _ => Real.sqrt_nonneg _
  set b := min b₀ (ε / (2 * (C + 1)))
  have hb : 0 < b := lt_min hb₀ (by positivity)
  have hbb : b ≤ b₀ := min_le_left _ _
  have hbC : C * b < ε / 2 := by
    have h1 : b ≤ ε / (2 * (C + 1)) := min_le_right _ _
    have h2 : C * b ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h1 hC
    have h3 : C * (ε / (2 * (C + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hLε : 0 < L + ε := by linarith
  set κ := ε / (4 * (L + ε))
  have hκ : κ * (L + ε) = ε / 4 := by simp only [κ]; field_simp
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hab : b * κ < b := mul_lt_of_lt_one_right hb hκ1
  refine ⟨b * κ, b, mul_pos hb hκ0, hab, ?_⟩
  intro Sr W hW oW hsrc hout R N₀ hN₀
  have hpos' : 0 < (b - b * κ) * (L + ε) := mul_pos (by linarith) hLε
  have hbound := band_area_le hZ hinj hpos hN hs hx₀ he₁ he₂ h01 h02 h12 hρ0 hρ P h3
    (Sr := Sr) (W := W) (hW := hW) (oW := oW) hK hcfg hsrc hb hbb hout
  have hlt : b * L + C * b ^ 2 < (b - b * κ) * (L + ε) := by
    have e : (b - b * κ) * (L + ε) = b * (L + ε) - b * (κ * (L + ε)) := by ring
    rw [e, hκ]
    have := mul_lt_mul_of_pos_left hbC hb
    nlinarith
  obtain ⟨u, hu, huN, hlam⟩ := exists_lam_avg hZ hinj hpos hN hs (R := R) hab hN₀
    (hbound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hpos').mpr hlt))
  exact ⟨u, hu, huN, le_of_mul_le_mul_left hlam (by linarith)⟩

end Area

end RouteAGL
end RSZ
