import Mathlib
import RouteA.Surface.Tri

/-!
# Route A, item 8, M8 brick (m5b): the inscribed polygon `P` and its `g_L`-length

Outer sweep (paper, proof of Lemma R_F, case `Q ≤ -1`). `∂U` is the round circle of angular
radius `ρ = ℓλ` about `x₀`, parametrized by `cpt θ = cos ρ x₀ + sin ρ (cos θ e₁ + sin θ e₂)`.

* `crossSet` : the angles `θ ∈ [0, 2π)` where `cpt θ` lies on an edge of a triangle of `𝒯`.
  It is finite (`cross_finite`): an edge lies in a plane through `0`, and a plane meets the circle
  in at most two points (`zeros_ncard_le`, roots of a quadratic in `e^{iθ}`).
* `Θ = {0} ∪ crossSet` are the corners of `P`; `nxt Θ θ` is the next corner.
* `arc_tri` : between consecutive corners the arc stays in one closed triangle of `𝒯`
  (connectedness of the arc; distinct triangles of `𝒯` meet only in edges, `surfTri_int`).
* `PolyData` : the polygon. Side `θ` is the flat segment, in the chart of the triangle `T θ`,
  from `cpt θ` to `cpt (nxt θ)`; `PolyData.len` is the sum of the flat side lengths.
* `exists_poly` : **brick (m5b).** `len ≤ e^{0.011} · 2π sin ρ + s (6 n_T + 1)`, where `n_T`
  bounds the number of bad triangles of `𝒯` meeting `∂U` (paper: at most `a_N` per bad side, and
  at most six corners on the edges of one triangle; the extra `1` is the corner `θ = 0`).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real ChandlerSpec
open scoped RealInnerProductSpace

/-! ## Trigonometric helpers -/

theorem arcsin_mul_sin_le {a δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ π / 2) : arcsin (a * sin δ) ≤ a * δ := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have h1 : a * sin δ ≤ sin (a * δ) := by
    have := hc.2 (show (0:ℝ) ∈ Icc 0 π from ⟨le_refl 0, pi_pos.le⟩)
      (show δ ∈ Icc 0 π from ⟨hδ0, by linarith [pi_pos]⟩) (show (0:ℝ) ≤ 1 - a by linarith) ha0
      (by ring)
    simpa [smul_eq_mul, sin_zero] using this
  have had : a * δ ≤ δ := by nlinarith
  calc arcsin (a * sin δ) ≤ arcsin (sin (a * δ)) := arcsin_le_arcsin h1
    _ = a * δ := arcsin_sin (by nlinarith [pi_pos]) (by linarith)

theorem arcsin_mul_sin_le' {a δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ π) : arcsin (a * sin δ) ≤ a * δ := by
  rcases le_or_gt δ (π / 2) with h | h
  · exact arcsin_mul_sin_le ha0 ha1 hδ0 h
  · have := arcsin_mul_sin_le ha0 ha1 (δ := π - δ) (by linarith) (by linarith)
    rw [sin_pi_sub] at this
    have : a * (π - δ) ≤ a * δ := mul_le_mul_of_nonneg_left (by linarith) ha0
    linarith

/-! ## The circle `∂U` -/

/-- The point of `∂U` at angle `θ`. -/
def cpt (x₀ e₁ e₂ : Space) (ρ θ : ℝ) : Space :=
  cos ρ • x₀ + sin ρ • (cos θ • e₁ + sin θ • e₂)

theorem inner_cpt (x₀ e₁ e₂ n : Space) (ρ θ : ℝ) :
    ⟪n, cpt x₀ e₁ e₂ ρ θ⟫ = cos ρ * ⟪n, x₀⟫ + sin ρ * (cos θ * ⟪n, e₁⟫ + sin θ * ⟪n, e₂⟫) := by
  simp only [cpt, inner_add_right, inner_smul_right]

theorem continuous_cpt (x₀ e₁ e₂ : Space) (ρ : ℝ) : Continuous (cpt x₀ e₁ e₂ ρ) := by
  unfold cpt
  fun_prop

section Circle

variable {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
include hx₀ h1 h2 h01 h02 h12

theorem norm_cpt (ρ θ : ℝ) : ‖cpt x₀ e₁ e₂ ρ θ‖ = 1 := by
  have hsq : ‖cpt x₀ e₁ e₂ ρ θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    have e1 := real_inner_self_eq_norm_sq x₀
    have e2 := real_inner_self_eq_norm_sq e₁
    have e3 := real_inner_self_eq_norm_sq e₂
    rw [hx₀] at e1
    rw [h1] at e2
    rw [h2] at e3
    have h10 : ⟪e₁, x₀⟫ = 0 := by rw [real_inner_comm]; exact h01
    have h20 : ⟪e₂, x₀⟫ = 0 := by rw [real_inner_comm]; exact h02
    have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
    simp only [cpt, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, e1, e2, e3,
      h01, h02, h12, h10, h20, h21, RCLike.conj_to_real]
    nlinarith [sin_sq_add_cos_sq ρ, sin_sq_add_cos_sq θ]
  have := norm_nonneg (cpt x₀ e₁ e₂ ρ θ)
  nlinarith

omit hx₀ h01 h02 in
theorem norm_sub_cpt_sq (ρ θ θ' : ℝ) :
    ‖cpt x₀ e₁ e₂ ρ θ - cpt x₀ e₁ e₂ ρ θ'‖ ^ 2 = (2 * sin ρ * sin ((θ - θ') / 2)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have e2 := real_inner_self_eq_norm_sq e₁
  have e3 := real_inner_self_eq_norm_sq e₂
  rw [h1] at e2
  rw [h2] at e3
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hd : cpt x₀ e₁ e₂ ρ θ - cpt x₀ e₁ e₂ ρ θ' =
      sin ρ • ((cos θ - cos θ') • e₁ + (sin θ - sin θ') • e₂) := by
    simp only [cpt, smul_add, sub_smul, smul_sub]
    abel
  rw [hd]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, e2, e3, h12, h21,
    RCLike.conj_to_real]
  have hc : cos (θ - θ') = 1 - 2 * sin ((θ - θ') / 2) ^ 2 := by
    rw [show θ - θ' = 2 * ((θ - θ') / 2) by ring, cos_two_mul, cos_sq']
    ring_nf
  have hc' := cos_sub θ θ'
  have hp1 := sin_sq_add_cos_sq θ
  have hp2 := sin_sq_add_cos_sq θ'
  linear_combination (sin ρ) ^ 2 * (hp1 + hp2 + 2 * hc' - 2 * hc)

omit hx₀ h01 h02 in
/-- **Chord of `∂U` vs arc.** -/
theorem sphDist_cpt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ π / 2) {θ θ' : ℝ} (h : θ ≤ θ')
    (h' : θ' - θ ≤ 2 * π) :
    sphDist (cpt x₀ e₁ e₂ ρ θ) (cpt x₀ e₁ e₂ ρ θ') ≤ sin ρ * (θ' - θ) := by
  have hs0 : 0 ≤ sin ρ := sin_nonneg_of_nonneg_of_le_pi hρ0 (by linarith [pi_pos])
  have hs1 : sin ρ ≤ 1 := sin_le_one ρ
  set δ := (θ' - θ) / 2 with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδπ : δ ≤ π := by rw [hδ]; linarith
  have hsδ : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ0 hδπ
  have hn := norm_sub_cpt_sq (x₀ := x₀) h1 h2 h12 ρ θ θ'
  have hθ : (θ - θ') / 2 = -δ := by rw [hδ]; ring
  rw [hθ, sin_neg] at hn
  have hnorm : ‖cpt x₀ e₁ e₂ ρ θ - cpt x₀ e₁ e₂ ρ θ'‖ = 2 * sin ρ * sin δ := by
    have h0 : 0 ≤ 2 * sin ρ * sin δ := by positivity
    have := norm_nonneg (cpt x₀ e₁ e₂ ρ θ - cpt x₀ e₁ e₂ ρ θ')
    nlinarith [sq_nonneg (‖cpt x₀ e₁ e₂ ρ θ - cpt x₀ e₁ e₂ ρ θ'‖ - 2 * sin ρ * sin δ),
      sq_nonneg (‖cpt x₀ e₁ e₂ ρ θ - cpt x₀ e₁ e₂ ρ θ'‖ + 2 * sin ρ * sin δ)]
  unfold sphDist
  rw [hnorm, show 2 * sin ρ * sin δ / 2 = sin ρ * sin δ by ring]
  have := arcsin_mul_sin_le' hs0 hs1 hδ0 hδπ
  rw [hδ] at this ⊢
  linarith

/-- The frame `x₀, e₁, e₂` is complete. -/
theorem frame_complete {n : Space} (hn0 : ⟪n, x₀⟫ = 0) (hn1 : ⟪n, e₁⟫ = 0) (hn2 : ⟪n, e₂⟫ = 0) :
    n = 0 := by
  let v : Fin 3 → Space := ![x₀, e₁, e₂]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, hx₀, h1, h2, h01, h02, h12, real_inner_comm]
  have hli := hon.linearIndependent
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli]
    simp
  have hmem : n ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    refine Submodule.span_induction (fun w hw => ?_) ?_ (fun x y _ _ hx hy => ?_)
      (fun c x _ hx => ?_) hu
    · obtain ⟨i, rfl⟩ := hw
      fin_cases i <;> simp [v, hn0, hn1, hn2]
    · simp
    · rw [inner_add_right, hx, hy, add_zero]
    · rw [inner_smul_right, hx, mul_zero]
  rw [hspan, Submodule.top_orthogonal_eq_bot] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

/-- **A plane through `0` meets `∂U` in at most two points.** -/
theorem zeros_ncard_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2) {n : Space} (hn : n ≠ 0) :
    {θ | θ ∈ Ico 0 (2 * π) ∧ ⟪n, cpt x₀ e₁ e₂ ρ θ⟫ = 0}.Finite ∧
      {θ | θ ∈ Ico 0 (2 * π) ∧ ⟪n, cpt x₀ e₁ e₂ ρ θ⟫ = 0}.ncard ≤ 2 := by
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
  set Sθ := {θ | θ ∈ Ico 0 (2 * π) ∧ ⟪n, cpt x₀ e₁ e₂ ρ θ⟫ = 0}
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

end Circle

/-! ## Edges of `𝒯` -/

theorem exists_normal (u v : Space) : ∃ n : Space, n ≠ 0 ∧ ⟪n, u⟫ = 0 ∧ ⟪n, v⟫ = 0 := by
  classical
  set K := Submodule.span ℝ (({u, v} : Finset Space) : Set Space)
  have hK : K ≠ ⊤ := by
    intro h
    have h3 : Module.finrank ℝ K = 3 := by rw [h, finrank_top]; simp
    have h2 : Module.finrank ℝ K ≤ 2 :=
      (finrank_span_finset_le_card ({u, v} : Finset Space)).trans
        ((Finset.card_insert_le _ _).trans (by simp))
    omega
  have hKo : Kᗮ ≠ ⊥ := fun h => hK (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  refine ⟨n, hn0, ?_, ?_⟩
  · rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn
  · rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn

/-- A normal of the plane through `0, u, v`. -/
def nrm (u v : Space) : Space := (exists_normal u v).choose

theorem nrm_ne (u v : Space) : nrm u v ≠ 0 := (exists_normal u v).choose_spec.1
theorem nrm_u (u v : Space) : ⟪nrm u v, u⟫ = 0 := (exists_normal u v).choose_spec.2.1
theorem nrm_v (u v : Space) : ⟪nrm u v, v⟫ = 0 := (exists_normal u v).choose_spec.2.2

variable {N : ℕ}

/-- `p` lies on an edge of a triangle of `𝒯`. -/
def onEdge (Z : Fin N → Space) (p : Space) : Prop :=
  ∃ t ∈ surfTri Z, ∃ a b, OnTri Z t p a b ∧ (a = 0 ∨ b = 0 ∨ a + b = 1)

theorem inner_onTri {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} {p : Space} {a b : ℝ}
    (hp : OnTri Z t p a b) (n : Space) :
    ⟪n, p⟫ = ‖Bary Z t a b‖⁻¹ * (⟪n, Z t.1⟫ + a * (⟪n, Z t.2.1⟫ - ⟪n, Z t.1⟫) +
      b * (⟪n, Z t.2.2⟫ - ⟪n, Z t.1⟫)) := by
  rw [hp.2.2.2, inner_smul_right]
  simp only [Bary, bary, inner_add_right, inner_smul_right, inner_sub_right]

/-- A point on an edge of `t` lies on one of the three edge planes. -/
theorem edge_normal {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} {p : Space} {a b : ℝ}
    (hp : OnTri Z t p a b) (he : a = 0 ∨ b = 0 ∨ a + b = 1) :
    ⟪nrm (Z t.1) (Z t.2.2), p⟫ = 0 ∨ ⟪nrm (Z t.1) (Z t.2.1), p⟫ = 0 ∨
      ⟪nrm (Z t.2.1) (Z t.2.2), p⟫ = 0 := by
  rcases he with h | h | h
  · left
    rw [inner_onTri hp, nrm_u, nrm_v, h]
    ring
  · right; left
    rw [inner_onTri hp, nrm_u, nrm_v, h]
    ring
  · right; right
    rw [inner_onTri hp, nrm_u, nrm_v, show b = 1 - a by linarith]
    ring

/-- The angles of `∂U` on the three edge planes of `t`. -/
def edgeSet (Z : Fin N → Space) (x₀ e₁ e₂ : Space) (ρ : ℝ) (t : Fin N × Fin N × Fin N) :
    Set ℝ :=
  {θ | θ ∈ Ico 0 (2 * π) ∧ ⟪nrm (Z t.1) (Z t.2.2), cpt x₀ e₁ e₂ ρ θ⟫ = 0} ∪
    {θ | θ ∈ Ico 0 (2 * π) ∧ ⟪nrm (Z t.1) (Z t.2.1), cpt x₀ e₁ e₂ ρ θ⟫ = 0} ∪
    {θ | θ ∈ Ico 0 (2 * π) ∧ ⟪nrm (Z t.2.1) (Z t.2.2), cpt x₀ e₁ e₂ ρ θ⟫ = 0}

/-- The angles where `∂U` meets an edge of `𝒯`. -/
def crossSet (Z : Fin N → Space) (x₀ e₁ e₂ : Space) (ρ : ℝ) : Set ℝ :=
  {θ | θ ∈ Ico 0 (2 * π) ∧ onEdge Z (cpt x₀ e₁ e₂ ρ θ)}

section Edges

variable {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2)
include hx₀ h1 h2 h01 h02 h12 hρ0 hρ

theorem edgeSet_finite (Z : Fin N → Space) (t : Fin N × Fin N × Fin N) :
    (edgeSet Z x₀ e₁ e₂ ρ t).Finite ∧ (edgeSet Z x₀ e₁ e₂ ρ t).ncard ≤ 6 := by
  have z1 := zeros_ncard_le hx₀ h1 h2 h01 h02 h12 hρ0 hρ (nrm_ne (Z t.1) (Z t.2.2))
  have z2 := zeros_ncard_le hx₀ h1 h2 h01 h02 h12 hρ0 hρ (nrm_ne (Z t.1) (Z t.2.1))
  have z3 := zeros_ncard_le hx₀ h1 h2 h01 h02 h12 hρ0 hρ (nrm_ne (Z t.2.1) (Z t.2.2))
  refine ⟨(z1.1.union z2.1).union z3.1, ?_⟩
  unfold edgeSet
  calc _ ≤ _ + _ := Set.ncard_union_le _ _
    _ ≤ (_ + _) + _ := by gcongr; exact Set.ncard_union_le _ _
    _ ≤ (2 + 2) + 2 := by gcongr <;> first | exact z1.2 | exact z2.2 | exact z3.2
    _ = 6 := by norm_num

theorem cross_finite (Z : Fin N → Space) : (crossSet Z x₀ e₁ e₂ ρ).Finite := by
  refine (Set.Finite.biUnion (surfTri Z).finite_toSet fun t _ =>
    (edgeSet_finite hx₀ h1 h2 h01 h02 h12 hρ0 hρ Z t).1).subset ?_
  rintro θ ⟨hθ, t, ht, a, b, hp, he⟩
  refine mem_iUnion₂.2 ⟨t, ht, ?_⟩
  rcases edge_normal hp he with h | h | h
  · exact Or.inl (Or.inl ⟨hθ, h⟩)
  · exact Or.inl (Or.inr ⟨hθ, h⟩)
  · exact Or.inr ⟨hθ, h⟩

end Edges

/-! ## Consecutive corners -/

open Classical in
/-- The next corner after `θ` (or `2π`). -/
def nxt (Θ : Finset ℝ) (θ : ℝ) : ℝ :=
  if h : (Θ.filter (θ < ·)).Nonempty then (Θ.filter (θ < ·)).min' h else 2 * π

section Nxt

variable {Θ : Finset ℝ} (hΘ : ∀ θ ∈ Θ, θ ∈ Ico 0 (2 * π))
include hΘ

theorem nxt_spec {θ : ℝ} (hθ : θ ∈ Θ) :
    θ < nxt Θ θ ∧ nxt Θ θ ≤ 2 * π ∧ ∀ φ ∈ Θ, θ < φ → nxt Θ θ ≤ φ := by
  classical
  unfold nxt
  split_ifs with h
  · have hm := Finset.min'_mem _ h
    rw [Finset.mem_filter] at hm
    exact ⟨hm.2, (hΘ _ hm.1).2.le,
      fun φ hφ hlt => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hφ, hlt⟩)⟩
  · exact ⟨(hΘ θ hθ).2, le_rfl, fun φ hφ hlt => absurd ⟨φ, Finset.mem_filter.mpr ⟨hφ, hlt⟩⟩ h⟩

/-- **The gaps add up to at most `2π`.** -/
theorem sum_gap_le : ∑ θ ∈ Θ, (nxt Θ θ - θ) ≤ 2 * π := by
  have hdisj : (Θ : Set ℝ).PairwiseDisjoint (fun θ => Ioo θ (nxt Θ θ)) := by
    intro θ₁ h₁ θ₂ h₂ hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (nxt_spec hΘ h₁).2.2 θ₂ h₂ h
      exact Set.disjoint_left.2 fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
    · have := (nxt_spec hΘ h₂).2.2 θ₁ h₁ h
      exact Set.disjoint_left.2 fun x hx1 hx2 => by linarith [hx1.1, hx2.2]
  have hU := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hdisj
    (fun _ _ => measurableSet_Ioo)
  have hsub : (⋃ θ ∈ Θ, Ioo θ (nxt Θ θ)) ⊆ Ioo 0 (2 * π) := by
    intro x hx
    obtain ⟨θ, hθ, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨by linarith [(hΘ θ hθ).1, hx.1], by linarith [hx.2, (nxt_spec hΘ hθ).2.1]⟩
  have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  rw [hU] at hle
  simp only [Real.volume_Ioo] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg (fun θ hθ => by linarith [(nxt_spec hΘ hθ).1])] at hle
  rwa [ENNReal.ofReal_le_ofReal_iff (by linarith [pi_pos]), sub_zero] at hle

end Nxt

/-! ## Arcs between corners -/

section Arc

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
  {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)

theorem interior_of_not_edge {t : Fin N × Fin N × Fin N} (ht : t ∈ surfTri Z) {p : Space}
    {a b : ℝ} (hp : OnTri Z t p a b) (hne : ¬ onEdge Z p) : 0 < a ∧ 0 < b ∧ a + b < 1 := by
  refine ⟨lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2.1 ?_, lt_of_le_of_ne hp.2.2.1 ?_⟩ <;>
    intro h <;> exact hne ⟨t, ht, a, b, hp, by tauto⟩

include hZ hinj hpos hN hx₀ h1 h2 h01 h02 h12 in
/-- **An arc of `∂U` meeting no edge lies in one closed triangle of `𝒯`.** -/
theorem arc_tri (ρ : ℝ) {α β : ℝ} (hαβ : α < β)
    (hno : ∀ φ ∈ Ioo α β, ¬ onEdge Z (cpt x₀ e₁ e₂ ρ φ)) :
    ∃ t ∈ surfTri Z, ∀ φ ∈ Icc α β, cpt x₀ e₁ e₂ ρ φ ∈ region Z t := by
  classical
  have hu1 := norm_cpt hx₀ h1 h2 h01 h02 h12 ρ
  have huniq : ∀ φ ∈ Ioo α β, ∀ t ∈ surfTri Z, ∀ t' ∈ surfTri Z,
      cpt x₀ e₁ e₂ ρ φ ∈ region Z t → cpt x₀ e₁ e₂ ρ φ ∈ region Z t' → t' = t := by
    rintro φ hφ t ht t' ht' ⟨a, b, hp⟩ ⟨a', b', hp'⟩
    obtain ⟨ha, hb, hab⟩ := interior_of_not_edge ht hp (hno φ hφ)
    exact surfTri_int hZ hinj hpos hN ht t' ht' hp ha hb hab hp'
  have hm : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, hm0⟩ := surf_cover hZ hinj hpos hN (hu1 ((α + β) / 2))
  have hcl : ∀ t ∈ surfTri Z, IsClosed (cpt x₀ e₁ e₂ ρ ⁻¹' region Z t) := fun t ht =>
    (region_closed Z t (surfTri_weak hZ hinj hpos hN ht).nonDeg).preimage
      (continuous_cpt _ _ _ _)
  set u := cpt x₀ e₁ e₂ ρ ⁻¹' region Z t₀ with hu_def
  set v := ⋃ t ∈ (surfTri Z).erase t₀, cpt x₀ e₁ e₂ ρ ⁻¹' region Z t with hv_def
  have hu : IsClosed u := hcl t₀ ht₀
  have hv : IsClosed v := isClosed_biUnion_finset fun t ht => hcl t (Finset.mem_of_mem_erase ht)
  have hcov : Ioo α β ⊆ u ∪ v := by
    intro φ _
    obtain ⟨t, ht, hφt⟩ := surf_cover hZ hinj hpos hN (hu1 φ)
    by_cases h : t = t₀
    · left; rw [hu_def, mem_preimage, ← h]; exact hφt
    · right; exact mem_iUnion₂.2 ⟨t, Finset.mem_erase.2 ⟨h, ht⟩, hφt⟩
  have hsub : Ioo α β ⊆ u := by
    intro φ hφ
    rcases hcov hφ with h | h
    · exact h
    · exfalso
      obtain ⟨ψ, hψ, hψu, hψv⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo u v hu hv hcov
        ⟨_, hm, hm0⟩ ⟨φ, hφ, h⟩
      obtain ⟨t, ht, hψt⟩ := mem_iUnion₂.1 hψv
      exact (Finset.mem_erase.1 ht).1
        (huniq ψ hψ t₀ ht₀ t (Finset.mem_of_mem_erase ht) hψu hψt)
  refine ⟨t₀, ht₀, fun φ hφ => ?_⟩
  have hI : Icc α β ⊆ u := by
    rw [← closure_Ioo hαβ.ne]
    exact hu.closure_subset_iff.2 hsub
  exact hI hφ

end Arc

/-! ## The polygon -/

/-- **The polygon `P` inscribed in `∂U`.** Corners `cpt θ`, `θ ∈ Θ`; side `θ` is the flat segment
in the chart of `T θ` from `(a₀ θ, b₀ θ)` (the corner `cpt θ`) to `(a₁ θ, b₁ θ)` (the next
corner), and the arc of `∂U` between the two corners lies in `T θ`. -/
structure PolyData (Z : Fin N → Space) (x₀ e₁ e₂ : Space) (ρ : ℝ) where
  Θ : Finset ℝ
  sub : ∀ θ ∈ Θ, θ ∈ Ico 0 (2 * π)
  zero_mem : (0 : ℝ) ∈ Θ
  cross : crossSet Z x₀ e₁ e₂ ρ ⊆ Θ
  sub_cross : ∀ θ ∈ Θ, θ = 0 ∨ θ ∈ crossSet Z x₀ e₁ e₂ ρ
  T : ℝ → Fin N × Fin N × Fin N
  T_mem : ∀ θ ∈ Θ, T θ ∈ surfTri Z
  arc : ∀ θ ∈ Θ, ∀ φ ∈ Icc θ (nxt Θ θ), cpt x₀ e₁ e₂ ρ φ ∈ region Z (T θ)
  a₀ : ℝ → ℝ
  b₀ : ℝ → ℝ
  a₁ : ℝ → ℝ
  b₁ : ℝ → ℝ
  on₀ : ∀ θ ∈ Θ, OnTri Z (T θ) (cpt x₀ e₁ e₂ ρ θ) (a₀ θ) (b₀ θ)
  on₁ : ∀ θ ∈ Θ, OnTri Z (T θ) (cpt x₀ e₁ e₂ ρ (nxt Θ θ)) (a₁ θ) (b₁ θ)

/-- `length_L(P)`: the sum of the flat side lengths. -/
def PolyData.len {Z : Fin N → Space} {x₀ e₁ e₂ : Space} {ρ : ℝ} (P : PolyData Z x₀ e₁ e₂ ρ)
    (s : ℝ) : ℝ :=
  ∑ θ ∈ P.Θ, √(refSq s (P.a₀ θ - P.a₁ θ) (P.b₀ θ - P.b₁ θ))

section Poly

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
  {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
  {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < π / 2)
include hZ hinj hpos hN hx₀ h1 h2 h01 h02 h12 hρ0 hρ

/-- **The polygon exists.** -/
theorem exists_polyData : Nonempty (PolyData Z x₀ e₁ e₂ ρ) := by
  classical
  have hcf := cross_finite hx₀ h1 h2 h01 h02 h12 hρ0 hρ Z
  set Θ : Finset ℝ := insert 0 hcf.toFinset with hΘ_def
  have hmem : ∀ θ, θ ∈ Θ ↔ θ = 0 ∨ θ ∈ crossSet Z x₀ e₁ e₂ ρ := by
    intro θ; rw [hΘ_def, Finset.mem_insert, Set.Finite.mem_toFinset]
  have hsub : ∀ θ ∈ Θ, θ ∈ Ico 0 (2 * π) := by
    intro θ hθ
    rcases (hmem θ).1 hθ with h | h
    · rw [h]; exact ⟨le_rfl, by positivity⟩
    · exact h.1
  obtain ⟨t₀, ht₀, -⟩ := surf_cover hZ hinj hpos hN (norm_cpt hx₀ h1 h2 h01 h02 h12 ρ 0)
  have hT : ∀ θ, ∃ t, θ ∈ Θ → t ∈ surfTri Z ∧
      ∀ φ ∈ Icc θ (nxt Θ θ), cpt x₀ e₁ e₂ ρ φ ∈ region Z t := by
    intro θ
    by_cases hθ : θ ∈ Θ
    · have hn := nxt_spec hsub hθ
      obtain ⟨t, ht, harc⟩ := arc_tri hZ hinj hpos hN hx₀ h1 h2 h01 h02 h12 ρ hn.1
        (fun φ hφ hon => by
          have hφΘ : φ ∈ Θ := (hmem φ).2 (Or.inr ⟨⟨by linarith [(hsub θ hθ).1, hφ.1],
            by linarith [hφ.2, hn.2.1]⟩, hon⟩)
          linarith [hn.2.2 φ hφΘ hφ.1, hφ.2])
      exact ⟨t, fun _ => ⟨ht, harc⟩⟩
    · exact ⟨t₀, fun h => absurd h hθ⟩
  choose T hT using hT
  have hc : ∀ θ, ∃ q : ℝ × ℝ × ℝ × ℝ, θ ∈ Θ →
      OnTri Z (T θ) (cpt x₀ e₁ e₂ ρ θ) q.1 q.2.1 ∧
        OnTri Z (T θ) (cpt x₀ e₁ e₂ ρ (nxt Θ θ)) q.2.2.1 q.2.2.2 := by
    intro θ
    by_cases hθ : θ ∈ Θ
    · have hn := nxt_spec hsub hθ
      obtain ⟨a, b, hab⟩ := (hT θ hθ).2 θ ⟨le_rfl, hn.1.le⟩
      obtain ⟨a', b', hab'⟩ := (hT θ hθ).2 (nxt Θ θ) ⟨hn.1.le, le_rfl⟩
      exact ⟨(a, b, a', b'), fun _ => ⟨hab, hab'⟩⟩
    · exact ⟨(0, 0, 0, 0), fun h => absurd h hθ⟩
  choose q hq using hc
  exact ⟨{
    Θ := Θ
    sub := hsub
    zero_mem := Finset.mem_insert_self _ _
    cross := fun θ h => (hmem θ).2 (Or.inr h)
    sub_cross := fun θ h => (hmem θ).1 h
    T := T
    T_mem := fun θ h => (hT θ h).1
    arc := fun θ h => (hT θ h).2
    a₀ := fun θ => (q θ).1
    b₀ := fun θ => (q θ).2.1
    a₁ := fun θ => (q θ).2.2.1
    b₁ := fun θ => (q θ).2.2.2
    on₀ := fun θ h => (hq θ h).1
    on₁ := fun θ h => (hq θ h).2 }⟩

open Classical in
/-- **Brick (m5b): `length_L(P) ≤ e^{0.011} · 2π sin ρ + s (6 n_T + 1)`**, where `n_T` bounds
the number of bad triangles of `𝒯` meeting `∂U`. -/
theorem PolyData.len_le (P : PolyData Z x₀ e₁ e₂ ρ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 0.02)
    (nT : ℕ) (hnT : ((surfTri Z).filter (fun t : Fin N × Fin N × Fin N =>
      ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) ∧ ∃ θ, cpt x₀ e₁ e₂ ρ θ ∈ region Z t)).card ≤ nT) :
    P.len s ≤ exp 0.011 * (2 * π * sin ρ) + s * (6 * nT + 1) := by
  classical
  set side := fun θ => √(refSq s (P.a₀ θ - P.a₁ θ) (P.b₀ θ - P.b₁ θ)) with hside
  set bad := fun θ => ¬ triGood s (Z (P.T θ).1) (Z (P.T θ).2.1) (Z (P.T θ).2.2) with hbad
  have hsρ : 0 ≤ sin ρ := sin_nonneg_of_nonneg_of_le_pi hρ0.le (by linarith [pi_pos])
  -- good sides
  have hgood_side : ∀ θ ∈ P.Θ, ¬ bad θ → side θ ≤ exp 0.011 * (sin ρ * (nxt P.Θ θ - θ)) := by
    intro θ hθ hg
    have hn := nxt_spec P.sub hθ
    obtain ⟨ha, hb, hab, e0⟩ := P.on₀ θ hθ
    obtain ⟨ha', hb', hab', e1⟩ := P.on₁ θ hθ
    have hgs := (good_step (hZ _) (hZ _) (hZ _) hs hs1 (not_not.mp hg) ha hb hab ha' hb' hab').1
    have e0' : ‖bary (Z (P.T θ).1) (Z (P.T θ).2.1) (Z (P.T θ).2.2) (P.a₀ θ) (P.b₀ θ)‖⁻¹ •
        bary (Z (P.T θ).1) (Z (P.T θ).2.1) (Z (P.T θ).2.2) (P.a₀ θ) (P.b₀ θ) =
          cpt x₀ e₁ e₂ ρ θ := e0.symm
    have e1' : ‖bary (Z (P.T θ).1) (Z (P.T θ).2.1) (Z (P.T θ).2.2) (P.a₁ θ) (P.b₁ θ)‖⁻¹ •
        bary (Z (P.T θ).1) (Z (P.T θ).2.1) (Z (P.T θ).2.2) (P.a₁ θ) (P.b₁ θ) =
          cpt x₀ e₁ e₂ ρ (nxt P.Θ θ) := e1.symm
    rw [e0', e1'] at hgs
    have hd := sphDist_cpt (x₀ := x₀) h1 h2 h12 hρ0.le hρ.le hn.1.le
      (by linarith [(P.sub θ hθ).1, hn.2.1])
    have hX : side θ ≤ exp 0.011 * sphDist (cpt x₀ e₁ e₂ ρ θ) (cpt x₀ e₁ e₂ ρ (nxt P.Θ θ)) := by
      have := mul_le_mul_of_nonneg_left hgs (exp_pos 0.011).le
      rwa [← mul_assoc, ← exp_add, show (0.011 : ℝ) + -0.011 = 0 by norm_num, exp_zero,
        one_mul] at this
    exact hX.trans (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
  have hgood : ∑ θ ∈ P.Θ.filter (fun θ => ¬ bad θ), side θ ≤ exp 0.011 * (2 * π * sin ρ) := by
    calc ∑ θ ∈ P.Θ.filter (fun θ => ¬ bad θ), side θ
        ≤ ∑ θ ∈ P.Θ.filter (fun θ => ¬ bad θ), exp 0.011 * (sin ρ * (nxt P.Θ θ - θ)) :=
          Finset.sum_le_sum fun θ hθ =>
            hgood_side θ (Finset.mem_filter.1 hθ).1 (Finset.mem_filter.1 hθ).2
      _ ≤ ∑ θ ∈ P.Θ, exp 0.011 * (sin ρ * (nxt P.Θ θ - θ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun θ hθ _ =>
            mul_nonneg (exp_pos _).le (mul_nonneg hsρ (by linarith [(nxt_spec P.sub hθ).1]))
      _ = exp 0.011 * (sin ρ * ∑ θ ∈ P.Θ, (nxt P.Θ θ - θ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ exp 0.011 * (sin ρ * (2 * π)) := by
          gcongr
          exact sum_gap_le P.sub
      _ = exp 0.011 * (2 * π * sin ρ) := by ring
  -- bad sides
  have hcard : (P.Θ.filter bad).card ≤ 6 * nT + 1 := by
    set badTs := (surfTri Z).filter (fun t : Fin N × Fin N × Fin N =>
      ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) ∧ ∃ θ, cpt x₀ e₁ e₂ ρ θ ∈ region Z t)
    have h0 : P.Θ.filter bad ⊆ insert 0 ((P.Θ.erase 0).filter bad) := by
      intro θ hθ
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
      rw [Finset.mem_filter] at hθ
      by_cases h : θ = 0
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, hθ.1⟩, hθ.2⟩
    have hmain : ((P.Θ.erase 0).filter bad).card ≤ 6 * badTs.card := by
      apply Finset.card_le_mul_card_image_of_maps_to (f := P.T)
      · intro θ hθ
        rw [Finset.mem_filter, Finset.mem_erase] at hθ
        have hn := nxt_spec P.sub hθ.1.2
        exact Finset.mem_filter.2 ⟨P.T_mem θ hθ.1.2, hθ.2,
          θ, P.arc θ hθ.1.2 θ ⟨le_rfl, hn.1.le⟩⟩
      · intro t ht
        have hfin := edgeSet_finite hx₀ h1 h2 h01 h02 h12 hρ0 hρ Z t
        rw [← Set.ncard_coe_finset]
        refine (Set.ncard_le_ncard ?_ hfin.1).trans hfin.2
        intro θ hθ
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_erase] at hθ
        obtain ⟨⟨⟨hθ0, hθΘ⟩, -⟩, hTt⟩ := hθ
        have hcr : θ ∈ crossSet Z x₀ e₁ e₂ ρ := (P.sub_cross θ hθΘ).resolve_left hθ0
        obtain ⟨hIco, t', ht', a', b', hp', he'⟩ := hcr
        have hp := P.on₀ θ hθΘ
        rw [hTt] at hp
        have htT : t ∈ surfTri Z := (Finset.mem_filter.1 ht).1
        have he : P.a₀ θ = 0 ∨ P.b₀ θ = 0 ∨ P.a₀ θ + P.b₀ θ = 1 := by
          by_contra hne
          push Not at hne
          have ha := lt_of_le_of_ne hp.1 (Ne.symm hne.1)
          have hb := lt_of_le_of_ne hp.2.1 (Ne.symm hne.2.1)
          have hab := lt_of_le_of_ne hp.2.2.1 hne.2.2
          have htt := surfTri_int hZ hinj hpos hN htT t' ht' hp ha hb hab hp'
          rw [htt] at hp'
          obtain ⟨rfl, rfl⟩ := surfTri_uniq hZ hinj hpos hN htT hp hp'
          rcases he' with h | h | h
          · exact hne.1 h
          · exact hne.2.1 h
          · exact hne.2.2 h
        rcases edge_normal hp he with h | h | h
        · exact Or.inl (Or.inl ⟨hIco, h⟩)
        · exact Or.inl (Or.inr ⟨hIco, h⟩)
        · exact Or.inr ⟨hIco, h⟩
    calc (P.Θ.filter bad).card ≤ (insert 0 ((P.Θ.erase 0).filter bad)).card :=
          Finset.card_le_card h0
      _ ≤ ((P.Θ.erase 0).filter bad).card + 1 := Finset.card_insert_le _ _
      _ ≤ 6 * badTs.card + 1 := by omega
      _ ≤ 6 * nT + 1 := by omega
  have hbad_side : ∀ θ ∈ P.Θ, side θ ≤ s := by
    intro θ hθ
    obtain ⟨ha, hb, hab, -⟩ := P.on₀ θ hθ
    obtain ⟨ha', hb', hab', -⟩ := P.on₁ θ hθ
    calc side θ ≤ √(s ^ 2) := Real.sqrt_le_sqrt (ref_diam ha hb hab ha' hb' hab')
      _ = s := Real.sqrt_sq hs.le
  have hbadsum : ∑ θ ∈ P.Θ.filter bad, side θ ≤ s * (6 * nT + 1) := by
    calc ∑ θ ∈ P.Θ.filter bad, side θ ≤ ∑ θ ∈ P.Θ.filter bad, s :=
          Finset.sum_le_sum fun θ hθ => hbad_side θ (Finset.mem_filter.1 hθ).1
      _ = s * (P.Θ.filter bad).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ s * (6 * nT + 1) := by
          gcongr
          exact_mod_cast hcard
  have hsplit := Finset.sum_filter_add_sum_filter_not P.Θ bad side
  unfold PolyData.len
  rw [← hsplit]
  linarith

open Classical in
/-- **(m5b), the form used by `rf_outer`:** `length_L(P) ≤ e^{0.011} · 2πρ + s (6 n_T + 1)`
with `ρ = ℓλ` the round radius of `U`. -/
theorem PolyData.len_le_rf (P : PolyData Z x₀ e₁ e₂ ρ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 0.02)
    (nT : ℕ) (hnT : ((surfTri Z).filter (fun t : Fin N × Fin N × Fin N =>
      ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) ∧ ∃ θ, cpt x₀ e₁ e₂ ρ θ ∈ region Z t)).card ≤ nT) :
    P.len s ≤ exp 0.011 * (2 * π * ρ) + s * (6 * nT + 1) := by
  have h := P.len_le hZ hinj hpos hN hx₀ h1 h2 h01 h02 h12 hρ0 hρ hs hs1 nT hnT
  have hsin : sin ρ ≤ ρ := sin_le hρ0.le
  have : exp 0.011 * (2 * π * sin ρ) ≤ exp 0.011 * (2 * π * ρ) := by
    gcongr
  linarith

end Poly

end RouteAGL
end RSZ
