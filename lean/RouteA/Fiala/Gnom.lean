import Mathlib
import RouteA.Fiala.Nerve
import RouteA.Fiala.AreaSurf

/-!
# Route A, item 8, brick (h1): the gnomonic chart

Brick (h) bounds the Euler characteristic of `Ω̄_u` by a number of components. Its first step
puts all pieces of all triangles into one plane where they are convex, so that
`chiN_le_b0_plane` applies to the global family.

The gnomonic chart about a unit vector `n` is `x ↦ x / ⟪n, x⟫`, followed by a linear
identification of the plane `⟪n, ·⟫ = 1` with `ℂ`. On the open hemisphere `⟪n, x⟫ > 0` of the unit
sphere it is injective. A piece of a triangle `T` is the radial projection of a planar set:
`ptT Z T (coA z) (coB z) = B z / ‖B z‖` with `B` affine in `z`. Its gnomonic image is the image of
the same set under `z ↦ B z / ⟪n, B z⟫`, a projective map, which preserves convexity.

* `convex_proj_image` : `z ↦ (ℓ z)⁻¹ • B z` maps convex sets to convex sets (`B`, `ℓ` affine,
  `ℓ > 0`).
* `gnom`, `injOn_gnom` : the chart and its injectivity on the hemisphere.
* `chiN_le_b0_sphere` : for finitely many compact convex `C i ⊆ ℂ` charted into triangles `T i`
  with `⟪n, B⟫ > 0`, the radial images satisfy `χN ≤ b0`.
-/

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec
open scoped RealInnerProductSpace

section Proj

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- `B` respects affine combinations of two points. -/
def Combo (B : E → F) : Prop :=
  ∀ p q : E, ∀ a b : ℝ, a + b = 1 → B (a • p + b • q) = a • B p + b • B q

/-- **Projective maps preserve convexity.** If `B` and `ℓ` respect affine combinations and
`ℓ > 0` on a convex `C`, then `z ↦ (ℓ z)⁻¹ • B z` maps `C` to a convex set. For `P = φ p`,
`Q = φ q` and `a + b = 1`, the point `z = (α p + β q)/(α + β)`, `α = a/ℓ p`, `β = b/ℓ q`, has
`φ z = a P + b Q`. -/
theorem convex_proj_image {B : E → F} {ℓ : E → ℝ} (hB : Combo B) (hℓ : Combo ℓ) {C : Set E}
    (hC : Convex ℝ C) (hpos : ∀ z ∈ C, 0 < ℓ z) :
    Convex ℝ ((fun z => (ℓ z)⁻¹ • B z) '' C) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  have hp0 := hpos p hp
  have hq0 := hpos q hq
  set α := a / ℓ p with hαd
  set β := b / ℓ q with hβd
  have hα : 0 ≤ α := div_nonneg ha hp0.le
  have hβ : 0 ≤ β := div_nonneg hb hq0.le
  have hs : 0 < α + β := by
    rcases lt_or_eq_of_le (add_nonneg hα hβ) with h | h
    · exact h
    · exfalso
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg hα hβ).1 h.symm
      rw [hαd, div_eq_zero_iff] at h1
      rw [hβd, div_eq_zero_iff] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  have hc : α / (α + β) + β / (α + β) = 1 := by field_simp
  refine ⟨(α / (α + β)) • p + (β / (α + β)) • q,
    hC hp hq (div_nonneg hα hs.le) (div_nonneg hβ hs.le) hc, ?_⟩
  simp only
  rw [hB p q _ _ hc, hℓ p q _ _ hc, smul_eq_mul, smul_eq_mul]
  have hl : α / (α + β) * ℓ p + β / (α + β) * ℓ q = (α + β)⁻¹ := by
    rw [hαd, hβd]; field_simp; rw [hab]
  rw [hl, inv_inv, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hs0 : α + β ≠ 0 := hs.ne'
  congr 2
  · rw [show (α + β) * (α / (α + β)) = α by field_simp, hαd, div_eq_mul_inv]
  · rw [show (α + β) * (β / (α + β)) = β by field_simp, hβd, div_eq_mul_inv]

theorem combo_inner {B : E → Space} (hB : Combo B) (n : Space) : Combo fun z => ⟪n, B z⟫ := by
  intro p q a b hab
  simp only [hB p q a b hab, inner_add_right, inner_smul_right, smul_eq_mul]

end Proj

section Chart

variable {N : ℕ}

theorem coA_combo (s : ℝ) (p q : ℂ) (a b : ℝ) :
    coA s (a • p + b • q) = a * coA s p + b * coA s q := by
  simp only [coA, coB, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  ring

theorem coB_combo (s : ℝ) (p q : ℂ) (a b : ℝ) :
    coB s (a • p + b • q) = a * coB s p + b * coB s q := by
  simp only [coB, Complex.add_im, Complex.smul_im, smul_eq_mul]
  ring

/-- The planar point of the chart, `B z = Bary Z T (coA z) (coB z)`, is affine in `z`. -/
theorem combo_bary (Z : Fin N → Space) (T : Fin N × Fin N × Fin N) (s : ℝ) :
    Combo fun z : ℂ => Bary Z T (coA s z) (coB s z) := by
  intro p q a b hab
  simp only [Bary, bary, coA_combo, coB_combo]
  obtain rfl : b = 1 - a := by linarith
  module

theorem continuous_bary (Z : Fin N → Space) (T : Fin N × Fin N × Fin N) (s : ℝ) :
    Continuous fun z : ℂ => Bary Z T (coA s z) (coB s z) := by
  simp only [Bary, bary, coA, coB]
  fun_prop

end Chart

section Gnom

variable (n : Space)

/-- The part of `x` orthogonal to the unit vector `n`. -/
noncomputable def perpL (hn : ‖n‖ = 1) : Space →ₗ[ℝ] (ℝ ∙ n)ᗮ where
  toFun x := ⟨x - ⟪n, x⟫ • n, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn]
    ring⟩
  map_add' x y := by
    ext1
    simp only [Submodule.coe_add, inner_add_right, add_smul]
    abel
  map_smul' c x := by
    ext1
    simp only [Submodule.coe_smul, inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]

theorem finrank_perp (hn : ‖n‖ = 1) : Module.finrank ℝ (ℝ ∙ n)ᗮ = Module.finrank ℝ ℂ := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  rw [Submodule.finrank_orthogonal_span_singleton (n := 2) hn0, Complex.finrank_real_complex]

/-- The linear part of the gnomonic chart: the orthogonal part, identified with `ℂ`. -/
noncomputable def gL (hn : ‖n‖ = 1) : Space →ₗ[ℝ] ℂ :=
  (LinearEquiv.ofFinrankEq _ _ (finrank_perp n hn)).toLinearMap ∘ₗ perpL n hn

/-- **The gnomonic chart** about `n`. -/
noncomputable def gnom (hn : ‖n‖ = 1) (x : Space) : ℂ := gL n hn ((⟪n, x⟫)⁻¹ • x)

/-- The open hemisphere about `n` (on the unit sphere). -/
def Hemi : Set Space := {x | ‖x‖ = 1 ∧ 0 < ⟪n, x⟫}

theorem gL_inj {hn : ‖n‖ = 1} {x y : Space} (hxy : ⟪n, x⟫ = ⟪n, y⟫)
    (h : gL n hn x = gL n hn y) : x = y := by
  simp only [gL, LinearMap.comp_apply, LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq] at h
  have h' := congrArg Subtype.val h
  simp only [perpL, LinearMap.coe_mk, AddHom.coe_mk, hxy] at h'
  simpa using h'

theorem injOn_gnom (hn : ‖n‖ = 1) : InjOn (gnom n hn) (Hemi n) := by
  rintro x ⟨hx1, hx⟩ y ⟨hy1, hy⟩ h
  have hxy : ⟪n, (⟪n, x⟫)⁻¹ • x⟫ = ⟪n, (⟪n, y⟫)⁻¹ • y⟫ := by
    rw [inner_smul_right, inner_smul_right, inv_mul_cancel₀ hx.ne',
      inv_mul_cancel₀ hy.ne']
  have he := gL_inj n hxy h
  have hx' : x = (⟪n, x⟫ / ⟪n, y⟫) • y := by
    rw [div_eq_mul_inv, mul_smul, ← he, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  have hc : ⟪n, x⟫ / ⟪n, y⟫ = 1 := by
    have := congrArg norm hx'
    rw [norm_smul, hx1, hy1, Real.norm_of_nonneg (div_pos hx hy).le, mul_one] at this
    exact this.symm
  rw [hx', hc, one_smul]

theorem continuous_gL (hn : ‖n‖ = 1) : Continuous (gL n hn) :=
  LinearMap.continuous_of_finiteDimensional _

end Gnom

section Sphere

variable {N : ℕ} {ι : Type*} [Fintype ι]

theorem ptT_facts (Z : Fin N → Space) (T : Fin N × Fin N × Fin N) (a b : ℝ) {n : Space}
    (h : 0 < ⟪n, Bary Z T a b⟫) :
    ptT Z T a b ∈ Hemi n ∧
      (⟪n, ptT Z T a b⟫)⁻¹ • ptT Z T a b = (⟪n, Bary Z T a b⟫)⁻¹ • Bary Z T a b := by
  have hB : Bary Z T a b ≠ 0 := by rintro hB; rw [hB, inner_zero_right] at h; exact lt_irrefl _ h
  have hBn : 0 < ‖Bary Z T a b‖ := norm_pos_iff.2 hB
  have hin : ⟪n, ptT Z T a b⟫ = ‖Bary Z T a b‖⁻¹ * ⟪n, Bary Z T a b⟫ := by
    rw [ptT, inner_smul_right]
  refine ⟨⟨by rw [ptT]; exact norm_smul_inv_norm hB, by rw [hin]; positivity⟩, ?_⟩
  rw [hin, ptT, smul_smul, mul_inv, inv_inv]
  congr 1
  field_simp

/-- **`χN ≤ b0` for pieces on the sphere.** Let `C i ⊆ ℂ` be compact and convex, charted into
the triangles `T i`, with every planar point `B z` in the open half-space `⟪n, ·⟫ > 0`. Then
the radial images `ptT '' C i` satisfy `χN ≤ b0`. The gnomonic chart about `n` is injective on
the hemisphere and maps each image to the convex compact set `gL '' {B z / ⟪n, B z⟫}`. -/
theorem chiN_le_b0_sphere (Z : Fin N → Space) (s : ℝ) {n : Space} (hn : ‖n‖ = 1)
    (T : ι → Fin N × Fin N × Fin N) (C : ι → Set ℂ) (hc : ∀ i, IsCompact (C i))
    (hv : ∀ i, Convex ℝ (C i))
    (hpos : ∀ i, ∀ z ∈ C i, 0 < ⟪n, Bary Z (T i) (coA s z) (coB s z)⟫) :
    chiN (fun i => (fun z => ptT Z (T i) (coA s z) (coB s z)) '' C i) ≤
      b0 (fun i => (fun z => ptT Z (T i) (coA s z) (coB s z)) '' C i) := by
  set K : ι → Set Space := fun i => (fun z => ptT Z (T i) (coA s z) (coB s z)) '' C i with hKd
  have hK : ∀ i, K i ⊆ Hemi n := by
    rintro i _ ⟨z, hz, rfl⟩
    exact (ptT_facts Z (T i) _ _ (hpos i z hz)).1
  rw [← chiN_image K (gnom n hn) (injOn_gnom n hn) hK,
    ← b0_image K (gnom n hn) (injOn_gnom n hn) hK]
  have heq : ∀ i, gnom n hn '' K i = gL n hn '' ((fun z =>
      (⟪n, Bary Z (T i) (coA s z) (coB s z)⟫)⁻¹ • Bary Z (T i) (coA s z) (coB s z)) '' C i) := by
    intro i
    rw [hKd, image_image, image_image]
    refine image_congr fun z hz => ?_
    rw [gnom, (ptT_facts Z (T i) _ _ (hpos i z hz)).2]
  refine chiN_le_b0_plane _ (fun i => ?_) (fun i => ?_)
  · rw [heq i]
    refine ((hc i).image_of_continuousOn ?_).image (continuous_gL n hn)
    have hcb := continuous_bary Z (T i) s
    refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun z hz => (hpos i z hz).ne')
      hcb.continuousOn
    exact (continuous_const.inner hcb).continuousOn
  · rw [heq i]
    exact (convex_proj_image (combo_bary Z (T i) s) (combo_inner (combo_bary Z (T i) s) n)
      (hv i) (hpos i)).linear_image (gL n hn)

end Sphere

end RouteAGL
end RSZ
