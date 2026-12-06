import Mathlib
import RouteA.RF.InnerDom

/-!
# Route A, item 8, milestone M8, brick (m4): the area lower bound of the inner sweep

Plan (gnomonic route):
* (m4a) `disc_in_omega` : the round disc `B(Z_{a₀}, λT′)`, `T′ = e^{−0.011}(17 − 0.01ℓ)`, lies
  in `Ω_{17λ}` (`dL_upper_v` on `surfTri`);
* (m4b) the gnomonic chart about `x₀` turns each flat triangle into a homography
  `H_T : ℂ → ℂ`, with `|det DH_T| = [P₀, u, v]·2/(√3 s²)/⟪x₀, w⟫³ ≤ e^{0.022}` on good triangles
  near `x₀`;
* (m4c) change of variables: `vol(H_T(X)) ≤ e^{0.022} vol(X)`;
* (m4d) the gnomonic disc is covered by the images of the open triangles up to a null set and
  the bad zones (`n_U` discs of radius `≈ r` about the bad vertices);
* (m4e) assembly into the hypothesis `harea` of `inner_sweep_dom` (`RouteAInnerFin`).

This file contains (m4a)–(m4d).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {W : Finset (Fin N)} {hW : W.Nonempty}
  {oW : Fin N → NNReal}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)

include hZ hinj hpos hN hs in
open Classical in
/-- **Brick (m4a): the round disc lies in `Ω_{17λ}`.** If `Z_{a₀}` is a source (offset `0`) and
the bad vertices of triangles meeting `B(Z_{a₀}, ℓλ)` satisfy `2s n_B < 0.01ℓλ`, every unit
vector within round distance `λ e^{−0.011}(17 − 0.01ℓ)` of `Z_{a₀}` has `f < 17λ`. -/
theorem disc_in_omega (hs1 : s ≤ 0.02) (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {a₀ : Fin N} (ha₀ : a₀ ∈ W) {lam ℓ : ℝ}
    (hlt : lam * (exp (-0.011) * (17 - 0.01 * ℓ)) < ℓ * lam)
    (nB : ℕ) (hnB : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ q ∈ region Z t, angle (Z a₀) q < ℓ * lam)).card ≤ nB)
    (hbud : 2 * s * nB < 0.01 * ℓ * lam)
    {p : Space} (hp : ‖p‖ = 1)
    (hang : angle (Z a₀) p ≤ lam * (exp (-0.011) * (17 - 0.01 * ℓ))) :
    fW Z s (Src.self Z) W hW oW p < 17 * lam := by
  have hnd : ∀ t ∈ surfTri Z, NonDeg Z t := fun t ht => (surfTri_weak hZ hinj hpos hN ht).nonDeg
  have hup := dL_upper_v hZ hs hs1 badV hnd hgood (fun q hq => surf_cover hZ hinj hpos hN hq)
    (hZ a₀) hp
  have hcard : ((Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ q ∈ region Z t, angle (Z a₀) q + angle q p = angle (Z a₀) p)).card : ℝ) ≤ nB := by
    have : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
        ∃ q ∈ region Z t, angle (Z a₀) q + angle q p = angle (Z a₀) p)).card ≤
        (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
          ∃ q ∈ region Z t, angle (Z a₀) q < ℓ * lam)).card := by
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨hb, t, ht, htv, q, hq, hsum⟩ := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, t, ht, htv, q, hq, ?_⟩
      have := angle_nonneg q p
      linarith
    exact_mod_cast this.trans hnB
  have he : exp 0.011 * exp (-0.011) = 1 := by rw [← exp_add]; norm_num
  have h1 : exp 0.011 * angle (Z a₀) p ≤ lam * (17 - 0.01 * ℓ) := by
    calc exp 0.011 * angle (Z a₀) p ≤ exp 0.011 * (lam * (exp (-0.011) * (17 - 0.01 * ℓ))) :=
          mul_le_mul_of_nonneg_left hang (exp_pos _).le
      _ = lam * (17 - 0.01 * ℓ) := by
          rw [show exp 0.011 * (lam * (exp (-0.011) * (17 - 0.01 * ℓ)))
            = (exp 0.011 * exp (-0.011)) * (lam * (17 - 0.01 * ℓ)) by ring, he, one_mul]
  have h2 : 2 * s * ((Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ q ∈ region Z t, angle (Z a₀) q + angle q p = angle (Z a₀) p)).card : ℝ) ≤
      2 * s * nB := mul_le_mul_of_nonneg_left hcard (by linarith)
  have hf : fW Z s (Src.self Z) W hW oW p ≤ dL Z (surfTri Z) s (Z a₀) p := by
    refine (Finset.inf'_le _ ha₀).trans ?_
    show (oW a₀ : ℝ) + dL Z (surfTri Z) s (Z a₀) p ≤ _
    rw [hact a₀ ha₀, zero_add]
  linarith

/-! ### (m4b) The gnomonic chart -/

section Gnom

variable (x₀ e₁ e₂ : Space)

/-- The gnomonic chart about `x₀`, with the frame `e₁, e₂` of the tangent plane. -/
def gn (p : Space) : ℂ := ⟨⟪e₁, p⟫ / ⟪x₀, p⟫, ⟪e₂, p⟫ / ⟪x₀, p⟫⟩

/-- Bessel for two orthonormal vectors. -/
theorem bessel2 {e₁ e₂ : Space} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (w : Space) : ⟪e₁, w⟫ ^ 2 + ⟪e₂, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h := sq_nonneg ‖w - ⟪e₁, w⟫ • e₁ - ⟪e₂, w⟫ • e₂‖
  rw [← real_inner_self_eq_norm_sq] at h
  have h1' : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h2' : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h1', h2', h12, h21, real_inner_comm w e₁, real_inner_comm w e₂] at h
  rw [← real_inner_self_eq_norm_sq, real_inner_comm w e₁, real_inner_comm w e₂]
  nlinarith

/-- **Brick (m4b): the gnomonic chart is `1/c²`-Lipschitz on `{⟪x₀, ·⟫ ≥ c}`.** -/
theorem gn_lip {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) {c : ℝ} (hc : 0 < c) {p q : Space} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpc : c ≤ ⟪x₀, p⟫) (hqc : c ≤ ⟪x₀, q⟫) :
    ‖gn x₀ e₁ e₂ p - gn x₀ e₁ e₂ q‖ ≤ ‖p - q‖ / c ^ 2 := by
  set a := ⟪x₀, p⟫ with ha
  set b := ⟪x₀, q⟫ with hb
  have ha0 : 0 < a := hc.trans_le hpc
  have hb0 : 0 < b := hc.trans_le hqc
  set w := b • p - a • q with hw
  -- the difference of the charts
  have hdiff : gn x₀ e₁ e₂ p - gn x₀ e₁ e₂ q = ⟨⟪e₁, w⟫ / (a * b), ⟪e₂, w⟫ / (a * b)⟩ := by
    apply Complex.ext <;>
    · simp only [gn, Complex.sub_re, Complex.sub_im, hw, inner_sub_right,
        real_inner_smul_right, ← ha, ← hb]
      field_simp
  -- `‖w‖ ≤ ‖p - q‖` by Cauchy–Schwarz on the parts orthogonal to `x₀`
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  have hxx : ⟪x₀, x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀]; norm_num
  set c' := ⟪p, q⟫ with hc'
  have hcs := real_inner_mul_inner_self_le (p - a • x₀) (q - b • x₀)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hpp, hqq, hxx, real_inner_comm x₀ p, real_inner_comm x₀ q,
    ← ha, ← hb, ← hc'] at hcs
  have hw2 : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * c' := by
    rw [← real_inner_self_eq_norm_sq, hw]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hpp, hqq, real_inner_comm p q, ← hc']
    ring
  have hpq2 : ‖p - q‖ ^ 2 = 2 - 2 * c' := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, hpp, hqq, real_inner_comm p q, ← hc']
    ring
  have hwle : ‖w‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [hw2, hpq2]; nlinarith [sq_nonneg (1 - c')]
  have hbes := bessel2 h1 h2 h12 w
  have hab : c ^ 2 ≤ a * b := by nlinarith
  have hab0 : 0 < a * b := by positivity
  have hn2 : ‖gn x₀ e₁ e₂ p - gn x₀ e₁ e₂ q‖ ^ 2 ≤ (‖p - q‖ / c ^ 2) ^ 2 := by
    rw [hdiff, Complex.sq_norm, Complex.normSq_mk, div_pow]
    have : ⟪e₁, w⟫ / (a * b) * (⟪e₁, w⟫ / (a * b)) + ⟪e₂, w⟫ / (a * b) * (⟪e₂, w⟫ / (a * b))
        = (⟪e₁, w⟫ ^ 2 + ⟪e₂, w⟫ ^ 2) / (a * b) ^ 2 := by field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc4 : (c ^ 2) ^ 2 ≤ (a * b) ^ 2 := by nlinarith
    calc (⟪e₁, w⟫ ^ 2 + ⟪e₂, w⟫ ^ 2) * (c ^ 2) ^ 2 ≤ ‖p - q‖ ^ 2 * (c ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (hbes.trans hwle) (by positivity)
      _ ≤ ‖p - q‖ ^ 2 * (a * b) ^ 2 := mul_le_mul_of_nonneg_left hc4 (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hn2

end Gnom

/-! ### (m4c) Lipschitz maps and area in `ℂ` -/

/-- A `K`-Lipschitz map of `ℂ` multiplies area by at most `K²`. -/
theorem vol_image_le_lip {f : ℂ → ℂ} {K : NNReal} {X : Set ℂ} (h : LipschitzOnWith K f X) :
    MeasureTheory.volume (f '' X) ≤ (K : ENNReal) ^ 2 * MeasureTheory.volume X := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Complex.finrank_real_complex,
    MeasureTheory.Measure.euclideanHausdorffMeasure_def]
  simp only [MeasureTheory.Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have := h.hausdorffMeasure_image_le (d := ((2 : ℕ) : ℝ)) (by norm_num)
  rw [show ((2 : ℕ) : ℝ) = (2 : ℕ) by rfl, ENNReal.rpow_natCast] at this
  calc _ ≤ _ * ((K : ENNReal) ^ 2 * MeasureTheory.Measure.hausdorffMeasure ((2 : ℕ) : ℝ) X) :=
        by gcongr
    _ = _ := by ring

/-! ### Null lines in `ℂ` -/

/-- A level set of a nonzero `ℝ`-linear functional on `ℂ` is null. -/
theorem null_level (φ : ℂ →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (c : ℝ) :
    MeasureTheory.volume {z : ℂ | φ z = c} = 0 := by
  rcases Set.eq_empty_or_nonempty {z : ℂ | φ z = c} with h | ⟨z₀, hz₀⟩
  · rw [h, MeasureTheory.measure_empty]
  have hker : MeasureTheory.volume (LinearMap.ker φ : Set ℂ) = 0 := by
    refine MeasureTheory.Measure.addHaar_submodule _ _ ?_
    intro htop
    exact hφ (LinearMap.ker_eq_top.mp htop)
  have e : {z : ℂ | φ z = c} = (fun z => z + -z₀) ⁻¹' (LinearMap.ker φ : Set ℂ) := by
    ext z
    simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add,
      map_neg]
    rw [show φ z₀ = c from hz₀]
    constructor <;> intro h <;> linarith
  rw [e, MeasureTheory.measure_preimage_add_right]
  exact hker

/-- The three edge lines of the flat triangle are null. -/
theorem null_edges {s : ℝ} (hs : 0 < s) :
    MeasureTheory.volume {z : ℂ | coA s z = 0 ∨ coB s z = 0 ∨ coA s z + coB s z = 1} = 0 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  set φB : ℂ →ₗ[ℝ] ℝ := (2 / (s * √3)) • Complex.imLm with hφB
  set φA : ℂ →ₗ[ℝ] ℝ := (1 / s) • Complex.reLm - (1 / (s * √3)) • Complex.imLm with hφA
  have eB : ∀ z, coB s z = φB z := fun z => by
    simp only [hφB, coB, LinearMap.smul_apply, Complex.imLm_coe, smul_eq_mul]; ring
  have eA : ∀ z, coA s z = φA z := fun z => by
    simp only [hφA, coA, coB, LinearMap.sub_apply, LinearMap.smul_apply, Complex.imLm_coe,
      Complex.reLm_coe, smul_eq_mul]
    field_simp
  have hB0 : φB ≠ 0 := fun h => by
    have := LinearMap.congr_fun h Complex.I
    rw [← eB] at this
    simp [coB] at this
    exact absurd this (by positivity)
  have hA0 : φA ≠ 0 := fun h => by
    have := LinearMap.congr_fun h 1
    rw [← eA] at this
    simp [coA, coB] at this
    exact hs.ne' this
  have hAB0 : φA + φB ≠ 0 := fun h => by
    have := LinearMap.congr_fun h 1
    rw [LinearMap.add_apply, ← eA, ← eB] at this
    simp [coA, coB] at this
    exact hs.ne' this
  refine MeasureTheory.measure_mono_null (t := {z | φA z = 0} ∪ {z | φB z = 0} ∪
    {z | (φA + φB) z = 1}) ?_ (MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null (null_level φA hA0 0) (null_level φB hB0 0))
      (null_level _ hAB0 1))
  rintro z (h | h | h)
  · exact Or.inl (Or.inl (by rw [mem_setOf_eq, ← eA]; exact h))
  · exact Or.inl (Or.inr (by rw [mem_setOf_eq, ← eB]; exact h))
  · exact Or.inr (by rw [mem_setOf_eq, LinearMap.add_apply, ← eA, ← eB]; exact h)

/-! ### (m4c) One good triangle -/

section Tri

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ}

/-- The flat triangle `T` read in the gnomonic chart: a homography `H_T : ℂ → ℂ`. -/
def HT (Z : Fin N → Space) (s : ℝ) (x₀ e₁ e₂ : Space) (T : Fin N × Fin N × Fin N) (z : ℂ) : ℂ :=
  gn x₀ e₁ e₂ (ptT Z T (coA s z) (coB s z))

theorem chord_le_sphDist {p q : Space} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - q‖ ≤ sphDist p q :=
  chord_le_arc (norm_nonneg _) ((norm_sub_le p q).trans (by rw [hp, hq]; norm_num))

/-- **Brick (m4c): `H_T` is `e^{0.011}/c²`-Lipschitz** on any part `X` of the closed flat
triangle of a good `T` on which `⟪x₀, ·⟫ ≥ c`. -/
theorem HT_lip (hZ : ∀ i, ‖Z i‖ = 1) (hs : 0 < s) (hs1 : s ≤ 0.02)
    {T : Fin N × Fin N × Fin N} (hnd : NonDeg Z T)
    (hg : triGood s (Z T.1) (Z T.2.1) (Z T.2.2)) {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) {c : ℝ} (hc : 0 < c) {X : Set ℂ}
    (hXT : ∀ z ∈ X, 0 ≤ coA s z ∧ 0 ≤ coB s z ∧ coA s z + coB s z ≤ 1)
    (hXc : ∀ z ∈ X, c ≤ ⟪x₀, ptT Z T (coA s z) (coB s z)⟫) :
    LipschitzOnWith (Real.toNNReal (exp 0.011 / c ^ 2)) (HT Z s x₀ e₁ e₂ T) X := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  have hu : ∀ w ∈ X, ‖ptT Z T (coA s w) (coB s w)‖ = 1 := fun w hw =>
    region_unit hnd ⟨_, _, onTri_ptT (hXT w hw).1 (hXT w hw).2.1 (hXT w hw).2.2⟩
  obtain ⟨ha, hb, hab⟩ := hXT z hz
  obtain ⟨ha', hb', hab'⟩ := hXT z' hz'
  have hgs := (good_step (hZ T.1) (hZ T.2.1) (hZ T.2.2) hs hs1 hg ha hb hab ha' hb' hab').2
  have hflat : √(refSq s (coA s z - coA s z') (coB s z - coB s z')) = dist z z' := by
    rw [← norm_flatPos_sub, flatPos_co hs.ne', flatPos_co hs.ne', dist_eq_norm]
  rw [hflat] at hgs
  have hgn := gn_lip hx₀ h1 h2 h12 hc (hu z hz) (hu z' hz') (hXc z hz) (hXc z' hz')
  have hch := chord_le_sphDist (hu z hz) (hu z' hz')
  have hc2 : 0 < c ^ 2 := by positivity
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  calc ‖HT Z s x₀ e₁ e₂ T z - HT Z s x₀ e₁ e₂ T z'‖
      ≤ ‖ptT Z T (coA s z) (coB s z) - ptT Z T (coA s z') (coB s z')‖ / c ^ 2 := hgn
    _ ≤ exp 0.011 * dist z z' / c ^ 2 := by
        refine div_le_div_of_nonneg_right (hch.trans ?_) hc2.le
        exact hgs
    _ = exp 0.011 / c ^ 2 * dist z z' := by ring

/-- **Area of one good triangle.** `vol(H_T(X)) ≤ (e^{0.011}/c²)² vol(X)`. -/
theorem HT_area (hZ : ∀ i, ‖Z i‖ = 1) (hs : 0 < s) (hs1 : s ≤ 0.02)
    {T : Fin N × Fin N × Fin N} (hnd : NonDeg Z T)
    (hg : triGood s (Z T.1) (Z T.2.1) (Z T.2.2)) {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) {c : ℝ} (hc : 0 < c) {X : Set ℂ}
    (hXT : ∀ z ∈ X, 0 ≤ coA s z ∧ 0 ≤ coB s z ∧ coA s z + coB s z ≤ 1)
    (hXc : ∀ z ∈ X, c ≤ ⟪x₀, ptT Z T (coA s z) (coB s z)⟫) :
    MeasureTheory.volume (HT Z s x₀ e₁ e₂ T '' X) ≤
      ENNReal.ofReal ((exp 0.011 / c ^ 2) ^ 2) * MeasureTheory.volume X := by
  refine (vol_image_le_lip (HT_lip hZ hs hs1 hnd hg hx₀ h1 h2 h12 hc hXT hXc)).trans
    (le_of_eq ?_)
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal]

end Tri

/-! ### (m4d) The gnomonic disc is covered -/

section Cover

/-- The inverse gnomonic chart (unnormalized): `q ↦ x₀ + Re q e₁ + Im q e₂`. -/
def Pq (x₀ e₁ e₂ : Space) (q : ℂ) : Space := x₀ + q.re • e₁ + q.im • e₂

variable {x₀ e₁ e₂ : Space} (hx₀ : ‖x₀‖ = 1) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
  (h01 : ⟪x₀, e₁⟫ = 0) (h02 : ⟪x₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)

include hx₀ h1 h2 h01 h02 h12

omit h1 h2 h12 in
theorem inner_Pq (q : ℂ) : ⟪x₀, Pq x₀ e₁ e₂ q⟫ = 1 := by
  have : ⟪x₀, x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀]; norm_num
  simp only [Pq, inner_add_right, real_inner_smul_right, this, h01, h02]
  ring

theorem gn_Pq (q : ℂ) : gn x₀ e₁ e₂ (Pq x₀ e₁ e₂ q) = q := by
  have h10 : ⟪e₁, x₀⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪e₂, x₀⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  rw [gn, inner_Pq hx₀ h01 h02]
  apply Complex.ext <;> simp [Pq, inner_add_right, real_inner_smul_right, h10, h20, h12, h21,
    h1, h2]

omit hx₀ h1 h2 h01 h02 h12 in
theorem gn_smul {t : ℝ} (ht : t ≠ 0) (w : Space) : gn x₀ e₁ e₂ (t • w) = gn x₀ e₁ e₂ w := by
  simp only [gn, real_inner_smul_right]
  apply Complex.ext <;> simp only <;> field_simp

omit hx₀ h01 h02 in
theorem norm_frame (q : ℂ) : ‖q.re • e₁ + q.im • e₂‖ = ‖q‖ := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hsq : ‖q.re • e₁ + q.im • e₂‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h11, h22, h12, h21]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

theorem angle_Pq (q : ℂ) : angle x₀ (Pq x₀ e₁ e₂ q) ≤ ‖q‖ := by
  have hx0 : x₀ ≠ 0 := by rw [← norm_ne_zero_iff, hx₀]; norm_num
  have horth : ⟪x₀, q.re • e₁ + q.im • e₂⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_right, h01, h02]; ring
  have e : Pq x₀ e₁ e₂ q = x₀ + (q.re • e₁ + q.im • e₂) := by rw [Pq, add_assoc]
  rw [e, angle_add_eq_arctan_of_inner_eq_zero horth hx0, norm_frame h1 h2 h12, hx₀, div_one]
  have h0 : 0 ≤ arctan ‖q‖ := arctan_nonneg.mpr (norm_nonneg _)
  calc arctan ‖q‖ ≤ tan (arctan ‖q‖) := le_tan h0 (arctan_lt_pi_div_two _)
    _ = ‖q‖ := tan_arctan _

end Cover

/-! ### (m4d) The covering inequality -/

section CoverMain

include hZ hinj hpos hN hs

open Classical in
/-- **Brick (m4d): covering.** The planar disc `B(0, ρ)` of the gnomonic chart about
`x₀ = Z_{a₀}` is covered by the images `H_T(T° ∩ Ω_{17λ})` of the good triangles, the images of
their edges (null), and `n_U` discs of radius `r/c²` about the bad vertices. Hence
`vol B(0, ρ) ≤ (e^{0.011}/c²)² Σ_T vol(T° ∩ Ω_{17λ}) + n_U vol B(0, r/c²)`. -/
theorem disc_area_cover (hs1 : s ≤ 0.02) (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {a₀ : Fin N} (ha₀ : a₀ ∈ W) {e₁ e₂ : Space}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h01 : ⟪Z a₀, e₁⟫ = 0) (h02 : ⟪Z a₀, e₂⟫ = 0)
    (h12 : ⟪e₁, e₂⟫ = 0) {lam ℓ ρ c : ℝ} (hc : 0 < c)
    (hlt : lam * (exp (-0.011) * (17 - 0.01 * ℓ)) < ℓ * lam)
    (nB : ℕ) (hnB : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ q ∈ region Z t, angle (Z a₀) q < ℓ * lam)).card ≤ nB)
    (hbud : 2 * s * nB < 0.01 * ℓ * lam)
    (hρ : ρ ≤ lam * (exp (-0.011) * (17 - 0.01 * ℓ))) (hρr : ρ + r ≤ ℓ * lam)
    (hcang : ∀ y : Space, ‖y‖ = 1 → angle (Z a₀) y < ℓ * lam → c ≤ ⟪Z a₀, y⟫)
    (homega : ∀ y : Space, ‖y‖ = 1 → fW Z s (Src.self Z) W hW oW y < 17 * lam →
      angle (Z a₀) y < ℓ * lam)
    (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle (Z a₀) p < ℓ * lam)).card ≤ nU) :
    MeasureTheory.volume (Metric.ball (0 : ℂ) ρ) ≤
      ENNReal.ofReal ((exp 0.011 / c ^ 2) ^ 2) *
        ∑ T ∈ surfTri Z, MeasureTheory.volume
          {z | z ∈ Topen s ∧ Ftri Z s (Src.self Z) W hW oW T z < 17 * lam} +
      nU * MeasureTheory.volume (Metric.closedBall (0 : ℂ) (r / c ^ 2)) := by
  set x₀ := Z a₀ with hx₀d
  have hx₀ : ‖x₀‖ = 1 := hZ a₀
  set K := ENNReal.ofReal ((exp 0.011 / c ^ 2) ^ 2) with hK
  set X : Fin N × Fin N × Fin N → Set ℂ :=
    fun T => {z | z ∈ Topen s ∧ Ftri Z s (Src.self Z) W hW oW T z < 17 * lam} with hX
  set Y : Fin N × Fin N × Fin N → Set ℂ := fun T => {z |
    (coA s z = 0 ∨ coB s z = 0 ∨ coA s z + coB s z = 1) ∧
    (0 ≤ coA s z ∧ 0 ≤ coB s z ∧ coA s z + coB s z ≤ 1) ∧
    c ≤ ⟪x₀, ptT Z T (coA s z) (coB s z)⟫} with hY
  set G := (surfTri Z).filter (fun T => ¬ badV T.1) with hG
  set B := Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
    ∃ p ∈ region Z t, angle x₀ p < ℓ * lam) with hB
  have hnd : ∀ T ∈ surfTri Z, NonDeg Z T := fun T hT =>
    (surfTri_weak hZ hinj hpos hN hT).nonDeg
  -- points of `X T` are below the level, hence in the cap
  have hXc : ∀ T ∈ surfTri Z, ∀ z ∈ X T, c ≤ ⟪x₀, ptT Z T (coA s z) (coB s z)⟫ := by
    intro T hT z hz
    obtain ⟨hzT, hzf⟩ := hz
    have hu : ‖ptT Z T (coA s z) (coB s z)‖ = 1 :=
      region_unit (hnd T hT) ⟨_, _, onTri_ptT hzT.1.le hzT.2.1.le hzT.2.2.le⟩
    have hf : fW Z s (Src.self Z) W hW oW (ptT Z T (coA s z) (coB s z)) < 17 * lam := by
      have : Ftri Z s (Src.self Z) W hW oW T z = fW Z s (Src.self Z) W hW oW (ptT Z T (coA s z)
          (coB s z)) := by
        rw [Ftri, Set.piecewise_eq_of_mem _ _ _ hzT]
      rw [← this]; exact hzf
    exact hcang _ hu (homega _ hu hf)
  -- the covering
  have hcov : Metric.ball (0 : ℂ) ρ ⊆
      (⋃ T ∈ G, (HT Z s x₀ e₁ e₂ T '' X T ∪ HT Z s x₀ e₁ e₂ T '' Y T)) ∪
        ⋃ v ∈ B, Metric.closedBall (gn x₀ e₁ e₂ (Z v)) (r / c ^ 2) := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    set w := Pq x₀ e₁ e₂ q with hwd
    have hw1 : ⟪x₀, w⟫ = 1 := inner_Pq hx₀ h01 h02 q
    have hw0 : w ≠ 0 := fun h => by rw [h, inner_zero_right] at hw1; norm_num at hw1
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set p := ‖w‖⁻¹ • w with hpd
    have hp : ‖p‖ = 1 := by
      rw [hpd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
    have hang : angle x₀ p < ρ := by
      rw [hpd, angle_smul_right_of_pos _ _ (inv_pos.mpr hwn)]
      exact (angle_Pq hx₀ h1 h2 h01 h02 h12 q).trans_lt hq
    have hf : fW Z s (Src.self Z) W hW oW p < 17 * lam :=
      disc_in_omega hZ hinj hpos hN hs hs1 badV hgood hact ha₀ hlt nB hnB hbud hp
        (hang.le.trans hρ)
    have hgnp : gn x₀ e₁ e₂ p = q := by
      rw [hpd, gn_smul (inv_pos.mpr hwn).ne', gn_Pq hx₀ h1 h2 h01 h02 h12]
    have hρℓ : ρ ≤ ℓ * lam := by linarith
    have hcp : c ≤ ⟪x₀, p⟫ := hcang p hp (hang.trans_le hρℓ)
    obtain ⟨T, hT, a, b, hon⟩ := surf_cover hZ hinj hpos hN hp
    obtain ⟨ha, hb, hab, hpe⟩ := hon
    have hpt : ptT Z T a b = p := hpe.symm
    by_cases hbad : badV T.1
    · -- a bad triangle: `q` is near the bad vertex
      refine Or.inr (Set.mem_biUnion (x := T.1) ?_ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, T, hT, rfl, p,
          ⟨a, b, ha, hb, hab, hpe⟩, hang.trans_le hρℓ⟩
      · have hvp : angle (Z T.1) p ≤ r := hrad T hT hbad p ⟨a, b, ha, hb, hab, hpe⟩
        have hxv : angle x₀ (Z T.1) < ℓ * lam := by
          have := angle_le_angle_add_angle x₀ p (Z T.1)
          rw [angle_comm p] at this
          linarith
        have hcv := hcang _ (hZ _) hxv
        rw [Metric.mem_closedBall, dist_eq_norm, ← hgnp]
        refine (gn_lip hx₀ h1 h2 h12 hc hp (hZ _) hcp hcv).trans ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine (chord_le_sphDist hp (hZ _)).trans ?_
        rw [sphDist_eq_angle hp (hZ _), angle_comm]
        exact hvp
    · -- a good triangle
      refine Or.inl (Set.mem_biUnion (x := T) (Finset.mem_filter.mpr ⟨hT, hbad⟩) ?_)
      set z := flatPos s a b with hzd
      have hcoA : coA s z = a := coA_flatPos hs.ne' a b
      have hcoB : coB s z = b := coB_flatPos hs.ne' a b
      have hHz : HT Z s x₀ e₁ e₂ T z = q := by
        rw [HT, hcoA, hcoB, hpt, hgnp]
      by_cases hint : 0 < a ∧ 0 < b ∧ a + b < 1
      · refine Or.inl ⟨z, ⟨?_, ?_⟩, hHz⟩
        · show 0 < coA s z ∧ 0 < coB s z ∧ coA s z + coB s z < 1
          rw [hcoA, hcoB]; exact hint
        · have hzT : z ∈ Topen s := by
            show 0 < coA s z ∧ 0 < coB s z ∧ coA s z + coB s z < 1
            rw [hcoA, hcoB]; exact hint
          rw [Ftri, Set.piecewise_eq_of_mem _ _ _ hzT, hcoA, hcoB, hpt]
          exact hf
      · refine Or.inr ⟨z, ⟨?_, ?_, ?_⟩, hHz⟩
        · rw [hcoA, hcoB]
          by_contra hne
          push Not at hne
          exact hint ⟨lt_of_le_of_ne ha (Ne.symm hne.1), lt_of_le_of_ne hb (Ne.symm hne.2.1),
            lt_of_le_of_ne hab hne.2.2⟩
        · rw [hcoA, hcoB]; exact ⟨ha, hb, hab⟩
        · rw [hcoA, hcoB, hpt]; exact hcp
  -- measures
  have hYnull : ∀ T, MeasureTheory.volume (Y T) = 0 := fun T =>
    MeasureTheory.measure_mono_null (fun z hz => hz.1) (null_edges hs)
  have hgoodT : ∀ T ∈ G, MeasureTheory.volume (HT Z s x₀ e₁ e₂ T '' X T ∪
      HT Z s x₀ e₁ e₂ T '' Y T) ≤ K * MeasureTheory.volume (X T) := by
    intro T hTG
    obtain ⟨hT, hgT⟩ := Finset.mem_filter.mp hTG
    have hg := hgood T hT hgT
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    have hA := HT_area hZ hs hs1 (hnd T hT) hg hx₀ h1 h2 h12 hc (X := X T)
      (fun z hz => ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2.le⟩) (hXc T hT)
    have hBd := HT_area hZ hs hs1 (hnd T hT) hg hx₀ h1 h2 h12 hc (X := Y T)
      (fun z hz => hz.2.1) (fun z hz => hz.2.2)
    rw [hYnull T, mul_zero] at hBd
    rw [nonpos_iff_eq_zero.mp hBd, add_zero]
    exact hA
  have hballs : ∀ v ∈ B, MeasureTheory.volume (Metric.closedBall (gn x₀ e₁ e₂ (Z v))
      (r / c ^ 2)) = MeasureTheory.volume (Metric.closedBall (0 : ℂ) (r / c ^ 2)) := by
    intro v _
    rw [Complex.volume_closedBall, Complex.volume_closedBall]
  calc MeasureTheory.volume (Metric.ball (0 : ℂ) ρ)
      ≤ MeasureTheory.volume ((⋃ T ∈ G, (HT Z s x₀ e₁ e₂ T '' X T ∪
          HT Z s x₀ e₁ e₂ T '' Y T)) ∪
          ⋃ v ∈ B, Metric.closedBall (gn x₀ e₁ e₂ (Z v)) (r / c ^ 2)) :=
        MeasureTheory.measure_mono hcov
    _ ≤ ∑ T ∈ G, MeasureTheory.volume (HT Z s x₀ e₁ e₂ T '' X T ∪ HT Z s x₀ e₁ e₂ T '' Y T) +
        ∑ v ∈ B, MeasureTheory.volume (Metric.closedBall (gn x₀ e₁ e₂ (Z v)) (r / c ^ 2)) :=
        (MeasureTheory.measure_union_le _ _).trans (add_le_add
          (MeasureTheory.measure_biUnion_finset_le _ _)
          (MeasureTheory.measure_biUnion_finset_le _ _))
    _ ≤ ∑ T ∈ G, K * MeasureTheory.volume (X T) +
        ∑ v ∈ B, MeasureTheory.volume (Metric.closedBall (0 : ℂ) (r / c ^ 2)) :=
        add_le_add (Finset.sum_le_sum hgoodT) (le_of_eq (Finset.sum_congr rfl hballs))
    _ ≤ K * ∑ T ∈ surfTri Z, MeasureTheory.volume (X T) +
        nU * MeasureTheory.volume (Metric.closedBall (0 : ℂ) (r / c ^ 2)) := by
        refine add_le_add ?_ ?_
        · rw [← Finset.mul_sum]
          gcongr
          exact Finset.filter_subset _ _
        · rw [Finset.sum_const, nsmul_eq_mul]
          gcongr

end CoverMain

end RouteAGL
end RSZ
