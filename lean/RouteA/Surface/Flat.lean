import Mathlib
import RouteA.Surface.GapS

/-!
# Route A, item 8, milestone M1: coordinates and flat distance on the hull triangles


* `bary_sub_bary` : the difference of two points of a planar triangle in edge coordinates.
* `lin_indep_of_unit` : three distinct unit vectors are affinely independent (a line meets the
  sphere in at most two points).
* `inner_Bary_le`, `inner_Bary_of_weak` : a convex combination stays below a supporting level, and
  stays on it for a weakly exposed triangle.
* `region_same_point` : if `p` lies in the spherical triangles of two weakly exposed triples, then
  the two planar points over `p` coincide (the radial scale is `1`, by the two supporting planes).
* `onTri_unique` : barycentric coordinates of a point of a weakly exposed triangle with distinct
  vertices are unique.
* `flatVec`, `sqrt_refSq_eq`, `sqrt_refSq_add_le` : the flat distance `√refSq` is `|s|` times a
  Euclidean norm in `ℂ`, hence satisfies the triangle inequality.
* `interior_unique` : at a point of the relative interior of a strictly exposed triangle `t`, every
  weakly exposed triangle containing the point has the same vertex set as `t`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

section Coords

variable {ι : Type*} {Z : ι → Space}

theorem bary_sub_bary (t : ι × ι × ι) (a b a' b' : ℝ) :
    Bary Z t a b - Bary Z t a' b' =
      (a - a') • (Z t.2.1 - Z t.1) + (b - b') • (Z t.2.2 - Z t.1) := by
  simp only [Bary, bary, sub_smul]; abel

/-- Three distinct unit vectors are affinely independent. -/
theorem lin_indep_of_unit {x y z : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {α β : ℝ}
    (h : α • (y - x) + β • (z - x) = 0) : α = 0 ∧ β = 0 := by
  -- if `β ≠ 0` then `z = x + t (y − x)` lies on the line `xy`, and on the sphere only at `t ∈ {0,1}`
  have key : ∀ {x y z : Space} {α β : ℝ}, ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 → x ≠ y → x ≠ z →
      y ≠ z → α • (y - x) + β • (z - x) = 0 → β = 0 := by
    intro x y z α β hx hy hz hxy hxz hyz h
    by_contra hβ
    set t := -α / β with ht
    have hzt : z = x + t • (y - x) := by
      have h' : β • (z - x) = (-α) • (y - x) := by
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact h
      have e : z - x = t • (y - x) := by
        calc z - x = β⁻¹ • (β • (z - x)) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
          _ = t • (y - x) := by rw [h', smul_smul, ht, div_eq_inv_mul]
      rw [← e]; abel
    set d := y - x with hd
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hdn : 0 < ‖d‖ ^ 2 := by positivity
    have h1 : ‖x + d‖ ^ 2 = 1 := by rw [hd, add_sub_cancel, hy]; norm_num
    have h2 : ‖x + t • d‖ ^ 2 = 1 := by rw [← hzt, hz]; norm_num
    have e1 : ‖x + d‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, d⟫ + ‖d‖ ^ 2 := norm_add_sq_real x d
    have e2 : ‖x + t • d‖ ^ 2 = ‖x‖ ^ 2 + 2 * (t * ⟪x, d⟫) + t ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
    rw [hx] at e1 e2
    -- `t² ‖d‖² + 2t⟪x,d⟫ = 0` and `2⟪x,d⟫ = −‖d‖²`, so `‖d‖² t (t − 1) = 0`
    have ht01 : t * (t - 1) = 0 := by
      have A : 2 * ⟪x, d⟫ + ‖d‖ ^ 2 = 0 := by norm_num at e1; linarith
      have B : 2 * (t * ⟪x, d⟫) + t ^ 2 * ‖d‖ ^ 2 = 0 := by norm_num at e2; linarith
      have : ‖d‖ ^ 2 * (t * (t - 1)) = 0 := by linear_combination B - t * A
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hdn.ne'
      · exact h0
    rcases mul_eq_zero.mp ht01 with h0 | h0
    · apply hxz; rw [hzt, h0, zero_smul, add_zero]
    · apply hyz; rw [hzt, sub_eq_zero.mp h0, one_smul, hd]; abel
  have hβ := key hx hy hz hxy hxz hyz h
  refine ⟨?_, hβ⟩
  rw [hβ, zero_smul, add_zero] at h
  rcases smul_eq_zero.mp h with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.mp h0) hxy.symm

theorem inner_Bary_le {u : Space} {h : ℝ} (hmax : ∀ m, ⟪u, Z m⟫ ≤ h) (t : ι × ι × ι)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) : ⟪u, Bary Z t a b⟫ ≤ h := by
  rw [inner_Bary]
  have h1 := mul_le_mul_of_nonneg_left (hmax t.1) (by linarith : (0 : ℝ) ≤ 1 - a - b)
  have h2 := mul_le_mul_of_nonneg_left (hmax t.2.1) ha
  have h3 := mul_le_mul_of_nonneg_left (hmax t.2.2) hb
  nlinarith

theorem inner_Bary_of_weak {u : Space} {t : ι × ι × ι} (h1 : ⟪u, Z t.2.1⟫ = ⟪u, Z t.1⟫)
    (h2 : ⟪u, Z t.2.2⟫ = ⟪u, Z t.1⟫) (a b : ℝ) : ⟪u, Bary Z t a b⟫ = ⟪u, Z t.1⟫ := by
  rw [inner_Bary, h1, h2]; ring

/-- Two planar points over the same point of the sphere, in two weakly exposed triangles,
coincide. -/
theorem region_same_point {t t' : ι × ι × ι} (ht : WeakExposed Z t) (ht' : WeakExposed Z t')
    {p : Space} {a b a' b' : ℝ} (hp : OnTri Z t p a b) (hp' : OnTri Z t' p a' b') :
    Bary Z t a b = Bary Z t' a' b' := by
  obtain ⟨u, h1, h2, h0, hmax⟩ := ht
  obtain ⟨u', h1', h2', h0', hmax'⟩ := ht'
  set B := Bary Z t a b with hB
  set B' := Bary Z t' a' b' with hB'
  have hB0 : B ≠ 0 := (WeakExposed.nonDeg ⟨u, h1, h2, h0, hmax⟩) a b hp.1 hp.2.1 hp.2.2.1
  have hB0' : B' ≠ 0 := (WeakExposed.nonDeg ⟨u', h1', h2', h0', hmax'⟩) a' b' hp'.1 hp'.2.1
    hp'.2.2.1
  have hn : 0 < ‖B‖ := norm_pos_iff.mpr hB0
  have hn' : 0 < ‖B'‖ := norm_pos_iff.mpr hB0'
  -- `B' = c • B` with `c = ‖B'‖ / ‖B‖`
  set c := ‖B'‖ / ‖B‖ with hc
  have hc0 : 0 < c := div_pos hn' hn
  have hBB : B' = c • B := by
    have e : ‖B‖⁻¹ • B = ‖B'‖⁻¹ • B' := hp.2.2.2.symm.trans hp'.2.2.2
    have := congrArg (fun v => ‖B'‖ • v) e
    simp only [smul_smul, mul_inv_cancel₀ hn'.ne', one_smul] at this
    rw [← this, hc, div_eq_mul_inv]
  -- `⟪u, B'⟫ = c h ≤ h` and `⟪u', B⟫ = h' / c ≤ h'`
  have e1 : ⟪u, B⟫ = ⟪u, Z t.1⟫ := inner_Bary_of_weak h1 h2 a b
  have e1' : ⟪u', B'⟫ = ⟪u', Z t'.1⟫ := inner_Bary_of_weak h1' h2' a' b'
  have l1 : ⟪u, B'⟫ ≤ ⟪u, Z t.1⟫ := inner_Bary_le hmax t' hp'.1 hp'.2.1 hp'.2.2.1
  have l1' : ⟪u', B⟫ ≤ ⟪u', Z t'.1⟫ := inner_Bary_le hmax' t hp.1 hp.2.1 hp.2.2.1
  rw [hBB, real_inner_smul_right, e1] at l1
  rw [hBB, real_inner_smul_right] at e1'
  have hc1 : c ≤ 1 := by
    by_contra hcon; push Not at hcon; nlinarith
  have hc2 : 1 ≤ c := by
    by_contra hcon; push Not at hcon
    have : ⟪u', B⟫ = ⟪u', Z t'.1⟫ / c := by rw [← e1']; field_simp
    rw [this, div_le_iff₀ hc0] at l1'
    nlinarith
  have : c = 1 := le_antisymm hc1 hc2
  rw [hBB, this, one_smul]

/-- Barycentric coordinates in a weakly exposed triangle with distinct vertices are unique. -/
theorem onTri_unique (hZ : ∀ i, ‖Z i‖ = 1) {t : ι × ι × ι} (ht : WeakExposed Z t)
    (hd12 : Z t.1 ≠ Z t.2.1) (hd13 : Z t.1 ≠ Z t.2.2) (hd23 : Z t.2.1 ≠ Z t.2.2)
    {p : Space} {a b a' b' : ℝ} (hp : OnTri Z t p a b) (hp' : OnTri Z t p a' b') :
    a = a' ∧ b = b' := by
  have e := region_same_point ht ht hp hp'
  have h0 := sub_eq_zero.mpr e
  rw [bary_sub_bary] at h0
  obtain ⟨h1, h2⟩ := lin_indep_of_unit (hZ _) (hZ _) (hZ _) hd12 hd13 hd23 h0
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

end Coords

/-! ## The flat distance is a norm distance -/

section FlatNorm

/-- The flat displacement `(da, db)` as a complex number (unit side length). -/
def flatVec (da db : ℝ) : ℂ := (da : ℂ) + (db : ℂ) * ⟨1 / 2, √3 / 2⟩

theorem norm_flatVec_sq (da db : ℝ) : ‖flatVec da db‖ ^ 2 = da ^ 2 + da * db + db ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [flatVec, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

theorem flatVec_add (a b c d : ℝ) : flatVec (a + c) (b + d) = flatVec a b + flatVec c d := by
  simp only [flatVec, Complex.ofReal_add]; ring

theorem flatVec_neg (a b : ℝ) : flatVec (-a) (-b) = -flatVec a b := by
  simp only [flatVec, Complex.ofReal_neg]; ring

theorem sqrt_refSq_eq (s da db : ℝ) : √(refSq s da db) = |s| * ‖flatVec da db‖ := by
  rw [refSq, ← norm_flatVec_sq,
    show s ^ 2 * ‖flatVec da db‖ ^ 2 = (|s| * ‖flatVec da db‖) ^ 2 by rw [mul_pow, sq_abs],
    Real.sqrt_sq (by positivity)]

theorem sqrt_refSq_add_le (s a b c d : ℝ) :
    √(refSq s (a + c) (b + d)) ≤ √(refSq s a b) + √(refSq s c d) := by
  rw [sqrt_refSq_eq, sqrt_refSq_eq, sqrt_refSq_eq, flatVec_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)

theorem sqrt_refSq_comm (s a b : ℝ) : √(refSq s (-a) (-b)) = √(refSq s a b) := by
  rw [sqrt_refSq_eq, sqrt_refSq_eq, flatVec_neg, norm_neg]

end FlatNorm

/-! ## Interior points of strictly exposed triangles -/

section Interior

variable {ι : Type*} {Z : ι → Space}

/-- At a point of the relative interior of a weakly exposed triangle `t`, every weakly exposed
triangle `t'` containing it has all its vertices on the supporting plane of `t`, and the vertices
of `t` lie on every supporting plane of `t'`. -/
theorem interior_coplanar {t t' : ι × ι × ι}
    {u : Space} (h1 : ⟪u, Z t.2.1⟫ = ⟪u, Z t.1⟫) (h2 : ⟪u, Z t.2.2⟫ = ⟪u, Z t.1⟫)
    (h0 : 0 < ⟪u, Z t.1⟫) (hmax : ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z t.1⟫)
    {u' : Space} (h1' : ⟪u', Z t'.2.1⟫ = ⟪u', Z t'.1⟫) (h2' : ⟪u', Z t'.2.2⟫ = ⟪u', Z t'.1⟫)
    (h0' : 0 < ⟪u', Z t'.1⟫) (hmax' : ∀ m, ⟪u', Z m⟫ ≤ ⟪u', Z t'.1⟫)
    {p : Space} {a b a' b' : ℝ} (hp : OnTri Z t p a b) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < 1) (hp' : OnTri Z t' p a' b') :
    ⟪u', Z t.1⟫ = ⟪u', Z t'.1⟫ ∧ ⟪u', Z t.2.1⟫ = ⟪u', Z t'.1⟫ ∧
      ⟪u', Z t.2.2⟫ = ⟪u', Z t'.1⟫ := by
  have e := region_same_point ⟨u, h1, h2, h0, hmax⟩ ⟨u', h1', h2', h0', hmax'⟩ hp hp'
  have ev : ⟪u', Bary Z t a b⟫ = ⟪u', Z t'.1⟫ := by rw [e]; exact inner_Bary_of_weak h1' h2' a' b'
  rw [inner_Bary] at ev
  have m1 := hmax' t.1
  have m2 := hmax' t.2.1
  have m3 := hmax' t.2.2
  -- a convex combination with positive weights attains the maximum only if every term does
  have w1 : 0 < 1 - a - b := by linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hne
    have : ⟪u', Z t.1⟫ < ⟪u', Z t'.1⟫ := lt_of_le_of_ne m1 hne
    nlinarith [mul_le_mul_of_nonneg_left m2 ha.le, mul_le_mul_of_nonneg_left m3 hb.le]
  · by_contra hne
    have : ⟪u', Z t.2.1⟫ < ⟪u', Z t'.1⟫ := lt_of_le_of_ne m2 hne
    nlinarith [mul_le_mul_of_nonneg_left m1 w1.le, mul_le_mul_of_nonneg_left m3 hb.le]
  · by_contra hne
    have : ⟪u', Z t.2.2⟫ < ⟪u', Z t'.1⟫ := lt_of_le_of_ne m3 hne
    nlinarith [mul_le_mul_of_nonneg_left m1 w1.le, mul_le_mul_of_nonneg_left m2 ha.le]

/-- **Interior uniqueness.** At a point of the relative interior of a *strictly* exposed
triangle `t` (no other point on a supporting plane `u`), every weakly exposed triangle containing
the point uses only vertices with the same images as those of `t`. -/
theorem interior_unique_of {t t' : ι × ι × ι}
    (h3 : ∀ α β : ℝ, α • (Z t.2.1 - Z t.1) + β • (Z t.2.2 - Z t.1) = 0 → α = 0 ∧ β = 0)
    {u : Space} (h1 : ⟪u, Z t.2.1⟫ = ⟪u, Z t.1⟫) (h2 : ⟪u, Z t.2.2⟫ = ⟪u, Z t.1⟫)
    (h0 : 0 < ⟪u, Z t.1⟫) (hmax : ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z t.1⟫)
    (hstrict : ∀ m, ⟪u, Z m⟫ = ⟪u, Z t.1⟫ → Z m = Z t.1 ∨ Z m = Z t.2.1 ∨ Z m = Z t.2.2)
    (ht' : WeakExposed Z t') {p : Space} {a b a' b' : ℝ} (hp : OnTri Z t p a b) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b < 1) (hp' : OnTri Z t' p a' b') :
    ∀ m ∈ ({t'.1, t'.2.1, t'.2.2} : Set ι), Z m = Z t.1 ∨ Z m = Z t.2.1 ∨ Z m = Z t.2.2 := by
  obtain ⟨u', h1', h2', h0', hmax'⟩ := ht'
  obtain ⟨c1, c2, c3⟩ := interior_coplanar h1 h2 h0 hmax h1' h2' h0' hmax' hp ha hb hab hp'
  -- the planes `⟪u, ·⟫ = h` and `⟪u', ·⟫ = h'` both contain the three affinely independent
  -- vertices of `t`, so `u' = λ u` with `h' = λ h`; hence the vertices of `t'` lie on `u`'s plane
  -- Write `u' = λ u + w` with `w ⟂ u`; then `w ⟂ Z t.2.1 − Z t.1` and `w ⟂ Z t.2.2 − Z t.1`.
  have hu0 : u ≠ 0 := by rintro rfl; simp at h0
  set lam := ⟪u', u⟫ / ⟪u, u⟫ with hlam
  set w := u' - lam • u with hw
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu0
  have hwu : ⟪w, u⟫ = 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, hlam]; field_simp; ring
  -- `w` is orthogonal to the edge vectors of `t`
  have we1 : ⟪w, Z t.2.1 - Z t.1⟫ = 0 := by
    rw [hw, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, c1, c2, h1]; ring
  have we2 : ⟪w, Z t.2.2 - Z t.1⟫ = 0 := by
    rw [hw, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, c1, c3, h2]; ring
  -- `u, e₁, e₂` span `ℝ³` (the edges are independent and `u` is not in their span since the
  -- plane misses `0`), so `w = 0`
  have hw0 : w = 0 := by
    -- the span of `u` and the edges is everything: else some `v ≠ 0` is orthogonal to all three
    by_contra hwne
    -- `w ⟂ u, e₁, e₂`; write `Z t.1 = μ u + (component in span of e's)`; inner of `w` with
    -- `Z t.1`: decompose via the plane equation
    set e₁ := Z t.2.1 - Z t.1
    set e₂ := Z t.2.2 - Z t.1
    -- `{u, e₁, e₂}` is linearly independent
    have hind : ∀ α β γ : ℝ, α • u + β • e₁ + γ • e₂ = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
      intro α β γ hlin
      have hie : ⟪u, e₁⟫ = 0 := by rw [inner_sub_right, h1, sub_self]
      have hie2 : ⟪u, e₂⟫ = 0 := by rw [inner_sub_right, h2, sub_self]
      have hα : α * ⟪u, u⟫ = 0 := by
        have := congrArg (fun v => ⟪u, v⟫) hlin
        simp only [inner_add_right, real_inner_smul_right, hie, hie2, inner_zero_right] at this
        linarith
      have hα0 : α = 0 := (mul_eq_zero.mp hα).resolve_right huu.ne'
      rw [hα0, zero_smul, zero_add] at hlin
      obtain ⟨hb0, hc0⟩ := h3 β γ hlin
      exact ⟨hα0, hb0, hc0⟩
    -- three independent vectors in `ℝ³` span it, so `⟪w, w⟫ = 0`
    have hspan : Submodule.span ℝ (Set.range ![u, e₁, e₂]) = ⊤ := by
      have hli : LinearIndependent ℝ ![u, e₁, e₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have := hind (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
        intro i; fin_cases i <;> simp [this.1, this.2.1, this.2.2]
      have hcard : Module.finrank ℝ Space = Fintype.card (Fin 3) := by
        simp [finrank_euclideanSpace]
      exact hli.span_eq_top_of_card_eq_finrank' hcard.symm
    have hwall : ∀ v ∈ Submodule.span ℝ (Set.range ![u, e₁, e₂]), ⟪w, v⟫ = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · exact hwu
        · exact we1
        · exact we2
      | zero => exact inner_zero_right _
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
    rw [hspan] at hwall
    exact hwne (inner_self_eq_zero.mp (hwall w Submodule.mem_top))
  have hu' : u' = lam • u := by rw [← sub_eq_zero, ← hw, hw0]
  -- `h' = λ h` and `λ > 0`; the vertices of `t'` are on `u'`'s plane, hence on `u`'s
  have hl : ⟪u', Z t'.1⟫ = lam * ⟪u, Z t.1⟫ := by
    rw [← c1, hu', real_inner_smul_left]
  have hlam0 : 0 < lam := by
    by_contra hc; push Not at hc
    have : ⟪u', Z t'.1⟫ ≤ 0 := by rw [hl]; exact mul_nonpos_of_nonpos_of_nonneg hc h0.le
    linarith
  have onu : ∀ m, ⟪u', Z m⟫ = ⟪u', Z t'.1⟫ → ⟪u, Z m⟫ = ⟪u, Z t.1⟫ := by
    intro m hm
    rw [hl, hu', real_inner_smul_left] at hm
    exact mul_left_cancel₀ hlam0.ne' hm
  intro m hm
  apply hstrict
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl
  · exact onu _ rfl
  · exact onu _ h1'
  · exact onu _ h2'

/-- `interior_unique_of` for unit vectors. -/
theorem interior_unique (hZ : ∀ i, ‖Z i‖ = 1) {t t' : ι × ι × ι}
    {u : Space} (h1 : ⟪u, Z t.2.1⟫ = ⟪u, Z t.1⟫) (h2 : ⟪u, Z t.2.2⟫ = ⟪u, Z t.1⟫)
    (h0 : 0 < ⟪u, Z t.1⟫) (hmax : ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z t.1⟫)
    (hstrict : ∀ m, ⟪u, Z m⟫ = ⟪u, Z t.1⟫ → Z m = Z t.1 ∨ Z m = Z t.2.1 ∨ Z m = Z t.2.2)
    (hd12 : Z t.1 ≠ Z t.2.1) (hd13 : Z t.1 ≠ Z t.2.2) (hd23 : Z t.2.1 ≠ Z t.2.2)
    (ht' : WeakExposed Z t') {p : Space} {a b a' b' : ℝ} (hp : OnTri Z t p a b) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b < 1) (hp' : OnTri Z t' p a' b') :
    ∀ m ∈ ({t'.1, t'.2.1, t'.2.2} : Set ι), Z m = Z t.1 ∨ Z m = Z t.2.1 ∨ Z m = Z t.2.2 :=
  interior_unique_of (fun _ _ h => lin_indep_of_unit (hZ _) (hZ _) (hZ _) hd12 hd13 hd23 h)
    h1 h2 h0 hmax hstrict ht' hp ha hb hab hp'

end Interior


/-! ## Local flatness at interior points -/

section LocalFlat

theorem flat_ge_a (s x y : ℝ) : |s| * (√3 / 2) * |x| ≤ √(refSq s x y) := by
  rw [show |s| * (√3 / 2) * |x| = √(refSq s x 0 * (3 / 4)) by
    rw [Real.sqrt_mul' _ (by norm_num), show refSq s x 0 = (s * x) ^ 2 by unfold refSq; ring,
      Real.sqrt_sq_eq_abs, abs_mul, show √(3 / 4 : ℝ) = √3 / 2 by
        rw [Real.sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]; ring]
  apply Real.sqrt_le_sqrt
  unfold refSq; nlinarith [sq_nonneg (s * (x + 2 * y)), sq_nonneg s]

theorem flat_ge_b (s x y : ℝ) : |s| * (√3 / 2) * |y| ≤ √(refSq s x y) := by
  have := flat_ge_a s y x
  rwa [show refSq s y x = refSq s x y by unfold refSq; ring] at this

theorem flat_ge_ab (s x y : ℝ) : |s| * (√3 / 2) * |x + y| ≤ √(refSq s x y) := by
  have := flat_ge_a s (x + y) (-y)
  rwa [show refSq s (x + y) (-y) = refSq s x y by unfold refSq; ring] at this

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}

/-- The prefix cost of a chain. -/
def Chain.pcost {x y : Space} (c : Chain V Tri s x y) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, c.len j

theorem Chain.pcost_mono {x y : Space} (c : Chain V Tri s x y) {k : ℕ} (hk : k < c.m) :
    c.pcost k ≤ c.pcost (k + 1) := by
  unfold Chain.pcost; rw [Finset.sum_range_succ]; linarith [(c.step k hk).len_nonneg]

theorem Chain.pcost_le {x y : Space} (c : Chain V Tri s x y) {k : ℕ} (hk : k ≤ c.m) :
    c.pcost k ≤ c.cost := by
  unfold Chain.pcost Chain.cost
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun j hj _ => (c.step j (Finset.mem_range.mp hj)).len_nonneg

/-- **Local flatness at an interior point.**  Let `t ∈ Tri` have unique coordinates, and suppose
that every triangle of `Tri` containing a point of the relative interior of `t` is `t` itself.
If `p = (a, b)` is interior and `q = (a', b') ∈ t` is within flat distance
`|s| (√3/2) min(a, b, 1 − a − b)` of `p`, then every chain from `p` to `q` costs at least the flat
distance; so `d_L(p, q)` is the flat distance. -/
theorem chain_ge_flat {t : ι × ι × ι}
    (huniq : ∀ {p : Space} {a b a' b' : ℝ}, OnTri V t p a b → OnTri V t p a' b' →
      a = a' ∧ b = b')
    (hint : ∀ t' ∈ Tri, ∀ {p : Space} {a b a' b' : ℝ}, OnTri V t p a b → 0 < a → 0 < b →
      a + b < 1 → OnTri V t' p a' b' → t' = t)
    {p q : Space} {a b a' b' : ℝ} (hp : OnTri V t p a b) (hq : OnTri V t q a' b')
    (hclose : √(refSq s (a - a') (b - b')) ≤ |s| * (√3 / 2) * min a (min b (1 - a - b)))
    (c : Chain V Tri s p q) : √(refSq s (a - a') (b - b')) ≤ c.cost := by
  set D := |s| * (√3 / 2) * min a (min b (1 - a - b)) with hD
  have hs3 : 0 ≤ |s| * (√3 / 2) := by positivity
  -- invariant along the chain
  have H : ∀ k ≤ c.m, (∃ ak bk, OnTri V t (c.pt k) ak bk ∧
      √(refSq s (a - ak) (b - bk)) ≤ c.pcost k) ∨ D ≤ c.pcost k := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      refine ⟨a, b, by rw [c.start]; exact hp, ?_⟩
      simp [Chain.pcost, refSq]
    | succ k ih =>
      intro hk
      have hkm : k < c.m := by omega
      rcases ih hkm.le with ⟨ak, bk, hpk, hcost⟩ | hD'
      · by_cases hin : 0 < ak ∧ 0 < bk ∧ ak + bk < 1
        · -- still interior: the step is in `t`
          obtain ⟨a1, b1, a2, b2, h1, h2, hlen⟩ := c.step k hkm
          have htk : c.tri k = t := hint _ (c.mem k hkm) hpk hin.1 hin.2.1 hin.2.2 h1
          rw [htk] at h1 h2
          obtain ⟨e1, e2⟩ := huniq hpk h1
          left
          refine ⟨a2, b2, h2, ?_⟩
          have tri := sqrt_refSq_add_le s (a - ak) (b - bk) (ak - a2) (bk - b2)
          rw [show a - ak + (ak - a2) = a - a2 by ring,
            show b - bk + (bk - b2) = b - b2 by ring] at tri
          unfold Chain.pcost; rw [Finset.sum_range_succ, hlen, ← e1, ← e2]
          unfold Chain.pcost at hcost; linarith
        · -- reached the boundary: the prefix already costs at least `D`
          right
          have hb : D ≤ √(refSq s (a - ak) (b - bk)) := by
            obtain ⟨hak, hbk, habk, -⟩ := hpk
            push Not at hin
            have hm1 : min a (min b (1 - a - b)) ≤ a := min_le_left _ _
            have hm2 : min a (min b (1 - a - b)) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
            have hm3 : min a (min b (1 - a - b)) ≤ 1 - a - b :=
              (min_le_right _ _).trans (min_le_right _ _)
            by_cases h1 : ak ≤ 0
            · have hak0 : ak = 0 := le_antisymm h1 hak
              calc D ≤ |s| * (√3 / 2) * |a - ak| := by
                    rw [hD, hak0, sub_zero]
                    exact mul_le_mul_of_nonneg_left (hm1.trans (le_abs_self a)) hs3
                _ ≤ _ := flat_ge_a _ _ _
            · push Not at h1
              by_cases h2 : bk ≤ 0
              · have hbk0 : bk = 0 := le_antisymm h2 hbk
                calc D ≤ |s| * (√3 / 2) * |b - bk| := by
                      rw [hD, hbk0, sub_zero]
                      exact mul_le_mul_of_nonneg_left (hm2.trans (le_abs_self b)) hs3
                  _ ≤ _ := flat_ge_b _ _ _
              · push Not at h2
                have h3 : ak + bk = 1 := le_antisymm habk (hin h1 h2)
                calc D ≤ |s| * (√3 / 2) * |a - ak + (b - bk)| := by
                      rw [hD]
                      apply mul_le_mul_of_nonneg_left _ hs3
                      rw [show a - ak + (b - bk) = -(1 - a - b) by linarith, abs_neg]
                      exact hm3.trans (le_abs_self _)
                  _ ≤ _ := flat_ge_ab _ _ _
          linarith [c.pcost_mono hkm]
      · right; linarith [c.pcost_mono hkm]
  rcases H c.m le_rfl with ⟨am, bm, hpm, hcost⟩ | hD'
  · rw [c.stop] at hpm
    obtain ⟨e1, e2⟩ := huniq hq hpm
    rw [e1, e2]
    exact hcost.trans (c.pcost_le le_rfl)
  · exact hclose.trans (hD'.trans (c.pcost_le le_rfl))

/-- `d_L` equals the flat distance near an interior point. -/
theorem dL_eq_flat {t : ι × ι × ι} (ht : t ∈ Tri)
    (huniq : ∀ {p : Space} {a b a' b' : ℝ}, OnTri V t p a b → OnTri V t p a' b' →
      a = a' ∧ b = b')
    (hint : ∀ t' ∈ Tri, ∀ {p : Space} {a b a' b' : ℝ}, OnTri V t p a b → 0 < a → 0 < b →
      a + b < 1 → OnTri V t' p a' b' → t' = t)
    {p q : Space} {a b a' b' : ℝ} (hp : OnTri V t p a b) (hq : OnTri V t q a' b')
    (hclose : √(refSq s (a - a') (b - b')) ≤ |s| * (√3 / 2) * min a (min b (1 - a - b))) :
    dL V Tri s p q = √(refSq s (a - a') (b - b')) := by
  have hstep : Step V s t p q (√(refSq s (a - a') (b - b'))) := ⟨a, b, a', b', hp, hq, rfl⟩
  apply le_antisymm (dL_le_step ht hstep)
  exact le_csInf ⟨_, Chain.single ht hstep, rfl⟩
    (by rintro _ ⟨c, rfl⟩; exact chain_ge_flat huniq hint hp hq hclose c)

end LocalFlat

end RouteAGL
end RSZ
