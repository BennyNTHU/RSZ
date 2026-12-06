import Mathlib
import RouteA.Surface.Strip
import RouteA.Surface.Edge

/-!
# Route A, item 8, milestone M3: unfolding chains of `𝒯` into strips


A triangle is placed in the plane by the positions `P : ι → ℂ` of its vertices: the point with
coordinates `(a, b)` of `t = (i, j, k)` goes to `placeOf P t a b = P i + a (P j − P i) +
b (P k − P i)`.  This is independent of the vertex order (`onTri_perm`), so two triangles glued
along an edge place the edge points identically when the edge vertices have the same positions.

* `norm_placeOf_sub` : if the positions form an equilateral triangle of side `s` (`Equi`), the
  placement is an isometry from the flat triangle `Δ_s`.
* `refl` : reflection across a line; the second triangle on an edge is placed by reflecting the
  apex of the first.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec ComplexConjugate
open scoped RealInnerProductSpace

section Planar

variable {ι : Type*}

/-- The point `(a, b)` of `t`, placed with vertex positions `P`. -/
def placeOf (P : ι → ℂ) (t : ι × ι × ι) (a b : ℝ) : ℂ :=
  P t.1 + (a : ℂ) * (P t.2.1 - P t.1) + (b : ℂ) * (P t.2.2 - P t.1)

/-- The vertex positions of `t` form an equilateral triangle of side `s`. -/
def Equi (s : ℝ) (P : ι → ℂ) (t : ι × ι × ι) : Prop :=
  ‖P t.2.1 - P t.1‖ = s ∧ ‖P t.2.2 - P t.1‖ = s ∧ ‖P t.2.2 - P t.2.1‖ = s

theorem sq_norm_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The placement of an equilateral triangle is an isometry from `Δ_s`. -/
theorem norm_placeOf_sub {s : ℝ} {P : ι → ℂ} {t : ι × ι × ι} (h : Equi s P t)
    (a b a' b' : ℝ) :
    ‖placeOf P t a b - placeOf P t a' b'‖ = √(refSq s (a - a') (b - b')) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := sq_norm_eq (P t.2.1 - P t.1)
  have e2 := sq_norm_eq (P t.2.2 - P t.1)
  have e3 := sq_norm_eq (P t.2.2 - P t.2.1)
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  simp only [Complex.sub_re, Complex.sub_im] at e1 e2 e3
  rw [← Real.sqrt_sq (norm_nonneg _), sq_norm_eq]
  congr 1
  simp only [placeOf, refSq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
  linear_combination (-((a - a') ^ 2 + (a - a') * (b - b'))) * e1 +
    (-((b - b') ^ 2 + (a - a') * (b - b'))) * e2 + ((a - a') * (b - b')) * e3

theorem cross_placeOf (P : ι → ℂ) (t : ι × ι × ι) (a b : ℝ) :
    cross (P t.1) (P t.2.1) (placeOf P t a b) = b * cross (P t.1) (P t.2.1) (P t.2.2) := by
  simp only [cross, placeOf, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
  ring

theorem cross_sq_aux (x1 y1 x2 y2 s : ℝ) (e1 : s ^ 2 = x1 ^ 2 + y1 ^ 2)
    (e2 : s ^ 2 = x2 ^ 2 + y2 ^ 2) (e3 : s ^ 2 = (x2 - x1) ^ 2 + (y2 - y1) ^ 2) :
    (x2 * y1 - y2 * x1) ^ 2 = 3 / 4 * s ^ 4 := by
  have hdot : x1 * x2 + y1 * y2 = s ^ 2 / 2 := by
    linear_combination (-1 / 2) * e1 + (-1 / 2) * e2 + (1 / 2) * e3
  have key : (x2 * y1 - y2 * x1) ^ 2 + (x1 * x2 + y1 * y2) ^ 2 =
      (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) := by ring
  rw [← e1, ← e2, hdot] at key
  linear_combination key

/-- An equilateral triangle is not degenerate: `cross² = (3/4) s⁴`. -/
theorem equi_cross_sq {s : ℝ} {P : ι → ℂ} {t : ι × ι × ι} (h : Equi s P t) :
    cross (P t.1) (P t.2.1) (P t.2.2) ^ 2 = 3 / 4 * s ^ 4 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := sq_norm_eq (P t.2.1 - P t.1)
  have e2 := sq_norm_eq (P t.2.2 - P t.1)
  have e3 := sq_norm_eq (P t.2.2 - P t.2.1)
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  simp only [Complex.sub_re, Complex.sub_im] at e1 e2 e3
  have := cross_sq_aux _ _ _ _ s e1 e2 (by rw [e3]; ring)
  simp only [cross, Complex.sub_re, Complex.sub_im]
  linear_combination this

theorem equi_cross_ne {s : ℝ} (hs : 0 < s) {P : ι → ℂ} {t : ι × ι × ι} (h : Equi s P t) :
    cross (P t.1) (P t.2.1) (P t.2.2) ≠ 0 := by
  intro h0
  have := equi_cross_sq h
  rw [h0] at this
  have : 0 < s ^ 4 := by positivity
  linarith

/-- The placement of a nondegenerate triangle is injective. -/
theorem placeOf_inj {P : ι → ℂ} {t : ι × ι × ι} (hc : cross (P t.1) (P t.2.1) (P t.2.2) ≠ 0)
    {a b a' b' : ℝ} (h : placeOf P t a b = placeOf P t a' b') : a = a' ∧ b = b' := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [placeOf, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im] at hre him
  simp only [cross, Complex.sub_re, Complex.sub_im] at hc
  have hb : (b - b') * (((P t.2.2).re - (P t.1).re) * ((P t.2.1).im - (P t.1).im) -
      ((P t.2.2).im - (P t.1).im) * ((P t.2.1).re - (P t.1).re)) = 0 := by
    linear_combination ((P t.2.1).im - (P t.1).im) * hre - ((P t.2.1).re - (P t.1).re) * him
  have ha : (a - a') * (((P t.2.2).re - (P t.1).re) * ((P t.2.1).im - (P t.1).im) -
      ((P t.2.2).im - (P t.1).im) * ((P t.2.1).re - (P t.1).re)) = 0 := by
    linear_combination (-((P t.2.2).im - (P t.1).im)) * hre + ((P t.2.2).re - (P t.1).re) * him
  exact ⟨by linarith [(mul_eq_zero.mp ha).resolve_right hc],
    by linarith [(mul_eq_zero.mp hb).resolve_right hc]⟩

theorem placeOf_edge (P : ι → ℂ) (t : ι × ι × ι) (l : ℝ) :
    placeOf P t l 0 = P t.1 + (l : ℂ) * (P t.2.1 - P t.1) := by simp [placeOf]

theorem placeOf_edge' (P : ι → ℂ) (t : ι × ι × ι) (l : ℝ) :
    placeOf P t (1 - l) 0 = P t.2.1 + (l : ℂ) * (P t.1 - P t.2.1) := by
  simp [placeOf]; ring

/-- The cross product along a line through `X`, `Y`. -/
theorem cross_line (X Y w : ℂ) :
    cross X Y (X + (Y - X) * w) = -(w.im * ((Y - X).re ^ 2 + (Y - X).im ^ 2)) := by
  simp only [cross, add_sub_cancel_left, Complex.mul_re, Complex.mul_im]
  ring

/-- Reflection across the line `XY`. -/
def refl (X Y z : ℂ) : ℂ := X + (Y - X) * conj ((z - X) / (Y - X))

theorem refl_spec {X Y : ℂ} (h : X ≠ Y) (z : ℂ) :
    ‖refl X Y z - X‖ = ‖z - X‖ ∧ ‖refl X Y z - Y‖ = ‖z - Y‖ ∧
      cross X Y (refl X Y z) = -cross X Y z := by
  have hd : Y - X ≠ 0 := sub_ne_zero.mpr h.symm
  set w := (z - X) / (Y - X) with hw
  have hz : z = X + (Y - X) * w := by rw [hw]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [refl, ← hw, add_sub_cancel_left, norm_mul, Complex.norm_conj, hz, add_sub_cancel_left,
      norm_mul]
  · have e1 : refl X Y z - Y = (Y - X) * conj (w - 1) := by
      rw [refl, ← hw, map_sub, map_one]; ring
    have e2 : z - Y = (Y - X) * (w - 1) := by rw [hz]; ring
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_conj]
  · rw [refl, ← hw, cross_line, hz, cross_line, Complex.conj_im]
    ring

end Planar

/-! ## Vertex orders -/

section Perm

variable {ι : Type*} {V : ι → Space}

/-- `t'` lists the vertices of `t` in some order (as three distinct vertices). -/
def Perm3 (t t' : ι × ι × ι) : Prop :=
  t'.1 ≠ t'.2.1 ∧ t'.2.1 ≠ t'.2.2 ∧ t'.1 ≠ t'.2.2 ∧
    (t'.1 = t.1 ∨ t'.1 = t.2.1 ∨ t'.1 = t.2.2) ∧ (t'.2.1 = t.1 ∨ t'.2.1 = t.2.1 ∨ t'.2.1 = t.2.2) ∧
    (t'.2.2 = t.1 ∨ t'.2.2 = t.2.1 ∨ t'.2.2 = t.2.2)

/-- Coordinates transported to another vertex order, with the same placement. -/
def PermRel (V : ι → Space) (t₀ t : ι × ι × ι) : Prop :=
  ∀ q a b, OnTri V t₀ q a b → ∃ a' b', OnTri V t q a' b' ∧ ∀ P, placeOf P t a' b' = placeOf P t₀ a b

theorem permRel_refl (t₀ : ι × ι × ι) : PermRel V t₀ t₀ :=
  fun _ a b h => ⟨a, b, h, fun _ => rfl⟩

theorem permRel_swap12 {t₀ : ι × ι × ι} {x y z : ι} (h : PermRel V t₀ (x, y, z)) :
    PermRel V t₀ (y, x, z) := by
  intro q a b hq
  obtain ⟨a', b', h', e⟩ := h q a b hq
  refine ⟨1 - a' - b', b', onTri_swap12 h', fun P => ?_⟩
  rw [← e P]; simp only [placeOf]; push_cast; ring

theorem permRel_swap23 {t₀ : ι × ι × ι} {x y z : ι} (h : PermRel V t₀ (x, y, z)) :
    PermRel V t₀ (x, z, y) := by
  intro q a b hq
  obtain ⟨a', b', h', e⟩ := h q a b hq
  refine ⟨b', a', onTri_swap23 h', fun P => ?_⟩
  rw [← e P]; simp only [placeOf]; ring

theorem permRel_of_perm3 {t t' : ι × ι × ι} (h : Perm3 t t') : PermRel V t t' := by
  obtain ⟨i, j, k⟩ := t
  obtain ⟨x, y, z⟩ := t'
  obtain ⟨hxy, hyz, hxz, hx, hy, hz⟩ := h
  have P0 := permRel_refl (V := V) (i, j, k)
  have P1 := permRel_swap12 P0
  have P2 := permRel_swap23 P0
  have P3 := permRel_swap23 P1
  have P4 := permRel_swap12 P2
  have P5 := permRel_swap12 P3
  simp only at hxy hyz hxz hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    | exact P0 | exact P1 | exact P2 | exact P3 | exact P4 | exact P5

theorem equi_of_perm3 {s : ℝ} {P : ι → ℂ} {t t' : ι × ι × ι} (h : Perm3 t t') (hE : Equi s P t) :
    Equi s P t' := by
  obtain ⟨i, j, k⟩ := t
  obtain ⟨x, y, z⟩ := t'
  obtain ⟨hxy, hyz, hxz, hx, hy, hz⟩ := h
  obtain ⟨h1, h2, h3⟩ := hE
  simp only at hxy hyz hxz hx hy hz h1 h2 h3 ⊢
  have r1 := norm_sub_rev (P j) (P i)
  have r2 := norm_sub_rev (P k) (P i)
  have r3 := norm_sub_rev (P k) (P j)
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    | exact ⟨by linarith, by linarith, by linarith⟩

theorem perm3_symm {t t' : ι × ι × ι} (ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)
    (h : Perm3 t t') : Perm3 t' t := by
  obtain ⟨i, j, k⟩ := t
  obtain ⟨x, y, z⟩ := t'
  obtain ⟨hxy, hyz, hxz, hx, hy, hz⟩ := h
  obtain ⟨hij, hjk, hik⟩ := ht
  simp only at *
  refine ⟨hij, hjk, hik, ?_, ?_, ?_⟩ <;>
  · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> simp_all

theorem perm3_trans {t t' t'' : ι × ι × ι} (h : Perm3 t t') (h' : Perm3 t' t'') : Perm3 t t'' := by
  obtain ⟨i, j, k⟩ := t
  obtain ⟨x, y, z⟩ := t'
  obtain ⟨a, b, c⟩ := t''
  obtain ⟨-, -, -, hx, hy, hz⟩ := h
  obtain ⟨hab, hbc, hac, ha, hb, hc⟩ := h'
  simp only at *
  refine ⟨hab, hbc, hac, ?_, ?_, ?_⟩ <;>
  · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> simp_all

end Perm

/-! ## Junctions of `𝒯` -/

section Junction

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)

/-- The vertex `(0, 0)` of a triangle. -/
theorem onTri_vertex {t : Fin N × Fin N × Fin N} {q : Space} (hZ : ∀ i, ‖Z i‖ = 1)
    (h : OnTri Z t q 0 0) : q = Z t.1 := by
  obtain ⟨-, -, -, rfl⟩ := h
  simp [Bary, bary, hZ]

include hZ hinj hpos hN

/-- The edge case of the junction lemma. -/
theorem junction_edge {T T' : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (hT' : T' ∈ surfTri Z)
    (hne : T ≠ T') {q : Space} {a' b' : ℝ} (hq' : OnTri Z T' q a' b') {i j o : Fin N} {l : ℝ}
    (hs : strictExposedTriple (genericRescale Z) i j o) (hP : Perm3 T (i, j, o))
    (hq₀ : OnTri Z (i, j, o) q l 0) (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ i j o o' : Fin N, ∃ l : ℝ, strictExposedTriple (genericRescale Z) i j o ∧
      strictExposedTriple (genericRescale Z) i j o' ∧ o ≠ o' ∧ Perm3 T (i, j, o) ∧
      Perm3 T' (i, j, o') ∧ 0 < l ∧ l < 1 ∧ OnTri Z (i, j, o) q l 0 := by
  have h4 := has4_fin hN
  obtain ⟨g1, g2, ht'⟩ := mem_surfTri.mp hT'
  obtain ⟨hi, hj⟩ := generic_edge_int hZ hinj hpos h4 hs ht' hq₀ hl0 hl1 hq'
  obtain ⟨hij, hjo, hio, -⟩ := id hs
  obtain ⟨w, hw, m1, m2, m3⟩ := strict_of_mem ht' hi hj hij
  obtain ⟨-, hjw, hiw, -⟩ := id hw
  have hT'd : T'.1 ≠ T'.2.1 ∧ T'.2.1 ≠ T'.2.2 ∧ T'.1 ≠ T'.2.2 :=
    ⟨g1.ne, g2.ne, (g1.trans g2).ne⟩
  have hP' : Perm3 T' (i, j, w) :=
    perm3_symm ⟨hij, hjw, hiw⟩ ⟨hT'd.1, hT'd.2.1, hT'd.2.2, m1, m2, m3⟩
  refine ⟨i, j, o, w, l, hs, hw, ?_, hP, hP', hl0, hl1, hq₀⟩
  rintro rfl
  obtain ⟨f1, f2, -⟩ := mem_surfTri.mp hT
  have hTT : Perm3 T T' := perm3_trans hP (perm3_symm hT'd hP')
  obtain ⟨x, y, z⟩ := T
  obtain ⟨x', y', z'⟩ := T'
  obtain ⟨-, -, -, n1, n2, n3⟩ := hTT
  have := sorted_eq f1 f2 g1 g2 (by
    rintro m (rfl | rfl | rfl)
    · exact n1
    · exact n2
    · exact n3)
  exact hne this.symm

/-- **Junctions.** Two different triangles of `𝒯` through a point that is not a vertex share
an edge, and the point lies in the open edge. -/
theorem surf_junction {T T' : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) (hT' : T' ∈ surfTri Z)
    (hne : T ≠ T') {q : Space} {a b a' b' : ℝ} (hq : OnTri Z T q a b) (hq' : OnTri Z T' q a' b')
    (hv : ∀ i, q ≠ Z i) :
    ∃ i j o o' : Fin N, ∃ l : ℝ, strictExposedTriple (genericRescale Z) i j o ∧
      strictExposedTriple (genericRescale Z) i j o' ∧ o ≠ o' ∧ Perm3 T (i, j, o) ∧
      Perm3 T' (i, j, o') ∧ 0 < l ∧ l < 1 ∧ OnTri Z (i, j, o) q l 0 := by
  have hT0 := hT
  obtain ⟨f1, f2, hs⟩ := mem_surfTri.mp hT
  obtain ⟨x, y, z⟩ := T
  simp only at f1 f2 hs
  have dxy : x ≠ y := f1.ne
  have dyz : y ≠ z := f2.ne
  have dxz : x ≠ z := (f1.trans f2).ne
  obtain ⟨ha, hb, hab, -⟩ := id hq
  have vx : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩; exact hv x (onTri_vertex hZ hq)
  have vy : ¬ (a = 1 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    have := onTri_swap12 hq
    norm_num at this
    exact hv y (onTri_vertex hZ this)
  have vz : ¬ (a = 0 ∧ b = 1) := by
    rintro ⟨rfl, rfl⟩
    have := onTri_swap12 (onTri_swap23 hq)
    norm_num at this
    exact hv z (onTri_vertex hZ this)
  by_cases hint : 0 < a ∧ 0 < b ∧ a + b < 1
  · exact absurd (surfTri_int hZ hinj hpos hN hT0 T' hT' hq hint.1 hint.2.1 hint.2.2 hq').symm hne
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · -- edge `xy`
    subst hb0
    refine junction_edge hZ hinj hpos hN hT0 hT' hne hq' hs
      ⟨dxy, dyz, dxz, by simp, by simp, by simp⟩ hq (lt_of_le_of_ne ha ?_) (lt_of_le_of_ne ?_ ?_)
    · rintro rfl; exact vx ⟨rfl, rfl⟩
    · linarith
    · rintro rfl; exact vy ⟨rfl, rfl⟩
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · -- edge `xz`
    subst ha0
    have h' := onTri_swap23 hq
    refine junction_edge hZ hinj hpos hN hT0 hT' hne hq' (strict_swap23 hs)
      ⟨dxz, dyz.symm, dxy, by simp, by simp, by simp⟩ h' hb0 (lt_of_le_of_ne (by linarith) ?_)
    rintro rfl; exact vz ⟨rfl, rfl⟩
  · -- edge `yz`
    have hab1 : a + b = 1 := by
      by_contra h
      exact hint ⟨ha0, hb0, lt_of_le_of_ne hab h⟩
    have h' := onTri_swap23 (onTri_swap12 hq)
    rw [show 1 - a - b = 0 by linarith] at h'
    refine junction_edge hZ hinj hpos hN hT0 hT' hne hq' (strict_swap23 (strict_swap12 hs))
      ⟨dyz, dxz.symm, dxy.symm, by simp, by simp, by simp⟩ h' hb0 (by linarith)

end Junction

/-! ## Strips from junction data -/

section Data

variable {ι : Type*}

theorem perm3_refl {t : ι × ι × ι} (ht : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) :
    Perm3 t t := ⟨ht.1, ht.2.1, ht.2.2, by simp, by simp, by simp⟩

theorem norm_omega6_sub_one : ‖omega6 - 1‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), sq_norm_eq]
  simp only [omega6, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  rw [show (1 / 2 - 1 : ℝ) ^ 2 + (√3 / 2 - 0) ^ 2 = 1 by
    rw [sub_zero, div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  simp

/-- The weight of the vertex `w` at the point `(a, b)` of `t`. -/
def wt [DecidableEq ι] (t : ι × ι × ι) (a b : ℝ) (w : ι) : ℝ :=
  (placeOf (fun x => if x = w then (1 : ℂ) else 0) t a b).re

theorem wt_fst [DecidableEq ι] {x y z : ι} (hxy : x ≠ y) (hxz : x ≠ z) (a b : ℝ) :
    wt (x, y, z) a b x = 1 - a - b := by
  simp [wt, placeOf, hxy.symm, hxz.symm]; ring

theorem wt_snd [DecidableEq ι] {x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) (a b : ℝ) :
    wt (x, y, z) a b y = a := by
  simp [wt, placeOf, hxy, hyz.symm]

theorem wt_thd [DecidableEq ι] {x y z : ι} (hxz : x ≠ z) (hyz : y ≠ z) (a b : ℝ) :
    wt (x, y, z) a b z = b := by
  simp [wt, placeOf, hxz, hyz]

end Data

/-- Junction data of a chain: the triangles `T k`, and for each junction `k < n` the common
edge `(I k, J k)` with apexes `O k` (in `T k`) and `O' k` (in `T (k + 1)`). -/
structure JunData (N : ℕ) where
  n : ℕ
  T : ℕ → Fin N × Fin N × Fin N
  I : ℕ → Fin N
  J : ℕ → Fin N
  O : ℕ → Fin N
  O' : ℕ → Fin N

namespace JunData

variable {N : ℕ} (D : JunData N)

/-- The vertex order used for the strip triangle `k`: outgoing edge first. -/
def st (k : ℕ) : Fin N × Fin N × Fin N := if k < D.n then (D.I k, D.J k, D.O k) else D.T k

/-- Vertex positions of the strip triangle `k`. -/
def pos (s : ℝ) : ℕ → Fin N → ℂ
  | 0 => fun x => if x = (D.st 0).1 then 0 else if x = (D.st 0).2.1 then (s : ℂ)
      else (s : ℂ) * omega6
  | k + 1 => Function.update (pos s k) (D.O' k)
      (refl (pos s k (D.I k)) (pos s k (D.J k)) (pos s k (D.O k)))

/-- Orientation test of the glued edge `k`. -/
abbrev lft (s : ℝ) (k : ℕ) : Prop :=
  cross (D.pos s k (D.I k)) (D.pos s k (D.J k)) (D.pos s k (D.O k)) ≤ 0

def u (s : ℝ) (k : ℕ) : ℂ := if D.lft s k then D.pos s k (D.I k) else D.pos s k (D.J k)

def v (s : ℝ) (k : ℕ) : ℂ := if D.lft s k then D.pos s k (D.J k) else D.pos s k (D.I k)

/-- The placement relation of the strip. -/
def plc (Z : Fin N → Space) (s : ℝ) (k : ℕ) (z : ℂ) (q : Space) : Prop :=
  ∃ a b, OnTri Z (D.st k) q a b ∧ z = placeOf (D.pos s k) (D.st k) a b

/-- Validity of junction data for `𝒯`. -/
def Valid (Z : Fin N → Space) : Prop :=
  (∀ k ≤ D.n, D.T k ∈ surfTri Z) ∧
  (∀ k < D.n, strictExposedTriple (genericRescale Z) (D.I k) (D.J k) (D.O k) ∧
    strictExposedTriple (genericRescale Z) (D.I k) (D.J k) (D.O' k) ∧ D.O k ≠ D.O' k ∧
    Perm3 (D.T k) (D.I k, D.J k, D.O k) ∧ Perm3 (D.T (k + 1)) (D.I k, D.J k, D.O' k)) ∧
  (∀ k, k + 1 < D.n → D.O (k + 1) ≠ D.O' k)

variable {D} {Z : Fin N → Space} (hD : D.Valid Z)
include hD

omit hD in
theorem dist3 {i j k : Fin N} (h : strictExposedTriple (genericRescale Z) i j k) :
    i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  obtain ⟨a, b, c, -⟩ := h; exact ⟨a, b, c⟩

omit hD in
theorem dist3' {t : Fin N × Fin N × Fin N} (h : t ∈ surfTri Z) :
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
  obtain ⟨g1, g2, -⟩ := mem_surfTri.mp h
  exact ⟨g1.ne, g2.ne, (g1.trans g2).ne⟩

/-- The strip triangle `k` is a reordering of `T k`, and a triangle of `𝒯` in that order. -/
theorem st_spec {k : ℕ} (hk : k ≤ D.n) :
    Perm3 (D.T k) (D.st k) ∧ strictExposedTriple (genericRescale Z) (D.st k).1 (D.st k).2.1
      (D.st k).2.2 := by
  unfold st
  split_ifs with h
  · exact ⟨(hD.2.1 k h).2.2.2.1, (hD.2.1 k h).1⟩
  · have hm := hD.1 k hk
    exact ⟨perm3_refl (dist3' hm), (mem_surfTri.mp hm).2.2⟩

omit hD in
theorem st_lt {k : ℕ} (hk : k < D.n) : D.st k = (D.I k, D.J k, D.O k) := by
  simp [st, hk]

/-- The incoming order `(I k, J k, O' k)` of the strip triangle `k + 1`. -/
theorem perm_in {k : ℕ} (hk : k < D.n) : Perm3 (D.I k, D.J k, D.O' k) (D.st (k + 1)) :=
  perm3_trans (perm3_symm (dist3' (hD.1 (k + 1) (by omega))) (hD.2.1 k hk).2.2.2.2)
    (st_spec hD (show k + 1 ≤ D.n by omega)).1

omit hD in
theorem pos_succ_of_ne (s : ℝ) (k : ℕ) {x : Fin N} (hx : x ≠ D.O' k) :
    D.pos s (k + 1) x = D.pos s k x := by
  simp only [pos]; exact Function.update_of_ne hx _ _

omit hD in
theorem pos_succ_O' (s : ℝ) (k : ℕ) : D.pos s (k + 1) (D.O' k) =
    refl (D.pos s k (D.I k)) (D.pos s k (D.J k)) (D.pos s k (D.O k)) := by
  simp only [pos]; exact Function.update_self _ _ _

/-- The strip triangles are placed as equilateral triangles of side `s`. -/
theorem equi_pos {s : ℝ} (hs : 0 < s) : ∀ k ≤ D.n, Equi s (D.pos s k) (D.st k) := by
  have hn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨d1, d2, d3⟩ := dist3 (st_spec hD (Nat.zero_le _)).2
    have e1 : D.pos s 0 (D.st 0).1 = 0 := by simp [pos]
    have e2 : D.pos s 0 (D.st 0).2.1 = s := by simp [pos, d1.symm]
    have e3 : D.pos s 0 (D.st 0).2.2 = s * omega6 := by simp [pos, d2.symm, d3.symm]
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, e2, sub_zero, hn]
    · rw [e1, e3, sub_zero, norm_mul, norm_omega6, mul_one, hn]
    · rw [e2, e3, show (s : ℂ) * omega6 - s = s * (omega6 - 1) by ring, norm_mul,
        norm_omega6_sub_one, mul_one, hn]
  | succ k ih =>
    intro hk
    have hk' : k < D.n := by omega
    have IH := ih hk'.le
    rw [st_lt hk'] at IH
    obtain ⟨h1, h2, h3⟩ := IH
    simp only at h1 h2 h3
    obtain ⟨-, djo, dio⟩ := dist3 (hD.2.1 k hk').2.1
    have hXY : D.pos s k (D.I k) ≠ D.pos s k (D.J k) := by
      intro h; rw [h, sub_self, norm_zero] at h1; linarith
    obtain ⟨r1, r2, -⟩ := refl_spec hXY (D.pos s k (D.O k))
    refine equi_of_perm3 (perm_in hD hk') ⟨?_, ?_, ?_⟩ <;> simp only
    · rw [pos_succ_of_ne _ _ djo, pos_succ_of_ne _ _ dio]; exact h1
    · rw [pos_succ_O', pos_succ_of_ne _ _ dio, r1]; exact h2
    · rw [pos_succ_O', pos_succ_of_ne _ _ djo, r2]; exact h3

omit hD in
theorem cross_swap (u v z : ℂ) : cross v u z = -cross u v z := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

omit hD in
/-- The `k`-th glued edge in the coordinates of `(I k, J k, O k)`. -/
theorem uv_param (s : ℝ) (k : ℕ) (l : ℝ) :
    D.u s k + (l : ℂ) * (D.v s k - D.u s k) =
      placeOf (D.pos s k) (D.I k, D.J k, D.O k) (if D.lft s k then l else 1 - l) 0 := by
  classical
  unfold u v
  split_ifs
  · rw [placeOf_edge]
  · rw [placeOf_edge']

theorem edge_pt (s : ℝ) {k : ℕ} (hk : k < D.n) (μ : ℝ) :
    placeOf (D.pos s (k + 1)) (D.I k, D.J k, D.O' k) μ 0 =
      placeOf (D.pos s k) (D.I k, D.J k, D.O k) μ 0 := by
  obtain ⟨-, djo, dio⟩ := dist3 (hD.2.1 k hk).2.1
  simp only [placeOf, pos_succ_of_ne _ _ djo, pos_succ_of_ne _ _ dio]
  simp

omit hD in
theorem plc_of_onTri (s : ℝ) {k : ℕ} {t : Fin N × Fin N × Fin N} (hP : Perm3 t (D.st k))
    {q : Space} {a b : ℝ} (h : OnTri Z t q a b) : D.plc Z s k (placeOf (D.pos s k) t a b) q := by
  obtain ⟨a', b', h', e⟩ := permRel_of_perm3 hP q a b h
  exact ⟨a', b', h', (e _).symm⟩

variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

include hs in
theorem toStrip_step {k : ℕ} (hk : k ≤ D.n) {z z' : ℂ} {q q' : Space} (h : D.plc Z s k z q)
    (h' : D.plc Z s k z' q') : ∃ t ∈ surfTri Z, Step Z s t q q' ‖z - z'‖ := by
  obtain ⟨a, b, hq, rfl⟩ := h
  obtain ⟨a', b', hq', rfl⟩ := h'
  have hP : Perm3 (D.st k) (D.T k) := perm3_symm (dist3' (hD.1 k hk)) (st_spec hD hk).1
  have hE := equi_of_perm3 hP (equi_pos hD hs k hk)
  obtain ⟨α, β, hα, e⟩ := permRel_of_perm3 hP q a b hq
  obtain ⟨α', β', hα', e'⟩ := permRel_of_perm3 hP q' a' b' hq'
  refine ⟨D.T k, hD.1 k hk, α, β, α', β', hα, hα', ?_⟩
  rw [← e, ← e', norm_placeOf_sub hE]

theorem toStrip_edge {k : ℕ} (hk : k < D.n) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    ∃ q, D.plc Z s k (D.u s k + (l : ℂ) * (D.v s k - D.u s k)) q ∧
      D.plc Z s (k + 1) (D.u s k + (l : ℂ) * (D.v s k - D.u s k)) q := by
  set μ := if D.lft s k then l else 1 - l with hμ
  have hμ0 : 0 ≤ μ := by rw [hμ]; split_ifs <;> linarith
  have hμ1 : μ ≤ 1 := by rw [hμ]; split_ifs <;> linarith
  have hq : OnTri Z (D.I k, D.J k, D.O k) (‖Bary Z (D.I k, D.J k, D.O k) μ 0‖⁻¹ •
      Bary Z (D.I k, D.J k, D.O k) μ 0) μ 0 := ⟨hμ0, le_rfl, by linarith, rfl⟩
  refine ⟨‖Bary Z (D.I k, D.J k, D.O k) μ 0‖⁻¹ • Bary Z (D.I k, D.J k, D.O k) μ 0, ?_, ?_⟩
  · rw [uv_param, ← hμ]
    exact plc_of_onTri s (by rw [st_lt hk]; exact perm3_refl (dist3 (hD.2.1 k hk).1)) hq
  · rw [uv_param, ← hμ, ← edge_pt hD s hk]
    exact plc_of_onTri s (perm_in hD hk) (onTri_edge_swap hq)

include hs in
theorem toStrip_ne {k : ℕ} (hk : k < D.n) : D.u s k ≠ D.v s k := by
  classical
  have hE := equi_pos hD hs k hk.le
  rw [st_lt hk] at hE
  obtain ⟨h1, -, -⟩ := hE
  simp only at h1
  have hXY : D.pos s k (D.I k) ≠ D.pos s k (D.J k) := by
    intro h; rw [h, sub_self, norm_zero] at h1; linarith
  unfold u v; split_ifs
  · exact hXY
  · exact hXY.symm

omit hD in
theorem toStrip_side_le {k : ℕ} (hk : k < D.n) {z : ℂ} {q : Space} (h : D.plc Z s k z q) :
    cross (D.u s k) (D.v s k) z ≤ 0 := by
  classical
  obtain ⟨a, b, hq, rfl⟩ := h
  have hb := hq.2.1
  rw [st_lt hk] at hq ⊢
  have hc := cross_placeOf (D.pos s k) (D.I k, D.J k, D.O k) a b
  simp only at hc
  unfold u v lft at *
  split_ifs with hl
  · rw [hc]; exact mul_nonpos_of_nonneg_of_nonpos hb hl
  · rw [cross_swap, hc]; push Not at hl; nlinarith

include hs in
theorem toStrip_side_ge {k : ℕ} (hk : k < D.n) {z : ℂ} {q : Space}
    (h : D.plc Z s (k + 1) z q) : 0 ≤ cross (D.u s k) (D.v s k) z := by
  classical
  obtain ⟨a, b, hq, rfl⟩ := h
  have hP := perm3_symm (dist3 (hD.2.1 k hk).2.1) (perm_in hD hk)
  obtain ⟨α, β, hα, e⟩ := permRel_of_perm3 hP q a b hq
  rw [← e]
  have hb := hα.2.1
  have hc := cross_placeOf (D.pos s (k + 1)) (D.I k, D.J k, D.O' k) α β
  obtain ⟨-, djo, dio⟩ := dist3 (hD.2.1 k hk).2.1
  simp only [pos_succ_of_ne _ _ djo, pos_succ_of_ne _ _ dio, pos_succ_O'] at hc
  have hE := equi_pos hD hs k hk.le
  rw [st_lt hk] at hE
  obtain ⟨h1, -, -⟩ := hE
  simp only at h1
  have hXY : D.pos s k (D.I k) ≠ D.pos s k (D.J k) := by
    intro h; rw [h, sub_self, norm_zero] at h1; linarith
  rw [(refl_spec hXY _).2.2] at hc
  by_cases hl : D.lft s k
  · simp only [u, v, if_pos hl]
    rw [hc]; nlinarith
  · simp only [u, v, if_neg hl]
    rw [cross_swap, hc]; simp only [lft] at hl; push Not at hl; nlinarith

omit hD in
theorem mu_01 {l : ℝ} (P : Prop) [Decidable P] (h : (if P then l else 1 - l) = 0 ∨
    (if P then l else 1 - l) = 1) : l = 0 ∨ l = 1 := by
  split_ifs at h <;> rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

include hs in
/-- Consecutive glued edges meet at most in a common end point. -/
theorem toStrip_adj {k : ℕ} (hk : k + 1 < D.n) {l l' : ℝ} (_hl0 : 0 ≤ l) (_hl1 : l ≤ 1)
    (hl0' : 0 ≤ l') (hl1' : l' ≤ 1)
    (heq : D.u s k + (l : ℂ) * (D.v s k - D.u s k) =
      D.u s (k + 1) + (l' : ℂ) * (D.v s (k + 1) - D.u s (k + 1))) :
    (l = 0 ∨ l = 1) ∧ (l' = 0 ∨ l' = 1) := by
  have hk' : k < D.n := by omega
  rw [uv_param, uv_param, ← edge_pt hD s hk'] at heq
  set μ := if D.lft s k then l else 1 - l with hμ
  set μ' := if D.lft s (k + 1) then l' else 1 - l' with hμ'
  have hμ0' : 0 ≤ μ' := by rw [hμ']; split_ifs <;> linarith
  have hμ1' : μ' ≤ 1 := by rw [hμ']; split_ifs <;> linarith
  have d₁ := dist3 (hD.2.1 k hk').2.1
  have d₂ := dist3 (hD.2.1 (k + 1) hk).1
  have hP12 := perm_in hD hk'
  rw [st_lt hk] at hP12
  have hP21 := perm3_symm d₁ hP12
  have hq' : OnTri Z (D.I (k + 1), D.J (k + 1), D.O (k + 1))
      (‖Bary Z (D.I (k + 1), D.J (k + 1), D.O (k + 1)) μ' 0‖⁻¹ •
        Bary Z (D.I (k + 1), D.J (k + 1), D.O (k + 1)) μ' 0) μ' 0 :=
    ⟨hμ0', le_rfl, by linarith, rfl⟩
  obtain ⟨a, b, -, e⟩ := permRel_of_perm3 hP21 _ _ _ hq'
  have hE := equi_pos hD hs (k + 1) hk.le
  rw [st_lt hk] at hE
  have hE1 := equi_of_perm3 hP21 hE
  obtain ⟨ha, hb⟩ := placeOf_inj (equi_cross_ne hs hE1) (heq.trans (e _).symm)
  rw [← ha, ← hb] at e
  have W : ∀ w, wt (D.I k, D.J k, D.O' k) μ 0 w =
      wt (D.I (k + 1), D.J (k + 1), D.O (k + 1)) μ' 0 w := fun w => by
    unfold wt; rw [e]
  have back := hD.2.2 k hk
  obtain ⟨-, -, -, m1, m2, m3⟩ := hP12
  obtain ⟨-, -, -, n1, n2, n3⟩ := hP21
  simp only at m1 m2 m3 n1 n2 n3
  refine ⟨mu_01 (D.lft s k) ?_, mu_01 (D.lft s (k + 1)) ?_⟩
  · have h0 := W (D.O (k + 1))
    rw [wt_thd d₂.2.2 d₂.2.1] at h0
    rcases m3 with h | h | h
    · rw [h, wt_fst d₁.1 d₁.2.2] at h0; right; linarith
    · rw [h, wt_snd d₁.1 d₁.2.1] at h0; left; exact h0
    · exact absurd h back
  · have h0 := W (D.O' k)
    rw [wt_thd d₁.2.2 d₁.2.1] at h0
    rcases n3 with h | h | h
    · rw [h, wt_fst d₂.1 d₂.2.2] at h0; right; linarith
    · rw [h, wt_snd d₂.1 d₂.2.1] at h0; left; exact h0.symm
    · exact absurd h.symm back

include hZ hs in
/-- End points of glued edges are vertices. -/
theorem toStrip_vtx {k : ℕ} (hk : k < D.n) {l : ℝ} (hl : l = 0 ∨ l = 1) {q : Space}
    (h : D.plc Z s k (D.u s k + (l : ℂ) * (D.v s k - D.u s k)) q) : ∃ i, q = Z i := by
  rw [uv_param] at h
  obtain ⟨a, b, hq, he⟩ := h
  rw [st_lt hk] at hq he
  have hE := equi_pos hD hs k hk.le
  rw [st_lt hk] at hE
  obtain ⟨ha, hb⟩ := placeOf_inj (equi_cross_ne hs hE) he
  rw [← ha, ← hb] at hq
  have d := dist3 (hD.2.1 k hk).1
  have hμ : (if D.lft s k then l else 1 - l) = 0 ∨ (if D.lft s k then l else 1 - l) = 1 := by
    split_ifs <;> rcases hl with rfl | rfl <;> norm_num
  rcases hμ with h0 | h1
  · rw [h0] at hq; exact ⟨_, onTri_vertex hZ hq⟩
  · rw [h1] at hq
    have := onTri_swap12 hq
    norm_num at this
    exact ⟨_, onTri_vertex hZ this⟩

include hZ hinj hpos hN in
/-- A placed point of the strip triangle `k` is the placement of its coordinates in `T k`. -/
theorem placed_eq {k : ℕ} (hk : k ≤ D.n) {z : ℂ} {q : Space} (h : D.plc Z s k z q) {a b : ℝ}
    (hq : OnTri Z (D.T k) q a b) : z = placeOf (D.pos s k) (D.T k) a b := by
  obtain ⟨a₁, b₁, h₁, rfl⟩ := h
  obtain ⟨a₂, b₂, h₂, e⟩ := permRel_of_perm3 (st_spec hD hk).1 q a b hq
  obtain ⟨r1, r2⟩ := generic_uniq hZ hinj hpos (has4_fin hN) (st_spec hD hk).2 h₁ h₂
  rw [r1, r2, e]

include hZ hs in
/-- The strip of junction data. -/
def toStrip : Strip Z (surfTri Z) s where
  n := D.n
  plc := D.plc Z s
  u := D.u s
  v := D.v s
  step := fun _ hk _ _ _ _ h h' => toStrip_step hD hs hk h h'
  edge := fun _ hk _ h0 h1 => toStrip_edge hD hk h0 h1
  side_le := fun _ hk _ _ h => toStrip_side_le hk h
  side_ge := fun _ hk _ _ h => toStrip_side_ge hD hs hk h
  ne := fun _ hk => toStrip_ne hD hs hk
  adj := fun _ hk _ _ a b c d e => toStrip_adj hD hs hk a b c d e
  vtx := fun _ hk _ hl _ h => toStrip_vtx hD hZ hs hk hl h

end JunData

/-! ## Unfolding normal chains -/

section ChainUnfold

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

theorem three_on_edge {i j a b c : Fin N} (ha : strictExposedTriple (genericRescale Z) i j a)
    (hb : strictExposedTriple (genericRescale Z) i j b)
    (hc : strictExposedTriple (genericRescale Z) i j c) (hab : a ≠ b) : c = a ∨ c = b := by
  have h4 := has4_fin hN
  obtain ⟨k₁, k₂, -, -, -, hu⟩ :=
    generic_edge_two_tri hZ hinj hpos h4 (generic_tri_edge hZ hinj hpos h4 ha)
  rcases hu a ha with h1 | h1 <;> rcases hu b hb with h2 | h2 <;> rcases hu c hc with h3 | h3 <;>
    first
    | exact absurd (h1.trans h2.symm) hab
    | exact Or.inl (h3.trans h1.symm)
    | exact Or.inr (h3.trans h2.symm)

/-- **No backtracking.** If the strip turns back across the same edge, the triangle two steps
later is the triangle two steps earlier. -/
theorem no_backtrack {T₀ T₁ T₂ : Fin N × Fin N × Fin N} (hT₀ : T₀ ∈ surfTri Z)
    (hT₁ : T₁ ∈ surfTri Z) (hT₂ : T₂ ∈ surfTri Z) {i j o o' i' j' o₂ o₂' : Fin N}
    (h1 : strictExposedTriple (genericRescale Z) i j o)
    (h2 : strictExposedTriple (genericRescale Z) i j o') (hoo : o ≠ o')
    (P0 : Perm3 T₀ (i, j, o)) (P1 : Perm3 T₁ (i, j, o'))
    (h2' : strictExposedTriple (genericRescale Z) i' j' o₂') (hoo' : o₂ ≠ o₂')
    (P1' : Perm3 T₁ (i', j', o₂)) (P2 : Perm3 T₂ (i', j', o₂')) (heq : o₂ = o') : T₂ = T₀ := by
  subst heq
  have Q := perm3_trans (perm3_symm (JunData.dist3' hT₁) P1) P1'
  obtain ⟨dij', djo', dio', mi, mj, -⟩ := Q
  simp only at dij' djo' dio' mi mj
  have key : ∀ {x y : Fin N}, Perm3 T₂ (x, y, o) → (x = i ∨ x = j) → (y = i ∨ y = j) →
      T₂ = T₀ := by
    intro x y hP hx hy
    have hP' := perm3_symm (JunData.dist3' hT₂) hP
    obtain ⟨f1, f2, -⟩ := mem_surfTri.mp hT₀
    obtain ⟨g1, g2, -⟩ := mem_surfTri.mp hT₂
    obtain ⟨-, -, -, n1, n2, n3⟩ := hP'
    obtain ⟨-, -, -, p1, p2, p3⟩ := P0
    obtain ⟨x₀, y₀, z₀⟩ := T₀
    obtain ⟨x₂, y₂, z₂⟩ := T₂
    simp only at *
    have mem : ∀ m, (m = x ∨ m = y ∨ m = o) → m = x₀ ∨ m = y₀ ∨ m = z₀ := by
      rintro m (rfl | rfl | rfl)
      · rcases hx with rfl | rfl
        · exact p1
        · exact p2
      · rcases hy with rfl | rfl
        · exact p1
        · exact p2
      · exact p3
    exact sorted_eq f1 f2 g1 g2 (by
      rintro m (rfl | rfl | rfl)
      · exact mem _ n1
      · exact mem _ n2
      · exact mem _ n3)
  have hi' : i' = i ∨ i' = j := by
    rcases mi with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h dio'
  have hj' : j' = i ∨ j' = j := by
    rcases mj with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h djo'
  have hs' : strictExposedTriple (genericRescale Z) i j o₂' := by
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl dij'
    · exact h2'
    · exact strict_swap12 h2'
    · exact absurd rfl dij'
  rcases three_on_edge hZ hinj hpos hN h1 h2 hs' hoo with h | h
  · subst h; exact key P2 hi' hj'
  · exact absurd h.symm hoo'

variable {s : ℝ} (hs : 0 < s)

include hs in
/-- **The last source of a normal chain** (no vertex junctions, consecutive triangles distinct,
no backtracking): the chain unfolds into a strip, and its cost is at least
`d_L(p, w) + |B − W|` for a point `w` that is `p` or a vertex, where the segment `[W, B]` runs
straight through the rest of the strip. -/
theorem unfold_normal {p x : Space} (c : Chain Z (surfTri Z) s p x) (hm : 0 < c.m)
    (H1 : ∀ k, 0 < k → k < c.m → ∀ i, c.pt k ≠ Z i)
    (H2 : ∀ k, k + 1 < c.m → c.tri k ≠ c.tri (k + 1))
    (H3 : ∀ k, k + 2 < c.m → c.tri k ≠ c.tri (k + 2)) :
    ∃ (S : Strip Z (surfTri Z) s), (∃ (D : JunData N) (hD : D.Valid Z), S = D.toStrip hD hZ hs) ∧
      ∃ (J : ℕ) (w : Space) (W B : ℂ), J ≤ S.n ∧ S.plc J W w ∧
      S.plc S.n B x ∧ (J = 0 ∧ w = p ∨ ∃ i, w = Z i) ∧
      (∀ k, J ≤ k → k < S.n → ∃ l : ℝ, 0 < l ∧ l < 1 ∧
        Wbtw ℝ W (S.u k + (l : ℂ) * (S.v k - S.u k)) B) ∧
      ∃ (c₁ : Chain Z (surfTri Z) s p w) (c₂ : Chain Z (surfTri Z) s w x),
        c₂.cost = ‖B - W‖ ∧ c₁.cost + c₂.cost ≤ c.cost := by
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, c.m = n + 1 := ⟨c.m - 1, by omega⟩
  have hjun : ∀ k < n, ∃ i j o o' : Fin N, ∃ l : ℝ,
      strictExposedTriple (genericRescale Z) i j o ∧
      strictExposedTriple (genericRescale Z) i j o' ∧ o ≠ o' ∧ Perm3 (c.tri k) (i, j, o) ∧
      Perm3 (c.tri (k + 1)) (i, j, o') ∧ 0 < l ∧ l < 1 ∧ OnTri Z (i, j, o) (c.pt (k + 1)) l 0 := by
    intro k hk
    obtain ⟨a, b, a', b', -, h1, -⟩ := c.step k (by omega)
    obtain ⟨a₂, b₂, a₂', b₂', h2, -, -⟩ := c.step (k + 1) (by omega)
    exact surf_junction hZ hinj hpos hN (c.mem k (by omega)) (c.mem (k + 1) (by omega))
      (H2 k (by omega)) h1 h2 (H1 (k + 1) (by omega) (by omega))
  choose! Iv Jv Ov Ov' Lv hI using hjun
  let D : JunData N := ⟨n, c.tri, Iv, Jv, Ov, Ov'⟩
  have hD : D.Valid Z := by
    refine ⟨fun k hk => c.mem k (by change k ≤ n at hk; omega), fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, -⟩ := hI k hk
      exact ⟨a1, a2, a3, a4, a5⟩
    · change k + 1 < n at hk
      intro heq
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := hI k (by omega)
      obtain ⟨-, b2, b3, b4, b5, -⟩ := hI (k + 1) hk
      exact H3 k (by omega) (no_backtrack hZ hinj hpos hN (c.mem k (by omega))
        (c.mem (k + 1) (by omega)) (c.mem (k + 2) (by omega)) a1 a2 a3 a4 a5 b2 b3 b4 b5 heq).symm
  let S := D.toStrip hD hZ hs
  obtain ⟨a₀, b₀, -, -, hp0, -, -⟩ := c.step 0 (by omega)
  obtain ⟨-, -, a₁, b₁, -, hx1, -⟩ := c.step n (by omega)
  rw [c.start] at hp0
  rw [show n + 1 = c.m from hn.symm, c.stop] at hx1
  set A := placeOf (D.pos s 0) (c.tri 0) a₀ b₀ with hAdef
  set B := placeOf (D.pos s n) (c.tri n) a₁ b₁ with hBdef
  have hA : D.plc Z s 0 A p := JunData.plc_of_onTri s (JunData.st_spec hD (Nat.zero_le _)).1 hp0
  have hB : D.plc Z s n B x := JunData.plc_of_onTri s (JunData.st_spec hD le_rfl).1 hx1
  let lam₀ : Fin n → ℝ := fun k => if D.lft s k then Lv k else 1 - Lv k
  have hlam₀ : lam₀ ∈ cube n := by
    intro k _
    obtain ⟨-, -, -, -, -, l0, l1, -⟩ := hI k k.2
    simp only [lam₀]
    split_ifs <;> constructor <;> linarith
  have hμ : ∀ k : Fin n, (if D.lft s k then lam₀ k else 1 - lam₀ k) = Lv k := by
    intro k; simp only [lam₀]; split_ifs <;> ring
  have hpl : ∀ k ≤ n, D.plc Z s k (tautPt A B (D.u s) (D.v s) lam₀ k) (c.pt k) ∧
      D.plc Z s k (tautPt A B (D.u s) (D.v s) lam₀ (k + 1)) (c.pt (k + 1)) := by
    intro k hk
    constructor
    · rcases k with _ | k
      · rw [tautPt_zero, c.start]; exact hA
      · have hk' : k < n := by omega
        rw [tautPt_succ lam₀ hk', JunData.uv_param, hμ ⟨k, hk'⟩, ← JunData.edge_pt hD s hk']
        exact JunData.plc_of_onTri s (JunData.perm_in hD hk')
          (onTri_edge_swap (hI k hk').2.2.2.2.2.2.2)
    · rcases lt_or_eq_of_le hk with hk' | rfl
      · rw [tautPt_succ lam₀ hk', JunData.uv_param, hμ ⟨k, hk'⟩]
        refine JunData.plc_of_onTri s ?_ (hI k hk').2.2.2.2.2.2.2
        rw [JunData.st_lt hk']
        exact perm3_refl (JunData.dist3 (hI k hk').1)
      · rw [tautPt_last, show k + 1 = c.m from hn.symm, c.stop]; exact hB
  have hcost : c.cost = tautLen A B (D.u s) (D.v s) lam₀ := by
    unfold Chain.cost tautLen
    rw [hn]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    obtain ⟨a, b, a', b', h1, h2, hl⟩ := c.step k (by omega)
    obtain ⟨e1, e2⟩ := hpl k hk'
    have hP : Perm3 (D.st k) (D.T k) :=
      perm3_symm (JunData.dist3' (c.mem k (by omega))) (JunData.st_spec hD hk').1
    have hE := equi_of_perm3 hP (JunData.equi_pos hD hs k hk')
    rw [hl, JunData.placed_eq hD hZ hinj hpos hN hk' e1 h1,
      JunData.placed_eq hD hZ hinj hpos hN hk' e2 h2, norm_sub_rev, norm_placeOf_sub hE]
  obtain ⟨Jx, hJ, w, W, hW, hw, hrun, c₁, c₂, hc₂, hle⟩ := S.taut hA hB
  exact ⟨S, ⟨D, hD, rfl⟩, Jx, w, W, B, hJ, hW, hB, hw, hrun, c₁, c₂, hc₂,
    (hle lam₀ hlam₀).trans hcost.ge⟩

end ChainUnfold

end RouteAGL
end RSZ
