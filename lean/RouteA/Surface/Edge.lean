import Mathlib
import RouteA.Surface.Chart

/-!
# Route A, item 8, milestone M2: the edges of `𝒯`


* `onTri_swap12`, `onTri_swap23`, `flatPos_swap12`, `flatPos_swap23` : reordering the vertices
  of a triangle changes the flat positions by an isometry of `ℂ` (a symmetry of the
  equilateral triangle).
* `PermPlaced`, `permPlaced_of_mem`, `step_of_perm` : any reordering of the vertices of a
  triangle is placed by an isometry; steps transfer between vertex orders.
* `generic_edge_meet` : two triangles of `𝒯` on a common edge `ij` meet only along that edge.
* `generic_edge_int` : a triangle of `𝒯` through a point of the open edge `ij` of a triangle
  of `𝒯` has `i` and `j` among its vertices.
* `rhombusPos`, `rhombus_ext` : the rhombus chart of an edge (one triangle in flat position, the
  other reflected across the edge) extends isometrically across every triangle of `𝒯` near the
  edge.
* `sorted_of_strict`, `surf_dL_le_step` : steps in a triangle of `𝒯` in any vertex order bound
  `d_L` over `surfTri`.
* `surf_edge_dist` : **M2, edge case.** Near a point of an open edge, `d_L` over `surfTri` is the
  planar distance in the rhombus chart.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec
open scoped RealInnerProductSpace ComplexConjugate

/-! ## Vertex permutations and symmetries of the flat triangle -/

section Perm

variable {ι : Type*} {V : ι → Space}

theorem onTri_swap12 {i j k : ι} {p : Space} {a b : ℝ} (h : OnTri V (i, j, k) p a b) :
    OnTri V (j, i, k) p (1 - a - b) b := by
  obtain ⟨ha, hb, hab, rfl⟩ := h
  refine ⟨by linarith, hb, by linarith, ?_⟩
  have : Bary V (j, i, k) (1 - a - b) b = Bary V (i, j, k) a b := by
    simp only [Bary, bary]; module
  rw [this]

theorem onTri_swap23 {i j k : ι} {p : Space} {a b : ℝ} (h : OnTri V (i, j, k) p a b) :
    OnTri V (i, k, j) p b a := by
  obtain ⟨ha, hb, hab, rfl⟩ := h
  refine ⟨hb, ha, by linarith, ?_⟩
  have : Bary V (i, k, j) b a = Bary V (i, j, k) a b := by
    simp only [Bary, bary]; module
  rw [this]

/-- `e^{iπ/3}`. -/
def omega6 : ℂ := ⟨1 / 2, √3 / 2⟩

theorem norm_omega6 : ‖omega6‖ = 1 := by
  have h : ‖omega6‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [omega6]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem flatPos_swap12 (s a b : ℝ) : flatPos s (1 - a - b) b = s - conj (flatPos s a b) := by
  apply Complex.ext <;>
    simp [flatPos, flatVec, Complex.mul_re, Complex.mul_im] <;> ring

theorem flatPos_swap23 (s a b : ℝ) : flatPos s b a = omega6 * conj (flatPos s a b) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;>
    simp [flatPos, flatVec, omega6, Complex.mul_re, Complex.mul_im] <;> ring_nf <;>
    rw [Real.sq_sqrt (by norm_num)] <;> ring

theorem iso_swap12 (s : ℝ) (x y : ℂ) :
    ‖((s : ℂ) - conj x) - ((s : ℂ) - conj y)‖ = ‖x - y‖ := by
  rw [sub_sub_sub_cancel_left, ← map_sub, Complex.norm_conj, norm_sub_rev]

theorem iso_swap23 (x y : ℂ) : ‖omega6 * conj x - omega6 * conj y‖ = ‖x - y‖ := by
  rw [← mul_sub, ← map_sub, norm_mul, norm_omega6, one_mul, Complex.norm_conj]

/-- `t` is placed relative to `t₀` by the isometry `ψ`: coordinates in `t` and in `t₀` of the
same point correspond under `ψ`, in both directions. -/
def PermPlaced (V : ι → Space) (s : ℝ) (t₀ t : ι × ι × ι) (ψ : ℂ → ℂ) : Prop :=
  (∀ x y, ‖ψ x - ψ y‖ = ‖x - y‖) ∧
  (∀ q a b, OnTri V t q a b → ∃ a₀ b₀, OnTri V t₀ q a₀ b₀ ∧ flatPos s a₀ b₀ = ψ (flatPos s a b)) ∧
  (∀ q a₀ b₀, OnTri V t₀ q a₀ b₀ → ∃ a b, OnTri V t q a b ∧ flatPos s a₀ b₀ = ψ (flatPos s a b))

theorem permPlaced_refl (s : ℝ) (t₀ : ι × ι × ι) : PermPlaced V s t₀ t₀ id :=
  ⟨fun _ _ => rfl, fun _ a b h => ⟨a, b, h, rfl⟩, fun _ a b h => ⟨a, b, h, rfl⟩⟩

theorem permPlaced_swap12 {s : ℝ} {t₀ : ι × ι × ι} {x y z : ι} {ψ : ℂ → ℂ}
    (h : PermPlaced V s t₀ (x, y, z) ψ) :
    PermPlaced V s t₀ (y, x, z) (fun w => ψ ((s : ℂ) - conj w)) := by
  obtain ⟨hi, hf, hb⟩ := h
  refine ⟨fun u v => by rw [hi, iso_swap12], fun q a b hq => ?_, fun q a₀ b₀ hq => ?_⟩
  · obtain ⟨a₁, b₁, h₁, e⟩ := hf q _ _ (onTri_swap12 hq)
    exact ⟨a₁, b₁, h₁, by rw [e, flatPos_swap12]⟩
  · obtain ⟨a, b, h₁, e⟩ := hb q a₀ b₀ hq
    refine ⟨1 - a - b, b, onTri_swap12 h₁, ?_⟩
    rw [e]
    show ψ (flatPos s a b) = ψ ((s : ℂ) - conj (flatPos s (1 - a - b) b))
    rw [← flatPos_swap12]
    congr 2; ring

theorem permPlaced_swap23 {s : ℝ} {t₀ : ι × ι × ι} {x y z : ι} {ψ : ℂ → ℂ}
    (h : PermPlaced V s t₀ (x, y, z) ψ) :
    PermPlaced V s t₀ (x, z, y) (fun w => ψ (omega6 * conj w)) := by
  obtain ⟨hi, hf, hb⟩ := h
  refine ⟨fun u v => by rw [hi, iso_swap23], fun q a b hq => ?_, fun q a₀ b₀ hq => ?_⟩
  · obtain ⟨a₁, b₁, h₁, e⟩ := hf q _ _ (onTri_swap23 hq)
    exact ⟨a₁, b₁, h₁, by rw [e, flatPos_swap23]⟩
  · obtain ⟨a, b, h₁, e⟩ := hb q a₀ b₀ hq
    refine ⟨b, a, onTri_swap23 h₁, ?_⟩
    rw [e]
    show ψ (flatPos s a b) = ψ (omega6 * conj (flatPos s b a))
    rw [← flatPos_swap23]

/-- Any reordering of three distinct vertices is placed by an isometry. -/
theorem permPlaced_of_mem (s : ℝ) {i j k x y z : ι} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : x = i ∨ x = j ∨ x = k) (hy : y = i ∨ y = j ∨ y = k) (hz : z = i ∨ z = j ∨ z = k) :
    ∃ ψ, PermPlaced V s (i, j, k) (x, y, z) ψ := by
  have P0 := permPlaced_refl (V := V) s (i, j, k)
  have P1 := permPlaced_swap12 P0
  have P2 := permPlaced_swap23 P0
  have P3 := permPlaced_swap23 P1
  have P4 := permPlaced_swap12 P2
  have P5 := permPlaced_swap12 P3
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
    | exact ⟨_, P0⟩ | exact ⟨_, P1⟩ | exact ⟨_, P2⟩ | exact ⟨_, P3⟩ | exact ⟨_, P4⟩
    | exact ⟨_, P5⟩

/-- A step transported to a reordered triangle. -/
theorem step_of_perm {s : ℝ} {t₀ t : ι × ι × ι} {ψ : ℂ → ℂ} (h : PermPlaced V s t₀ t ψ)
    {p q : Space} {ℓ : ℝ} (hst : Step V s t₀ p q ℓ) : Step V s t p q ℓ := by
  obtain ⟨a, b, a', b', hp, hq, rfl⟩ := hst
  obtain ⟨c, d, hp', e⟩ := h.2.2 p a b hp
  obtain ⟨c', d', hq', e'⟩ := h.2.2 q a' b' hq
  refine ⟨c, d, c', d', hp', hq', ?_⟩
  rw [← norm_flatPos_sub, ← norm_flatPos_sub, e, e', h.1]

theorem strict_of_mem {Z : ι → Space} {x y z : ι} (ht : strictExposedTriple Z x y z) {i j : ι}
    (hi : i = x ∨ i = y ∨ i = z) (hj : j = x ∨ j = y ∨ j = z) (hij : i ≠ j) :
    ∃ w, strictExposedTriple Z i j w ∧ (x = i ∨ x = j ∨ x = w) ∧ (y = i ∨ y = j ∨ y = w) ∧
      (z = i ∨ z = j ∨ z = w) := by
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact ⟨z, ht, by simp⟩
  · exact ⟨y, strict_swap23 ht, by simp⟩
  · exact ⟨z, strict_swap12 ht, by simp⟩
  · exact absurd rfl hij
  · exact ⟨x, strict_swap23 (strict_swap12 ht), by simp⟩
  · exact ⟨y, strict_swap12 (strict_swap23 ht), by simp⟩
  · exact ⟨x, strict_swap12 (strict_swap23 (strict_swap12 ht)), by simp⟩
  · exact absurd rfl hij

end Perm

open Classical in
/-- The rhombus chart of the edge `ij`: the triangle `t₁` in its flat position, the triangle
`t₂` reflected across the real axis. -/
def rhombusPos {ι : Type*} (Z : ι → Space) (s : ℝ) (t₁ t₂ : ι × ι × ι) (q : Space) : ℂ :=
  if h : ∃ ab : ℝ × ℝ, OnTri Z t₁ q ab.1 ab.2 then flatPos s h.choose.1 h.choose.2
  else if h' : ∃ ab : ℝ × ℝ, OnTri Z t₂ q ab.1 ab.2 then conj (flatPos s h'.choose.1 h'.choose.2)
  else 0

theorem flatPos_real (s a : ℝ) : flatPos s a 0 = ((s * a : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [flatPos, flatVec]

theorem conj_flatPos_real (s a : ℝ) : conj (flatPos s a 0) = flatPos s a 0 := by
  rw [flatPos_real, Complex.conj_ofReal]

/-- Points of the flat triangle within `s (√3/2) min(a₀, 1 − a₀)` of the edge point `(a₀, 0)`
are off the two other sides. -/
theorem near_edge {s a₀ α β : ℝ} (hs : 0 < s)
    (h : ‖flatPos s α β - flatPos s a₀ 0‖ < s * (√3 / 2) * min a₀ (1 - a₀)) :
    a₀ - α < a₀ ∧ α + β < 1 := by
  rw [norm_flatPos_sub] at h
  have h1 := flat_ge_a s (α - a₀) (β - 0)
  have h2 := flat_ge_ab s (α - a₀) (β - 0)
  rw [abs_of_pos hs] at h1 h2
  have hs3 : 0 < s * (√3 / 2) := by positivity
  have m1 : min a₀ (1 - a₀) ≤ a₀ := min_le_left _ _
  have m2 : min a₀ (1 - a₀) ≤ 1 - a₀ := min_le_right _ _
  have e1 : |α - a₀| < a₀ := by
    have := h1.trans_lt h
    have := lt_of_mul_lt_mul_left this hs3.le
    linarith
  have e2 : |α - a₀ + (β - 0)| < 1 - a₀ := by
    have := h2.trans_lt h
    have := lt_of_mul_lt_mul_left this hs3.le
    linarith
  constructor
  · linarith [neg_abs_le (α - a₀)]
  · linarith [le_abs_self (α - a₀ + (β - 0))]

/-! ## Edges of `𝒯` -/

section Edges

variable {ι : Type*} [Fintype ι] {Z : ι → Space} (hZ : ∀ i, ‖Z i‖ = 1)
  (hinj : Function.Injective Z) (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (h4 : Has4 ι)
include hZ hinj hpos h4

/-- **Adjacent triangles of `𝒯` meet only along their common edge.** -/
theorem generic_edge_meet {i j k k' : ι} (ht : strictExposedTriple (genericRescale Z) i j k)
    (ht' : strictExposedTriple (genericRescale Z) i j k') (hkk : k ≠ k') {p : Space}
    {a b a' b' : ℝ} (hp : OnTri Z (i, j, k) p a b) (hp' : OnTri Z (i, j, k') p a' b') :
    b = 0 := by
  obtain ⟨y, hy, he⟩ := genericRescale_spec (exists_goodRescale hZ hinj hpos)
  rw [he] at ht ht'
  have hy0 := hy.1
  have hyi : ∀ i, 0 < (fun i => (y i)⁻¹) i := fun i => inv_pos.mpr (hy0 i)
  have back := rescale_inv (Z := Z) hy0
  have hpos' := hpos_rescale hy0 hpos
  have hb := hp.2.1
  rw [← back] at hp hp'
  obtain ⟨a₂, b₂, hp₂, -, hb₂, -⟩ := onTri_of_rescale hyi hp
  obtain ⟨a₂', b₂', hp₂', -⟩ := onTri_of_rescale hyi hp'
  obtain ⟨u, -, hs, h0, hju, hku, -⟩ := tri_normal hpos' h4 ht
  obtain ⟨u', -, hs', h0', hju', hku', hlt'⟩ := tri_normal hpos' h4 ht'
  have e := region_same_point (t := (i, j, k)) (t' := (i, j, k')) ⟨u, hju, hku, h0, hs⟩
    ⟨u', hju', hku', h0', hs'⟩ hp₂ hp₂'
  have v := inner_Bary_of_weak (Z := rescale Z y) (t := (i, j, k')) (u := u') hju' hku' a₂' b₂'
  rw [← e, inner_Bary] at v
  simp only at v
  rw [hju'] at v
  have hk : ⟪u', rescale Z y k⟫ < ⟪u', rescale Z y i⟫ :=
    hlt' k ht.2.2.1.symm ht.2.1.symm hkk
  have hz : b₂ * (⟪u', rescale Z y k⟫ - ⟪u', rescale Z y i⟫) = 0 := by linear_combination v
  have hb₂0 : b₂ = 0 := (mul_eq_zero.mp hz).resolve_right (by linarith)
  by_contra hb0
  exact (hb₂ (lt_of_le_of_ne hb (Ne.symm hb0))).ne' hb₂0

/-- **A triangle of `𝒯` through a point of an open edge contains the edge.** -/
theorem generic_edge_int {i j k i' j' k' : ι}
    (ht : strictExposedTriple (genericRescale Z) i j k)
    (ht' : strictExposedTriple (genericRescale Z) i' j' k') {p : Space} {a a' b' : ℝ}
    (hp : OnTri Z (i, j, k) p a 0) (ha : 0 < a) (ha1 : a < 1)
    (hp' : OnTri Z (i', j', k') p a' b') :
    (i = i' ∨ i = j' ∨ i = k') ∧ (j = i' ∨ j = j' ∨ j = k') := by
  obtain ⟨y, hy, he⟩ := genericRescale_spec (exists_goodRescale hZ hinj hpos)
  rw [he] at ht ht'
  have hy0 := hy.1
  have hyi : ∀ i, 0 < (fun i => (y i)⁻¹) i := fun i => inv_pos.mpr (hy0 i)
  have back := rescale_inv (Z := Z) hy0
  have hpos' := hpos_rescale hy0 hpos
  rw [← back] at hp hp'
  obtain ⟨a₂, b₂, hp₂, ha₂, -, hab₂, -, hb0⟩ := onTri_of_rescale hyi hp
  obtain ⟨a₂', b₂', hp₂', -⟩ := onTri_of_rescale hyi hp'
  have hb₂ : b₂ = 0 := hb0 rfl
  have ha₂' := ha₂ ha
  have ha₂1 : a₂ < 1 := by have := hab₂ (by linarith); linarith
  obtain ⟨u, -, hs, h0, hju, hku, -⟩ := tri_normal hpos' h4 ht
  obtain ⟨u', -, hs', h0', hju', hku', hlt'⟩ := tri_normal hpos' h4 ht'
  have e := region_same_point (t := (i, j, k)) (t' := (i', j', k')) ⟨u, hju, hku, h0, hs⟩
    ⟨u', hju', hku', h0', hs'⟩ hp₂ hp₂'
  have v := inner_Bary_of_weak (Z := rescale Z y) (t := (i', j', k')) (u := u') hju' hku' a₂' b₂'
  rw [← e, inner_Bary, hb₂] at v
  simp only at v
  have m1 := hs' i
  have m2 := hs' j
  have ei : ⟪u', rescale Z y i⟫ = ⟪u', rescale Z y i'⟫ := by
    by_contra hne
    have := lt_of_le_of_ne m1 hne
    nlinarith [mul_le_mul_of_nonneg_left m2 ha₂'.le]
  have ej : ⟪u', rescale Z y j⟫ = ⟪u', rescale Z y i'⟫ := by
    by_contra hne
    have := lt_of_le_of_ne m2 hne
    nlinarith [mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ 1 - a₂)]
  have mem : ∀ m, ⟪u', rescale Z y m⟫ = ⟪u', rescale Z y i'⟫ → m = i' ∨ m = j' ∨ m = k' := by
    intro m hm
    by_contra hc
    push Not at hc
    exact (hlt' m hc.1 hc.2.1 hc.2.2).ne hm
  exact ⟨mem i ei, mem j ej⟩

/-- Coordinates in a triangle of `𝒯` (any vertex order) are unique. -/
theorem generic_uniq {i j k : ι} (ht : strictExposedTriple (genericRescale Z) i j k) {q : Space}
    {a b a' b' : ℝ} (h : OnTri Z (i, j, k) q a b) (h' : OnTri Z (i, j, k) q a' b') :
    a = a' ∧ b = b' := by
  have hw := (generic_props hZ hinj hpos).2.2.2.2 i j k
    (weak_of_strict (generic_props hZ hinj hpos).2.2.1 h4 ht)
  obtain ⟨hij, hjk, hik, -⟩ := ht
  exact onTri_unique hZ (weakExposed_of_triple hw) (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk) h h'

omit [Fintype ι] hZ hinj hpos h4 in
theorem onTri_edge_swap {i j k k' : ι} {q : Space} {a : ℝ} (h : OnTri Z (i, j, k) q a 0) :
    OnTri Z (i, j, k') q a 0 := by
  obtain ⟨ha, -, hab, rfl⟩ := h
  refine ⟨ha, le_rfl, hab, ?_⟩
  simp [Bary, bary]

section Rhombus

variable {i j k₁ k₂ : ι} (h1 : strictExposedTriple (genericRescale Z) i j k₁)
  (h2 : strictExposedTriple (genericRescale Z) i j k₂) (hk : k₁ ≠ k₂) (s : ℝ)
include h1 h2 hk

omit h2 hk in
theorem rhombusPos_eq1 {q : Space} {a b : ℝ} (hq : OnTri Z (i, j, k₁) q a b) :
    rhombusPos Z s (i, j, k₁) (i, j, k₂) q = flatPos s a b := by
  classical
  have hex : ∃ ab : ℝ × ℝ, OnTri Z (i, j, k₁) q ab.1 ab.2 := ⟨(a, b), hq⟩
  rw [rhombusPos, dif_pos hex]
  obtain ⟨e1, e2⟩ := generic_uniq hZ hinj hpos h4 h1 hex.choose_spec hq
  rw [e1, e2]

theorem rhombusPos_eq2 {q : Space} {a b : ℝ} (hq : OnTri Z (i, j, k₂) q a b) :
    rhombusPos Z s (i, j, k₁) (i, j, k₂) q = conj (flatPos s a b) := by
  classical
  by_cases hex : ∃ ab : ℝ × ℝ, OnTri Z (i, j, k₁) q ab.1 ab.2
  · obtain ⟨⟨a', b'⟩, hq'⟩ := hex
    have hb : b = 0 := generic_edge_meet hZ hinj hpos h4 h2 h1 (Ne.symm hk) hq hq'
    have hb' : b' = 0 := generic_edge_meet hZ hinj hpos h4 h1 h2 hk hq' hq
    subst hb hb'
    have := (generic_uniq hZ hinj hpos h4 h1 hq' (onTri_edge_swap hq)).1
    rw [rhombusPos_eq1 hZ hinj hpos h4 h1 s hq', this, conj_flatPos_real]
  · have hex' : ∃ ab : ℝ × ℝ, OnTri Z (i, j, k₂) q ab.1 ab.2 := ⟨(a, b), hq⟩
    rw [rhombusPos, dif_neg hex, dif_pos hex']
    obtain ⟨e1, e2⟩ := generic_uniq hZ hinj hpos h4 h2 hex'.choose_spec hq
    rw [e1, e2]

/-- **The rhombus chart extends across every triangle of `𝒯` near the edge.** With
`D = s (√3/2) min(a₀, 1 − a₀)`, every triangle of `𝒯` through a point of the rhombus within
chart distance `D` of the edge point `(a₀, 0)` is `t₁` or `t₂`, placed isometrically. -/
theorem rhombus_ext (hs : 0 < s) {a₀ : ℝ} {p₀ : Space}
    (hp₀ : OnTri Z (i, j, k₁) p₀ a₀ 0) {Tri : Finset (ι × ι × ι)}
    (hTri : ∀ t ∈ Tri, strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2) :
    ∀ p ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂),
      ‖rhombusPos Z s (i, j, k₁) (i, j, k₂) p - rhombusPos Z s (i, j, k₁) (i, j, k₂) p₀‖ <
        s * (√3 / 2) * min a₀ (1 - a₀) →
      ∀ t ∈ Tri, ∀ a b, OnTri Z t p a b →
        ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧
          ∀ q a' b', OnTri Z t q a' b' →
            q ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂) ∧
              rhombusPos Z s (i, j, k₁) (i, j, k₂) q = φ (flatPos s a' b') := by
  set pos := rhombusPos Z s (i, j, k₁) (i, j, k₂)
  have e1 : ∀ {q a b}, OnTri Z (i, j, k₁) q a b → pos q = flatPos s a b :=
    fun hq => rhombusPos_eq1 hZ hinj hpos h4 h1 s hq
  have e2 : ∀ {q a b}, OnTri Z (i, j, k₂) q a b → pos q = conj (flatPos s a b) :=
    fun hq => rhombusPos_eq2 hZ hinj hpos h4 h1 h2 hk s hq
  have hpos₀ : pos p₀ = flatPos s a₀ 0 := e1 hp₀
  -- placements of `t₁` and `t₂`
  have place1 : ∀ {x y z : ι}, x ≠ y → y ≠ z → x ≠ z → (x = i ∨ x = j ∨ x = k₁) →
      (y = i ∨ y = j ∨ y = k₁) → (z = i ∨ z = j ∨ z = k₁) →
      ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧ ∀ q a' b', OnTri Z (x, y, z) q a' b' →
        q ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂) ∧ pos q = φ (flatPos s a' b') := by
    intro x y z hxy hyz hxz hx hy hz
    obtain ⟨ψ, hψi, hψf, -⟩ := permPlaced_of_mem (V := Z) s hxy hyz hxz hx hy hz
    refine ⟨ψ, hψi, fun q a' b' hq => ?_⟩
    obtain ⟨c, d, hc, e⟩ := hψf q a' b' hq
    exact ⟨Or.inl ⟨c, d, hc⟩, by rw [e1 hc, e]⟩
  have place2 : ∀ {x y z : ι}, x ≠ y → y ≠ z → x ≠ z → (x = i ∨ x = j ∨ x = k₂) →
      (y = i ∨ y = j ∨ y = k₂) → (z = i ∨ z = j ∨ z = k₂) →
      ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧ ∀ q a' b', OnTri Z (x, y, z) q a' b' →
        q ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂) ∧ pos q = φ (flatPos s a' b') := by
    intro x y z hxy hyz hxz hx hy hz
    obtain ⟨ψ, hψi, hψf, -⟩ := permPlaced_of_mem (V := Z) s hxy hyz hxz hx hy hz
    refine ⟨fun w => conj (ψ w), fun u v => by rw [← map_sub, Complex.norm_conj, hψi],
      fun q a' b' hq => ?_⟩
    obtain ⟨c, d, hc, e⟩ := hψf q a' b' hq
    exact ⟨Or.inr ⟨c, d, hc⟩, by rw [e2 hc, e]⟩
  -- the edge case: a triangle of `𝒯` through an open-edge point is `t₁` or `t₂`
  have edge : ∀ {x y z : ι}, strictExposedTriple (genericRescale Z) x y z → ∀ {q : Space}
      {α a' b' : ℝ}, OnTri Z (i, j, k₁) q α 0 → 0 < α → α < 1 → OnTri Z (x, y, z) q a' b' →
      ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧ ∀ q a' b', OnTri Z (x, y, z) q a' b' →
        q ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂) ∧ pos q = φ (flatPos s a' b') := by
    intro x y z ht q α a' b' hq hα hα1 hq'
    obtain ⟨hi, hj⟩ := generic_edge_int hZ hinj hpos h4 h1 ht hq hα hα1 hq'
    obtain ⟨w, hw, hx, hy, hz⟩ := strict_of_mem ht hi hj h1.1
    obtain ⟨hxy, hyz, hxz, -⟩ := ht
    have hpair := tri_edge (generic_props hZ hinj hpos).1 (generic_props hZ hinj hpos).2.2.1 h4
      (generic_props hZ hinj hpos).2.2.2.1 h1
    obtain ⟨m₁, m₂, -, -, -, huniq⟩ := generic_edge_two_tri hZ hinj hpos h4 hpair
    have hw12 : w = k₁ ∨ w = k₂ := by
      rcases huniq k₁ h1 with a1 | a1 <;> rcases huniq k₂ h2 with a2 | a2 <;>
        rcases huniq w hw with a3 | a3 <;> first
        | exact absurd (a1.trans a2.symm) hk
        | exact Or.inl (a3.trans a1.symm) | exact Or.inr (a3.trans a2.symm)
    rcases hw12 with rfl | rfl
    · exact place1 hxy hyz hxz hx hy hz
    · exact place2 hxy hyz hxz hx hy hz
  intro p hp hD t ht a b hpt
  obtain ⟨x, y, z⟩ := t
  have hst := hTri _ ht
  rw [hpos₀] at hD
  rcases hp with ⟨α, β, hpα⟩ | ⟨α, β, hpα⟩
  · rw [e1 hpα] at hD
    obtain ⟨hα, hαβ⟩ := near_edge hs hD
    have hα0 : 0 < α := by linarith
    rcases (hpα.2.1).lt_or_eq with hβ | hβ
    · have hin := generic_interior hZ hinj hpos h4 h1 hst hpα hα0 hβ hαβ hpt
      obtain ⟨hxy, hyz, hxz, -⟩ := hst
      exact place1 hxy hyz hxz (hin x (by simp)) (hin y (by simp)) (hin z (by simp))
    · rw [← hβ] at hpα
      exact edge hst hpα hα0 (by linarith) hpt
  · rw [e2 hpα, ← conj_flatPos_real, ← map_sub, Complex.norm_conj] at hD
    obtain ⟨hα, hαβ⟩ := near_edge hs hD
    have hα0 : 0 < α := by linarith
    rcases (hpα.2.1).lt_or_eq with hβ | hβ
    · have hin := generic_interior hZ hinj hpos h4 h2 hst hpα hα0 hβ hαβ hpt
      obtain ⟨hxy, hyz, hxz, -⟩ := hst
      exact place2 hxy hyz hxz (hin x (by simp)) (hin y (by simp)) (hin z (by simp))
    · rw [← hβ] at hpα
      exact edge hst (onTri_edge_swap hpα) hα0 (by linarith) hpt

end Rhombus

end Edges

/-! ## Distances from an edge point, on `surfTri` -/

section SurfEdge

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

omit hZ hinj hpos hN in
/-- Every triangle of `𝒯` appears in `surfTri` in increasing order. -/
theorem sorted_of_strict {i j k : Fin N} (h : strictExposedTriple (genericRescale Z) i j k) :
    ∃ x y z : Fin N, (x, y, z) ∈ surfTri Z ∧ (x = i ∨ x = j ∨ x = k) ∧ (y = i ∨ y = j ∨ y = k) ∧
      (z = i ∨ z = j ∨ z = k) := by
  have done : ∀ {x y z : Fin N}, x < y → y < z → strictExposedTriple (genericRescale Z) x y z →
      (x = i ∨ x = j ∨ x = k) → (y = i ∨ y = j ∨ y = k) → (z = i ∨ z = j ∨ z = k) →
      ∃ x y z : Fin N, (x, y, z) ∈ surfTri Z ∧ (x = i ∨ x = j ∨ x = k) ∧
        (y = i ∨ y = j ∨ y = k) ∧ (z = i ∨ z = j ∨ z = k) :=
    fun h1 h2 h hx hy hz => ⟨_, _, _, mem_surfTri.mpr ⟨h1, h2, h⟩, hx, hy, hz⟩
  obtain ⟨hij, hjk, hik, -⟩ := id h
  rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hjk with b | b <;>
    rcases lt_or_gt_of_ne hik with c | c
  · exact done a b h (by simp) (by simp) (by simp)
  · exact absurd (a.trans (b.trans c)) (lt_irrefl _)
  · exact done c b (strict_swap23 h) (by simp) (by simp) (by simp)
  · exact done c a (strict_swap12 (strict_swap23 h)) (by simp) (by simp) (by simp)
  · exact done a c (strict_swap12 h) (by simp) (by simp) (by simp)
  · exact done b c (strict_swap23 (strict_swap12 h)) (by simp) (by simp) (by simp)
  · exact absurd (b.trans (a.trans c)) (lt_irrefl _)
  · exact done b a (strict_swap12 (strict_swap23 (strict_swap12 h))) (by simp) (by simp)
      (by simp)

omit hZ hinj hpos hN in
/-- A step in a triangle of `𝒯`, in any vertex order, bounds `d_L` over `surfTri`. -/
theorem surf_dL_le_step (s : ℝ) {i j k : Fin N}
    (h : strictExposedTriple (genericRescale Z) i j k) {p q : Space} {ℓ : ℝ}
    (hst : Step Z s (i, j, k) p q ℓ) : dL Z (surfTri Z) s p q ≤ ℓ := by
  obtain ⟨x, y, z, hmem, hx, hy, hz⟩ := sorted_of_strict h
  have hd := (mem_surfTri.mp hmem)
  obtain ⟨ψ, hψ⟩ := permPlaced_of_mem (V := Z) s hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hx hy hz
  exact dL_le_step hmem (step_of_perm hψ hst)

/-- **`d_L` near an edge point (M2, edge case).** Let `t₁ = (i, j, k₁)` and `t₂ = (i, j, k₂)` be
the two triangles of `𝒯` on the edge `ij`, and `p₀` the point `(a₀, 0)` of the open edge. In
the rhombus chart (`t₁` in flat position, `t₂` reflected across the edge), `d_L` from `p₀` is
the planar distance, within `D = s (√3/2) min(a₀, 1 − a₀)`. -/
theorem surf_edge_dist {s : ℝ} (hs : 0 < s) {i j k₁ k₂ : Fin N}
    (h1 : strictExposedTriple (genericRescale Z) i j k₁)
    (h2 : strictExposedTriple (genericRescale Z) i j k₂) (hk : k₁ ≠ k₂) {a₀ : ℝ} {p₀ : Space}
    (hp₀ : OnTri Z (i, j, k₁) p₀ a₀ 0) :
    (∀ q a b, OnTri Z (i, j, k₁) q a b →
      ‖flatPos s a b - flatPos s a₀ 0‖ ≤ s * (√3 / 2) * min a₀ (1 - a₀) →
      dL Z (surfTri Z) s p₀ q = ‖flatPos s a b - flatPos s a₀ 0‖) ∧
    (∀ q a b, OnTri Z (i, j, k₂) q a b →
      ‖conj (flatPos s a b) - flatPos s a₀ 0‖ ≤ s * (√3 / 2) * min a₀ (1 - a₀) →
      dL Z (surfTri Z) s p₀ q = ‖conj (flatPos s a b) - flatPos s a₀ 0‖) := by
  have h4 := has4_fin hN
  have hext := rhombus_ext hZ hinj hpos h4 h1 h2 hk s hs hp₀ (Tri := surfTri Z)
    (fun t ht => (mem_surfTri.mp ht).2.2)
  have hdom : p₀ ∈ region Z (i, j, k₁) ∪ region Z (i, j, k₂) := Or.inl ⟨a₀, 0, hp₀⟩
  have e0 := rhombusPos_eq1 hZ hinj hpos h4 (k₂ := k₂) h1 s hp₀
  constructor
  · intro q a b hq hD
    have hst : Step Z s (i, j, k₁) p₀ q ‖flatPos s a b - flatPos s a₀ 0‖ :=
      ⟨a₀, 0, a, b, hp₀, hq, by rw [← norm_flatPos_sub, norm_sub_rev]⟩
    obtain ⟨x, y, z, hmem, hx, hy, hz⟩ := sorted_of_strict h1
    have hd := mem_surfTri.mp hmem
    obtain ⟨ψ, hψ⟩ := permPlaced_of_mem (V := Z) s hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hx hy hz
    have hst' := step_of_perm hψ hst
    apply le_antisymm (dL_le_step hmem hst')
    have e := rhombusPos_eq1 hZ hinj hpos h4 (k₂ := k₂) h1 s hq
    have := dL_ge_chart hext hdom (q := q) (by rw [e, e0]; exact hD)
      ⟨Chain.single hmem hst'⟩
    rwa [e, e0] at this
  · intro q a b hq hD
    have hp₀' : OnTri Z (i, j, k₂) p₀ a₀ 0 := onTri_edge_swap hp₀
    have hlen : ‖conj (flatPos s a b) - flatPos s a₀ 0‖ = ‖flatPos s a₀ 0 - flatPos s a b‖ := by
      conv_lhs => rw [← conj_flatPos_real s a₀]
      rw [← map_sub, Complex.norm_conj, norm_sub_rev]
    have hst : Step Z s (i, j, k₂) p₀ q ‖conj (flatPos s a b) - flatPos s a₀ 0‖ :=
      ⟨a₀, 0, a, b, hp₀', hq, by rw [hlen, norm_flatPos_sub]⟩
    obtain ⟨x, y, z, hmem, hx, hy, hz⟩ := sorted_of_strict h2
    have hd := mem_surfTri.mp hmem
    obtain ⟨ψ, hψ⟩ := permPlaced_of_mem (V := Z) s hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hx hy hz
    have hst' := step_of_perm hψ hst
    apply le_antisymm (dL_le_step hmem hst')
    have e := rhombusPos_eq2 hZ hinj hpos h4 h1 h2 hk s hq
    have := dL_ge_chart hext hdom (q := q) (by rw [e, e0]; exact hD)
      ⟨Chain.single hmem hst'⟩
    rwa [e, e0] at this

end SurfEdge

end RouteAGL
end RSZ
