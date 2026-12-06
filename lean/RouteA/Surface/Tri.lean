import Mathlib
import RouteA.Surface.Generic

/-!
# Route A, item 8, milestone M1: the surface triangulation `𝒯`


The triangulation is `𝒯 := ` the strictly exposed triples of the generic rescaling
`Z' = genericRescale Z`. Every triple of `𝒯` is a weakly exposed triple of `Z`
(`face_of_rescale`), so its spherical triangle and its `g_L` chart are those of `Z`.

* `NoFour Z` : no four points on a face plane `⟪n, ·⟫ = c > 0`.
* `noCol_rescale`, `noFour_rescale` : a good rescaling has `NoCol` and `NoFour`.
* `tri_of_face` : in general position a face through three points is a strict triangle whose
  contact set is exactly those three points.
* `edge_two_tri` : **every strictly exposed edge lies in exactly two triangles of `𝒯`.**
* `tri_edge` : every edge of a triangle of `𝒯` is a strictly exposed edge.
* `onTri_of_rescale`, `region_of_rescale` : radial rescaling does not move spherical triangles
  and keeps relative interiors.
* `generic_cover` : the triangles of `𝒯` cover the sphere.
* `generic_interior` : at a relative interior point of a triangle of `𝒯`, every triangle of `𝒯`
  containing the point has the same vertices.
* `surfTri` : `𝒯` as a `Finset` (one increasing vertex order per triangle); `surf_cover`,
  `surfTri_uniq` (unique coordinates), `surfTri_int` (interior uniqueness).
* `surf_dL_eq_flat` : near a relative interior point of a triangle of `𝒯`, `d_L` over `𝒯` is the
  flat distance (M2, interior case).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec
open scoped RealInnerProductSpace

section General

variable {ι : Type*} {Z : ι → Space}

/-- **General position, four points.** No four distinct points on a plane
`⟪n, ·⟫ = c` with `c > 0`. -/
def NoFour (Z : ι → Space) : Prop :=
  ∀ (n : Space) (a b c d : ι), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    0 < ⟪n, Z a⟫ → ⟪n, Z b⟫ = ⟪n, Z a⟫ → ⟪n, Z c⟫ = ⟪n, Z a⟫ → ⟪n, Z d⟫ = ⟪n, Z a⟫ → False

/-- At least four points: every three indices miss a fourth. -/
def Has4 (ι : Type*) : Prop := ∀ i j k : ι, ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k

theorem has4_fin {N : ℕ} (hN : 4 ≤ N) : Has4 (Fin N) := by
  intro i j k
  by_contra hcon
  push Not at hcon
  have : (Finset.univ : Finset (Fin N)) ⊆ {i, j, k} := fun x _ => by
    by_cases hx : x = i
    · simp [hx]
    by_cases hx' : x = j
    · simp [hx']
    · simp [hcon x hx hx']
  have := Finset.card_le_card this
  rw [Finset.card_univ, Fintype.card_fin] at this
  have := Finset.card_le_three (a := i) (b := j) (c := k)
  omega

/-- **A face in general position is a strict triangle.** If a supporting plane at `Z i` with
`⟪u, Z i⟫ > 0` passes through three distinct points `i, j, k`, then they form a strictly
exposed triple, and no other point lies on the plane. -/
theorem tri_of_face (hfour : NoFour Z) {i j k : ι} {u : Space} (hs : Supp Z u i)
    (hp : 0 < ⟪u, Z i⟫) (hj : ⟪u, Z j⟫ = ⟪u, Z i⟫) (hk : ⟪u, Z k⟫ = ⟪u, Z i⟫)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    strictExposedTriple Z i j k ∧ ∀ m, ⟪u, Z m⟫ = ⟪u, Z i⟫ → m = i ∨ m = j ∨ m = k := by
  have only : ∀ m, ⟪u, Z m⟫ = ⟪u, Z i⟫ → m = i ∨ m = j ∨ m = k := by
    intro m hm
    by_contra hcon
    push Not at hcon
    exact hfour u i j k m hij hik (Ne.symm hcon.1) hjk (Ne.symm hcon.2.1) (Ne.symm hcon.2.2)
      hp hj hk hm
  refine ⟨⟨hij, hjk, hik, u, hj.symm, hk.symm, fun m hmi hmj hmk => ?_⟩, only⟩
  refine lt_of_le_of_ne (hs m) fun h => ?_
  rcases only m h with h | h | h
  · exact hmi h
  · exact hmj h
  · exact hmk h


/-! ### Vertex permutations -/

theorem strict_swap12 {i j k : ι} (h : strictExposedTriple Z i j k) :
    strictExposedTriple Z j i k := by
  obtain ⟨hij, hjk, hik, u, h1, h2, hlt⟩ := h
  exact ⟨hij.symm, hik, hjk, u, h1.symm, h1.symm.trans h2,
    fun m hmj hmi hmk => h1 ▸ hlt m hmi hmj hmk⟩

theorem strict_swap23 {i j k : ι} (h : strictExposedTriple Z i j k) :
    strictExposedTriple Z i k j := by
  obtain ⟨hij, hjk, hik, u, h1, h2, hlt⟩ := h
  exact ⟨hik, hjk.symm, hij, u, h2, h1, fun m hmi hmk hmj => hlt m hmi hmj hmk⟩

theorem region_swap12 {i j k : ι} {p : Space} (h : p ∈ region Z (i, j, k)) :
    p ∈ region Z (j, i, k) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨1 - a - b, b, by linarith, hb, by linarith, ?_⟩
  have : Bary Z (j, i, k) (1 - a - b) b = Bary Z (i, j, k) a b := by
    simp only [Bary, bary]; module
  rw [this]

theorem region_swap23 {i j k : ι} {p : Space} (h : p ∈ region Z (i, j, k)) :
    p ∈ region Z (i, k, j) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨b, a, hb, ha, by linarith, ?_⟩
  have : Bary Z (i, k, j) b a = Bary Z (i, j, k) a b := by
    simp only [Bary, bary]; module
  rw [this]

variable (hcol : NoCol Z) (hfour : NoFour Z) (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫)
  (h4 : Has4 ι)
include hcol hfour hpos h4

omit hcol hfour in
/-- The data of a strict triangle: a nonzero supporting normal, positive at the vertices. -/
theorem tri_normal {i j k : ι} (h : strictExposedTriple Z i j k) :
    ∃ u : Space, u ≠ 0 ∧ Supp Z u i ∧ 0 < ⟪u, Z i⟫ ∧ ⟪u, Z j⟫ = ⟪u, Z i⟫ ∧
      ⟪u, Z k⟫ = ⟪u, Z i⟫ ∧ ∀ m, m ≠ i → m ≠ j → m ≠ k → ⟪u, Z m⟫ < ⟪u, Z i⟫ := by
  obtain ⟨hij, hjk, hik, u, hu1, hu2, hlt⟩ := h
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := h4 i j k
    have := hlt m hm.1 hm.2.1 hm.2.2
    simp at this
  have hs : Supp Z u i := fun m => by
    by_cases hmi : m = i
    · rw [hmi]
    by_cases hmj : m = j
    · rw [hmj, ← hu1]
    by_cases hmk : m = k
    · rw [hmk, ← hu2]
    exact (hlt m hmi hmj hmk).le
  exact ⟨u, hu0, hs, (exists_below hpos hu0 hs).1, hu1.symm, hu2.symm, hlt⟩

omit hcol hfour in
theorem weak_of_strict {i j k : ι} (h : strictExposedTriple Z i j k) :
    weakExposedTriple Z i j k := by
  obtain ⟨u, -, hs, h0, hju, hku, -⟩ := tri_normal hpos h4 h
  obtain ⟨hij, hjk, hik, -⟩ := h
  exact ⟨hij, hjk, hik, u, hju, hku, h0, hs⟩

/-- **Every strictly exposed edge lies in exactly two triangles of `𝒯`.** -/
theorem edge_two_tri [Fintype ι] (hinj : Function.Injective Z) {i j : ι}
    (h : strictExposedPair Z i j) :
    ∃ k₁ k₂ : ι, k₁ ≠ k₂ ∧ strictExposedTriple Z i j k₁ ∧ strictExposedTriple Z i j k₂ ∧
      ∀ k, strictExposedTriple Z i j k → k = k₁ ∨ k = k₂ := by
  obtain ⟨hij, hZij, u₀, hu, hlt⟩ := h
  have hu₀ : u₀ ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := h4 i j j
    have := hlt m hm.1 hm.2.1
    simp at this
  have hs₀ : Supp Z u₀ i := fun m => by
    by_cases hmi : m = i
    · rw [hmi]
    by_cases hmj : m = j
    · rw [hmj, ← hu]
    exact (hlt m hmi hmj).le
  have hstrict : ∀ m, ⟪u₀, Z m⟫ = ⟪u₀, Z i⟫ → Z m = Z i ∨ Z m = Z j := by
    intro m hm
    by_cases hmi : m = i
    · exact Or.inl (by rw [hmi])
    by_cases hmj : m = j
    · exact Or.inr (by rw [hmj])
    exact absurd hm (hlt m hmi hmj).ne
  obtain ⟨u₁, u₂, k₁, k₂, hs₁, hs₂, hj₁, hj₂, hk₁, hk₂, hk₁i, hk₁j, hk₂i, hk₂j, hlt₁, hlt₂,
    hp₁, hp₂⟩ := two_faces hcol hpos hZij hu₀ hs₀ hu.symm hstrict
  have ne : ∀ {a b : ι}, Z a ≠ Z b → a ≠ b := fun h e => h (by rw [e])
  obtain ⟨t₁, o₁⟩ := tri_of_face hfour hs₁ hp₁ hj₁ hk₁ hij (ne hk₁j).symm (ne hk₁i).symm
  obtain ⟨t₂, o₂⟩ := tri_of_face hfour hs₂ hp₂ hj₂ hk₂ hij (ne hk₂j).symm (ne hk₂i).symm
  have hk12 : k₁ ≠ k₂ := by
    rintro rfl
    exact absurd hk₁ hlt₁.ne
  refine ⟨k₁, k₂, hk12, t₁, t₂, fun k hk => ?_⟩
  obtain ⟨u, hu0, hs, hp, hju, hku, -⟩ := tri_normal hpos h4 hk
  have hki : Z k ≠ Z i := hinj.ne hk.2.2.1.symm
  have hkj : Z k ≠ Z j := hinj.ne hk.2.1.symm
  rcases edge_cone_face hcol hZij hs₁ hs₂ hs hj₁ hj₂ hju hk₁ hk₂ hlt₁ hlt₂ hu0 hku hki hkj hp₁
    with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · have e : ⟪u₁, Z k⟫ = ⟪u₁, Z i⟫ := by
      simp only [real_inner_smul_left] at hku
      exact mul_left_cancel₀ ha.ne' hku
    rcases o₁ k e with h | h | h
    · exact absurd h hk.2.2.1.symm
    · exact absurd h hk.2.1.symm
    · exact Or.inl h
  · have e : ⟪u₂, Z k⟫ = ⟪u₂, Z i⟫ := by
      simp only [real_inner_smul_left] at hku
      exact mul_left_cancel₀ hb.ne' hku
    rcases o₂ k e with h | h | h
    · exact absurd h hk.2.2.1.symm
    · exact absurd h hk.2.1.symm
    · exact Or.inr h

omit hfour in
/-- **Every edge of a triangle of `𝒯` is strictly exposed.** -/
theorem tri_edge [Fintype ι] (hinj : Function.Injective Z) {i j k : ι}
    (h : strictExposedTriple Z i j k) : strictExposedPair Z i j := by
  obtain ⟨u, hu0, hs, hp, hju, hku, hlt⟩ := tri_normal hpos h4 h
  obtain ⟨hij, hjk, hik, -⟩ := h
  exact strict_edge_of_face hinj hij hik hjk
    (hcol u i j k hp hju hku (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk)) hu0 hju hku hlt

end General

section Rescale

variable {ι : Type*} [Fintype ι] {Z : ι → Space}

omit [Fintype ι] in
/-- Values on a face plane of `Z'` become `y`-values after normalising the normal. -/
theorem val_rescale {y : ι → ℝ} (hy0 : ∀ i, 0 < y i) {n : Space} {c : ℝ} (hc : 0 < c) {v : ι}
    (hv : ⟪n, rescale Z y v⟫ = c) : ⟪c⁻¹ • n, Z v⟫ = y v := by
  rw [inner_rescale] at hv
  rw [real_inner_smul_left]
  have : ⟪n, Z v⟫ = c * y v := by
    field_simp [(hy0 v).ne'] at hv ⊢; linarith
  rw [this]; field_simp [hc.ne']

omit [Fintype ι] in
theorem inj4 {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  have := hab.symm; have := hac.symm; have := had.symm
  have := hbc.symm; have := hbd.symm; have := hcd.symm
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all

theorem noFour_rescale {y : ι → ℝ} (hy : GoodRescale Z y) : NoFour (rescale Z y) := by
  intro n a b c d hab hac had hbc hbd hcd hp hb hc hd
  have hy0 := hy.1
  have hn : ∀ q, ⟪(⟪n, rescale Z y a⟫)⁻¹ • n, Z (![a, b, c, d] q)⟫ = y (![a, b, c, d] q) := by
    intro q; fin_cases q
    · exact val_rescale hy0 hp rfl
    · exact val_rescale hy0 hp hb
    · exact val_rescale hy0 hp hc
    · exact val_rescale hy0 hp hd
  exact gp4 hy.2.1 (inj4 hab hac had hbc hbd hcd) hn

theorem noCol_rescale {y : ι → ℝ} (hy : GoodRescale Z y) : NoCol (rescale Z y) := by
  intro n i j k hp hj hk hij hik hjk α β h
  have hy0 := hy.1
  have ne : ∀ {a b : ι}, rescale Z y a ≠ rescale Z y b → a ≠ b := fun h e => h (by rw [e])
  have hn : ∀ q, ⟪(⟪n, rescale Z y i⟫)⁻¹ • n, Z (![i, j, k] q)⟫ = y (![i, j, k] q) := by
    intro q; fin_cases q
    · exact val_rescale hy0 hp rfl
    · exact val_rescale hy0 hp hj
    · exact val_rescale hy0 hp hk
  have hind := gp3 hy.2.1 (inj3 (ne hij) (ne hjk) (ne hik)) hn
  rw [Fintype.linearIndependent_iff] at hind
  have key := hind ![-(α + β) * (y i)⁻¹, α * (y j)⁻¹, β * (y k)⁻¹] (by
    simp only [Fin.sum_univ_three, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simp only [rescale, smul_sub, smul_smul] at h
    rw [← h]
    simp only [neg_mul, neg_smul, add_mul, add_smul]
    abel)
  have h1 := key 1
  have h2 := key 2
  simp [(hy0 j).ne', (hy0 k).ne'] at h1 h2
  exact ⟨h1, h2⟩

omit [Fintype ι] in
theorem rescale_injective {y : ι → ℝ} (hy0 : ∀ i, 0 < y i) (hZ : ∀ i, ‖Z i‖ = 1)
    (hinj : Function.Injective Z) : Function.Injective (rescale Z y) := by
  intro a b h
  by_contra hab
  have na : ‖rescale Z y a‖ = (y a)⁻¹ := by
    simp [rescale, norm_smul, hZ, abs_of_pos (hy0 a)]
  have nb : ‖rescale Z y b‖ = (y b)⁻¹ := by
    simp [rescale, norm_smul, hZ, abs_of_pos (hy0 b)]
  have hyab : y a = y b := by
    have := na.symm.trans ((congrArg norm h).trans nb)
    exact inv_injective this
  have : Z a = Z b := by
    have := congrArg (fun x => y a • x) h
    simp only [rescale, smul_smul, hyab] at this
    simpa [(hy0 b).ne'] using this
  exact hab (hinj this)

omit [Fintype ι] in
theorem normalize_smul {c : ℝ} (hc : 0 < c) (B : Space) : ‖c • B‖⁻¹ • (c • B) = ‖B‖⁻¹ • B := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  rw [mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

omit [Fintype ι] in
/-- **Radial rescaling does not move spherical triangles**, and keeps relative interiors. -/
theorem onTri_of_rescale {y : ι → ℝ} (hy0 : ∀ i, 0 < y i) {t : ι × ι × ι} {p : Space}
    {a b : ℝ} (h : OnTri (rescale Z y) t p a b) :
    ∃ a' b', OnTri Z t p a' b' ∧ (0 < a → 0 < a') ∧ (0 < b → 0 < b') ∧
      (a + b < 1 → a' + b' < 1) ∧ (a = 0 → a' = 0) ∧ (b = 0 → b' = 0) := by
  obtain ⟨ha, hb, hab, rfl⟩ := h
  obtain ⟨i, j, k⟩ := t
  set wi := (1 - a - b) / y i
  set wj := a / y j
  set wk := b / y k
  have hwi : 0 ≤ wi := div_nonneg (by linarith) (hy0 i).le
  have hwj : 0 ≤ wj := div_nonneg ha (hy0 j).le
  have hwk : 0 ≤ wk := div_nonneg hb (hy0 k).le
  set c := wi + wj + wk
  have hc : 0 < c := by
    by_contra hc
    have e1 : wi = 0 := by linarith
    have e2 : wj = 0 := by linarith
    have e3 : wk = 0 := by linarith
    simp only [wi, wj, wk, div_eq_zero_iff, (hy0 i).ne', (hy0 j).ne', (hy0 k).ne',
      or_false] at e1 e2 e3
    linarith
  have hB : Bary (rescale Z y) (i, j, k) a b = c • Bary Z (i, j, k) (wj / c) (wk / c) := by
    have h1 : c * (1 - wj / c - wk / c) = wi := by field_simp; ring
    have h2 : c * (wj / c) = wj := by field_simp
    have h3 : c * (wk / c) = wk := by field_simp
    have lhs : Bary (rescale Z y) (i, j, k) a b = wi • Z i + wj • Z j + wk • Z k := by
      simp only [Bary, bary, rescale, wi, wj, wk, smul_sub, smul_smul, div_eq_mul_inv]
      module
    have rhs : Bary Z (i, j, k) (wj / c) (wk / c) =
        (1 - wj / c - wk / c) • Z i + (wj / c) • Z j + (wk / c) • Z k := by
      simp only [Bary, bary]; module
    rw [lhs, rhs, smul_add, smul_add, smul_smul, smul_smul, smul_smul, h1, h2, h3]
  refine ⟨wj / c, wk / c, ⟨div_nonneg hwj hc.le, div_nonneg hwk hc.le, ?_, ?_⟩,
    fun ha' => div_pos (div_pos ha' (hy0 j)) hc, fun hb' => div_pos (div_pos hb' (hy0 k)) hc,
    fun hab' => ?_, fun h => by simp [wj, h], fun h => by simp [wk, h]⟩
  · rw [← add_div, div_le_one hc]; linarith
  · rw [hB, normalize_smul hc]
  · have : 0 < wi := div_pos (by linarith) (hy0 i)
    rw [← add_div, div_lt_one hc]; linarith

omit [Fintype ι] in
theorem region_of_rescale {y : ι → ℝ} (hy0 : ∀ i, 0 < y i) {t : ι × ι × ι} {p : Space}
    (h : p ∈ region (rescale Z y) t) : p ∈ region Z t := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a', b', h', -⟩ := onTri_of_rescale hy0 h
  exact ⟨a', b', h'⟩

omit [Fintype ι] in
theorem rescale_inv {y : ι → ℝ} (hy0 : ∀ i, 0 < y i) :
    rescale (rescale Z y) (fun i => (y i)⁻¹) = Z := by
  funext i
  simp only [rescale, smul_smul, inv_inv, mul_inv_cancel₀ (hy0 i).ne', one_smul]

/-- **The surface triangulation is a closed triangulated surface, combinatorially.** For unit,
injective `Z` with `0` inside the hull, the generic rescaling `Z'` is in general position,
every edge of a triangle of `𝒯` is strictly exposed, and every strictly exposed edge lies in
exactly two triangles of `𝒯`. -/
theorem generic_props (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) :
    NoCol (genericRescale Z) ∧ NoFour (genericRescale Z) ∧
      (∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, genericRescale Z m⟫) ∧
      Function.Injective (genericRescale Z) ∧
      ∀ i j k, weakExposedTriple (genericRescale Z) i j k → weakExposedTriple Z i j k := by
  obtain ⟨y, hy, he⟩ := genericRescale_spec (exists_goodRescale hZ hinj hpos)
  rw [he]
  exact ⟨noCol_rescale hy, noFour_rescale hy, hpos_rescale hy.1 hpos,
    rescale_injective hy.1 hZ hinj, fun _ _ _ h => face_of_rescale hy h⟩

theorem generic_edge_two_tri (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (h4 : Has4 ι) {i j : ι}
    (h : strictExposedPair (genericRescale Z) i j) :
    ∃ k₁ k₂ : ι, k₁ ≠ k₂ ∧ strictExposedTriple (genericRescale Z) i j k₁ ∧
      strictExposedTriple (genericRescale Z) i j k₂ ∧
      ∀ k, strictExposedTriple (genericRescale Z) i j k → k = k₁ ∨ k = k₂ := by
  obtain ⟨hc, hf, hp, hi, -⟩ := generic_props hZ hinj hpos
  exact edge_two_tri hc hf hp h4 hi h

theorem generic_tri_edge (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (h4 : Has4 ι) {i j k : ι}
    (h : strictExposedTriple (genericRescale Z) i j k) :
    strictExposedPair (genericRescale Z) i j := by
  obtain ⟨hc, hf, hp, hi, -⟩ := generic_props hZ hinj hpos
  exact tri_edge hc hp h4 hi h

/-- **The triangles of `𝒯` cover the sphere.** Every unit vector lies in the spherical triangle
(of `Z`) of a strictly exposed triple of the generic rescaling. -/
theorem generic_cover [Nonempty ι] (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) {p : Space} (hp : ‖p‖ = 1) :
    ∃ i j k : ι, strictExposedTriple (genericRescale Z) i j k ∧ p ∈ region Z (i, j, k) := by
  obtain ⟨y, hy, he⟩ := genericRescale_spec (exists_goodRescale hZ hinj hpos)
  have hy0 := hy.1
  -- a bound for the rescaled points
  obtain ⟨m₀, hm₀⟩ := Finite.exists_min y
  have hR : ∀ m, ‖rescale Z y m‖ ≤ (y m₀)⁻¹ := fun m => by
    simp only [rescale, norm_smul, hZ, mul_one, norm_inv, Real.norm_eq_abs,
      abs_of_pos (hy0 m)]
    exact inv_anti₀ (hy0 m₀) (hm₀ m)
  obtain ⟨i, j, k, hw, hreg⟩ := hull_cover_distinct_R (hpos_rescale hy0 hpos) hR hp
  obtain ⟨hij, hjk, hik, u, h1, h2, h0, hmax⟩ := hw
  refine ⟨i, j, k, ?_, region_of_rescale hy0 hreg⟩
  rw [he]
  exact (tri_of_face (noFour_rescale hy) hmax h0 h1 h2 hij hjk hik).1

/-- **Interior uniqueness for `𝒯`.** At a point of the relative interior of a triangle of `𝒯`,
every triangle of `𝒯` containing the point has the same vertices. -/
theorem generic_interior (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (h4 : Has4 ι) {i j k i' j' k' : ι}
    (ht : strictExposedTriple (genericRescale Z) i j k)
    (ht' : strictExposedTriple (genericRescale Z) i' j' k') {p : Space} {a b a' b' : ℝ}
    (hp : OnTri Z (i, j, k) p a b) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (hp' : OnTri Z (i', j', k') p a' b') :
    ∀ m ∈ ({i', j', k'} : Set ι), m = i ∨ m = j ∨ m = k := by
  obtain ⟨y, hy, he⟩ := genericRescale_spec (exists_goodRescale hZ hinj hpos)
  rw [he] at ht ht'
  have hy0 := hy.1
  set Z' := rescale Z y
  have hyi : ∀ i, 0 < (fun i => (y i)⁻¹) i := fun i => inv_pos.mpr (hy0 i)
  have back := rescale_inv (Z := Z) hy0
  have hcol := noCol_rescale hy
  have hpos' := hpos_rescale hy0 hpos
  have hinj' := rescale_injective hy0 hZ hinj
  rw [← back] at hp hp'
  obtain ⟨a₂, b₂, hp₂, ha₂, hb₂, hab₂, -⟩ := onTri_of_rescale hyi hp
  obtain ⟨a₂', b₂', hp₂', -⟩ := onTri_of_rescale hyi hp'
  obtain ⟨u, -, hs, h0, hju, hku, hlt⟩ := tri_normal hpos' h4 ht
  obtain ⟨u', -, hs', h0', hju', hku', -⟩ := tri_normal hpos' h4 ht'
  obtain ⟨hij, hjk, hik, -⟩ := ht
  have hstrict : ∀ m, ⟪u, Z' m⟫ = ⟪u, Z' i⟫ → Z' m = Z' i ∨ Z' m = Z' j ∨ Z' m = Z' k := by
    intro m hm
    by_cases hmi : m = i
    · exact Or.inl (by rw [hmi])
    by_cases hmj : m = j
    · exact Or.inr (Or.inl (by rw [hmj]))
    by_cases hmk : m = k
    · exact Or.inr (Or.inr (by rw [hmk]))
    exact absurd hm (hlt m hmi hmj hmk).ne
  have key := interior_unique_of (t := (i, j, k)) (t' := (i', j', k'))
    (hcol u i j k h0 hju hku (hinj'.ne hij) (hinj'.ne hik) (hinj'.ne hjk))
    hju hku h0 hs hstrict ⟨u', hju', hku', h0', hs'⟩ hp₂ (ha₂ ha) (hb₂ hb) (hab₂ hab) hp₂'
  intro m hm
  rcases key m hm with h | h | h
  · exact Or.inl (hinj' h)
  · exact Or.inr (Or.inl (hinj' h))
  · exact Or.inr (Or.inr (hinj' h))

end Rescale

/-! ## The surface triangulation as a `Finset`, and local flatness of `d_L` on it -/

section SurfTri

variable {N : ℕ}

open Classical in
/-- **The surface triangulation `𝒯`**: strictly exposed triples of the generic rescaling, one
vertex order per triangle (increasing indices). -/
def surfTri (Z : Fin N → Space) : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2

theorem mem_surfTri {Z : Fin N → Space} {t : Fin N × Fin N × Fin N} :
    t ∈ surfTri Z ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2 := by
  classical
  unfold surfTri
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Two increasing triples with the vertices of one among those of the other are equal. -/
theorem sorted_eq {i j k i' j' k' : Fin N} (h1 : i < j) (h2 : j < k) (h1' : i' < j')
    (h2' : j' < k') (h : ∀ m ∈ ({i', j', k'} : Set (Fin N)), m = i ∨ m = j ∨ m = k) :
    (i', j', k') = (i, j, k) := by
  have a := h i' (by simp)
  have b := h j' (by simp)
  have c := h k' (by simp)
  simp only [Fin.lt_def] at h1 h2 h1' h2'
  simp only [Fin.ext_iff] at a b c
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

variable {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

theorem surfTri_weak {t : Fin N × Fin N × Fin N} (ht : t ∈ surfTri Z) : WeakExposed Z t :=
  weakExposed_of_triple ((generic_props hZ hinj hpos).2.2.2.2 _ _ _
    (weak_of_strict (generic_props hZ hinj hpos).2.2.1 (has4_fin hN) (mem_surfTri.mp ht).2.2))

/-- Coordinates in a triangle of `𝒯` are unique. -/
theorem surfTri_uniq {t : Fin N × Fin N × Fin N} (ht : t ∈ surfTri Z) {p : Space}
    {a b a' b' : ℝ} (hp : OnTri Z t p a b) (hp' : OnTri Z t p a' b') : a = a' ∧ b = b' := by
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp ht
  exact onTri_unique hZ (surfTri_weak hZ hinj hpos hN ht) (hinj.ne h1.ne) (hinj.ne (h1.trans h2).ne)
    (hinj.ne h2.ne) hp hp'

/-- At a relative interior point of a triangle of `𝒯`, no other triangle of `𝒯` contains it. -/
theorem surfTri_int {t : Fin N × Fin N × Fin N} (ht : t ∈ surfTri Z) :
    ∀ t' ∈ surfTri Z, ∀ {p : Space} {a b a' b' : ℝ}, OnTri Z t p a b → 0 < a → 0 < b →
      a + b < 1 → OnTri Z t' p a' b' → t' = t := by
  intro t' ht' p a b a' b' hp ha hb hab hp'
  obtain ⟨h1, h2, hs⟩ := mem_surfTri.mp ht
  obtain ⟨h1', h2', hs'⟩ := mem_surfTri.mp ht'
  obtain ⟨i, j, k⟩ := t
  obtain ⟨i', j', k'⟩ := t'
  exact sorted_eq h1 h2 h1' h2'
    (generic_interior hZ hinj hpos (has4_fin hN) hs hs' hp ha hb hab hp')

/-- **Local flatness of `d_L` on `𝒯` at interior points (M2, interior case).** Near a relative
interior point of a triangle of `𝒯`, the lattice distance is the flat distance of `Δ_s`. -/
theorem surf_dL_eq_flat (s : ℝ) {t : Fin N × Fin N × Fin N} (ht : t ∈ surfTri Z) {p q : Space}
    {a b a' b' : ℝ} (hp : OnTri Z t p a b) (hq : OnTri Z t q a' b')
    (hclose : √(refSq s (a - a') (b - b')) ≤ |s| * (√3 / 2) * min a (min b (1 - a - b))) :
    dL Z (surfTri Z) s p q = √(refSq s (a - a') (b - b')) :=
  dL_eq_flat ht (surfTri_uniq hZ hinj hpos hN ht) (surfTri_int hZ hinj hpos hN ht) hp hq hclose

/-- **`𝒯` covers the sphere.** -/
theorem surf_cover {p : Space} (hp : ‖p‖ = 1) : ∃ t ∈ surfTri Z, p ∈ region Z t := by
  have hne : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, j, k, hs, hr⟩ := generic_cover hZ hinj hpos hp
  have P12 : ∀ {i j k : Fin N}, strictExposedTriple (genericRescale Z) i j k ∧
      p ∈ region Z (i, j, k) → strictExposedTriple (genericRescale Z) j i k ∧
      p ∈ region Z (j, i, k) := fun h => ⟨strict_swap12 h.1, region_swap12 h.2⟩
  have P23 : ∀ {i j k : Fin N}, strictExposedTriple (genericRescale Z) i j k ∧
      p ∈ region Z (i, j, k) → strictExposedTriple (genericRescale Z) i k j ∧
      p ∈ region Z (i, k, j) := fun h => ⟨strict_swap23 h.1, region_swap23 h.2⟩
  have done : ∀ {i j k : Fin N}, i < j → j < k → strictExposedTriple (genericRescale Z) i j k ∧
      p ∈ region Z (i, j, k) → ∃ t ∈ surfTri Z, p ∈ region Z t :=
    fun h1 h2 h => ⟨_, mem_surfTri.mpr ⟨h1, h2, h.1⟩, h.2⟩
  have H : strictExposedTriple (genericRescale Z) i j k ∧ p ∈ region Z (i, j, k) := ⟨hs, hr⟩
  obtain ⟨hij, hjk, hik, -⟩ := hs
  rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hjk with b | b <;>
    rcases lt_or_gt_of_ne hik with c | c
  · exact done a b H
  · exact absurd (a.trans (b.trans c)) (lt_irrefl _)
  · exact done c b (P23 H)
  · exact done c a (P12 (P23 H))
  · exact done a c (P12 H)
  · exact done b c (P23 (P12 H))
  · exact absurd (b.trans (a.trans c)) (lt_irrefl _)
  · exact done b a (P12 (P23 (P12 H)))

end SurfTri

end RouteAGL
end RSZ
