import Mathlib
import RouteA.Surface.Surf

/-!
# Route A, item 8: a generic radial rescaling, and the degrees of the surface triangulation

The strict Delaunay degree `delaunayDeg Z i` counts the strictly exposed pairs at `Z i`. When
four or more points are cocircular, a polygonal face is not a triangle. Every triangulation `𝒯`
of the hull adds diagonals, and the cone angle of `g_L` at a vertex is `z^𝒯 π/3` with
`z^𝒯 ≥ z`. So the strict charge `Σ (6 − zᵢ)` of a group can differ from its curvature.

The cure is to take the degrees of a *generic radial rescaling*: `Z' i = (y i)⁻¹ • Z i` with
`y = 1 + t w`, `w` generic and `t > 0` small.

* `exists_avoid` : finitely many nonzero linear functionals have a common non-zero.
* Along `t → 0⁺`, eventually:
  - `gp4_ev`, `gp3_ev` : general position. No four points of `Z'` lie on a plane `⟪n, ·⟫ = 1`,
    and three points on such a plane come from linearly independent `Z`'s.
  - `pair_persist_ev` : strictly exposed pairs of `Z` stay strictly exposed.
  - `triple_persist_ev` : strictly exposed triples of `Z` stay strictly exposed.
  - `face_limit_ev` : weakly exposed triples of `Z'` are weakly exposed triples of `Z`.
* `GoodRescale`, `genericRescale` : a fixed choice of such `y`, with all the properties above.
* `strict_edge_of_face` : an edge of a strict triangle (with contact set exactly the three
  vertices) is a strictly exposed pair.
* `deg_rescale_eq` : at a vertex on no non-strict weakly exposed triple, the degree of `Z'`
  equals the strict Delaunay degree of `Z`.

Euler's inequality for `Z'` is Chandler's (`EulerStatement` holds for every configuration).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-! ## Generic vectors and eventual signs -/

section Avoid

/-- Finitely many nonzero linear functionals on `ι → ℝ` have a common non-zero. -/
theorem exists_avoid {ι κ : Type*} [Fintype ι] [Finite κ] (f : κ → (ι → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ k, f k ≠ 0) : ∃ w : ι → ℝ, ∀ k, f k w ≠ 0 := by
  have hker : ∀ k, LinearMap.ker (f k) ≠ ⊤ := fun k h => hf k (LinearMap.ker_eq_top.mp h)
  have hnull : ∀ k, volume ((LinearMap.ker (f k) : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ)) = 0 :=
    fun k => Measure.addHaar_submodule volume _ (hker k)
  have hU : volume (⋃ k, ((LinearMap.ker (f k)) : Set (ι → ℝ))) = 0 := measure_iUnion_null hnull
  have hne : (⋃ k, ((LinearMap.ker (f k)) : Set (ι → ℝ))) ≠ Set.univ := by
    intro h
    rw [h] at hU
    exact (NeZero.ne (volume : Measure (ι → ℝ))) (Measure.measure_univ_eq_zero.mp hU)
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  refine ⟨w, fun k hk => hw (Set.mem_iUnion.mpr ⟨k, ?_⟩)⟩
  exact LinearMap.mem_ker.mpr hk

theorem tendsto_affine (a b : ℝ) : Tendsto (fun t : ℝ => a + t * b) (𝓝 0) (𝓝 a) := by
  have h := (by fun_prop : Continuous fun t : ℝ => a + t * b).tendsto 0
  simpa using h

theorem ev_pos {a b : ℝ} (ha : 0 < a) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < a + t * b :=
  ((tendsto_affine a b).eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds

theorem ev_ne {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * b ≠ 0 := by
  by_cases ha : a = 0
  · subst ha
    have hb := h.resolve_left (not_not.mpr rfl)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add]
    exact mul_ne_zero (ne_of_gt ht) hb
  · exact ((tendsto_affine a b).eventually (isOpen_ne.mem_nhds ha)).filter_mono
      nhdsWithin_le_nhds

theorem ev_tpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin

end Avoid

/-! ## Linear algebra: three independent vectors -/

section Three

theorem eq_of_inner_eq3 {v : Fin 3 → Space} (hind : LinearIndependent ℝ v) {n n' : Space}
    (h : ∀ k, ⟪n, v k⟫ = ⟪n', v k⟫) : n = n' := by
  have htop := hind.span_eq_top_of_card_eq_finrank' (by simp)
  have hd : n - n' ∈ Submodule.span ℝ (Set.range v) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hd
  have h0 : ⟪n - n', n - n'⟫ = 0 := by
    nth_rewrite 1 [← hc]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [real_inner_smul_left, real_inner_comm, inner_sub_left, h k, sub_self, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

theorem exists_inner_eq3 {v : Fin 3 → Space} (hind : LinearIndependent ℝ v) (p : Fin 3 → ℝ) :
    ∃ n : Space, ∀ k, ⟪n, v k⟫ = p k := by
  let L : Space →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun k => (innerₗ Space).flip (v k)
  have hL : ∀ n k, L n k = ⟪n, v k⟫ := fun n k => by
    simp [L, real_inner_comm]
  have hinj : Function.Injective L := fun n n' h =>
    eq_of_inner_eq3 hind fun k => by rw [← hL, ← hL, h]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj
  obtain ⟨n, hn⟩ := hsurj p
  exact ⟨n, fun k => by rw [← hL, hn]⟩

end Three

/-! ## The rescaling -/

section Rescale

variable {ι : Type*} [Fintype ι] {Z : ι → Space}

/-- Radial rescaling `Z' i = (y i)⁻¹ • Z i`. -/
def rescale (Z : ι → Space) (y : ι → ℝ) : ι → Space := fun i => (y i)⁻¹ • Z i

omit [Fintype ι] in
theorem inner_rescale (y : ι → ℝ) (n : Space) (i : ι) :
    ⟪n, rescale Z y i⟫ = (y i)⁻¹ * ⟪n, Z i⟫ := by
  unfold rescale; rw [real_inner_smul_right]

theorem hpos_rescale {y : ι → ℝ} (hy : ∀ i, 0 < y i)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) :
    ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, rescale Z y m⟫ := by
  intro v hv
  obtain ⟨m, hm⟩ := hpos v hv
  exact ⟨m, by rw [inner_rescale]; exact mul_pos (inv_pos.mpr (hy m)) hm⟩

/-- `y t = 1 + t w`. -/
def ylin (w : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => 1 + t * w i

theorem ev_ylin_pos (w : ι → ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < ylin w t i :=
  eventually_all.mpr fun _ => ev_pos one_pos

/-! ### Dependent tuples and general position -/

/-- The functional `w ↦ Σ g k * w (p k)` of a linear relation `Σ g k • Z (p k) = 0`. -/
def relFun {m : ℕ} (p : Fin m → ι) (g : Fin m → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ k, g k • LinearMap.proj (p k)

theorem relFun_apply {m : ℕ} (p : Fin m → ι) (g : Fin m → ℝ) (w : ι → ℝ) :
    relFun p g w = ∑ k, g k * w (p k) := by
  simp [relFun]

theorem relFun_ne {m : ℕ} {p : Fin m → ι} (hp : Function.Injective p) {g : Fin m → ℝ}
    (hg : ∃ k, g k ≠ 0) : relFun p g ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ := hg
  intro h0
  have := relFun_apply p g (Pi.single (p k) 1)
  rw [h0, LinearMap.zero_apply] at this
  have hs : ∑ j, g j * (Pi.single (p k) (1 : ℝ) : ι → ℝ) (p j) = g k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [Pi.single_eq_of_ne (fun h => hjk (hp h)), mul_zero]
    · simp
  rw [hs] at this
  exact hk this.symm

theorem relFun_zero {m : ℕ} {p : Fin m → ι} {g : Fin m → ℝ} (hg : ∑ k, g k • Z (p k) = 0)
    {y : ι → ℝ} {n : Space} (hn : ∀ k, ⟪n, Z (p k)⟫ = y (p k)) : relFun p g y = 0 := by
  rw [relFun_apply]
  have : ⟪n, ∑ k, g k • Z (p k)⟫ = 0 := by rw [hg, inner_zero_right]
  rw [inner_sum] at this
  simp_rw [real_inner_smul_right, hn] at this
  exact this

/-- Injective quadruples, and injective triples with linearly dependent images. -/
def DepIdx (Z : ι → Space) : Type _ :=
  {p : Fin 4 → ι // Function.Injective p} ⊕
    {p : Fin 3 → ι // Function.Injective p ∧ ¬ LinearIndependent ℝ (Z ∘ p)}

instance : Finite (DepIdx Z) := by unfold DepIdx; infer_instance

theorem rel_of_dep {m : ℕ} {p : Fin m → ι} (h : ¬ LinearIndependent ℝ (Z ∘ p)) :
    ∃ g : Fin m → ℝ, ∑ k, g k • Z (p k) = 0 ∧ ∃ k, g k ≠ 0 :=
  Fintype.not_linearIndependent_iff.mp h

theorem dep4 (p : Fin 4 → ι) : ¬ LinearIndependent ℝ (Z ∘ p) := fun h => by
  have := h.fintype_card_le_finrank; simp at this

/-- The functional attached to a dependent tuple. -/
def depFun : DepIdx Z → (ι → ℝ) →ₗ[ℝ] ℝ
  | .inl p => relFun p.1 (Classical.choose (rel_of_dep (dep4 (Z := Z) p.1)))
  | .inr p => relFun p.1 (Classical.choose (rel_of_dep p.2.2))

theorem depFun_ne (d : DepIdx Z) : depFun d ≠ 0 := by
  rcases d with p | p
  · exact relFun_ne p.2 (Classical.choose_spec (rel_of_dep (dep4 (Z := Z) p.1))).2
  · exact relFun_ne p.2.1 (Classical.choose_spec (rel_of_dep p.2.2)).2

/-- **General position.** If `depFun d y ≠ 0` for all dependent tuples `d`, then no four
points of `Z'` lie on a plane `⟪n, ·⟫ = 1`, and three points on such a plane come from
linearly independent vectors. -/
theorem gp4 {y : ι → ℝ} (hy : ∀ d : DepIdx Z, depFun d y ≠ 0) {p : Fin 4 → ι}
    (hp : Function.Injective p) {n : Space} : ¬ ∀ k, ⟪n, Z (p k)⟫ = y (p k) := fun hn =>
  hy (.inl ⟨p, hp⟩)
    (relFun_zero (Classical.choose_spec (rel_of_dep (dep4 (Z := Z) p))).1 hn)

theorem gp3 {y : ι → ℝ} (hy : ∀ d : DepIdx Z, depFun d y ≠ 0) {p : Fin 3 → ι}
    (hp : Function.Injective p) {n : Space} (hn : ∀ k, ⟪n, Z (p k)⟫ = y (p k)) :
    LinearIndependent ℝ (Z ∘ p) := by
  by_contra hdep
  exact hy (.inr ⟨p, hp, hdep⟩) (relFun_zero (Classical.choose_spec (rel_of_dep hdep)).1 hn)

theorem ev_gp (w : ι → ℝ) (hw : ∀ d : DepIdx Z, depFun d w ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d : DepIdx Z, depFun d (ylin w t) ≠ 0 := by
  have : ∀ d : DepIdx Z, ∀ᶠ t in 𝓝[>] (0 : ℝ), depFun d (ylin w t) ≠ 0 := by
    intro d
    have hlin : ∀ t, depFun d (ylin w t) = depFun d 1 + t * depFun d w := fun t => by
      have : ylin w t = 1 + t • w := by ext i; simp [ylin]
      rw [this, map_add, map_smul, smul_eq_mul]
    simp_rw [hlin]
    exact ev_ne (Or.inr (hw d))
  exact eventually_all.mpr this

/-! ### Persistence of strict pairs and triples, and limits of faces -/

omit [Fintype ι] in
theorem inner_lt_one_of_ne {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    ⟪x, y⟫ < 1 := by
  have h1 : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2
  rw [norm_sub_sq_real, hx, hy] at h1
  linarith

omit [Fintype ι] in
theorem neg_one_lt_inner {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ -y) :
    -1 < ⟪x, y⟫ := by
  have h1 : 0 < ‖x + y‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr fun h0 => h (eq_neg_of_add_eq_zero_left h0)) 2
  rw [norm_add_sq_real, hx, hy] at h1
  linarith

omit [Fintype ι] in
theorem rescale_ne (hZ : ∀ i, ‖Z i‖ = 1) {y : ι → ℝ} (hy : ∀ i, 0 < y i) {i j : ι}
    (h : Z i ≠ Z j) : rescale Z y i ≠ rescale Z y j := by
  intro he
  have hn := congrArg norm he
  simp only [rescale, norm_smul, hZ, mul_one, Real.norm_eq_abs, abs_inv,
    abs_of_pos (hy i), abs_of_pos (hy j)] at hn
  have hyij : y i = y j := by
    have := congrArg (·⁻¹) hn; simpa using this
  apply h
  have := congrArg (fun x => y i • x) he
  simp only [rescale, smul_smul, hyij, mul_inv_cancel₀ (hy j).ne', one_smul] at this
  exact this

omit [Fintype ι] in
/-- `⟪n, Z' i⟫ = h` with `Z' = rescale Z (ylin w t)` and `⟪n, Z i⟫ = h (1 + t w i)`. -/
theorem inner_rescale_ylin {w : ι → ℝ} {t h : ℝ} {n : Space} {i : ι}
    (hy : 0 < ylin w t i) (hn : ⟪n, Z i⟫ = h * (1 + t * w i)) :
    ⟪n, rescale Z (ylin w t) i⟫ = h := by
  rw [inner_rescale, hn]
  have : ylin w t i = 1 + t * w i := rfl
  rw [← this]; field_simp

omit [Fintype ι] in
theorem inner_rescale_lt {w : ι → ℝ} {t h : ℝ} {n : Space} {k : ι}
    (hy : 0 < ylin w t k) (hn : ⟪n, Z k⟫ < h * (1 + t * w k)) :
    ⟪n, rescale Z (ylin w t) k⟫ < h := by
  rw [inner_rescale, inv_mul_lt_iff₀ hy]
  have : ylin w t k = 1 + t * w k := rfl
  rw [this]; linarith

/-- **Strictly exposed pairs persist.** -/
theorem pair_persist_ev (hZ : ∀ i, ‖Z i‖ = 1) (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫)
    (w : ι → ℝ) {i j : ι} (hij : strictExposedPair Z i j) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), strictExposedPair (rescale Z (ylin w t)) i j := by
  obtain ⟨hne, hZne, u, hu, hlt⟩ := hij
  by_cases hk : ∃ k, k ≠ i ∧ k ≠ j
  · obtain ⟨k₀, hk₀i, hk₀j⟩ := hk
    have hu0 : u ≠ 0 := by
      rintro rfl; have := hlt k₀ hk₀i hk₀j; simp at this
    have hmax : ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z i⟫ := fun m => by
      by_cases hmi : m = i
      · rw [hmi]
      by_cases hmj : m = j
      · rw [hmj, ← hu]
      exact (hlt m hmi hmj).le
    obtain ⟨m, hm⟩ := hpos u hu0
    have hh : 0 < ⟪u, Z i⟫ := lt_of_lt_of_le hm (hmax m)
    have hanti : Z i ≠ -Z j := fun h' => by
      have : ⟪u, Z i⟫ = -⟪u, Z j⟫ := by rw [h', inner_neg_right]
      rw [← hu] at this; linarith
    set h := ⟪u, Z i⟫ with hhdef
    set g := ⟪Z i, Z j⟫ with hg
    have hg1 := inner_lt_one_of_ne (hZ i) (hZ j) hZne
    have hg2 := neg_one_lt_inner (hZ i) (hZ j) hanti
    have hD : 0 < 1 - g ^ 2 := by nlinarith
    set Δ := (h * (w i - g * w j) / (1 - g ^ 2)) • Z i +
      (h * (w j - g * w i) / (1 - g ^ 2)) • Z j with hΔ
    have hii : ⟪Z i, Z i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hZ]; norm_num
    have hjj : ⟪Z j, Z j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hZ]; norm_num
    have hji : ⟪Z j, Z i⟫ = g := real_inner_comm _ _
    have hΔi : ⟪Δ, Z i⟫ = h * w i := by
      rw [hΔ, inner_add_left, real_inner_smul_left, real_inner_smul_left, hii, hji]
      field_simp; ring
    have hΔj : ⟪Δ, Z j⟫ = h * w j := by
      rw [hΔ, inner_add_left, real_inner_smul_left, real_inner_smul_left, hjj, ← hg]
      field_simp; ring
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, k ≠ i → k ≠ j →
        0 < (h - ⟪u, Z k⟫) + t * (h * w k - ⟪Δ, Z k⟫) := by
      refine eventually_all.mpr fun k => ?_
      by_cases hki : k ≠ i ∧ k ≠ j
      · filter_upwards [ev_pos (b := h * w k - ⟪Δ, Z k⟫) (sub_pos.mpr (hlt k hki.1 hki.2))]
          with t ht _ _ using ht
      · exact Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hki
    filter_upwards [hev, ev_ylin_pos w] with t ht hy
    have hval : ∀ v, ⟪u, Z v⟫ = h → ⟪Δ, Z v⟫ = h * w v →
        ⟪u + t • Δ, rescale Z (ylin w t) v⟫ = h := fun v h1 h2 =>
      inner_rescale_ylin (hy v) (by rw [inner_add_left, real_inner_smul_left, h1, h2]; ring)
    refine ⟨hne, rescale_ne hZ hy hZne, u + t • Δ, ?_, ?_⟩
    · rw [hval i rfl hΔi, hval j hu.symm hΔj]
    · intro k hki hkj
      rw [hval i rfl hΔi]
      apply inner_rescale_lt (hy k)
      rw [inner_add_left, real_inner_smul_left]
      have := ht k hki hkj
      nlinarith
  · push Not at hk
    filter_upwards [ev_ylin_pos w] with t hy
    refine ⟨hne, rescale_ne hZ hy hZne, 0, by simp, fun k hki hkj => ?_⟩
    exact absurd (hk k hki) hkj

omit [Fintype ι] in
/-- The vertices of a strict triangle (positive level) are linearly independent. -/
theorem indep_of_level (hZ : ∀ i, ‖Z i‖ = 1) {a b c : ι} (hab : Z a ≠ Z b) (hac : Z a ≠ Z c)
    (hbc : Z b ≠ Z c) {u : Space} (hb : ⟪u, Z b⟫ = ⟪u, Z a⟫) (hc : ⟪u, Z c⟫ = ⟪u, Z a⟫)
    (hh : 0 < ⟪u, Z a⟫) : LinearIndependent ℝ ![Z a, Z b, Z c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
  have hs : g 0 + g 1 + g 2 = 0 := by
    have := congrArg (fun x => ⟪u, x⟫) hg
    simp only [inner_add_right, real_inner_smul_right, hb, hc, inner_zero_right] at this
    have : (g 0 + g 1 + g 2) * ⟪u, Z a⟫ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hh.ne'
  have hrel : g 1 • (Z b - Z a) + g 2 • (Z c - Z a) = 0 := by
    have e : g 0 = -(g 1) - g 2 := by linarith
    rw [e] at hg
    rw [← hg]; simp only [smul_sub, sub_smul, neg_smul]; abel
  obtain ⟨h1, h2⟩ := lin_indep_of_unit (hZ a) (hZ b) (hZ c) hab hac hbc hrel
  intro k
  fin_cases k
  · simp; linarith
  · simpa using h1
  · simpa using h2

/-- **Strictly exposed triples persist.** -/
theorem triple_persist_ev (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (w : ι → ℝ) {a b c : ι}
    (habc : strictExposedTriple Z a b c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), strictExposedTriple (rescale Z (ylin w t)) a b c := by
  obtain ⟨hab, hbc, hac, u, hub, huc, hlt⟩ := habc
  by_cases hk : ∃ k, k ≠ a ∧ k ≠ b ∧ k ≠ c
  · obtain ⟨k₀, h₀a, h₀b, h₀c⟩ := hk
    have hu0 : u ≠ 0 := by
      rintro rfl; have := hlt k₀ h₀a h₀b h₀c; simp at this
    have hmax : ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z a⟫ := fun m => by
      by_cases hma : m = a
      · rw [hma]
      by_cases hmb : m = b
      · rw [hmb, ← hub]
      by_cases hmc : m = c
      · rw [hmc, ← huc]
      exact (hlt m hma hmb hmc).le
    obtain ⟨m, hm⟩ := hpos u hu0
    have hh : 0 < ⟪u, Z a⟫ := lt_of_lt_of_le hm (hmax m)
    set h := ⟪u, Z a⟫ with hhdef
    have hind := indep_of_level hZ (hinj.ne hab) (hinj.ne hac) (hinj.ne hbc) hub.symm huc.symm hh
    obtain ⟨Δ, hΔ⟩ := exists_inner_eq3 hind ![h * w a, h * w b, h * w c]
    have hΔa : ⟪Δ, Z a⟫ = h * w a := by simpa using hΔ 0
    have hΔb : ⟪Δ, Z b⟫ = h * w b := by simpa using hΔ 1
    have hΔc : ⟪Δ, Z c⟫ = h * w c := by simpa using hΔ 2
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, k ≠ a → k ≠ b → k ≠ c →
        0 < (h - ⟪u, Z k⟫) + t * (h * w k - ⟪Δ, Z k⟫) := by
      refine eventually_all.mpr fun k => ?_
      by_cases hk : k ≠ a ∧ k ≠ b ∧ k ≠ c
      · filter_upwards [ev_pos (b := h * w k - ⟪Δ, Z k⟫) (sub_pos.mpr (hlt k hk.1 hk.2.1 hk.2.2))]
          with t ht _ _ _ using ht
      · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hk
    filter_upwards [hev, ev_ylin_pos w] with t ht hy
    have hval : ∀ v, ⟪u, Z v⟫ = h → ⟪Δ, Z v⟫ = h * w v →
        ⟪u + t • Δ, rescale Z (ylin w t) v⟫ = h := fun v h1 h2 =>
      inner_rescale_ylin (hy v) (by rw [inner_add_left, real_inner_smul_left, h1, h2]; ring)
    refine ⟨hab, hbc, hac, u + t • Δ, ?_, ?_, ?_⟩
    · rw [hval a rfl hΔa, hval b hub.symm hΔb]
    · rw [hval a rfl hΔa, hval c huc.symm hΔc]
    · intro k hka hkb hkc
      rw [hval a rfl hΔa]
      apply inner_rescale_lt (hy k)
      rw [inner_add_left, real_inner_smul_left]
      have := ht k hka hkb hkc
      nlinarith
  · push Not at hk
    filter_upwards [ev_ylin_pos w] with t hy
    refine ⟨hab, hbc, hac, 0, by simp, by simp, fun k hka hkb hkc => ?_⟩
    exact absurd (hk k hka hkb) hkc

/-- **Limits of faces.** For an injective triple with independent vectors that is not weakly
exposed, eventually no plane `⟪n, ·⟫ = 1` through the three rescaled points supports `Z'`. -/
theorem face_limit_ev (w : ι → ℝ) {p : Fin 3 → ι} (hp : Function.Injective p)
    (hind : LinearIndependent ℝ (Z ∘ p)) (hnw : ¬ weakExposedTriple Z (p 0) (p 1) (p 2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n : Space, (∀ k, ⟪n, Z (p k)⟫ = ylin w t (p k)) →
      ∃ m, ylin w t m < ⟪n, Z m⟫ := by
  obtain ⟨n₀, hn₀⟩ := exists_inner_eq3 hind (fun _ => 1)
  obtain ⟨n₁, hn₁⟩ := exists_inner_eq3 hind (fun k => w (p k))
  simp only [Function.comp] at hn₀ hn₁
  have hm : ∃ m, 1 < ⟪n₀, Z m⟫ := by
    by_contra hcon
    push Not at hcon
    apply hnw
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, n₀, by rw [hn₀, hn₀], by rw [hn₀, hn₀],
      by rw [hn₀]; norm_num, fun m => by rw [hn₀]; exact hcon m⟩
    · exact absurd (hp h) (by decide)
    · exact absurd (hp h) (by decide)
    · exact absurd (hp h) (by decide)
  obtain ⟨m, hm⟩ := hm
  filter_upwards [ev_pos (b := ⟪n₁, Z m⟫ - w m) (sub_pos.mpr hm)] with t ht n hn
  have hn' : n = n₀ + t • n₁ := by
    apply eq_of_inner_eq3 hind
    intro k
    simp only [Function.comp, inner_add_left, real_inner_smul_left, hn₀, hn₁, hn k, ylin]
  refine ⟨m, ?_⟩
  rw [hn', inner_add_left, real_inner_smul_left]
  simp only [ylin]
  nlinarith

/-! ### The chosen rescaling -/

/-- The properties of the rescaling used for the degrees of the surface triangulation. -/
def GoodRescale (Z : ι → Space) (y : ι → ℝ) : Prop :=
  (∀ i, 0 < y i) ∧ (∀ d : DepIdx Z, depFun d y ≠ 0) ∧
  (∀ i j, strictExposedPair Z i j → strictExposedPair (rescale Z y) i j) ∧
  (∀ a b c, strictExposedTriple Z a b c → strictExposedTriple (rescale Z y) a b c) ∧
  (∀ p : Fin 3 → ι, Function.Injective p → LinearIndependent ℝ (Z ∘ p) →
    ¬ weakExposedTriple Z (p 0) (p 1) (p 2) →
    ∀ n : Space, (∀ k, ⟪n, Z (p k)⟫ = y (p k)) → ∃ m, y m < ⟪n, Z m⟫)

theorem exists_goodRescale (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) : ∃ y, GoodRescale Z y := by
  classical
  obtain ⟨w, hw⟩ := exists_avoid (depFun (Z := Z)) depFun_ne
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, strictExposedPair Z i j →
      strictExposedPair (rescale Z (ylin w t)) i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => by
      by_cases h : strictExposedPair Z i j
      · filter_upwards [pair_persist_ev hZ hpos w h] with t ht _ using ht
      · exact Eventually.of_forall fun t h' => absurd h' h
  have e4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b c, strictExposedTriple Z a b c →
      strictExposedTriple (rescale Z (ylin w t)) a b c :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c => by
      by_cases h : strictExposedTriple Z a b c
      · filter_upwards [triple_persist_ev hZ hinj hpos w h] with t ht _ using ht
      · exact Eventually.of_forall fun t h' => absurd h' h
  have e5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Fin 3 → ι, Function.Injective p →
      LinearIndependent ℝ (Z ∘ p) → ¬ weakExposedTriple Z (p 0) (p 1) (p 2) →
      ∀ n : Space, (∀ k, ⟪n, Z (p k)⟫ = ylin w t (p k)) → ∃ m, ylin w t m < ⟪n, Z m⟫ :=
    eventually_all.mpr fun p => by
      by_cases h : Function.Injective p ∧ LinearIndependent ℝ (Z ∘ p) ∧
          ¬ weakExposedTriple Z (p 0) (p 1) (p 2)
      · filter_upwards [face_limit_ev w h.1 h.2.1 h.2.2] with t ht _ _ _ using ht
      · exact Eventually.of_forall fun t h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  obtain ⟨t, h1, h2, h3, h4, h5⟩ :=
    ((ev_ylin_pos w).and ((ev_gp w hw).and (e3.and (e4.and e5)))).exists
  exact ⟨ylin w t, h1, h2, h3, h4, h5⟩

omit [Fintype ι] in
theorem inj3 {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Function.Injective ![i, j, k] := by
  have := hij.symm; have := hjk.symm; have := hik.symm
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

/-- **Faces of `Z'` are faces of `Z`.** -/
theorem face_of_rescale {y : ι → ℝ} (hy : GoodRescale Z y) {i j k : ι}
    (h : weakExposedTriple (rescale Z y) i j k) : weakExposedTriple Z i j k := by
  obtain ⟨hij, hjk, hik, u, h1, h2, h0, hmax⟩ := h
  have hy0 := hy.1
  set c := ⟪u, rescale Z y i⟫ with hc
  set n := c⁻¹ • u with hn
  have hval : ∀ v, ⟪u, rescale Z y v⟫ = c → ⟪n, Z v⟫ = y v := fun v hv => by
    rw [inner_rescale] at hv
    rw [hn, real_inner_smul_left]
    have : ⟪u, Z v⟫ = c * y v := by
      field_simp [(hy0 v).ne'] at hv ⊢; linarith
    rw [this]; field_simp [h0.ne']
  have hle : ∀ m, ⟪n, Z m⟫ ≤ y m := fun m => by
    have := hmax m
    rw [inner_rescale, inv_mul_le_iff₀ (hy0 m)] at this
    rw [hn, real_inner_smul_left, inv_mul_le_iff₀ h0]
    linarith
  have hp := inj3 hij hjk hik
  have hn3 : ∀ q, ⟪n, Z (![i, j, k] q)⟫ = y (![i, j, k] q) := by
    intro q; fin_cases q
    · exact hval i rfl
    · exact hval j h1
    · exact hval k h2
  have hind := gp3 hy.2.1 hp hn3
  by_contra hnw
  obtain ⟨m, hm⟩ := hy.2.2.2.2 _ hp hind (by simpa using hnw) n hn3
  exact absurd (hle m) (not_le.mpr hm)

omit [Fintype ι] in
theorem exists_perp2 (a b : Space) : ∃ v : Space, v ≠ 0 ∧ ⟪v, a⟫ = 0 ∧ ⟪v, b⟫ = 0 := by
  classical
  set K := Submodule.span ℝ ({a, b} : Set Space) with hK
  have hKtop : K ≠ ⊤ := by
    intro htop
    have h2 : ({a, b} : Set Space).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    have h1 : Module.finrank ℝ K ≤ 2 :=
      (finrank_span_le_card (R := ℝ) ({a, b} : Set Space)).trans h2
    rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  have hort : Kᗮ ≠ ⊥ := by rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hort
  exact ⟨v, hv0, Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hv,
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hv⟩

/-- **An edge of a strict triangle is a strictly exposed pair.** -/
theorem strict_edge_of_face (hinj : Function.Injective Z) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h3 : ∀ α β : ℝ, α • (Z j - Z i) + β • (Z k - Z i) = 0 → α = 0 ∧ β = 0)
    {u₀ : Space} (hu₀ : u₀ ≠ 0)
    (hj : ⟪u₀, Z j⟫ = ⟪u₀, Z i⟫) (hk : ⟪u₀, Z k⟫ = ⟪u₀, Z i⟫)
    (hlt : ∀ m, m ≠ i → m ≠ j → m ≠ k → ⟪u₀, Z m⟫ < ⟪u₀, Z i⟫) : strictExposedPair Z i j := by
  obtain ⟨v, hv0, hvu, hvd⟩ := exists_perp2 u₀ (Z j - Z i)
  have hind : ∀ a b : ℝ, a • u₀ + b • v = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have e₁ := congrArg (fun x => ⟪u₀, x⟫) h
    have e₂ := congrArg (fun x => ⟪v, x⟫) h
    have huv : ⟪u₀, v⟫ = 0 := by rw [real_inner_comm]; exact hvu
    simp only [inner_add_right, real_inner_smul_right, huv, hvu, inner_zero_right, mul_zero,
      add_zero, zero_add] at e₁ e₂
    exact ⟨(mul_eq_zero.mp e₁).resolve_right (inner_self_ne_zero.mpr hu₀),
      (mul_eq_zero.mp e₂).resolve_right (inner_self_ne_zero.mpr hv0)⟩
  set s := ⟪v, Z k - Z i⟫ with hs
  have hs0 : s ≠ 0 := by
    intro hs0
    have hd : Z j - Z i ≠ 0 := sub_ne_zero.mpr (hinj.ne hij).symm
    obtain ⟨c, hc⟩ := parallel_of_perp (x := Z k - Z i) hind hd
      (by rw [inner_sub_right, hj, sub_self]) hvd (by rw [inner_sub_right, hk, sub_self]) hs0
    have := h3 c (-1) (by rw [hc, neg_one_smul, add_neg_cancel])
    norm_num at this
  set v' := (-s) • v with hv'
  have hv'k : ⟪v', Z k⟫ - ⟪v', Z i⟫ = -s ^ 2 := by
    rw [hv', real_inner_smul_left, real_inner_smul_left, hs, inner_sub_right]; ring
  have hv'j : ⟪v', Z j⟫ = ⟪v', Z i⟫ := by
    rw [inner_sub_right] at hvd
    rw [hv', real_inner_smul_left, real_inner_smul_left]; rw [sub_eq_zero] at hvd; rw [hvd]
  clear_value v'
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m, m ≠ i → m ≠ j → m ≠ k →
      0 < (⟪u₀, Z i⟫ - ⟪u₀, Z m⟫) + ε * (⟪v', Z i⟫ - ⟪v', Z m⟫) := by
    refine eventually_all.mpr fun m => ?_
    by_cases hm : m ≠ i ∧ m ≠ j ∧ m ≠ k
    · filter_upwards [ev_pos (b := ⟪v', Z i⟫ - ⟪v', Z m⟫)
        (sub_pos.mpr (hlt m hm.1 hm.2.1 hm.2.2))] with ε hε _ _ _ using hε
    · exact Eventually.of_forall fun ε h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hm
  obtain ⟨ε, hε, hε0⟩ := (hev.and ev_tpos).exists
  refine ⟨hij, hinj.ne hij, u₀ + ε • v', ?_, fun m hmi hmj => ?_⟩
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hj, hv'j]
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    by_cases hmk : m = k
    · subst hmk
      rw [hk]
      have h1 : 0 < s ^ 2 := by positivity
      have h2 : ε * (⟪v', Z m⟫ - ⟪v', Z i⟫) < 0 := by rw [hv'k]; nlinarith
      linarith
    · have := hε m hmi hmj hmk
      linarith

end Rescale

/-! ## Degrees -/

section Degree

variable {N : ℕ} {Z : Fin N → Space}

/-- **Degrees off polygonal faces.** At a vertex lying on no weak bad triangle (in particular,
on no non-strict weakly exposed triple), the degree of the rescaled configuration equals the
strict Delaunay degree. -/
theorem deg_rescale_eq (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {y : Fin N → ℝ}
    (hy : GoodRescale Z y) (s : ℝ) {i : Fin N} (hi : ∀ t ∈ weakBadTri Z s, i ∉ t) :
    delaunayDeg (rescale Z y) i = delaunayDeg Z i := by
  classical
  unfold delaunayDeg
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, hy.2.2.1 i j⟩
  -- a strict pair of `Z'` lies on a face of `Z'`, hence on a weakly exposed triple of `Z`
  obtain ⟨hij, hZij, u, hu, hlt⟩ := h
  have hpos' := hpos_rescale hy.1 hpos
  obtain ⟨k₀, hk₀i, hk₀j⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin N)) ⊆ {i, j} := fun x _ => by
      by_cases hx : x = i
      · simp [hx]
      · simp [hcon x hx]
    have := Finset.card_le_card this
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := Finset.card_le_two (a := i) (b := j)
    omega
  have hu0 : u ≠ 0 := by rintro rfl; have := hlt k₀ hk₀i hk₀j; simp at this
  have hmax : ∀ m, ⟪u, rescale Z y m⟫ ≤ ⟪u, rescale Z y i⟫ := fun m => by
    by_cases hmi : m = i
    · rw [hmi]
    by_cases hmj : m = j
    · rw [hmj, ← hu]
    exact (hlt m hmi hmj).le
  obtain ⟨u', k, hki, hkj, e1, e2, h0, hle⟩ := rotate_face hpos' hu0 hu.symm hmax
  have hw' : weakExposedTriple (rescale Z y) i j k :=
    ⟨hij, fun h => hkj (by rw [h]), fun h => hki (by rw [h]), u', e1, e2, h0, hle⟩
  have hw := face_of_rescale hy hw'
  have hjk : j ≠ k := hw.2.1
  have hik : i ≠ k := hw.2.2.1
  -- the triple is not weakly bad, so it is a strict triangle
  have hnb : ({i, j, k} : Finset (Fin N)) ∉ weakBadTri Z s := fun hb =>
    hi _ hb (by simp)
  simp only [weakBadTri, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnb
  obtain ⟨a, b, c, habc, hstr, -⟩ := hnb ⟨i, j, k, rfl, hw⟩
  obtain ⟨hab, hbc, hac, u₀, hub, huc, hlt₀⟩ := hstr
  have hmem : ∀ x, x ∈ ({i, j, k} : Finset (Fin N)) ↔ x ∈ ({a, b, c} : Finset (Fin N)) :=
    fun x => by rw [habc]
  have hval : ∀ x, x ∈ ({a, b, c} : Finset (Fin N)) → ⟪u₀, Z x⟫ = ⟪u₀, Z a⟫ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact hub.symm
    · exact huc.symm
  have vi := hval i ((hmem i).mp (by simp))
  have vj := hval j ((hmem j).mp (by simp))
  have vk := hval k ((hmem k).mp (by simp))
  have hout : ∀ m, m ≠ i → m ≠ j → m ≠ k → ⟪u₀, Z m⟫ < ⟪u₀, Z i⟫ := by
    intro m hmi hmj hmk
    have hm : m ∉ ({a, b, c} : Finset (Fin N)) := fun hm => by
      have := (hmem m).mpr hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact hmi h
      · exact hmj h
      · exact hmk h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [vi]; exact hlt₀ m hm.1 hm.2.1 hm.2.2
  have hu₀ : u₀ ≠ 0 := by
    obtain ⟨m, hm⟩ : ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k := by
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
    rintro rfl
    have := hout m hm.1 hm.2.1 hm.2.2
    simp at this
  exact strict_edge_of_face hinj hij hik hjk
    (fun _ _ h => lin_indep_of_unit (hZ i) (hZ j) (hZ k) (hinj.ne hij) (hinj.ne hik)
      (hinj.ne hjk) h) hu₀ (by rw [vj, vi]) (by rw [vk, vi]) hout

end Degree

/-! ## The generic rescaling -/

section Choice

variable {ι : Type*} [Fintype ι]

open scoped Classical in
/-- A fixed generic radial rescaling of `Z` (or `Z` itself if none exists). -/
def genericRescale (Z : ι → Space) : ι → Space :=
  if h : ∃ y, GoodRescale Z y then rescale Z (Classical.choose h) else Z

theorem genericRescale_spec {Z : ι → Space} (h : ∃ y, GoodRescale Z y) :
    ∃ y, GoodRescale Z y ∧ genericRescale Z = rescale Z y :=
  ⟨Classical.choose h, Classical.choose_spec h, by classical rw [genericRescale, dif_pos h]⟩

end Choice

/-- **Degree discrepancy is charged to weak bad triangles.** If the degree of the generic
rescaling at `i` is not `6`, then the strict degree at `i` is not `6`, or `i` lies on a weak
bad triangle. -/
theorem deg_generic_ne6 {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1)
    (hinj : Function.Injective Z) (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫)
    (hN : 4 ≤ N) (s : ℝ) {i : Fin N} (h : delaunayDeg (genericRescale Z) i ≠ 6) :
    delaunayDeg Z i ≠ 6 ∨ ∃ t ∈ weakBadTri Z s, i ∈ t := by
  obtain ⟨y, hy, he⟩ := genericRescale_spec (exists_goodRescale hZ hinj hpos)
  by_contra hcon
  push Not at hcon
  rw [he, deg_rescale_eq hZ hinj hpos hN hy s hcon.2] at h
  exact h hcon.1



/-! ## The degree used for the charges -/

section SurfDeg

variable {N : ℕ}

open scoped Classical in
/-- The degree used for the charges of Route A: the degree of the generic rescaling when `0` is
inside the hull (then it is the vertex degree of the surface triangulation `𝒯`), the strict
Delaunay degree otherwise. -/
def surfDeg (Z : Fin N → Space) (i : Fin N) : ℕ :=
  if (∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) then delaunayDeg (genericRescale Z) i
  else delaunayDeg Z i

/-- Euler's inequality for `surfDeg` (Chandler's, applied to the rescaled configuration). -/
theorem surfDeg_euler (hE : EulerStatement) (hN : 3 ≤ N) (Z : Fin N → Space) :
    ∑ i, surfDeg Z i ≤ 6 * N - 12 := by
  classical
  by_cases hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫
  · simp only [surfDeg, if_pos hpos]
    exact hE N hN _
  · simp only [surfDeg, if_neg hpos]
    exact hE N hN _

/-- A vertex with `surfDeg ≠ 6` has strict degree `≠ 6` or lies on a weak bad triangle. -/
theorem surfDeg_ne6 {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
    (hN : 4 ≤ N) (s : ℝ) {i : Fin N} (h : surfDeg Z i ≠ 6) :
    delaunayDeg Z i ≠ 6 ∨ ∃ t ∈ weakBadTri Z s, i ∈ t := by
  classical
  by_cases hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫
  · simp only [surfDeg, if_pos hpos] at h
    exact deg_generic_ne6 hZ hinj hpos hN s h
  · simp only [surfDeg, if_neg hpos] at h
    exact Or.inl h

end SurfDeg

end RouteAGL
end RSZ
