import Mathlib
import RouteA.Surface.GLMetric

/-!
# Route A, item 7 (global part): the hull triangulation and `lem:dist`

Let `Z : ι → Space` be finitely many unit vectors with covering radius `ρ < π/2`
(every unit `y` has some `Z m` with `∠(y, Z m) ≤ ρ`).

* `WeakExposed Z t` : the triple `t = (i, j, k)` lies on a supporting plane `⟪u, ·⟫ = h > 0` of
  `conv Z` (a face of the hull, possibly non-strict: other points may lie on the same plane).
* `hull_cover` : the spherical triangles of the weakly exposed triples cover the sphere
  (supporting hyperplane at the point where the ray through `p` leaves `conv Z`, then
  Carathéodory in the supporting plane, which has dimension `2`).
* `WeakExposed.nonDeg` : such triangles never pass through `0`.
* `WeakExposed.diam_le` : the spherical triangle lies in the empty circumcap, of angular radius
  `≤ ρ`; hence its round diameter is `≤ 2ρ` (`lem:cov` input of `lem:dist`).
* `dist_hull` : **`lem:dist`** for the hull triangulation:
  `∠(z,w) ≤ e^{0.011} d_L(z,w) + 2ρ n_T` and `d_L(z,w) ≤ e^{0.011} ∠(z,w) + s n_T`,
  where `n_T` is the number of bad triangles (the upper bound counts only bad triangles meeting
  the minor arc from `z` to `w`).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

section Hull

variable {ι : Type*} (Z : ι → Space)

/-- A weakly exposed triple: `Z i, Z j, Z k` lie on a supporting plane `⟪u, ·⟫ = h > 0`
of the convex hull of `Z`. -/
def WeakExposed (t : ι × ι × ι) : Prop :=
  ∃ u : Space, ⟪u, Z t.2.1⟫ = ⟪u, Z t.1⟫ ∧ ⟪u, Z t.2.2⟫ = ⟪u, Z t.1⟫ ∧ 0 < ⟪u, Z t.1⟫ ∧
    ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z t.1⟫

/-- The triangles of the hull triangulation. -/
def hullTri [Fintype ι] : Finset (ι × ι × ι) := by
  classical exact Finset.univ.filter (WeakExposed Z)

theorem mem_hullTri [Fintype ι] {t : ι × ι × ι} : t ∈ hullTri Z ↔ WeakExposed Z t := by
  classical
  unfold hullTri
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

variable {Z}

theorem inner_Bary (u : Space) (t : ι × ι × ι) (a b : ℝ) :
    ⟪u, Bary Z t a b⟫ = (1 - a - b) * ⟪u, Z t.1⟫ + a * ⟪u, Z t.2.1⟫ + b * ⟪u, Z t.2.2⟫ := by
  unfold Bary bary
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring

theorem norm_Bary_le (hZ : ∀ i, ‖Z i‖ = 1) (t : ι × ι × ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : ‖Bary Z t a b‖ ≤ 1 := by
  unfold Bary
  rw [bary, bary_eq]
  calc ‖(1 - a - b) • Z t.1 + a • Z t.2.1 + b • Z t.2.2‖
      ≤ ‖(1 - a - b) • Z t.1‖ + ‖a • Z t.2.1‖ + ‖b • Z t.2.2‖ := norm_add₃_le
    _ = 1 := by
      rw [norm_smul, norm_smul, norm_smul, hZ, hZ, hZ, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg ha, abs_of_nonneg hb]
      ring

theorem WeakExposed.nonDeg {t : ι × ι × ι} (h : WeakExposed Z t) : NonDeg Z t := by
  obtain ⟨u, h1, h2, h0, -⟩ := h
  intro a b _ _ _ hB
  have e := inner_Bary (Z := Z) u t a b
  rw [hB, inner_zero_right, h1, h2] at e
  have : (1 - a - b) * ⟪u, Z t.1⟫ + a * ⟪u, Z t.1⟫ + b * ⟪u, Z t.1⟫ = ⟪u, Z t.1⟫ := by ring
  linarith

/-- A spherical triangle whose vertices satisfy `⟪u, ·⟫ ≥ c > 0` stays in that cap. -/
theorem region_in_cap (hZ : ∀ i, ‖Z i‖ = 1) {t : ι × ι × ι} {u : Space} {c : ℝ} (hc : 0 < c)
    (hi : c ≤ ⟪u, Z t.1⟫) (hj : c ≤ ⟪u, Z t.2.1⟫) (hk : c ≤ ⟪u, Z t.2.2⟫) {p : Space}
    (hp : p ∈ region Z t) : c ≤ ⟪u, p⟫ ∧ ‖p‖ = 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hB : c ≤ ⟪u, Bary Z t a b⟫ := by
    rw [inner_Bary]
    have h3 : (1 - a - b) * c + a * c + b * c = c := by ring
    have : 0 ≤ 1 - a - b := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hi this, mul_le_mul_of_nonneg_left hj ha,
      mul_le_mul_of_nonneg_left hk hb]
  have hB0 : Bary Z t a b ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hB; linarith
  have hn0 : 0 < ‖Bary Z t a b‖ := norm_pos_iff.mpr hB0
  have hn1 := norm_Bary_le hZ t ha hb hab
  refine ⟨?_, ?_⟩
  · rw [real_inner_smul_right, inv_mul_eq_div, le_div_iff₀ hn0]
    nlinarith
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']

/-- **Bad-triangle diameter.**  If the covering radius of `Z` is `ρ < π/2`, every spherical
triangle of a weakly exposed triple has round diameter `≤ 2ρ`. -/
theorem WeakExposed.diam_le (hZ : ∀ i, ‖Z i‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < π / 2)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ m, angle y (Z m) ≤ ρ) {t : ι × ι × ι}
    (ht : WeakExposed Z t) {p q : Space} (hp : p ∈ region Z t) (hq : q ∈ region Z t) :
    angle p q ≤ 2 * ρ := by
  obtain ⟨u, h1, h2, h0, hmax⟩ := ht
  have hu0 : u ≠ 0 := by rintro rfl; simp at h0
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set v := ‖u‖⁻¹ • u with hv
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have hvin : ∀ x, ⟪v, x⟫ = ⟪u, x⟫ / ‖u‖ := fun x => by
    rw [hv, real_inner_smul_left, inv_mul_eq_div]
  -- the cap `⟪v, ·⟫ ≥ cos ρ` contains the three vertices
  obtain ⟨m, hm⟩ := hcov v hv1
  have hcosρ : cos ρ ≤ ⟪v, Z m⟫ := by
    rw [angle_unit hv1 (hZ m)] at hm
    have hb := abs_le.mp (by
      have := abs_real_inner_le_norm v (Z m); rwa [hv1, hZ, one_mul] at this)
    have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) hm
    rwa [cos_arccos hb.1 hb.2] at this
  have hcap : cos ρ ≤ ⟪v, Z t.1⟫ := by
    rw [hvin] at hcosρ ⊢
    exact hcosρ.trans (div_le_div_of_nonneg_right (hmax m) hun.le)
  have hcpos : 0 < cos ρ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hρ⟩
  have hj : cos ρ ≤ ⟪v, Z t.2.1⟫ := by rw [hvin] at hcap ⊢; rwa [h1]
  have hk : cos ρ ≤ ⟪v, Z t.2.2⟫ := by rw [hvin] at hcap ⊢; rwa [h2]
  have key : ∀ x ∈ region Z t, angle v x ≤ ρ := by
    intro x hx
    obtain ⟨hcx, hx1⟩ := region_in_cap hZ hcpos hcap hj hk hx
    rw [angle_unit hv1 hx1]
    have hb := abs_le.mp (by
      have := abs_real_inner_le_norm v x; rwa [hv1, hx1, one_mul] at this)
    have hcρ : cos ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, cos_le_one ρ⟩
    calc arccos ⟪v, x⟫ ≤ arccos (cos ρ) :=
          strictAntiOn_arccos.antitoneOn hcρ ⟨hb.1, hb.2⟩ hcx
      _ = ρ := arccos_cos hρ0 (by linarith [pi_pos])
  calc angle p q ≤ angle p v + angle v q := angle_le_angle_add_angle _ _ _
    _ ≤ ρ + ρ := by rw [angle_comm]; exact add_le_add (key p hp) (key q hq)
    _ = 2 * ρ := by ring

/-! ## The weakly exposed triangles cover the sphere -/

/-- Three or fewer points: a convex combination is a barycentric point of a triple. -/
theorem triple_of_sum {κ : Type*} [Fintype κ] (hc : Fintype.card κ ≤ 3) (z : κ → Space)
    (w : κ → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ i j k : κ, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      ∑ i, w i • z i = bary (z i) (z j) (z k) a b := by
  have hpos : 0 < Fintype.card κ := by
    rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
    · haveI := Fintype.card_eq_zero_iff.mp h
      simp at hw1
    · exact h
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card κ = n := ⟨_, rfl⟩
  let e := Fintype.equivFinOfCardEq hn
  have hsum : ∀ f : κ → Space, ∑ i, f i = ∑ j, f (e.symm j) := fun f =>
    (Equiv.sum_comp e.symm f).symm
  have hsumr : ∀ f : κ → ℝ, ∑ i, f i = ∑ j, f (e.symm j) := fun f =>
    (Equiv.sum_comp e.symm f).symm
  rw [hsum]; rw [hsumr] at hw1
  rw [hn] at hc hpos
  interval_cases n
  · refine ⟨e.symm 0, e.symm 0, e.symm 0, 0, 0, le_rfl, le_rfl, by norm_num, ?_⟩
    simp only [Fin.sum_univ_one] at hw1 ⊢
    rw [hw1, bary]; simp
  · refine ⟨e.symm 0, e.symm 1, e.symm 1, w (e.symm 1), 0, hw0 _, le_rfl, ?_, ?_⟩
    · simp only [Fin.sum_univ_two] at hw1; linarith [hw0 (e.symm 0)]
    · simp only [Fin.sum_univ_two] at hw1 ⊢
      have h0 : w (e.symm 0) = 1 - w (e.symm 1) := by linarith
      rw [h0, bary]; simp only [smul_sub, sub_smul, one_smul, zero_smul, sub_zero, add_zero]; abel
  · refine ⟨e.symm 0, e.symm 1, e.symm 2, w (e.symm 1), w (e.symm 2), hw0 _, hw0 _, ?_, ?_⟩
    · simp only [Fin.sum_univ_three] at hw1; linarith [hw0 (e.symm 0)]
    · simp only [Fin.sum_univ_three] at hw1 ⊢
      have h0 : w (e.symm 0) = 1 - w (e.symm 1) - w (e.symm 2) := by linarith
      rw [h0, bary]; simp only [smul_sub, sub_smul, one_smul]; abel

/-- **Covering, bounded points.**  If `‖Z i‖ ≤ R` and every open hemisphere contains a point
of `Z`, the radial projections of the weakly exposed triples cover the sphere. -/
theorem hull_cover_R [Finite ι] {R : ℝ} (hZ : ∀ i, ‖Z i‖ ≤ R)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) {p : Space} (hp : ‖p‖ = 1) :
    ∃ t, WeakExposed Z t ∧ p ∈ region Z t := by
  classical
  set C := convexHull ℝ (Set.range Z) with hC
  have hCc : Convex ℝ C := convex_convexHull ℝ _
  have hCk : IsCompact C := (Set.finite_range Z).isCompact_convexHull (𝕜 := ℝ)
  have hZC : ∀ m, Z m ∈ C := fun m => subset_convexHull ℝ _ ⟨m, rfl⟩
  have hCb : ∀ x ∈ C, ‖x‖ ≤ R := by
    intro x hx
    have hsub : C ⊆ Metric.closedBall 0 R :=
      convexHull_min (by rintro _ ⟨m, rfl⟩; simp [hZ m]) (convex_closedBall 0 R)
    simpa using hsub hx
  have hdual : ∀ f : StrongDual ℝ Space, ∃ v : Space, ∀ x, ⟪v, x⟫ = f x := fun f =>
    ⟨(InnerProductSpace.toDual ℝ Space).symm f, fun _ => InnerProductSpace.toDual_symm_apply⟩
  have hp0 : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; norm_num)
  obtain ⟨m₀, -⟩ := hpos p hp0
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hZ m₀)
  -- `conv Z` has nonempty interior
  have hint : (interior C).Nonempty := by
    rw [hCc.interior_nonempty_iff_affineSpan_eq_top]
    by_contra hne
    have hvs : vectorSpan ℝ C ≠ ⊤ := by
      intro htop; apply hne
      rw [← AffineSubspace.direction_eq_top_iff_of_nonempty
        ((affineSpan_nonempty (k := ℝ)).mpr ⟨_, hZC m₀⟩), direction_affineSpan]
      exact htop
    have hort : (vectorSpan ℝ C)ᗮ ≠ ⊥ := by
      rwa [Ne, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hort
    obtain ⟨m1, hm1⟩ := hpos v hv0
    obtain ⟨m2, hm2⟩ := hpos (-v) (neg_ne_zero.mpr hv0)
    have h12 := Submodule.inner_left_of_mem_orthogonal
      (vsub_mem_vectorSpan ℝ (hZC m1) (hZC m2)) hv
    rw [vsub_eq_sub, inner_sub_right] at h12
    rw [inner_neg_left] at hm2
    linarith
  -- a functional bounded by its value on a point outside the interior
  have hsupp : ∀ y ∉ interior C, ∃ u : Space, (∀ x ∈ C, ⟪u, x⟫ ≤ ⟪u, y⟫) ∧
      ∀ x ∈ interior C, ⟪u, x⟫ < ⟪u, y⟫ := by
    intro y hy
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hCc.interior isOpen_interior hy
    obtain ⟨u, hu⟩ := hdual f
    refine ⟨u, fun x hx => ?_, fun x hx => by rw [hu, hu]; exact hf x hx⟩
    have hx' : x ∈ closure (interior C) := by
      rw [hCc.closure_interior_eq_closure_of_nonempty_interior hint]; exact subset_closure hx
    have hcl : closure (interior C) ⊆ {z | f z ≤ f y} :=
      closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
    rw [hu, hu]; exact hcl hx'
  -- `0` is an interior point
  have h0int : (0 : Space) ∈ interior C := by
    by_contra h0
    obtain ⟨u, hle, hlt⟩ := hsupp 0 h0
    obtain ⟨a, ha⟩ := hint
    have hu0 : u ≠ 0 := by
      rintro rfl; have := hlt a ha; simp at this
    obtain ⟨m, hm⟩ := hpos u hu0
    have := hle (Z m) (hZC m)
    rw [inner_zero_right] at this; linarith
  -- the exit point `q = λ p` of the ray
  let Λ : Set ℝ := Set.Icc (0 : ℝ) R ∩ (fun l : ℝ => l • p) ⁻¹' C
  have hΛc : IsCompact Λ :=
    isCompact_Icc.inter_right (hCk.isClosed.preimage (continuous_id.smul continuous_const))
  have hΛ0 : (0 : ℝ) ∈ Λ := ⟨⟨le_rfl, hR0⟩, by simpa using interior_subset h0int⟩
  obtain ⟨l, hlΛ, hlmax⟩ := hΛc.exists_isGreatest ⟨0, hΛ0⟩
  have hqC : l • p ∈ C := hlΛ.2
  have hqint : l • p ∉ interior C := by
    intro hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hq
    have hmem : (l + ε / 2) • p ∈ C := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, hp, mul_one, Real.norm_eq_abs,
        show l + ε / 2 - l = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith
    have hle1 : l + ε / 2 ≤ R := by
      have := hCb _ hmem
      rw [norm_smul, hp, mul_one, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have := hlmax ⟨⟨by linarith [hlΛ.1.1], hle1⟩, hmem⟩
    linarith
  obtain ⟨u, hle, hlt⟩ := hsupp _ hqint
  have hh : 0 < ⟪u, l • p⟫ := by
    have := hlt 0 h0int; rwa [inner_zero_right] at this
  -- Carathéodory in the supporting plane
  obtain ⟨κ, _, z, w, hzZ, hai, hw0, hw1, hwq⟩ := eq_pos_convex_span_of_mem_convexHull hqC
  have hface : ∀ i, ⟪u, z i⟫ = ⟪u, l • p⟫ := by
    have hzi : ∀ i, ⟪u, z i⟫ ≤ ⟪u, l • p⟫ := fun i => hle _ (subset_convexHull ℝ _ (hzZ ⟨i, rfl⟩))
    have hsum : ∑ i, w i * ⟪u, z i⟫ = ⟪u, l • p⟫ := by
      rw [← hwq, inner_sum]; simp [real_inner_smul_right]
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    have hlt0 : ⟪u, z i0⟫ < ⟪u, l • p⟫ := lt_of_le_of_ne (hzi i0) hi0
    have : ∑ i, w i * ⟪u, z i⟫ < ∑ i, w i * ⟪u, l • p⟫ :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hzi i) (hw0 i).le)
        ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt0 (hw0 i0)⟩
    rw [← Finset.sum_mul, hw1, one_mul, hsum] at this
    exact lt_irrefl _ this
  have hu0 : u ≠ 0 := by rintro rfl; simp at hh
  have hcard : Fintype.card κ ≤ 3 := by
    have hne : Nonempty κ := by
      by_contra h; rw [not_nonempty_iff] at h; simp at hw1
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card κ = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
    have hfr := hai.finrank_vectorSpan hn
    have hsub : vectorSpan ℝ (Set.range z) ≤ (ℝ ∙ u)ᗮ := by
      rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      show ⟪u, z i - z j⟫ = 0
      rw [inner_sub_right, hface, hface, sub_self]
    haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
    have h2 := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hu0
    have := Submodule.finrank_mono hsub
    omega
  have hidx : ∀ i, ∃ m, Z m = z i := fun i => hzZ ⟨i, rfl⟩
  choose idx hidx using hidx
  obtain ⟨i, j, k, a, b, ha, hb, hab, hbary⟩ :=
    triple_of_sum hcard z w (fun i => (hw0 i).le) hw1
  refine ⟨(idx i, idx j, idx k), ⟨u, ?_, ?_, ?_, ?_⟩, a, b, ha, hb, hab, ?_⟩
  · simp only [hidx, hface]
  · simp only [hidx, hface]
  · simp only [hidx, hface]; exact hh
  · intro m; simp only [hidx, hface]; exact hle _ (hZC m)
  · have hB : Bary Z (idx i, idx j, idx k) a b = l • p := by
      simp only [Bary, hidx]; rw [← hbary, hwq]
    have hl0 : 0 < l := by
      rcases eq_or_lt_of_le hlΛ.1.1 with h | h
      · rw [← h, zero_smul, inner_zero_right] at hh; exact absurd hh (lt_irrefl 0)
      · exact h
    rw [hB, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos hl0, smul_smul,
      inv_mul_cancel₀ hl0.ne', one_smul]

/-- **Covering.**  If every open hemisphere contains a point of `Z`, the spherical triangles of
the weakly exposed triples cover the sphere. -/
theorem hull_cover [Finite ι] (hZ : ∀ i, ‖Z i‖ = 1)
    (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) {p : Space} (hp : ‖p‖ = 1) :
    ∃ t, WeakExposed Z t ∧ p ∈ region Z t :=
  hull_cover_R (R := 1) (fun i => (hZ i).le) hpos hp

/-! ## `lem:dist` for the hull triangulation -/

theorem hpos_of_cov (hZ : ∀ i, ‖Z i‖ = 1) {ρ : ℝ} (hρ : ρ < π / 2)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ m, angle y (Z m) ≤ ρ) :
    ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫ := by
  intro v hv
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hy : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨m, hm⟩ := hcov _ hy
  rw [angle_unit hy (hZ m)] at hm
  have h1 : 0 < ⟪‖v‖⁻¹ • v, Z m⟫ := arccos_lt_pi_div_two.mp (by linarith)
  rw [real_inner_smul_left] at h1
  exact ⟨m, by
    have := mul_pos hn h1
    rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this⟩

variable [Fintype ι]

theorem hullTri_cover (hZ : ∀ i, ‖Z i‖ = 1) {ρ : ℝ} (hρ : ρ < π / 2)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ m, angle y (Z m) ≤ ρ) :
    ∀ p : Space, ‖p‖ = 1 → ∃ t ∈ hullTri Z, p ∈ region Z t := by
  intro p hp
  obtain ⟨t, ht, hpt⟩ := hull_cover hZ (hpos_of_cov hZ hρ hcov) hp
  exact ⟨t, (mem_hullTri Z).mpr ht, hpt⟩

open Classical in
/-- **`lem:dist` (distance comparison) for the hull triangulation.**  `Z` has covering radius
`ρ < π/2`; `s ≤ 0.02` is the lattice side; triangles of `hullTri Z` that are not `bad` are
`0.01`-good.  Then for unit `z, w`, with `n_T` the number of bad triangles:
`∠(z,w) ≤ e^{0.011} d_L(z,w) + 2ρ n_T` and `d_L(z,w) ≤ e^{0.011} ∠(z,w) + s n_T^{arc}`, where
`n_T^{arc} ≤ n_T` counts the bad triangles meeting the minor arc from `z` to `w`. -/
theorem dist_hull (hZ : ∀ i, ‖Z i‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < π / 2)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ m, angle y (Z m) ≤ ρ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 0.02)
    (bad : ι × ι × ι → Prop)
    (hgood : ∀ t ∈ hullTri Z, ¬ bad t → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    {z w : Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    angle z w ≤ exp 0.011 * dL Z (hullTri Z) s z w + 2 * ρ * ((hullTri Z).filter bad).card ∧
    dL Z (hullTri Z) s z w ≤ exp 0.011 * angle z w + s *
      ((hullTri Z).filter (fun t => bad t ∧ ∃ p ∈ region Z t,
        angle z p + angle p w = angle z w)).card ∧
    ((hullTri Z).filter (fun t => bad t ∧ ∃ p ∈ region Z t,
        angle z p + angle p w = angle z w)).card ≤ ((hullTri Z).filter bad).card := by
  have hnd : ∀ t ∈ hullTri Z, NonDeg Z t := fun t ht => ((mem_hullTri Z).mp ht).nonDeg
  have hcover := hullTri_cover hZ hρ hcov
  refine ⟨?_, dL_upper hZ hs hs1 bad hnd hgood hcover hz hw,
    Finset.card_le_card fun t ht => by
      simp only [Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩⟩
  refine dL_lower hZ hs hs1 bad hnd hgood (2 * ρ) (by linarith)
    (fun t ht _ p hp q hq => ((mem_hullTri Z).mp ht).diam_le hZ hρ0 hρ hcov hp hq) hz
    (chain_nonempty hZ hs hs1 hnd hcover hz hw) _ ?_
  intro c
  apply Finset.card_le_card
  intro t ht
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨c.mem k (Finset.mem_Ico.mp hk1).2, hk2⟩

end Hull

end RouteAGL
end RSZ
