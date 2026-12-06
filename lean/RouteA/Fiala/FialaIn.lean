import Mathlib
import RouteA.Fiala.SphTop

/-!
# Route A, item 8, bricks (h4) and (j2): the Fiala inequality

Sources are vertices `Z_a`, `a ∈ W`, with offsets `o_a ≥ 0`: `f = min_a (o_a + d_L(Z_a, ·))`.
If `Ω̄_u` misses a point `p` of the sphere, then at generic levels
`Θ(u) = 2π χ_glue(u) − ω(u) ≤ 2π χ_N(𝒦_u) − ω(u) ≤ 2π b₀(𝒦_u) − ω(u) ≤ 2π c_<(u) − ω(u)`
(`theta_le_cls`, from (h2), (j1) and (h3)). Here `c_<(u)` counts the classes of the active sources
(`o_a < u`) under the chained relation `o_a + o_b + d_L(Z_a, Z_b) < 2u`.

`c_<` agrees with the non-strict count `c` (`cls`) off the finite set of thresholds `halfD`.
`c` is right-continuous, and `ω` is a finite sum of steps.

* `fiala_main` : `Λ(t) ≤ Λ(x) + ∫_x^t h` for any integrable `h` that is right-continuous off the
  vertex levels and satisfies `h ≥ 2πc − ω` there. Used for the outer sweep with `h = 2π − ω`
  once `c ≤ 1`.
* `fiala_inner` : the case `h = 2πc − ω`, under the hemisphere hypothesis, with all sources
  active by time `x` (then `c` is antitone).
-/

namespace RSZ
namespace RouteAGL

open Set Filter Topology ChandlerSpec MeasureTheory Real
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

section FialaE

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

/-- **`fiala_iv` with an extra finite exceptional set `E`.** -/
theorem fiala_ivE {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty} {oW : Fin Sr.M → NNReal}
    {R x t : ℝ} (hxt : x
    < t)
    (hR : t + 2 ≤ R) (E : Finset ℝ) {h : ℝ → ℝ} (hint : IntervalIntegrable h volume x t)
    (hcont : ∀ u ∈ Ioo x t, u ∉ Exc s Sr.k R (Dv Z s Sr W hW oW) → (∀ j, u ≠ fW Z s Sr W hW oW
        (Sr.Y j)) →
      u ∉ E → ContinuousWithinAt h (Ici u) u)
    (hΘ : ∀ u ∈ Ioo x t, u ∉ Exc s Sr.k R (Dv Z s Sr W hW oW) → (∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y
        j)) →
      u ∉ E → Theta Z s Sr W hW oW u ≤ h u) :
    Lam Z s Sr W hW oW R t ≤ Lam Z s Sr W hW oW R x + ∫ u in x..t, h u := by
  classical
  set G : ℝ → ℝ := fun v => ∫ w in x..v, h w with hG
  set F : ℝ → ℝ := fun v => Lam Z s Sr W hW oW R v - G v with hF
  have hI : ∀ {a b : ℝ}, a ∈ Icc x t → b ∈ Icc x t → IntervalIntegrable h volume a b := by
    intro a b ha hb
    refine hint.mono_set (Set.uIcc_subset_uIcc ?_ ?_) <;> rw [uIcc_of_le hxt.le] <;> assumption
  have hGc : ContinuousOn G (Icc x t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := h) (a := x)
      (b := t) (by rw [uIcc_of_le hxt.le]
                   exact (intervalIntegrable_iff_integrableOn_Icc_of_le hxt.le).mp hint)
    rwa [uIcc_of_le hxt.le] at this
  set S : Finset ℝ := ((finite_Exc s Sr.k R (Dv Z s Sr W hW oW)).toFinset ∪
    Finset.univ.image fun j => fW Z s Sr W hW oW (Sr.Y j)) ∪ E with hS
  have hD : ∀ u ∈ Ioo x t, u ∉ S → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u, F v ≤ F u + (v - u) * ε := by
    intro u hu huS ε hε
    have hgen : u ∉ Exc s Sr.k R (Dv Z s Sr W hW oW) := fun h' =>
      huS (Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h')))
    have hu' : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j) := fun j e =>
      huS (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e.symm⟩)))
    have huE : u ∉ E := fun h' => huS (Finset.mem_union_right _ h')
    have hd := dini_right hZ hinj hpos hN hs (by linarith [hu.2] : u + 2 ≤ R) hgen hu'
      (half_pos hε)
    have hθ := hΘ u hu hgen hu' huE
    obtain ⟨l, hl, hlsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      ((hcont u hu hgen hu' huE).eventually (lt_mem_nhds (by linarith : h u - ε / 2 < h u)))
    filter_upwards [hd, Ioo_mem_nhdsGT (lt_min (show u < l from hl) hu.2)] with v hdv hv
    have hvl : v < l := hv.2.trans_le (min_le_left _ _)
    have hvt : v < t := hv.2.trans_le (min_le_right _ _)
    have huI : u ∈ Icc x t := ⟨hu.1.le, hu.2.le⟩
    have hvI : v ∈ Icc x t := ⟨hu.1.le.trans hv.1.le, hvt.le⟩
    have hxI : x ∈ Icc x t := ⟨le_rfl, hxt.le⟩
    have hGuv : G v - G u = ∫ w in u..v, h w :=
      intervalIntegral.integral_interval_sub_left (hI hxI hvI) (hI hxI huI)
    have hlow : (v - u) * (h u - ε / 2) ≤ ∫ w in u..v, h w := by
      have := intervalIntegral.integral_mono_on (μ := volume) hv.1.le
        (intervalIntegrable_const (c := h u - ε / 2)) (hI huI hvI)
        (fun w hw => (hlsub ⟨hw.1, hw.2.trans_lt hvl⟩ : h u - ε / 2 < h w).le)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    have hvu : 0 ≤ v - u := by linarith [hv.1]
    have e1 : (v - u) * (Theta Z s Sr W hW oW u - h u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hvu (by linarith)
    simp only [hF]
    nlinarith
  have hLs : ∀ u ∈ Ioc x t, ∀ δ > 0, ∀ᶠ v in 𝓝[<] u, F u ≤ F v + δ := by
    intro u hu δ hδ
    have hc : ContinuousWithinAt G (Iio u) u :=
      (hGc u ⟨hu.1.le, hu.2⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hu.1)
        fun v hv => ⟨hv.1.le, hv.2.le.trans hu.2⟩)
    filter_upwards [lam_lsc hZ hinj hpos hN hs Sr W hW oW R u _ (half_pos hδ),
      hc.eventually (Metric.ball_mem_nhds _ (half_pos hδ))] with v h1 h2
    rw [Real.dist_eq] at h2
    simp only [hF]
    linarith [abs_lt.mp h2]
  have hRs : ∀ u ∈ Ico x t, ∀ δ > 0, ∀ᶠ v in 𝓝[>] u, F v ≤ F u + δ := by
    intro u hu δ hδ
    have hc : ContinuousWithinAt G (Ioi u) u :=
      (hGc u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hu.2)
        fun v hv => ⟨hu.1.trans hv.1.le, hv.2.le⟩)
    filter_upwards [lam_usc hZ hinj hpos hN hs Sr W hW oW R u _ (half_pos hδ),
      hc.eventually (Metric.ball_mem_nhds _ (half_pos hδ))] with v h1 h2
    rw [Real.dist_eq] at h2
    simp only [hF]
    linarith [abs_lt.mp h2]
  have key := mono_fin S hD hLs hRs x ⟨le_rfl, hxt⟩
  simp only [hF, hG, intervalIntegral.integral_same, sub_zero] at key
  linarith

end FialaE

/-! ### The class count -/

/-- `d_L(x, x) = 0` (no triangle needed: without chains the infimum is `0`). -/
theorem dL_self' {N : ℕ} {Z : Fin N → Space} {Tri : Finset (Fin N × Fin N × Fin N)} {s : ℝ}
    (x : Space) : dL Z Tri s x x = 0 := by
  by_cases h : Nonempty (Chain Z Tri s x x)
  · obtain ⟨c⟩ := h
    exact dL_self (c.tri 0) x
  · have e : Set.range (fun c : Chain Z Tri s x x => c.cost) = ∅ :=
      Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp h)
    unfold dL
    rw [e, Real.sInf_empty]

section Cls

variable {N : ℕ} (Z : Fin N → Space) (s : ℝ) (Sr : Src Z) (W : Finset (Fin Sr.M)) (oW : Fin Sr.M →
    NNReal)

/-- The non-strict source relation `o_a + o_b + d_L(Z_a, Z_b) ≤ 2u`. -/
def SrcRelLe (u : ℝ) : {a // a ∈ W} → {a // a ∈ W} → Prop :=
  fun a b => (oW a.1 : ℝ) + oW b.1 + dL Z (surfTri Z) s (Sr.Y a.1) (Sr.Y b.1) ≤ 2 * u

/-- **`c(u)`**: the number of classes of the sources active at `u` (`o_a ≤ u`) under the
chained relation `o_a + o_b + d_L ≤ 2u`. -/
noncomputable def cls (u : ℝ) : ℕ := b0P (SrcRelLe Z s Sr W oW u)

open Classical in
/-- The thresholds `(o_a + o_b + d_L(Z_a, Z_b))/2`. -/
noncomputable def halfD : Finset ℝ :=
  (Finset.univ : Finset ({a // a ∈ W} × {a // a ∈ W})).image
    fun p => ((oW p.1.1 : ℝ) + oW p.2.1 + dL Z (surfTri Z) s (Sr.Y p.1.1) (Sr.Y p.2.1)) / 2

theorem srcRel_eq {u : ℝ} (hu : u ∉ halfD Z s Sr W oW) :
    SrcRel Z s Sr W oW u = SrcRelLe Z s Sr W oW u := by
  classical
  funext a b
  apply propext
  unfold SrcRel SrcRelLe
  constructor
  · exact le_of_lt
  · intro h
    refine lt_of_le_of_ne h fun e => hu ?_
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, by rw [e]; ring⟩

/-- A coarser relation with the same reflexive part has fewer classes. -/
theorem b0P_le_of {α : Type*} [Finite α] {P P' : α → α → Prop} (h : ∀ a b, P a b → P' a b)
    (hd : ∀ a, P' a a → P a a) : b0P P' ≤ b0P P := by
  refine Nat.card_le_card_of_surjective (Quot.lift (fun a : {i // P i i} =>
    Quot.mk (fun a b : {i // P' i i} => P' a b) ⟨a.1, h _ _ a.2⟩) fun a b hab =>
      Quot.sound (h _ _ hab)) ?_
  intro q
  induction q using Quot.ind with
  | mk a => exact ⟨Quot.mk _ ⟨a.1, hd _ a.2⟩, rfl⟩

/-- **`c` is antitone once all sources are active.** -/
theorem cls_antiOn {x : ℝ} (hx : ∀ a ∈ W, (oW a : ℝ) ≤ x) : AntitoneOn (cls Z s Sr W oW) (Ici x) :=
    by
  intro u hu v hv huv
  refine b0P_le_of (fun a b (h : _ ≤ 2 * u) => (show _ ≤ 2 * v by linarith)) fun a _ => ?_
  show _ ≤ 2 * u
  rw [dL_self']
  have := hx a.1 a.2
  have : x ≤ u := hu
  linarith

/-- **`c` is right-continuous**: locally constant to the right. -/
theorem cls_right (u : ℝ) : ∀ᶠ v in 𝓝[≥] u, cls Z s Sr W oW v = cls Z s Sr W oW u := by
  have hev : ∀ᶠ v in 𝓝[≥] u, ∀ p : {a // a ∈ W} × {a // a ∈ W},
      ((oW p.1.1 : ℝ) + oW p.2.1 + dL Z (surfTri Z) s (Sr.Y p.1.1) (Sr.Y p.2.1) ≤ 2 * v ↔
        (oW p.1.1 : ℝ) + oW p.2.1 + dL Z (surfTri Z) s (Sr.Y p.1.1) (Sr.Y p.2.1) ≤ 2 * u) := by
    rw [Filter.eventually_all]
    intro p
    set c := (oW p.1.1 : ℝ) + oW p.2.1 + dL Z (surfTri Z) s (Sr.Y p.1.1) (Sr.Y p.2.1)
    by_cases hp : c ≤ 2 * u
    · filter_upwards [self_mem_nhdsWithin] with v (hv : u ≤ v)
      exact ⟨fun _ => hp, fun _ => by linarith⟩
    · push Not at hp
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show u < c / 2 by linarith))]
        with v (hv : v < _)
      exact ⟨fun h => absurd h (by linarith), fun h => absurd h (by linarith)⟩
  filter_upwards [hev] with v hv
  unfold cls
  have : SrcRelLe Z s Sr W oW v = SrcRelLe Z s Sr W oW u := by
    funext a b
    exact propext (hv (a, b))
  rw [this]

end Cls

/-! ### The Fiala inequality -/

section Inner

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty}
  {oW : Fin Sr.M → NNReal}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

/-- **`χN(𝒦_u) ≤ b₀(𝒦_u)`** when `Ω̄_u` misses a point `p` of the sphere (brick (j1)). -/
theorem chiN_le_b0_Kg {u : ℝ} {p : Space} (hp : ‖p‖ = 1) (hpu : u < fW Z s Sr W hW oW p) :
    chiN (Kg Z s Sr W hW oW u) ≤ (b0 (Kg Z s Sr W hW oW u) : ℤ) := by
  classical
  set D : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u → Set Space :=
    fun q => (fun z => Bary Z q.1 (coA s z) (coB s z)) '' Cg Z s Sr W hW oW u q.1 q.2 with hDd
  have hK : Kg Z s Sr W hW oW u = fun q => (fun x : Space => ‖x‖⁻¹ • x) '' D q := by
    funext q
    rw [hDd, image_image]
    rfl
  have hc : ∀ q : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u, IsCompact (Cg Z s Sr W hW oW u q.1
      q.2) := by
    intro q
    unfold Cg
    split_ifs
    · exact isCompact_piece hs Sr W hW oW q.1 u q.2.1
    · exact isCompact_empty
  have hv : ∀ q : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u, Convex ℝ (Cg Z s Sr W hW oW u q.1
      q.2) := by
    intro q
    unfold Cg
    split_ifs
    · exact convex_piece Sr W hW oW q.1 u q.2.1
    · exact convex_empty
  have hDv : ∀ q, Convex ℝ (D q) := by
    intro q
    have h1 : Combo fun _ : ℂ => (1 : ℝ) := fun _ _ a b hab => by simp [hab]
    have := convex_proj_image (combo_bary Z q.1 s) h1 (hv q) fun _ _ => one_pos
    simpa only [inv_one, one_smul] using this
  have hDc : ∀ q, IsCompact (D q) := fun q => (hc q).image (continuous_bary Z q.1 s)
  have hD0 : ∀ q, (0 : Space) ∉ D q := by
    rintro q ⟨z, hz, h0⟩
    have hx : ptT Z q.1 (coA s z) (coB s z) ∈ Kg Z s Sr W hW oW u q := ⟨z, hz, rfl⟩
    have hx1 := unit_of_Kg hZ hinj hpos hN hs hx
    have e : ptT Z q.1 (coA s z) (coB s z) = 0 := by
      unfold ptT
      simp only at h0
      rw [h0, smul_zero]
    rw [e, norm_zero] at hx1
    exact zero_ne_one hx1
  have hpD : ∀ q, p ∉ (fun x : Space => ‖x‖⁻¹ • x) '' D q := by
    intro q hq
    rw [← congrFun hK q] at hq
    have hf := (onTri_of_Kg hZ hinj hpos hN hs (T := q.1) (i := q.2) hq).2.2
    linarith
  rw [hK]
  exact chiN_le_b0_punct_rad D hDv hDc hD0 hp hpD

/-- **`Θ ≤ 2π c_< − ω`** at generic levels, when `Ω̄_u` misses a point of the sphere. -/
theorem theta_le_cls {u R : ℝ} (hR : u + 2 ≤ R)
    (hgen : u ∉ Exc s Sr.k R (Dv Z s Sr W hW oW)) (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) {p :
        Space}
    (hp : ‖p‖ = 1) (hpu : u < fW Z s Sr W hW oW p) :
    Theta Z s Sr W hW oW u ≤ 2 * π * (b0P (SrcRel Z s Sr W oW u) : ℝ) - omegaL Z s Sr W hW oW u :=
        by
  have h1 := chiGlue_le_chiN hZ hinj hpos hN hs hR hgen hu
  have h2 := chiN_le_b0_Kg hZ hinj hpos hN hs hp hpu
  have h3 := b0_le_cls hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hu
  have h23 : (chiN (Kg Z s Sr W hW oW u) : ℝ) ≤ (b0P (SrcRel Z s Sr W oW u) : ℝ) := by
    have : (b0 (Kg Z s Sr W hW oW u) : ℝ) ≤ (b0P (SrcRel Z s Sr W oW u) : ℝ) := by exact_mod_cast h3
    have h2r : (chiN (Kg Z s Sr W hW oW u) : ℝ) ≤ (b0 (Kg Z s Sr W hW oW u) : ℝ) := by
        exact_mod_cast h2
    linarith
  rw [gauss_bonnet hZ hinj hpos hN hs hu]
  nlinarith [Real.pi_pos]

/-- `ω` is locally constant off the vertex levels. -/
theorem omega_right {u : ℝ} (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) :
    ∀ᶠ v in 𝓝 u, omegaL Z s Sr W hW oW v = omegaL Z s Sr W hW oW u := by
  have hev : ∀ᶠ v in 𝓝 u, ∀ j, (fW Z s Sr W hW oW (Z j) < v ↔ fW Z s Sr W hW oW (Z j) < u) := by
    rw [Filter.eventually_all]
    intro j
    rcases lt_or_gt_of_ne (ne_fW_vertex hu j) with h | h
    · filter_upwards [Iio_mem_nhds h] with v (hv : v < _)
      exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩
    · filter_upwards [Ioi_mem_nhds h] with v (hv : _ < v)
      exact ⟨fun _ => h, fun _ => hv⟩
  filter_upwards [hev] with v hv
  unfold omegaL
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hv j]

omit hZ hinj hpos hN hs in
theorem omega_integrable (x t : ℝ) :
    IntervalIntegrable (fun u => omegaL Z s Sr W hW oW u) volume x t := by
  have e : (fun u => omegaL Z s Sr W hW oW u) = ∑ j, fun u =>
      if fW Z s Sr W hW oW (Z j) < u then 2 * π - surfDeg Z j * π / 3 else 0 := by
    funext u; unfold omegaL; rw [Finset.sum_apply]
  rw [e]
  refine IntervalIntegrable.sum _ fun j _ => ?_
  set c := 2 * π - surfDeg Z j * π / 3
  set a := fW Z s Sr W hW oW (Z j)
  by_cases hc : 0 ≤ c
  · refine Monotone.intervalIntegrable fun v w hvw => ?_
    split_ifs with h1 h2 h2 <;> first | exact le_rfl | exact hc | linarith
  · push Not at hc
    refine Antitone.intervalIntegrable fun v w hvw => ?_
    split_ifs with h1 h2 h2 <;> first | exact le_rfl | linarith

/-- **The Fiala inequality (item 8), general form.** Sources: the vertices `Z_a`, `a ∈ W`, with
offsets `o_a ≥ 0`, so `f = min_a (o_a + d_L(Z_a, ·))`. Suppose `Ω̄_t = {f ≤ t}` misses a point
`p` of the sphere, and `h` is integrable on `[x, t]`, right-continuous off the vertex levels,
and `h ≥ 2π c − ω` there. Then `Λ(t) ≤ Λ(x) + ∫_x^t h`. -/
theorem fiala_main {R x t : ℝ} (hxt : x < t) (hR : t + 2 ≤ R) {p : Space} (hp : ‖p‖ = 1)
    (hpt : t < fW Z s Sr W hW oW p) {h : ℝ → ℝ} (hint : IntervalIntegrable h volume x t)
    (hcont : ∀ u ∈ Ioo x t, (∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) → ContinuousWithinAt h (Ici u) u)
    (hdom : ∀ u ∈ Ioo x t, (∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) →
      2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u ≤ h u) :
    Lam Z s Sr W hW oW R t ≤ Lam Z s Sr W hW oW R x + ∫ u in x..t, h u := by
  refine fiala_ivE hZ hinj hpos hN hs hxt hR (halfD Z s Sr W oW) hint
    (fun u hu _ hu' _ => hcont u hu hu') fun u hu hgen hu' huE => ?_
  have h1 := theta_le_cls hZ hinj hpos hN hs (by linarith [hu.2]) hgen hu' hp
    (hu.2.trans hpt)
  rw [srcRel_eq Z s Sr W oW huE] at h1
  exact h1.trans (hdom u hu hu')

/-- **Brick (h): the inner Fiala inequality.** If `Ω̄_t` lies in an open hemisphere and every
source is active by time `x`, then `Λ(t) ≤ Λ(x) + ∫_x^t (2π c(u) − ω(u)) du`. -/
theorem fiala_inner {R x t : ℝ} (hxt : x < t) (hR : t + 2 ≤ R)
    (hact : ∀ a ∈ W, (oW a : ℝ) ≤ x) {n : Space}
    (hn : ‖n‖ = 1) (hhemi : ∀ y : Space, ‖y‖ = 1 → fW Z s Sr W hW oW y ≤ t → 0 < ⟪n, y⟫) :
    Lam Z s Sr W hW oW R t ≤ Lam Z s Sr W hW oW R x +
      ∫ u in x..t, (2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u) := by
  have hpn : ‖-n‖ = 1 := by rw [norm_neg, hn]
  have hpt : t < fW Z s Sr W hW oW (-n) := by
    by_contra hle
    push Not at hle
    have := hhemi (-n) hpn hle
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hn] at this
    linarith
  refine fiala_main hZ hinj hpos hN hs hxt hR hpn hpt ?_ ?_ fun u _ _ => le_rfl
  · refine IntervalIntegrable.sub ?_ (omega_integrable x t)
    refine IntervalIntegrable.const_mul ?_ _
    refine AntitoneOn.intervalIntegrable fun u hu v hv huv => ?_
    rw [uIcc_of_le hxt.le] at hu hv
    exact_mod_cast cls_antiOn Z s Sr W oW hact hu.1 hv.1 huv
  · intro u hu hu'
    have hev : ∀ᶠ v in 𝓝[Ici u] u, (2 * π * (cls Z s Sr W oW v : ℝ) - omegaL Z s Sr W hW oW v) =
        2 * π * (cls Z s Sr W oW u : ℝ) - omegaL Z s Sr W hW oW u := by
      filter_upwards [cls_right Z s Sr W oW u,
        nhdsWithin_le_nhds (omega_right hZ hinj hpos hN hs hu')] with v h1 h2
      rw [h1, h2]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

end Inner

end RouteAGL
end RSZ
