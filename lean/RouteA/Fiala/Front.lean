import Mathlib
import RouteA.Fiala.PieceCst

/-!
# Route A, item 8, M6 brick (c3): the front


For a circle `p = (ŝ, r)` of the pieces at level `u` (`circC`), the location function is the
circle point `ℓ_p(θ) = ŝ + r e^{iθ}`. Its *front set* is

  `frontP p = {θ | ℓ_p(θ) ∈ T° and f(ℓ_p(θ)) = u}`,

the directions in which the circle point is on the level set `{f = u}` inside the open triangle.

* `circle_ae_off_line` : for almost every `θ`, the circle point is off a given line.
* `tau_front` : for almost every `θ`, `τ(ℓ_p(θ), θ) = 1_{frontP p}(θ)`.
* `integral_tau_front` : **(c3)** `∫_0^{2π} τ(ℓ_p(θ), θ) dθ = |frontP p ∩ (0, 2π]|`.

Proof of `tau_front` at a good direction (`tau_circle`): `τ = 1` iff some piece contains the
point and every piece containing it has the disc `p`.
* If the point is on the front: every piece containing it has the point on its own circle
  (the good inequality `d_L ≤ |· − ŝ|` and `f(x) = u`), and two different circles meet only in
  `Xset`, which good directions avoid.
* Conversely, if `f < u` at the point, `gen_value` gives a piece containing it strictly inside
  its disc, so that piece has another disc.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory Real ChandlerSpec
open scoped RealInnerProductSpace

/-- A property that fails only on a finite subset of `(0, 2π]` holds almost everywhere there. -/
theorem ae_of_finite_bad {Q : ℝ → Prop} (h : {θ | θ ∈ Ioc 0 (2 * π) ∧ ¬ Q θ}.Finite) :
    ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), Q θ := by
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (h.measure_zero volume)),
    ae_restrict_mem measurableSet_Ioc] with θ h1 h2
  by_contra hq
  exact h1 ⟨h2, hq⟩

theorem norm_circle_sub (c : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖c + r * dir θ - c‖ = r := by
  rw [add_sub_cancel_left, norm_mul, norm_dir, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, mul_one]

/-- For almost every `θ`, the circle point is off the line `uv`. -/
theorem circle_ae_off_line (c : ℂ) {r : ℝ} (hr : 0 < r) {u v : ℂ} (huv : u ≠ v) :
    ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), cross u v (c + r * dir θ) ≠ 0 := by
  apply ae_of_finite_bad
  have hfin := finite_line_sphere (nv_ne huv) (dotp (nv u v) u) c r
  refine (Set.Finite.biUnion hfin fun y _ => finite_dir_eq ((y - c) / r)).subset ?_
  rintro θ ⟨hθ, h⟩
  push Not at h
  refine mem_biUnion (x := c + r * dir θ) ⟨?_, ?_⟩ ⟨hθ, ?_⟩
  · show dotp (nv u v) (c + r * dir θ) = dotp (nv u v) u
    rw [cross_eq_dotp] at h; linarith
  · rw [mem_sphere_iff_norm]; exact norm_circle_sub c hr θ
  · have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [eq_div_iff h0]; ring

theorem cross_V01 {s : ℝ} (hs : 0 < s) (z : ℂ) :
    cross (flatPos s 0 0) (flatPos s 1 0) z = -(s ^ 2 * √3 / 2) * coB s z := by
  have := cross_flatPos3 s 0 0 1 0 (coA s z) (coB s z)
  rw [flatPos_co hs.ne'] at this
  rw [this]; ring

theorem cross_V12 {s : ℝ} (hs : 0 < s) (z : ℂ) :
    cross (flatPos s 1 0) (flatPos s 0 1) z = -(s ^ 2 * √3 / 2) * (1 - coA s z - coB s z) := by
  have := cross_flatPos3 s 1 0 0 1 (coA s z) (coB s z)
  rw [flatPos_co hs.ne'] at this
  rw [this]; ring

theorem cross_V20 {s : ℝ} (hs : 0 < s) (z : ℂ) :
    cross (flatPos s 0 1) (flatPos s 0 0) z = -(s ^ 2 * √3 / 2) * coA s z := by
  have := cross_flatPos3 s 0 1 0 0 (coA s z) (coB s z)
  rw [flatPos_co hs.ne'] at this
  rw [this]; ring

/-- A point of the closed triangle off its three side lines is in the open triangle. -/
theorem mem_Topen_of_off {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ Tcl s)
    (h1 : cross (flatPos s 0 0) (flatPos s 1 0) z ≠ 0)
    (h2 : cross (flatPos s 1 0) (flatPos s 0 1) z ≠ 0)
    (h3 : cross (flatPos s 0 1) (flatPos s 0 0) z ≠ 0) : z ∈ Topen s := by
  rw [cross_V01 hs] at h1
  rw [cross_V12 hs] at h2
  rw [cross_V20 hs] at h3
  obtain ⟨a, b, c⟩ := hz
  refine ⟨lt_of_le_of_ne a fun e => h3 (by rw [← e]; ring), lt_of_le_of_ne b
    fun e => h1 (by rw [← e]; ring), lt_of_le_of_ne c fun e => h2 (by
      rw [show 1 - coA s z - coB s z = 0 by linarith]; ring)⟩

section Surf

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

variable (Z s) in
/-- Directions in which the circle point of `p` is on the front `{f = u}` in the open triangle. -/
def frontP (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N
    × Fin N × Fin N)
    (u : ℝ)
    (p : ℂ × ℝ) : Set ℝ :=
  {θ | p.1 + p.2 * dir θ ∈ Topen s ∧ Fcl Z s S W hW oW T (p.1 + p.2 * dir θ) = u}

/-- What a point of a piece knows. -/
theorem mem_piece {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N} {u : ℝ}
    {i : PIdx S.M} {z : ℂ} (h : z ∈ piece Z s S W hW oW T u i) :
    GoodP Z s S T i ∧ NDp s S.k i ∧ z ∈ Kp s S.k i ∧ ‖z - lp s S.k i.2.1‖ ≤ u - fW Z s S W hW oW
        (S.Y i.1) := by
  classical
  unfold piece at h
  split_ifs at h with hg
  · obtain ⟨h1, h2⟩ := h
    rw [Metric.mem_closedBall, dist_eq_norm] at h2
    exact ⟨hg.1, hg.2, h1, h2⟩
  · exact absurd h (notMem_empty z)

/-- The only disc of a nonempty piece is its own. -/
theorem disc_pieceC {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N} {u : ℝ}
    {i : PIdx S.M} (hg : GoodP Z s S T i ∧ NDp s S.k i ∧ 0 < u - fW Z s S W hW oW (S.Y i.1)) {c :
        ℂ} {r : ℝ} :
    Cst.disc c r ∈ pieceC Z s S W hW oW T u i ↔ (c, r) = (lp s S.k i.2.1, u - fW Z s S W hW oW (S.Y
        i.1)) :=
        by
  classical
  unfold pieceC
  rw [if_pos hg]
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · cases h; rfl
    rcases Finset.mem_union.mp h with h | h
    · simp [tclC, halfX] at h
    · obtain ⟨e, -, h⟩ := Finset.mem_biUnion.mp h
      simp [shC, halfX] at h
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Finset.mem_insert_self _ _

include hZ hinj hpos hN hs

/-- On the front, a piece containing the point has the point on its own circle. -/
theorem front_on_circle {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M →
    NNReal} {T : Fin N ×
    Fin N × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {i : PIdx S.M} {z : ℂ}
    (hz : z ∈ piece Z s S W hW oW T u i) (hf : Fcl Z s S W hW oW T z = u) :
    GoodP Z s S T i ∧ NDp s S.k i ∧ 0 < u - fW Z s S W hW oW (S.Y i.1) ∧
      ‖z - lp s S.k i.2.1‖ = u - fW Z s S W hW oW (S.Y i.1) := by
  obtain ⟨hg, hnd, hK, hb⟩ := mem_piece hz
  have hzT : z ∈ Tcl s := hK.1
  have h1 := hg z hK
  have h2 := fW_le hZ hinj hpos hN hs S W hW oW (S.unit hZ i.1) (ptT_unit hZ hinj hpos hN hT hzT)
  have h3 : Fcl Z s S W hW oW T z = fW Z s S W hW oW (ptT Z T (coA s z) (coB s z)) := rfl
  have heq : ‖z - lp s S.k i.2.1‖ = u - fW Z s S W hW oW (S.Y i.1) := by linarith
  refine ⟨hg, hnd, lt_of_le_of_ne (heq ▸ norm_nonneg _) (Ne.symm (sub_ne_zero.mpr (hu i.1))),
    heq⟩

/-- **τ on the front.** For almost every `θ`, `τ(ℓ_p(θ), θ)` is the indicator of `frontP p`. -/
theorem tau_front (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {p : ℂ × ℝ}
    (hp : p ∈ circC Z s S W hW oW T u) :
    ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))),
      (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ (p.1 + p.2 * dir θ) : ℝ) =
        (frontP Z s S W hW oW T u p).indicator 1 θ := by
  classical
  have hr : 0 < p.2 := ok_allC hs S W hW oW T u _ (mem_circC.mp hp)
  set G := allC Z s S W hW oW T u
  set P := fixC Z s S W hW oW T u
  set C := circC Z s S W hW oW T u
  -- generic directions
  have hgood := ae_goodDir G (ok_allC hs S W hW oW T u) P C (circC_ne hs)
  have hcor := cross_flatPos_corners hs
  have hc := ne_of_cross_ne hcor
  have hl1 := circle_ae_off_line p.1 hr hc.1
  have hl2 := circle_ae_off_line p.1 hr hc.2.2
  have hl3 := circle_ae_off_line p.1 hr (Ne.symm hc.2.1)
  have hgen : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), Gen s S.k (u + 1) (p.1 + p.2 * dir θ) := by
    have : ∀ a ∈ (pts s S.k (u + 1) ×ˢ pts s S.k (u + 1)).filter (fun a => lp s S.k a.1 ≠ lp s S.k
        a.2),
        ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))),
          cross (lp s S.k a.1) (lp s S.k a.2) (p.1 + p.2 * dir θ) ≠ 0 :=
      fun a ha => circle_ae_off_line p.1 hr (Finset.mem_filter.mp ha).2
    filter_upwards [(Filter.eventually_all_finset _).mpr this] with θ h
    intro a ha b hb hab
    exact h (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩)
  filter_upwards [hgood, hl1, hl2, hl3, hgen] with θ hθ h1 h2 h3 hg
  set x := p.1 + p.2 * dir θ with hx
  have hK : (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) =
      fun i => interC (pieceC Z s S W hW oW T u i.1) :=
    funext fun i => piece_eq_interC hs S W hW oW T hu i.1
  have htau := tau_circle (ok_allC hs S W hW oW T u) (fun i : PI S.M s S.k u => pieceC Z s S W hW
      oW T u i.1)
    (pieceC_sub S W hW oW T u) (Xset_sub_fixC S W hW oW T u) (fun c r h => mem_circC.mpr h) hθ hp
  rw [hK, htau]
  simp_rw [← piece_eq_interC hs S W hW oW T hu]
  have hxs : ‖x - p.1‖ = p.2 := norm_circle_sub p.1 hr θ
  have hxP : x ∉ P := fun h => hθ.2.2.1 p hp x h rfl
  -- the key equivalence
  have key : ((∃ i : PI S.M s S.k u, x ∈ piece Z s S W hW oW T u i.1) ∧
      ∀ i : PI S.M s S.k u, x ∈ piece Z s S W hW oW T u i.1 → Cst.disc p.1 p.2 ∈ pieceC Z s S W hW
          oW T u
          i.1) ↔
      θ ∈ frontP Z s S W hW oW T u p := by
    constructor
    · rintro ⟨⟨i₀, hi₀⟩, hall⟩
      obtain ⟨-, -, hK0, -⟩ := mem_piece hi₀
      have hxT : x ∈ Tcl s := hK0.1
      have hxo : x ∈ Topen s := mem_Topen_of_off hs hxT h1 h2 h3
      have hle := (piece_sub hZ hinj hpos hN hs S W hW oW hT u i₀.1 hi₀).2
      refine ⟨hxo, le_antisymm hle ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨i, hi, hgi, hndi, hKi, hvi⟩ :=
        gen_value hZ hinj hpos hN hs S W hW oW hT hxo hg (by linarith)
      have hrpos : 0 < u - fW Z s S W hW oW (S.Y i.1) := by
          linarith [norm_nonneg (x - lp s S.k i.2.1)]
      have hxi : x ∈ piece Z s S W hW oW T u i := by
        unfold piece
        rw [if_pos ⟨hgi, hndi⟩]
        refine ⟨hKi, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith
      have hd := hall ⟨i, hi⟩ hxi
      have hpe := (disc_pieceC ⟨hgi, hndi, hrpos⟩).mp hd
      obtain ⟨e1, e2⟩ := Prod.mk.inj hpe
      rw [← e1, hxs] at hvi
      have hlt' : Fcl Z s S W hW oW T x < u := hlt
      linarith
    · rintro ⟨hxo, hfx⟩
      have hxT := Topen_sub_Tcl s hxo
      have hU := (sublevel_eq_pieces hZ hinj hpos hN hs S W hW oW hT u).subset
        (show x ∈ {z | z ∈ Tcl s ∧ Fcl Z s S W hW oW T z ≤ u} from ⟨hxT, hfx.le⟩)
      obtain ⟨i₀, hi₀, hx₀⟩ := mem_iUnion₂.mp hU
      refine ⟨⟨⟨i₀, hi₀⟩, hx₀⟩, fun i hi => ?_⟩
      obtain ⟨hgi, hndi, hri, hci⟩ := front_on_circle hZ hinj hpos hN hs hT hu hi hfx
      have hd := (disc_pieceC (u := u) (W := W) (hW := hW) (oW := oW) (T := T) ⟨hgi, hndi,
          hri⟩).mpr rfl
      have hdG : Cst.disc (lp s S.k i.1.2.1) (u - fW Z s S W hW oW (S.Y i.1.1)) ∈ G :=
        pieceC_sub S W hW oW T u i hd
      by_cases hpe : (lp s S.k i.1.2.1, u - fW Z s S W hW oW (S.Y i.1.1)) = p
      · rw [← hpe]; exact hd
      · exfalso
        apply hxP
        apply Xset_sub_fixC S W hW oW T u
        refine ⟨_, hdG, Cst.disc p.1 p.2, mem_circC.mp hp, finite_sphere_sphere hpe, ?_, ?_⟩
        · show x ∈ Metric.sphere _ _
          rw [mem_sphere_iff_norm]; exact hci
        · show x ∈ Metric.sphere _ _
          rw [mem_sphere_iff_norm]; exact hxs
  by_cases hf : θ ∈ frontP Z s S W hW oW T u p
  · obtain ⟨hex, hall⟩ := key.mpr hf
    rw [Set.indicator_of_mem hf, if_pos hex, if_neg]
    · simp
    · rintro ⟨i, hi, hni⟩
      exact hni (hall i hi)
  · rw [Set.indicator_of_notMem hf]
    by_cases hex : ∃ i : PI S.M s S.k u, x ∈ piece Z s S W hW oW T u i.1
    · have : ∃ i : PI S.M s S.k u, x ∈ piece Z s S W hW oW T u i.1 ∧
          Cst.disc p.1 p.2 ∉ pieceC Z s S W hW oW T u i.1 := by
        by_contra hc
        push Not at hc
        exact hf (key.mp ⟨hex, hc⟩)
      rw [if_pos hex, if_pos this]
      simp
    · rw [if_neg hex, if_neg fun h => hex (h.elim fun i hi => ⟨i, hi.1⟩)]
      simp

theorem measurableSet_frontP (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) {T : Fin
    N × Fin N × Fin N}
    (hT : T ∈ surfTri Z) (u : ℝ) (p : ℂ × ℝ) : MeasurableSet (frontP Z s S W hW oW T u p) := by
  have hℓ : Continuous fun θ : ℝ => p.1 + p.2 * dir θ :=
    continuous_const.add (continuous_const.mul continuous_dir)
  have hcl : IsClosed ((fun θ : ℝ => p.1 + p.2 * dir θ) ⁻¹' Tcl s ∩
      (fun θ => Fcl Z s S W hW oW T (p.1 + p.2 * dir θ)) ⁻¹' {u}) :=
    ContinuousOn.preimage_isClosed_of_isClosed
      ((fcl_lip hZ hinj hpos hN hs S W hW oW hT).continuousOn.comp hℓ.continuousOn fun _ h => h)
      ((isCompact_Tcl hs).isClosed.preimage hℓ) isClosed_singleton
  have e : frontP Z s S W hW oW T u p = (fun θ : ℝ => p.1 + p.2 * dir θ) ⁻¹' Topen s ∩
      ((fun θ : ℝ => p.1 + p.2 * dir θ) ⁻¹' Tcl s ∩
        (fun θ => Fcl Z s S W hW oW T (p.1 + p.2 * dir θ)) ⁻¹' {u}) := by
    ext θ
    simp only [frontP, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun h => ⟨h.1, Topen_sub_Tcl s h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [e]
  exact ((isOpen_Topen s).preimage hℓ).measurableSet.inter hcl.measurableSet

/-- **(c3) The front.** `∫_0^{2π} τ(ℓ_p(θ), θ) dθ = |frontP p ∩ (0, 2π]|`. -/
theorem integral_tau_front (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) {T : Fin N
    × Fin N × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {p : ℂ × ℝ}
    (hp : p ∈ circC Z s S W hW oW T u) :
    ∫ θ in Ioc 0 (2 * π),
        (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ (p.1 + p.2 * dir θ) : ℝ) =
      volume.real (frontP Z s S W hW oW T u p ∩ Ioc 0 (2 * π)) := by
  rw [integral_congr_ae (tau_front hZ hinj hpos hN hs S W hW oW hT hu hp),
    integral_indicator_one (measurableSet_frontP hZ hinj hpos hN hs S W hW oW hT u p),
    measureReal_restrict_apply (measurableSet_frontP hZ hinj hpos hN hs S W hW oW hT u p)]

end Surf

end RouteAGL
end RSZ
