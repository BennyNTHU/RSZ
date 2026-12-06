import Mathlib
import RouteA.Fiala.Glue

/-!
# Route A, item 8, M6 brick (f), (f1): ray monotonicity


Rays of the front die but are never born inside the open chart triangle: if the circle point of
`(c, d)` at level `v` is on the front `{f = v}` in `T°`, and the point of the same ray at a lower
level `u` is also in `T°`, then it is on the front `{f = u}` — except for finitely many
directions.

* `finite_circle_line`, `finite_circle_circle`: finitely many directions of a circle on a line or
  on another circle.
* `Kp_mem_nhds`: a generic point of a piece set is interior to it.
* `seg_norm_eq`: equality in the triangle inequality along a ray.
* `ray_mono`: **ray monotonicity**.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec
open scoped RealInnerProductSpace

/-! ### Planar finiteness and a triangle equality -/

section Planar

/-- A circle meets a line in finitely many directions. -/
theorem finite_circle_line (c : ℂ) {r : ℝ} (hr : 0 < r) {u v : ℂ} (huv : u ≠ v) :
    {θ | θ ∈ Ioc 0 (2 * π) ∧ cross u v (c + r * dir θ) = 0}.Finite := by
  have hfin := finite_line_sphere (nv_ne huv) (dotp (nv u v) u) c r
  refine (Set.Finite.biUnion hfin fun y _ => finite_dir_eq ((y - c) / r)).subset ?_
  rintro θ ⟨hθ, h⟩
  refine mem_biUnion (x := c + r * dir θ) ⟨?_, ?_⟩ ⟨hθ, ?_⟩
  · show dotp (nv u v) (c + r * dir θ) = dotp (nv u v) u
    rw [cross_eq_dotp] at h; linarith
  · rw [mem_sphere_iff_norm]; exact norm_circle_sub c hr θ
  · have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [eq_div_iff h0]; ring

/-- Two distinct circles meet in finitely many directions. -/
theorem finite_circle_circle (c : ℂ) {r : ℝ} (hr : 0 < r) (c' : ℂ) (r' : ℝ)
    (hne : (c, r) ≠ (c', r')) :
    {θ | θ ∈ Ioc 0 (2 * π) ∧ ‖c + r * dir θ - c'‖ = r'}.Finite := by
  by_cases hc : c = c'
  · subst hc
    have hr' : r ≠ r' := fun h => hne (by rw [h])
    refine Set.finite_empty.subset ?_
    rintro θ ⟨-, h⟩
    rw [norm_circle_sub c hr θ] at h
    exact hr' h
  · have hn : (2 : ℂ) * (c' - c) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hc))
    have hfin := finite_line_sphere hn (r ^ 2 - r' ^ 2 + (‖c'‖ ^ 2 - ‖c‖ ^ 2)) c r
    refine (Set.Finite.biUnion hfin fun y _ => finite_dir_eq ((y - c) / r)).subset ?_
    rintro θ ⟨hθ, h⟩
    refine mem_biUnion (x := c + r * dir θ) ⟨?_, ?_⟩ ⟨hθ, ?_⟩
    · have e1 : ‖c + r * dir θ - c‖ ^ 2 = r ^ 2 := by rw [norm_circle_sub c hr θ]
      have e2 : ‖c + r * dir θ - c'‖ ^ 2 = r' ^ 2 := by rw [h]
      rw [nsq] at e1 e2
      show dotp (2 * (c' - c)) (c + r * dir θ) = r ^ 2 - r' ^ 2 + (‖c'‖ ^ 2 - ‖c‖ ^ 2)
      rw [nsq, nsq]
      simp only [dotp, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat] at e1 e2 ⊢
      linear_combination e1 - e2
    · rw [mem_sphere_iff_norm]; exact norm_circle_sub c hr θ
    · have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [eq_div_iff h0]; ring

/-- **Equality in the triangle inequality along a ray.** If `‖a‖ = ρ`, `‖e‖ = 1`, `t > 0` and
`‖t e + a‖ ≥ t + ρ`, then `a = ρ e`. -/
theorem seg_norm_eq {a e : ℂ} {t ρ : ℝ} (he : ‖e‖ = 1) (ht : 0 < t) (hρ : 0 ≤ ρ) (ha : ‖a‖ = ρ)
    (h : t + ρ ≤ ‖(t : ℂ) * e + a‖) : a = (ρ : ℂ) * e := by
  have hsq : (t + ρ) ^ 2 ≤ ‖(t : ℂ) * e + a‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have he2 : e.re ^ 2 + e.im ^ 2 = 1 := by rw [← nsq, he]; norm_num
  have ha2 : a.re ^ 2 + a.im ^ 2 = ρ ^ 2 := by rw [← nsq, ha]
  rw [nsq] at hsq
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hsq
  have hexp : (t * e.re + a.re) ^ 2 + (t * e.im + a.im) ^ 2 =
      t ^ 2 * (e.re ^ 2 + e.im ^ 2) + 2 * t * (e.re * a.re + e.im * a.im) +
        (a.re ^ 2 + a.im ^ 2) := by ring
  rw [hexp, he2, ha2] at hsq
  have hdot : ρ ≤ e.re * a.re + e.im * a.im := by
    have h2 : 2 * t * ρ ≤ 2 * t * (e.re * a.re + e.im * a.im) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hz : (a.re - ρ * e.re) ^ 2 + (a.im - ρ * e.im) ^ 2 ≤ 0 := by
    have hexp2 : (a.re - ρ * e.re) ^ 2 + (a.im - ρ * e.im) ^ 2 =
        (a.re ^ 2 + a.im ^ 2) - 2 * ρ * (e.re * a.re + e.im * a.im) +
          ρ ^ 2 * (e.re ^ 2 + e.im ^ 2) := by ring
    rw [hexp2, he2, ha2]
    nlinarith [mul_le_mul_of_nonneg_left hdot hρ]
  have h1 : a.re - ρ * e.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by
    nlinarith [sq_nonneg (a.re - ρ * e.re), sq_nonneg (a.im - ρ * e.im)])
  have h2 : a.im - ρ * e.im = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by
    nlinarith [sq_nonneg (a.re - ρ * e.re), sq_nonneg (a.im - ρ * e.im)])
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    linarith

/-- Segments of the open chart triangle stay in it. -/
theorem Topen_seg {s : ℝ} {y₁ y₂ : ℂ} (h₁ : y₁ ∈ Topen s) (h₂ : y₂ ∈ Topen s) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : y₁ + (l : ℂ) * (y₂ - y₁) ∈ Topen s := by
  obtain ⟨a1, b1, c1⟩ := h₁
  obtain ⟨a2, b2, c2⟩ := h₂
  have hm := sub_nonneg.mpr hl1
  rcases hl0.eq_or_lt with rfl | hl
  · rw [Complex.ofReal_zero, zero_mul, add_zero]; exact ⟨a1, b1, c1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [coA_line]; nlinarith [mul_pos hl a2, mul_nonneg hm a1.le]
  · rw [coB_line]; nlinarith [mul_pos hl b2, mul_nonneg hm b1.le]
  · rw [coA_line, coB_line]
    nlinarith [mul_pos hl (show 0 < 1 - coA s y₂ - coB s y₂ by linarith),
      mul_nonneg hm (show 0 ≤ 1 - coA s y₁ - coB s y₁ by linarith)]

end Planar

/-! ### Generic points are interior to their piece sets -/

section Surf

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

omit hs in
theorem cross_ne_of_gen {S : Src Z} {R : ℝ} {z : ℂ} (hg : Gen s S.k R z) {L : ℂ × ℂ} (hL : L ∈
    Lines s S.k R) :
    cross L.1 L.2 z ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := mem_Lines.mp hL
  obtain ⟨p, hp, e1⟩ := Finset.mem_image.mp h1
  obtain ⟨q, hq, e2⟩ := Finset.mem_image.mp h2
  rw [← e1, ← e2] at h3 ⊢
  exact hg p hp q hq h3

include hs in
/-- **A generic point of a piece set is interior to it.** -/
theorem Kp_mem_nhds {S : Src Z} {R : ℝ} {i : PIdx S.M} (hi : i ∈ pidx S.M s S.k R) (hnd : NDp s S.k
    i) {z : ℂ}
    (hz : z ∈ Kp s S.k i) (hzo : z ∈ Topen s) (hg : Gen s S.k R z) : Kp s S.k i ∈ nhds z := by
  classical
  set F := i.2.2.biUnion fun e => shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2) with hFdef
  have hint : ∀ c ∈ F, z ∈ c.int := by
    intro c hc
    have hc' : c ∈ tclC s ∪ F := Finset.mem_union_right _ hc
    have hzc := Kp_sub_half hs hnd hc' hz
    obtain ⟨L, hL, σ, hσ, rfl⟩ := half_struct hs hi hnd hc'
    refine Cst.mem_int _ hzc fun hb => ?_
    have hb' : dotp ((σ : ℂ) * nv L.1 L.2) z = σ * dotp (nv L.1 L.2) L.1 := hb
    have h := dotp_halfX_sub L.1 L.2 z σ
    rw [hb', sub_self] at h
    rcases mul_eq_zero.mp h.symm with h | h
    · exact hσ h
    · exact cross_ne_of_gen hg hL h
  have hO : IsOpen (Topen s ∩ ⋂ c ∈ F, c.int) :=
    (isOpen_Topen s).inter (isOpen_biInter_finset fun c _ => c.isOpen_int)
  refine Filter.mem_of_superset (hO.mem_nhds ⟨hzo, mem_iInter₂.mpr hint⟩) ?_
  rintro x ⟨hx1, hx2⟩
  refine ⟨Topen_sub_Tcl s hx1, mem_iInter₂.mpr fun e he => ?_⟩
  rw [← interC_shC (hnd e he)]
  refine mem_iInter₂.mpr fun c hc => Cst.int_sub_set c (mem_iInter₂.mp hx2 c ?_)
  exact Finset.mem_biUnion.mpr ⟨e, he, hc⟩

/-! ### Ray monotonicity -/

include hZ hinj hpos hN hs

/-- **(f1) Ray monotonicity.** For `d < u < v`, except for finitely many directions `θ`: if the
point of `(c, d)` at level `v` is on the front `{f = v}` in `T°` and the point of the same ray at
level `u` is in `T°`, then that point is on the front `{f = u}`. -/
theorem ray_mono (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) (c : ℂ) {d u v : ℝ} (hdu : d < u) (huv : u < v) :
    {θ | θ ∈ Ioc 0 (2 * π) ∧ c + ((v - d : ℝ) : ℂ) * dir θ ∈ Topen s ∧
      Fcl Z s S W hW oW T (c + ((v - d : ℝ) : ℂ) * dir θ) = v ∧
      c + ((u - d : ℝ) : ℂ) * dir θ ∈ Topen s ∧
      Fcl Z s S W hW oW T (c + ((u - d : ℝ) : ℂ) * dir θ) ≠ u}.Finite := by
  classical
  set R := v + 2 with hRdef
  set r := v - d with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  let P := (pts s S.k R ×ˢ pts s S.k R).filter fun pq => lp s S.k pq.1 ≠ lp s S.k pq.2
  have hB1 : {θ | θ ∈ Ioc 0 (2 * π) ∧ ¬ Gen s S.k R (c + (r : ℂ) * dir θ)}.Finite := by
    refine (Set.Finite.biUnion P.finite_toSet fun pq hpq =>
      finite_circle_line c hr (Finset.mem_filter.mp hpq).2).subset ?_
    rintro θ ⟨hθ, hng⟩
    simp only [Gen, not_forall, not_not] at hng
    obtain ⟨p, hp, q, hq, hpq, h⟩ := hng
    rw [mem_iUnion₂]
    exact ⟨(p, q), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩), hθ, h⟩
  let Q := (pidx S.M s S.k R).filter fun i => (lp s S.k i.2.1, fW Z s S W hW oW (S.Y i.1)) ≠ (c, d)
  have hB2 : {θ | θ ∈ Ioc 0 (2 * π) ∧ ∃ i ∈ Q,
      ‖c + (r : ℂ) * dir θ - lp s S.k i.2.1‖ = v - fW Z s S W hW oW (S.Y i.1)}.Finite := by
    refine (Set.Finite.biUnion Q.finite_toSet fun i hi => finite_circle_circle c hr
      (lp s S.k i.2.1) (v - fW Z s S W hW oW (S.Y i.1)) ?_).subset ?_
    · intro h
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      refine (Finset.mem_filter.mp hi).2 ?_
      rw [← e1, show fW Z s S W hW oW (S.Y i.1) = d by rw [hrdef] at e2; linarith]
    · rintro θ ⟨hθ, i, hi, h⟩
      rw [mem_iUnion₂]
      exact ⟨i, hi, hθ, h⟩
  let A := Finset.univ.filter fun a : Fin S.M => c ≠ triPos Z s T (S.Y a)
  have hB3 : {θ | θ ∈ Ioc 0 (2 * π) ∧ ∃ a ∈ A,
      cross c (triPos Z s T (S.Y a)) (c + (r : ℂ) * dir θ) = 0}.Finite := by
    refine (Set.Finite.biUnion A.finite_toSet fun a ha =>
      finite_circle_line c hr (Finset.mem_filter.mp ha).2).subset ?_
    rintro θ ⟨hθ, a, ha, h⟩
    rw [mem_iUnion₂]
    exact ⟨a, ha, hθ, h⟩
  refine ((hB1.union hB2).union hB3).subset ?_
  rintro θ ⟨hθ, hzT, hzv, hxT, hxu⟩
  by_contra hnot
  rw [mem_union, mem_union] at hnot
  push Not at hnot
  obtain ⟨hnot, hn3⟩ := hnot
  set e := dir θ with hedef
  set z := c + (r : ℂ) * e with hzdef
  have he : ‖e‖ = 1 := norm_dir θ
  -- no source of `T` lies on the ray
  have hsrc : ∀ a, ∀ t : ℝ, 0 < t → triPos Z s T (S.Y a) ≠ c + (t : ℂ) * e := by
    intro a t ht heq
    by_cases hca : c = triPos Z s T (S.Y a)
    · have : (t : ℂ) * e = 0 := by rw [← hca] at heq; linear_combination -heq
      rcases mul_eq_zero.mp this with h | h
      · exact ht.ne' (by exact_mod_cast h)
      · rw [h, norm_zero] at he; exact zero_ne_one he
    · refine hn3 ⟨hθ, a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩, ?_⟩
      rw [heq]
      simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, add_sub_cancel_left]
      ring
  have hgen : Gen s S.k R z := by
    by_contra h
    exact hnot.1 ⟨hθ, h⟩
  have hcand : ∀ i ∈ Q, ‖z - lp s S.k i.2.1‖ ≠ v - fW Z s S W hW oW (S.Y i.1) :=
    fun i hi h => hnot.2 ⟨hθ, i, hi, h⟩
  have hlip := fcl_lip hZ hinj hpos hN hs S W hW oW hT
  have hdist : ∀ x ∈ Tcl s, ∀ y ∈ Tcl s,
      Fcl Z s S W hW oW T x - Fcl Z s S W hW oW T y ≤ ‖x - y‖ := by
    intro x hx y hy
    have := hlip.dist_le_mul x hx y hy
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this
    linarith [(abs_le.mp this).2]
  -- the good piece at the generic point `z`
  obtain ⟨i, hi, hg, hnd, hzK, hle⟩ := gen_value hZ hinj hpos hN hs S W hW oW hT hzT hgen
    (by rw [hzv]; linarith)
  have hge : Fcl Z s S W hW oW T z ≤ fW Z s S W hW oW (S.Y i.1) + ‖z - lp s S.k i.2.1‖ := by
    have h1 := hg z hzK
    have h2 := fW_le hZ hinj hpos hN hs S W hW oW (S.unit hZ i.1)
      (ptT_unit hZ hinj hpos hN hT (Topen_sub_Tcl s hzT))
    unfold Fcl; linarith
  have hcd : (lp s S.k i.2.1, fW Z s S W hW oW (S.Y i.1)) = (c, d) := by
    by_contra hne
    exact hcand i (Finset.mem_filter.mpr ⟨hi, hne⟩) (by linarith)
  obtain ⟨hc, hd⟩ := Prod.mk.inj hcd
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Kp_mem_nhds hs hi hnd hzK hzT hgen)
  have hnorm : ∀ t : ℝ, ‖z - (t : ℂ) * e - c‖ = |r - t| := by
    intro t
    rw [hzdef, show c + (r : ℂ) * e - (t : ℂ) * e - c = ((r - t : ℝ) : ℂ) * e by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]
  have hstep0 : ∀ t, 0 ≤ t → t < ε → t ≤ r → Fcl Z s S W hW oW T (z - (t : ℂ) * e) ≤ v - t := by
    intro t ht0 htε htr
    have hK : z - (t : ℂ) * e ∈ Kp s S.k i := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, he, mul_one]
      exact htε)
    have hmem : z - (t : ℂ) * e ∈ piece Z s S W hW oW T (v - t) i := by
      unfold piece
      rw [if_pos ⟨hg, hnd⟩]
      refine ⟨hK, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, hc, hd, hnorm, abs_of_nonneg (by linarith)]
      rw [hrdef]; linarith
    exact (piece_sub hZ hinj hpos hN hs S W hW oW hT (v - t) i hmem).2
  -- the segment from `z` to the `u`-point
  set T₀ := v - u with hT₀
  have hT₀pos : 0 < T₀ := by rw [hT₀]; linarith
  have hT₀r : T₀ < r := by rw [hT₀, hrdef]; linarith
  have hxdef : c + ((u - d : ℝ) : ℂ) * e = z - (T₀ : ℂ) * e := by
    rw [hzdef, hT₀, hrdef]; push_cast; ring
  rw [hxdef] at hxT hxu
  have hseg : ∀ t ∈ Icc 0 T₀, z - (t : ℂ) * e ∈ Topen s := by
    intro t ht
    have := Topen_seg hzT hxT (l := t / T₀) (div_nonneg ht.1 hT₀pos.le)
      ((div_le_one hT₀pos).mpr ht.2)
    convert this using 1
    have : (T₀ : ℂ) ≠ 0 := by exact_mod_cast hT₀pos.ne'
    push_cast
    field_simp
    ring
  set St := {t | t ∈ Icc 0 T₀ ∧ Fcl Z s S W hW oW T (z - (t : ℂ) * e) ≤ v - t} with hSdef
  have hcont : ContinuousOn (fun t : ℝ => Fcl Z s S W hW oW T (z - (t : ℂ) * e) - (v - t))
      (Icc 0 T₀) := by
    refine ContinuousOn.sub ?_ (continuousOn_const.sub continuousOn_id)
    exact hlip.continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => z - (t : ℂ) * e).continuousOn
      fun t ht => Topen_sub_Tcl s (hseg t ht)
  have hScl : IsClosed St := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
    convert this using 1
    ext t
    simp only [hSdef, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  have hS0 : (0 : ℝ) ∈ St := ⟨⟨le_rfl, hT₀pos.le⟩, by simp [hzv]⟩
  have hSbdd : BddAbove St := ⟨T₀, fun t ht => ht.1.2⟩
  set t₁ := sSup St with ht₁def
  have ht₁S : t₁ ∈ St := hScl.csSup_mem ⟨0, hS0⟩ hSbdd
  have ht₁T : t₁ = T₀ := by
    by_contra hne
    have hlt : t₁ < T₀ := lt_of_le_of_ne ht₁S.1.2 hne
    rcases ht₁S.1.1.eq_or_lt with h0 | hpos'
    · -- start of the ray: the piece
      set t' := min (ε / 2) T₀ with ht'
      have ht'0 : 0 < t' := lt_min (by linarith) hT₀pos
      have ht'S : t' ∈ St := ⟨⟨ht'0.le, min_le_right _ _⟩,
        hstep0 t' ht'0.le (lt_of_le_of_lt (min_le_left _ _) (by linarith))
          ((min_le_right _ _).trans hT₀r.le)⟩
      have := le_csSup hSbdd ht'S
      rw [← ht₁def, ← h0] at this
      linarith
    · -- inside the ray: the inner ball
      set p := z - (t₁ : ℂ) * e with hpdef
      have hp : p ∈ Topen s := hseg t₁ ht₁S.1
      have hD : 0 < inrad s (coA s p) (coB s p) := by
        obtain ⟨h1, h2, h3⟩ := hp
        have : 0 < min (coA s p) (min (coB s p) (1 - coA s p - coB s p)) :=
          lt_min h1 (lt_min h2 (by linarith))
        rw [inrad]; positivity
      have hne : (Finset.univ : Finset (Fin S.M)).Nonempty :=
        ⟨(S.hasZ T.1).choose, Finset.mem_univ _⟩
      set g : Fin S.M → ℝ := fun a =>
        if S.Y a ∈ region Z T then ‖triPos Z s T (S.Y a) - p‖ else 1 with hg
      have hgpos : ∀ a, 0 < g a := by
        intro a
        simp only [hg]
        split_ifs
        · refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
          have := hsrc a (r - t₁) (by linarith)
          rwa [hpdef, hzdef, show c + (r : ℂ) * e - (t₁ : ℂ) * e = c + ((r - t₁ : ℝ) : ℂ) * e by
            push_cast; ring]
        · exact one_pos
      set δ := Finset.univ.inf' hne g with hδ
      have hδ0 : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun a _ => hgpos a
      set ρ := min (min (inrad s (coA s p) (coB s p) / 2) (T₀ - t₁)) δ with hρdef
      have hρ : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) hδ0
      have hρD : ρ < inrad s (coA s p) (coB s p) :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
      have hρS : ∀ a a' b', OnTri Z T (S.Y a) a' b' → ρ ≤ ‖flatPos s a' b' - p‖ := by
        intro a a' b' h'
        have h1 : δ ≤ g a := Finset.inf'_le _ (Finset.mem_univ a)
        have h2 : g a = ‖flatPos s a' b' - p‖ := by
          simp only [hg, triPos_eq hZ hinj hpos hN hT h']
          exact if_pos ⟨a', b', h'⟩
        have : ρ ≤ δ := min_le_right _ _
        linarith
      obtain ⟨w, hwp, hwT, hFw⟩ := inner_ball hZ hinj hpos hN hs S W hW oW hT hp hρ hρD hρS
      have hFp := ht₁S.2
      have hlz := hdist z (Topen_sub_Tcl s hzT) w (Topen_sub_Tcl s hwT)
      have hzw : t₁ + ρ ≤ ‖(t₁ : ℂ) * e + (p - w)‖ := by
        rw [show (t₁ : ℂ) * e + (p - w) = z - w by rw [hpdef]; ring]
        linarith
      have hpw : ‖p - w‖ = ρ := by rw [norm_sub_rev]; exact hwp
      have hw := seg_norm_eq he hpos' hρ.le hpw hzw
      have hwe : w = z - ((t₁ + ρ : ℝ) : ℂ) * e := by
        have : w = p - (ρ : ℂ) * e := by rw [← hw]; ring
        rw [this, hpdef]; push_cast; ring
      have hnS : t₁ + ρ ∈ St := by
        have hρle : ρ ≤ T₀ - t₁ := (min_le_left _ _).trans (min_le_right _ _)
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [← hwe]
        linarith
      have := le_csSup hSbdd hnS
      rw [← ht₁def] at this
      linarith
  have hFx : Fcl Z s S W hW oW T (z - (T₀ : ℂ) * e) ≤ u := by
    have := ht₁S.2
    rw [ht₁T] at this
    rw [hT₀] at this ⊢
    linarith
  have hFx' : u ≤ Fcl Z s S W hW oW T (z - (T₀ : ℂ) * e) := by
    have := hdist z (Topen_sub_Tcl s hzT) _ (Topen_sub_Tcl s hxT)
    rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT₀pos, he,
      mul_one, hzv, hT₀] at this
    linarith
  exact hxu (le_antisymm hFx hFx')

end Surf

end RouteAGL
end RSZ
