import Mathlib
import RouteA.Fiala.Dini

/-!
# Route A, item 8, M6 brick (f), (f4): no lens at the edges


At a generic level, the two edge angles `β₁, β₂` of an edge level point (seen from the two
triangles of its edge) satisfy `β₁ + β₂ ≤ π`:

* (i) `cos² β₁ = cos² β₂`: the two charts agree along the edge, so the tangential derivatives
  of the two local distance functions agree;
* (ii) `cos β₁ ≥ 0 ∨ cos β₂ ≥ 0`: otherwise `f` would have a strict valley along the edge,
  against the dynamic programming principle (a near-optimal chain leaves a small chart circle
  with `f ≤ u − ρ + ε`);
* (iii) `beta_sum_le`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory Filter Topology ChandlerSpec
open scoped RealInnerProductSpace ComplexConjugate

/-! ### Planar lemmas -/

section Planar

/-- An isometry of `ℂ` maps lines to lines at unit speed. -/
theorem iso_line {ψ : ℂ → ℂ} (hψ : ∀ x y, ‖ψ x - ψ y‖ = ‖x - y‖) (y E : ℂ) :
    ∃ w : ℂ, ‖w‖ = ‖E‖ ∧ ∀ t : ℝ, ψ (y + (t : ℂ) * E) = ψ y + (t : ℂ) * w := by
  have hi : Isometry ψ := Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, hψ]
  set A := hi.affineIsometryOfStrictConvexSpace
  have hA : ∀ z, A z = ψ z := fun z => by simp [A]
  refine ⟨A.linearIsometry E, A.linearIsometry.norm_map E, fun t => ?_⟩
  have := A.map_vadd y (t • E)
  rw [vadd_eq_add, vadd_eq_add, hA, hA, A.linearIsometry.map_smul, Complex.real_smul,
    Complex.real_smul] at this
  rw [add_comm y, this, add_comm]

/-- The derivative of `t ↦ ‖e + t w‖` at `0`. -/
theorem hasDerivAt_norm_line {e : ℂ} (he : e ≠ 0) (w : ℂ) :
    HasDerivAt (fun t : ℝ => ‖e + (t : ℂ) * w‖) (dotp e w / ‖e‖) 0 := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const w.re).const_add e.re).pow 2
  have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const w.im).const_add e.im).pow 2
  have hq0 : (e.re + id (0 : ℝ) * w.re) ^ 2 + (e.im + id (0 : ℝ) * w.im) ^ 2 ≠ 0 := by
    simpa using (nsq_pos_of_ne he).ne'
  have hs := (h1.add h2).sqrt hq0
  have heq : (fun t : ℝ => ‖e + (t : ℂ) * w‖) =
      fun t => √((e.re + id t * w.re) ^ 2 + (e.im + id t * w.im) ^ 2) := by
    funext t
    rw [← Real.sqrt_sq (norm_nonneg _), nsq]
    simp
  rw [heq]
  convert hs using 1
  · rfl
  have e0 : (e.re + id (0 : ℝ) * w.re) ^ 2 + (e.im + id (0 : ℝ) * w.im) ^ 2 = ‖e‖ ^ 2 := by
    rw [nsq]; simp
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [e0, Real.sqrt_sq (norm_nonneg _)]
  have hne : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  simp only [dotp, id, Nat.cast_ofNat]
  field_simp
  ring

/-- With `n ⊥ w`: `(e·n)² |w|² + (e·w)² |n|² = |e|² |n|² |w|²`. -/
theorem orth_id {e n w : ℂ} (h : dotp n w = 0) :
    dotp e n ^ 2 * ‖w‖ ^ 2 + dotp e w ^ 2 * ‖n‖ ^ 2 = ‖e‖ ^ 2 * ‖n‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [nsq, nsq, nsq]
  simp only [dotp] at h ⊢
  linear_combination ((n.re * w.re - n.im * w.im) * e.re ^ 2 -
    (n.re * w.re - n.im * w.im) * e.im ^ 2 + 2 * (n.re * w.im + n.im * w.re) * e.re * e.im) * h

theorem cos_sq_of_orth {e n w : ℂ} (he : e ≠ 0) (hn : n ≠ 0) (hw : w ≠ 0) (h : dotp n w = 0) :
    (dotp e n / (‖e‖ * ‖n‖)) ^ 2 = 1 - (dotp e w / ‖e‖) ^ 2 / ‖w‖ ^ 2 := by
  have i := orth_id (e := e) h
  have he' : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  have hn' : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  field_simp
  linear_combination i

/-- **(i)** Equal tangential derivatives give equal `cos²` of the edge angles. -/
theorem cos_sq_eq {e₁ e₂ n₁ n₂ w₁ w₂ : ℂ} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (hn₁ : n₁ ≠ 0)
    (hn₂ : n₂ ≠ 0) (hw₁ : w₁ ≠ 0) (hw : ‖w₁‖ = ‖w₂‖) (h₁ : dotp n₁ w₁ = 0)
    (h₂ : dotp n₂ w₂ = 0) (hd : dotp e₁ w₁ / ‖e₁‖ = dotp e₂ w₂ / ‖e₂‖) :
    (dotp e₁ n₁ / (‖e₁‖ * ‖n₁‖)) ^ 2 = (dotp e₂ n₂ / (‖e₂‖ * ‖n₂‖)) ^ 2 := by
  have hw₂ : w₂ ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; exact hw₁ (norm_eq_zero.mp hw)
  rw [cos_sq_of_orth he₁ hn₁ hw₁ h₁, cos_sq_of_orth he₂ hn₂ hw₂ h₂, hd, hw]

/-- **(iii)** Two angles in `(0, π)` with equal `cos²`, one with `cos ≥ 0`, add up to `≤ π`. -/
theorem beta_sum_le {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h1' : β₁ < π) (h2 : 0 < β₂) (h2' : β₂ < π)
    (hsq : cos β₁ ^ 2 = cos β₂ ^ 2) (hs : 0 ≤ cos β₁ ∨ 0 ≤ cos β₂) : β₁ + β₂ ≤ π := by
  have half : ∀ β, 0 < β → β < π → 0 ≤ cos β → β ≤ π / 2 := by
    intro β hb hb' hc
    by_contra h; push Not at h
    exact absurd hc (not_le.mpr (cos_neg_of_pi_div_two_lt_of_lt h (by linarith)))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
  · have hb : β₁ = β₂ := injOn_cos ⟨h1.le, h1'.le⟩ ⟨h2.le, h2'.le⟩ e
    subst hb
    rcases hs with hs | hs <;> linarith [half β₁ h1 h1' hs]
  · have : cos β₁ = cos (π - β₂) := by rw [cos_pi_sub, e]
    have hb : β₁ = π - β₂ :=
      injOn_cos ⟨h1.le, h1'.le⟩ ⟨by linarith, by linarith⟩ this
    linarith

/-- **The far-side gap.** If `e · n < 0` (the centre `c = y − e` lies beyond the line through `y`
with normal `n`), points `y + v` at distance `ρ < |e|` on the near side `v · n ≤ 0` keep a
definite gap: `|e + v| ≥ |e| − ρ + δ`. -/
theorem far_gap {e n : ℂ} {r ρ : ℝ} (hn : n ≠ 0) (he : ‖e‖ = r) (hen : dotp e n < 0)
    (hρ : 0 < ρ) (hρr : ρ < r) :
    ∃ δ > 0, ∀ v : ℂ, ‖v‖ = ρ → dotp n v ≤ 0 → r - ρ + δ ≤ ‖e + v‖ := by
  set m := ‖n‖ with hm
  have hm0 : 0 < m := norm_pos_iff.mpr hn
  have hr0 : 0 < r := hρ.trans hρr
  set K := |crs e n| with hK
  have hLe := dotp_sq_add_crs_sq e n
  rw [← nsq, ← nsq, he, ← hm] at hLe
  have hK2 : K ^ 2 = crs e n ^ 2 := sq_abs _
  have hK0 : 0 ≤ K := abs_nonneg _
  have hKlt : K < r * m := by
    have : K ^ 2 < (r * m) ^ 2 := by nlinarith [sq_pos_of_neg hen]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  set κ := K / m with hκ
  have hκ0 : 0 ≤ κ := div_nonneg hK0 hm0.le
  have hκr : κ < r := by rw [hκ, div_lt_iff₀ hm0]; exact hKlt
  refine ⟨ρ * (r - κ) / (2 * r), by have := sub_pos.mpr hκr; positivity, fun v hv hnv => ?_⟩
  have hLv := dotp_sq_add_crs_sq v n
  rw [← nsq, ← nsq, hv, ← hm] at hLv
  have hcv : |crs v n| ≤ ρ * m := by
    rw [← abs_of_pos (by positivity : 0 < ρ * m)]
    exact sq_le_sq.mp (by nlinarith [sq_nonneg (dotp v n)])
  have hbin : m ^ 2 * dotp e v = dotp e n * dotp v n + crs e n * crs v n := by
    rw [hm, nsq]; simp only [dotp, crs]; ring
  have hdvn : dotp v n = dotp n v := by simp only [dotp]; ring
  have h1 : 0 ≤ dotp e n * dotp v n := by rw [hdvn]; nlinarith
  have h2 : -(K * (ρ * m)) ≤ crs e n * crs v n := by
    have := abs_mul (crs e n) (crs v n)
    have h3 : |crs e n * crs v n| ≤ K * (ρ * m) := by
      rw [this]; exact mul_le_mul_of_nonneg_left hcv hK0
    linarith [neg_abs_le (crs e n * crs v n)]
  have hev : -(κ * ρ) ≤ dotp e v := by
    have : m ^ 2 * (-(κ * ρ)) ≤ m ^ 2 * dotp e v := by
      rw [hbin, hκ]; field_simp; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hsq : ‖e + v‖ ^ 2 = r ^ 2 + 2 * dotp e v + ρ ^ 2 := by
    rw [nsq, ← he, ← hv, nsq, nsq]; simp only [dotp, Complex.add_re, Complex.add_im]; ring
  have hδ : ρ * (r - κ) / (2 * r) ≤ ρ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set δ := ρ * (r - κ) / (2 * r) with hδdef
  have hδr : 2 * r * δ = ρ * (r - κ) := by rw [hδdef]; field_simp
  have hδ0 : 0 < δ := by have := sub_pos.mpr hκr; positivity
  by_contra hlt
  push Not at hlt
  have hpos : 0 ≤ ‖e + v‖ := norm_nonneg _
  have : ‖e + v‖ ^ 2 < (r - ρ + δ) ^ 2 := by nlinarith
  nlinarith

end Planar

/-! ### The two charts of an edge -/

section Charts

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

/-- A point of a placed triangle read in the chart of `T`. -/
theorem side_pt {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T t :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {ψ : ℂ → ℂ} (hψ : PermPlaced Z s T t ψ) {w : Space} {α β : ℝ}
    (hw : OnTri Z t w α β) :
    ψ (flatPos s α β) ∈ Tcl s ∧ Fcl Z s S W hW oW T (ψ (flatPos s α β)) = fW Z s S W hW oW w ∧
      ∀ a₁ b₁, OnTri Z T w a₁ b₁ → ψ (flatPos s α β) = flatPos s a₁ b₁ := by
  obtain ⟨a₀, b₀, h0, e⟩ := hψ.2.1 w α β hw
  rw [← e]
  refine ⟨flatPos_mem_Tcl hs h0.1 h0.2.1 h0.2.2.1, ?_, fun a₁ b₁ h1 => ?_⟩
  · simp only [Fcl, coA_flatPos hs.ne', coB_flatPos hs.ne']
    exact congrArg _ h0.2.2.2.symm
  · obtain ⟨e1, e2⟩ := surfTri_uniq hZ hinj hpos hN hT h0 h1
    rw [e1, e2]

omit hZ hinj hpos hN hs in
theorem cross_lineL (L : ℂ × ℂ) (y w : ℂ) (t : ℝ) :
    cross L.1 L.2 (y + (t : ℂ) * w) = cross L.1 L.2 y + t * dotp (nvL L) w := by
  simp only [cross, dotp, nvL, nv, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

omit hZ hinj hpos hN in
theorem dotp_sub_of_onL {L : ℂ × ℂ} (hL : L ∈ edgesT s) {y z : ℂ} (hyL : OnL L y)
    (hz : z ∈ Tcl s) : dotp (nvL L) (z - y) ≤ 0 := by
  have h1 := cross_nonpos_of_Tcl hs hz hL
  have h2 : cross L.1 L.2 y = 0 := hyL
  rw [cross_eq_dotp] at h1 h2
  have : dotp (nvL L) (z - y) = dotp (nv L.1 L.2) z - dotp (nv L.1 L.2) y := by
    simp only [dotp, nvL, Complex.sub_re, Complex.sub_im]; ring
  linarith

/-- **One side of the valley.** A point of the placed triangle `t` at chart distance `ρ` from the
edge point has `f ≥ u − ρ + δ`, when the centre lies beyond the edge. -/
theorem side_low {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T
    t : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {ψ : ℂ → ℂ} (hψ : PermPlaced Z s T t ψ) {F₀ y c : ℂ}
    {d u ρ δ η : ℝ} {L : ℂ × ℂ} (hy : ψ F₀ = y) (hL : L ∈ edgesT s) (hyL : OnL L y)
    (hmod : ∀ z, dist z y < η → z ∈ Tcl s → Fcl Z s S W hW oW T z = d + ‖z - c‖) (hρη : ρ < η)
    (hgap : ∀ v : ℂ, ‖v‖ = ρ → dotp (nvL L) v ≤ 0 → u - d - ρ + δ ≤ ‖y - c + v‖)
    {w : Space} {α β : ℝ} (hw : OnTri Z t w α β) (hwρ : ‖flatPos s α β - F₀‖ = ρ) :
    u - ρ + δ ≤ fW Z s S W hW oW w := by
  obtain ⟨hzT, hzf, -⟩ := side_pt hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hT hψ hw
  set z := ψ (flatPos s α β)
  have hzy : ‖z - y‖ = ρ := by rw [← hy, hψ.1]; exact hwρ
  have hm := hmod z (by rw [dist_eq_norm, hzy]; exact hρη) hzT
  have hg := hgap (z - y) hzy (dotp_sub_of_onL hs hL hyL hzT)
  rw [show y - c + (z - y) = z - c by ring] at hg
  linarith

/-- **(i) The tangential derivatives agree**, hence `cos² β₁ = cos² β₂`. -/
theorem edge_tan {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T1
    T2 : Fin N × Fin
    N × Fin N}
    (hT1 : T1 ∈ surfTri Z) (hT2 : T2 ∈ surfTri Z) {p q r k : Fin N} {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {ψ₁ ψ₂ : ℂ → ℂ} (hψ₁ : PermPlaced Z s T1 (p, q, r) ψ₁)
    (hψ₂ : PermPlaced Z s T2 (p, q, k) ψ₂) {y₁ y₂ c₁ c₂ : ℂ} {d₁ d₂ u : ℝ} {L₁ L₂ : ℂ × ℂ}
    (hy₁ : ψ₁ (flatPos s a 0) = y₁) (hy₂ : ψ₂ (flatPos s a 0) = y₂)
    (hL₁ : L₁ ∈ edgesT s) (hL₂ : L₂ ∈ edgesT s) (hyL₁ : OnL L₁ y₁) (hyL₂ : OnL L₂ y₂)
    (hr₁ : 0 < u - d₁) (hr₂ : 0 < u - d₂) (hd₁ : ‖y₁ - c₁‖ = u - d₁) (hd₂ : ‖y₂ - c₂‖ = u - d₂)
    (hm₁ : ∀ᶠ z in 𝓝 y₁, z ∈ Tcl s → Fcl Z s S W hW oW T1 z = d₁ + ‖z - c₁‖)
    (hm₂ : ∀ᶠ z in 𝓝 y₂, z ∈ Tcl s → Fcl Z s S W hW oW T2 z = d₂ + ‖z - c₂‖) :
    (dotp (y₁ - c₁) (nvL L₁) / (‖y₁ - c₁‖ * ‖nvL L₁‖)) ^ 2 =
      (dotp (y₂ - c₂) (nvL L₂) / (‖y₂ - c₂‖ * ‖nvL L₂‖)) ^ 2 := by
  obtain ⟨w₁, hw₁n, hw₁⟩ := iso_line hψ₁.1 (flatPos s a 0) (s : ℂ)
  obtain ⟨w₂, hw₂n, hw₂⟩ := iso_line hψ₂.1 (flatPos s a 0) (s : ℂ)
  have hF : ∀ t : ℝ, flatPos s (a + t) 0 = flatPos s a 0 + (t : ℂ) * (s : ℂ) := by
    intro t; rw [flatPos_real, flatPos_real]; push_cast; ring
  have hpt : ∀ t : ℝ, -a ≤ t → t ≤ 1 - a →
      y₁ + (t : ℂ) * w₁ ∈ Tcl s ∧ y₂ + (t : ℂ) * w₂ ∈ Tcl s ∧
        Fcl Z s S W hW oW T1 (y₁ + (t : ℂ) * w₁) = Fcl Z s S W hW oW T2 (y₂ + (t : ℂ) * w₂) := by
    intro t ht0 ht1
    have hxt : OnTri Z (p, q, r) (‖Bary Z (p, q, r) (a + t) 0‖⁻¹ • Bary Z (p, q, r) (a + t) 0)
        (a + t) 0 := ⟨by linarith, le_rfl, by linarith, rfl⟩
    obtain ⟨i1, f1, -⟩ := side_pt hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hT1 hψ₁ hxt
    obtain ⟨i2, f2, -⟩ := side_pt hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hT2 hψ₂
      (onTri_edge_swap (k' := k) hxt)
    rw [hF, hw₁, hy₁] at i1 f1
    rw [hF, hw₂, hy₂] at i2 f2
    exact ⟨i1, i2, f1.trans f2.symm⟩
  have horth : ∀ {L : ℂ × ℂ} {y w : ℂ}, OnL L y →
      (∀ t : ℝ, -a ≤ t → t ≤ 1 - a → cross L.1 L.2 (y + (t : ℂ) * w) ≤ 0) →
      dotp (nvL L) w = 0 := by
    intro L y w hyL h
    have h0 : cross L.1 L.2 y = 0 := hyL
    have e1 := h (-a) le_rfl (by linarith)
    have e2 := h (1 - a) (by linarith) le_rfl
    rw [cross_lineL, h0] at e1 e2
    nlinarith
  have o₁ := horth hyL₁ fun t h0 h1 => cross_nonpos_of_Tcl hs (hpt t h0 h1).1 hL₁
  have o₂ := horth hyL₂ fun t h0 h1 => cross_nonpos_of_Tcl hs (hpt t h0 h1).2.1 hL₂
  have he₁ : y₁ - c₁ ≠ 0 := fun h => by rw [h, norm_zero] at hd₁; linarith
  have he₂ : y₂ - c₂ ≠ 0 := fun h => by rw [h, norm_zero] at hd₂; linarith
  have hlim : ∀ (y w : ℂ), Tendsto (fun t : ℝ => y + (t : ℂ) * w) (𝓝 0) (𝓝 y) := by
    intro y w
    have hc : Continuous fun t : ℝ => y + (t : ℂ) * w := by fun_prop
    simpa using hc.tendsto 0
  have hev : (fun t : ℝ => d₁ + ‖y₁ - c₁ + (t : ℂ) * w₁‖) =ᶠ[𝓝 0]
      fun t : ℝ => d₂ + ‖y₂ - c₂ + (t : ℂ) * w₂‖ := by
    filter_upwards [(hlim y₁ w₁).eventually hm₁, (hlim y₂ w₂).eventually hm₂,
      Ioo_mem_nhds (by linarith : -a < 0) (by linarith : (0 : ℝ) < 1 - a)] with t m1 m2 ht
    obtain ⟨i1, i2, he⟩ := hpt t ht.1.le ht.2.le
    have k1 := m1 i1
    have k2 := m2 i2
    rw [show y₁ + (t : ℂ) * w₁ - c₁ = y₁ - c₁ + (t : ℂ) * w₁ by ring] at k1
    rw [show y₂ + (t : ℂ) * w₂ - c₂ = y₂ - c₂ + (t : ℂ) * w₂ by ring] at k2
    linarith
  have D1 := (hasDerivAt_norm_line he₁ w₁).const_add d₁
  have D2 := (hasDerivAt_norm_line he₂ w₂).const_add d₂
  have hder := D1.unique (D2.congr_of_eventuallyEq hev)
  have hn₁ : nvL L₁ ≠ 0 := nvL_ne (edgesT_lines (R := 0) hs S.k_pos hL₁)
  have hn₂ : nvL L₂ ≠ 0 := nvL_ne (edgesT_lines (R := 0) hs S.k_pos hL₂)
  have hw0 : w₁ ≠ 0 := by
    intro h; rw [h, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hw₁n
    linarith
  exact cos_sq_eq he₁ he₂ hn₁ hn₂ hw0 (hw₁n.trans hw₂n.symm) o₁ o₂ hder

/-- **(ii) No valley along the edge.** If both centres lay beyond the edge (`e_i · n_i < 0`),
every point at small rhombus distance `ρ` from the edge point would have `f ≥ u − ρ + δ`; but
a near-optimal chain from the source leaves the rhombus circle with `f ≤ u − ρ + ε`. -/
theorem edge_dpp {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {u :
    ℝ} {T1 T2 : Fin
    N × Fin N × Fin N}
    (hT1 : T1 ∈ surfTri Z) (hT2 : T2 ∈ surfTri Z) {p q r k : Fin N} {a : ℝ}
    (hpqr : strictExposedTriple (genericRescale Z) p q r)
    (hk : strictExposedTriple (genericRescale Z) p q k) (hrk : r ≠ k) (ha0 : 0 < a)
    (ha1 : a < 1) {x : Space} (hxa : OnTri Z (p, q, r) x a 0) (hxu : ‖x‖ = 1)
    (hfx : fW Z s S W hW oW x = u) {ψ₁ ψ₂ : ℂ → ℂ} (hψ₁ : PermPlaced Z s T1 (p, q, r) ψ₁)
    (hψ₂ : PermPlaced Z s T2 (p, q, k) ψ₂) {y₁ y₂ c₁ c₂ : ℂ} {d₁ d₂ : ℝ} {L₁ L₂ : ℂ × ℂ}
    (hy₁ : ψ₁ (flatPos s a 0) = y₁) (hy₂ : ψ₂ (flatPos s a 0) = y₂)
    (hL₁ : L₁ ∈ edgesT s) (hL₂ : L₂ ∈ edgesT s) (hyL₁ : OnL L₁ y₁) (hyL₂ : OnL L₂ y₂)
    (hr₁ : 0 < u - d₁) (hr₂ : 0 < u - d₂) (hd₁ : ‖y₁ - c₁‖ = u - d₁) (hd₂ : ‖y₂ - c₂‖ = u - d₂)
    (hm₁ : ∀ᶠ z in 𝓝 y₁, z ∈ Tcl s → Fcl Z s S W hW oW T1 z = d₁ + ‖z - c₁‖)
    (hm₂ : ∀ᶠ z in 𝓝 y₂, z ∈ Tcl s → Fcl Z s S W hW oW T2 z = d₂ + ‖z - c₂‖) :
    0 ≤ dotp (y₁ - c₁) (nvL L₁) ∨ 0 ≤ dotp (y₂ - c₂) (nvL L₂) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨n₁, n₂⟩ := hcon
  obtain ⟨η₁, hη₁, hm₁'⟩ := Metric.eventually_nhds_iff.mp hm₁
  obtain ⟨η₂, hη₂, hm₂'⟩ := Metric.eventually_nhds_iff.mp hm₂
  have hD0 : 0 < s * (√3 / 2) * min a (1 - a) := by
    have := lt_min ha0 (sub_pos.mpr ha1); positivity
  set D := s * (√3 / 2) * min a (1 - a) with hD
  -- the distance from `x` to the sources in the rhombus
  have h4 := has4_fin hN
  have e0 := rhombusPos_eq1 hZ hinj hpos h4 (k₂ := k) hpqr s hxa
  have hne : (Finset.univ : Finset (Fin S.M)).Nonempty := ⟨(S.hasZ p).choose, Finset.mem_univ _⟩
  set g : Fin S.M → ℝ := fun b =>
    if S.Y b ∈ region Z (p, q, r) ∪ region Z (p, q, k) then
      ‖rhombusPos Z s (p, q, r) (p, q, k) (S.Y b) - rhombusPos Z s (p, q, r) (p, q, k) x‖
    else 1 with hg
  have hfl : ∀ {α β : ℝ}, flatPos s α β = flatPos s a 0 → α = a ∧ β = 0 := fun {α β} h =>
    ⟨by rw [← coA_flatPos hs.ne' α β, h, coA_flatPos hs.ne'],
      by rw [← coB_flatPos hs.ne' α β, h, coB_flatPos hs.ne']⟩
  have hgpos : ∀ b, 0 < g b := by
    intro b
    simp only [hg]
    split_ifs with hb
    · refine norm_pos_iff.mpr (sub_ne_zero.mpr fun e => ?_)
      rcases hb with ⟨α, β, h⟩ | ⟨α, β, h⟩
      · rw [rhombusPos_eq1 hZ hinj hpos h4 (k₂ := k) hpqr s h, e0] at e
        obtain ⟨rfl, rfl⟩ := hfl e
        exact S.not_edge hZ hinj hpos hN hpqr b h ha0 ha1
      · rw [rhombusPos_eq2 hZ hinj hpos h4 hpqr hk hrk s h, e0, ← conj_flatPos_real s a] at e
        obtain ⟨rfl, rfl⟩ := hfl (RingHom.injective _ e)
        exact S.not_edge hZ hinj hpos hN hk b h ha0 ha1
    · exact one_pos
  set δ := Finset.univ.inf' hne g with hδ
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun b _ => hgpos b
  obtain ⟨ρ, hρ0, hρη₁, hρη₂, hρD, hρ₁, hρ₂, hρδ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < η₁ ∧ ρ < η₂ ∧ ρ < D ∧
      ρ < u - d₁ ∧ ρ < u - d₂ ∧ ρ ≤ δ := by
    refine ⟨min (min (min (η₁ / 2) (η₂ / 2)) (min (D / 2) (min ((u - d₁) / 2) ((u - d₂) / 2)))) δ,
      ?_, ?_, ?_, ?_, ?_, ?_, min_le_right _ _⟩
    · exact lt_min (lt_min (lt_min (by linarith) (by linarith))
        (lt_min (by linarith) (lt_min (by linarith) (by linarith)))) hδ0
    · exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt
        ((min_le_left _ _).trans_lt (by linarith)))
    · exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt
        ((min_le_right _ _).trans_lt (by linarith)))
    · exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (by linarith)))
    · exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt
        ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))))
    · exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt
        ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))))
  have hn₁ : nvL L₁ ≠ 0 := nvL_ne (edgesT_lines (R := 0) hs S.k_pos hL₁)
  have hn₂ : nvL L₂ ≠ 0 := nvL_ne (edgesT_lines (R := 0) hs S.k_pos hL₂)
  obtain ⟨δ₁, hδ₁, hg₁⟩ := far_gap hn₁ hd₁ n₁ hρ0 hρ₁
  obtain ⟨δ₂, hδ₂, hg₂⟩ := far_gap hn₂ hd₂ n₂ hρ0 hρ₂
  obtain ⟨ε, hε⟩ : ∃ e : ℝ, e = min δ₁ δ₂ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min hδ₁ hδ₂
  have hε1 : ε ≤ δ₁ := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ δ₂ := by rw [hε]; exact min_le_right _ _
  obtain ⟨j₀, hj₀, e₀⟩ := Finset.exists_mem_eq_inf' hW
    fun j => (oW j : ℝ) + dL Z (surfTri Z) s (S.Y j) x
  have hFx : (oW j₀ : ℝ) + dL Z (surfTri Z) s (S.Y j₀) x = u := by rw [← hfx]; exact e₀.symm
  obtain ⟨c₀⟩ := surf_chain_nonempty hZ hinj hpos hN hs (S.unit hZ j₀) hxu
  have hne : (range fun c : Chain Z (surfTri Z) s (S.Y j₀) x => c.cost).Nonempty := ⟨_, c₀, rfl⟩
  obtain ⟨_, ⟨c₁, rfl⟩, hc₁⟩ := exists_lt_of_csInf_lt hne
    (show dL Z (surfTri Z) s (S.Y j₀) x < dL Z (surfTri Z) s (S.Y j₀) x + ε by linarith)
  have hext := rhombus_ext hZ hinj hpos h4 hpqr hk hrk s hs hxa (Tri := surfTri Z)
    (fun t ht => (mem_surfTri.mp ht).2.2)
  have hq : S.Y j₀ ∈ region Z (p, q, r) ∪ region Z (p, q, k) →
      ρ ≤ ‖rhombusPos Z s (p, q, r) (p, q, k) (S.Y j₀) - rhombusPos Z s (p, q, r) (p, q, k) x‖ := by
    intro hreg
    have h1 : δ ≤ g j₀ := Finset.inf'_le _ (Finset.mem_univ j₀)
    have h2 : g j₀ = ‖rhombusPos Z s (p, q, r) (p, q, k) (S.Y j₀) -
        rhombusPos Z s (p, q, r) (p, q, k) x‖ := if_pos hreg
    linarith
  obtain ⟨w', hw'D, hw'ρ, c', hc'⟩ := chart_cross hext (Or.inl ⟨a, 0, hxa⟩) hρ0 hρD.le
    c₁.reverse hq
  have hfw : fW Z s S W hW oW w' < u - ρ + ε := by
    have h2 := dL_le c'.reverse
    rw [Chain.reverse_cost] at h2 hc'
    have h3 : fW Z s S W hW oW w' ≤ (oW j₀ : ℝ) + dL Z (surfTri Z) s (S.Y j₀) w' :=
      Finset.inf'_le _ hj₀
    have hc₁' : c₁.cost < dL Z (surfTri Z) s (S.Y j₀) x + ε := hc₁
    linarith
  rcases hw'D with ⟨α, β, h⟩ | ⟨α, β, h⟩
  · have hρ' : ‖flatPos s α β - flatPos s a 0‖ = ρ := by
      rwa [rhombusPos_eq1 hZ hinj hpos h4 (k₂ := k) hpqr s h, e0] at hw'ρ
    have := side_low hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hT1 hψ₁ hy₁ hL₁ hyL₁
      (fun z hz => hm₁' hz) hρη₁ hg₁ h hρ'
    linarith
  · have hρ' : ‖flatPos s α β - flatPos s a 0‖ = ρ := by
      rw [rhombusPos_eq2 hZ hinj hpos h4 hpqr hk hrk s h, e0, ← conj_flatPos_real s a,
        ← map_sub, Complex.norm_conj] at hw'ρ
      exact hw'ρ
    have := side_low hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hT2 hψ₂ hy₂ hL₂ hyL₂
      (fun z hz => hm₂' hz) hρη₂ hg₂ h hρ'
    linarith

/-! ### The frame of an edge level point and the no-lens bound -/

open Classical in
/-- **The frame of an edge level point** seen from two distinct charts: the two charts are the
two triangles `(p, q, r)`, `(p, q, k)` of an edge `pq`, placed isometrically. -/
theorem edge_frame {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {u : ℝ}
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {T1 T2 : Fin N × Fin N × Fin N} {y1 y2 : ℂ}
    (h₁ : (⟨T1, y1⟩ : Σ _ : Fin N × Fin N × Fin N, ℂ) ∈ edgeP Z s S W hW oW u)
    (h₂ : (⟨T2, y2⟩ : Σ _ : Fin N × Fin N × Fin N, ℂ) ∈ edgeP Z s S W hW oW u)
    (hne : (⟨T1, y1⟩ : Σ _ : Fin N × Fin N × Fin N, ℂ) ≠ ⟨T2, y2⟩)
    (hpt : edgePt Z s ⟨T2, y2⟩ = edgePt Z s ⟨T1, y1⟩) :
    ∃ p q r k : Fin N, ∃ a : ℝ, strictExposedTriple (genericRescale Z) p q r ∧
      strictExposedTriple (genericRescale Z) p q k ∧ r ≠ k ∧ 0 < a ∧ a < 1 ∧
      OnTri Z (p, q, r) (edgePt Z s ⟨T1, y1⟩) a 0 ∧
      (∃ ψ, PermPlaced Z s T1 (p, q, r) ψ) ∧ ∃ ψ, PermPlaced Z s T2 (p, q, k) ψ := by
  obtain ⟨hT1, hy1⟩ := Finset.mem_sigma.mp h₁
  obtain ⟨hT2, hy2⟩ := Finset.mem_sigma.mp h₂
  simp only [EdgeLev, LevT, Finset.mem_filter] at hy1 hy2
  obtain ⟨⟨-, hy1T, hyf1⟩, hyo1⟩ := hy1
  obtain ⟨⟨-, hy2T, -⟩, -⟩ := hy2
  have h4 := has4_fin hN
  obtain ⟨p, q, r, hpqr, ⟨mp, mq, mr⟩, a, ha0, ha1, hxa⟩ :=
    edge_onTri hT1 hy1T hyo1 (not_vertex hZ hu hyf1)
  set x := edgePt Z s ⟨T1, y1⟩ with hx
  have hxa' : OnTri Z (p, q, r) x a 0 := hxa
  have hpq : p ≠ q := hpqr.1
  have hqr : q ≠ r := hpqr.2.1
  have hpr : p ≠ r := hpqr.2.2.1
  have back : ∀ {T : Fin N × Fin N × Fin N} {m}, MemT m T → m = T.1 ∨ m = T.2.1 ∨ m = T.2.2 :=
    fun {T m} h => by rcases h with h | h | h <;> simp [h]
  have hO1 : OnTri Z T1 x (coA s y1) (coB s y1) := onTri_ptT hy1T.1 hy1T.2.1 hy1T.2.2
  have hO2 : OnTri Z T2 x (coA s y2) (coB s y2) := by
    have := onTri_ptT (Z := Z) (T := T2) hy2T.1 hy2T.2.1 hy2T.2.2
    rwa [show ptT Z T2 (coA s y2) (coB s y2) = x from hpt] at this
  obtain ⟨o1, o2, hst2⟩ := mem_surfTri.mp hT2
  obtain ⟨ip, iq⟩ := generic_edge_int hZ hinj hpos h4 hpqr hst2 hxa' ha0 ha1 hO2
  have mp2 : MemT p T2 := by rcases ip with h | h | h <;> simp [MemT, h]
  have mq2 : MemT q T2 := by rcases iq with h | h | h <;> simp [MemT, h]
  obtain ⟨k, hk, c1, c2, c3⟩ := pair_of_memT hT2 mp2 mq2 hpq
  have hpk : p ≠ k := hk.2.2.1
  have hqk : q ≠ k := hk.2.1
  obtain ⟨-, Mp, Mq, Mk⟩ := third_eq hpq hpk hqk o1 o2 c1 c2 c3
  have hrk : r ≠ k := by
    rintro rfl
    obtain ⟨g1, g2, -⟩ := mem_surfTri.mp hT1
    have hTT : (T2.1, T2.2.1, T2.2.2) = (T1.1, T1.2.1, T1.2.2) := sorted_eq g1 g2 o1 o2 (by
      intro m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl | rfl
      · rcases c1 with h | h | h <;> rw [h] <;> [exact back mp; exact back mq; exact back mr]
      · rcases c2 with h | h | h <;> rw [h] <;> [exact back mp; exact back mq; exact back mr]
      · rcases c3 with h | h | h <;> rw [h] <;> [exact back mp; exact back mq; exact back mr])
    have hT : T2 = T1 := hTT
    subst hT
    obtain ⟨e1, e2⟩ := surfTri_uniq hZ hinj hpos hN hT2 hO2 hO1
    apply hne
    rw [← flatPos_co hs.ne' y1, ← flatPos_co hs.ne' y2, e1, e2]
  obtain ⟨t1, t2, t3⟩ := T1
  obtain ⟨s1, s2, s3⟩ := T2
  exact ⟨p, q, r, k, a, hpqr, hk, hrk, ha0, ha1, hxa',
    permPlaced_of_mem (V := Z) s hpq hqr hpr (back mp) (back mq) (back mr),
    permPlaced_of_mem (V := Z) s hpq hqk hpk (back Mp) (back Mq) (back Mk)⟩

open Classical in
/-- **No lens at an edge level point**: `β₁ + β₂ ≤ π` for the two chart points. -/
theorem pair_le {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {u R :
    ℝ} (hR : u + 2
    ≤ R)
    (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW)) (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j))
    {P₁ P₂ : Σ _ : Fin N × Fin N × Fin N, ℂ} (h₁ : P₁ ∈ edgeP Z s S W hW oW u)
    (h₂ : P₂ ∈ edgeP Z s S W hW oW u) (hne : P₁ ≠ P₂) (hpt : edgePt Z s P₂ = edgePt Z s P₁) :
    germT Z s S W hW oW u P₁.1 P₁.2 + germT Z s S W hW oW u P₂.1 P₂.2 ≤ π := by
  obtain ⟨T1, y1⟩ := P₁
  obtain ⟨T2, y2⟩ := P₂
  obtain ⟨p, q, r, k, a, hpqr, hk, hrk, ha0, ha1, hxa, ⟨ψ₁, hψ₁⟩, ⟨ψ₂, hψ₂⟩⟩ :=
    edge_frame hZ hinj hpos hN hs hu h₁ h₂ hne hpt
  obtain ⟨hT1, hy1⟩ := Finset.mem_sigma.mp h₁
  obtain ⟨hT2, hy2⟩ := Finset.mem_sigma.mp h₂
  simp only [EdgeLev, LevT, Finset.mem_filter] at hy1 hy2
  obtain ⟨⟨-, hy1T, hyf1⟩, hyo1⟩ := hy1
  obtain ⟨⟨-, hy2T, hyf2⟩, hyo2⟩ := hy2
  obtain ⟨L₁, hL₁, hyL₁, -, g₁, -, hr₁, hd₁, hm₁, hgm₁, hb₁, hb₁'⟩ :=
    edge_data hZ hinj hpos hN hs hT1 hR hgen hu hy1T hyo1 hyf1
  obtain ⟨L₂, hL₂, hyL₂, -, g₂, -, hr₂, hd₂, hm₂, hgm₂, hb₂, hb₂'⟩ :=
    edge_data hZ hinj hpos hN hs hT2 hR hgen hu hy2T hyo2 hyf2
  set x := edgePt Z s ⟨T1, y1⟩ with hx
  have hO1 : OnTri Z T1 x (coA s y1) (coB s y1) := onTri_ptT hy1T.1 hy1T.2.1 hy1T.2.2
  have hO2 : OnTri Z T2 x (coA s y2) (coB s y2) := by
    have := onTri_ptT (Z := Z) (T := T2) hy2T.1 hy2T.2.1 hy2T.2.2
    rwa [show ptT Z T2 (coA s y2) (coB s y2) = x from hpt] at this
  have hy₁ : ψ₁ (flatPos s a 0) = y1 := by
    rw [(side_pt hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hT1 hψ₁ hxa).2.2 _ _ hO1,
      flatPos_co hs.ne']
  have hy₂ : ψ₂ (flatPos s a 0) = y2 := by
    rw [(side_pt hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) hT2 hψ₂
      (onTri_edge_swap (k' := k) hxa)).2.2 _ _ hO2, flatPos_co hs.ne']
  have hfx : fW Z s S W hW oW x = u := hyf1
  have hxu : ‖x‖ = 1 := ptT_unit hZ hinj hpos hN hT1 hy1T
  have hsq := edge_tan hZ hinj hpos hN hs hT1 hT2 ha0 ha1 hψ₁ hψ₂ hy₁ hy₂ hL₁ hL₂ hyL₁ hyL₂
    hr₁ hr₂ hd₁ hd₂ hm₁ hm₂
  have hsg := edge_dpp hZ hinj hpos hN hs hT1 hT2 hpqr hk hrk ha0 ha1 hxa hxu hfx hψ₁ hψ₂
    hy₁ hy₂ hL₁ hL₂ hyL₁ hyL₂ hr₁ hr₂ hd₁ hd₂ hm₁ hm₂
  show germT Z s S W hW oW u T1 y1 + germT Z s S W hW oW u T2 y2 ≤ π
  set v₁ := dotp (y1 - g₁.1) (nvL L₁) / (‖y1 - g₁.1‖ * ‖nvL L₁‖) with hv₁
  set v₂ := dotp (y2 - g₂.1) (nvL L₂) / (‖y2 - g₂.1‖ * ‖nvL L₂‖) with hv₂
  have hc : ∀ {v : ℝ}, 0 < arccos v → arccos v < π → cos (arccos v) = v := by
    intro v h0 h1
    exact cos_arccos (arccos_lt_pi.mp h1).le (arccos_pos.mp h0).le
  rw [hgm₁] at hb₁ hb₁' ⊢
  rw [hgm₂] at hb₂ hb₂' ⊢
  refine beta_sum_le hb₁ hb₁' hb₂ hb₂' (by rw [hc hb₁ hb₁', hc hb₂ hb₂']; exact hsq) ?_
  rw [hc hb₁ hb₁', hc hb₂ hb₂']
  rcases hsg with h | h
  · left; exact div_nonneg h (by positivity)
  · right; exact div_nonneg h (by positivity)

open Classical in
/-- **(f4) No lens** at a generic level. -/
theorem noLens {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {u R :
    ℝ} (hR : u + 2 ≤
    R)
    (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW)) (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) :
    NoLens Z s S W hW oW u := by
  intro x hx
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨p₁, p₂, hne, he⟩ := Finset.card_eq_two.mp (fiber_two hZ hinj hpos hN hs hu hP)
  have hm : ∀ p' ∈ (edgeP Z s S W hW oW u).filter (fun p' => edgePt Z s p' = edgePt Z s P),
      p' ∈ edgeP Z s S W hW oW u ∧ edgePt Z s p' = edgePt Z s P := fun p' h => Finset.mem_filter.mp
          h
  have m1 := hm p₁ (by rw [he]; exact Finset.mem_insert_self _ _)
  have m2 := hm p₂ (by rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [he, Finset.sum_pair hne]
  exact pair_le hZ hinj hpos hN hs hR hgen hu m1.1 m2.1 hne (m2.2.trans m1.2.symm)

/-- **(f) The right Dini bound** at a generic level `u`:
`Λ(v) ≤ Λ(u) + (v − u)(Θ(u) + ε)` for `v` slightly above `u`. -/
theorem dini_right {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {u
    R : ℝ} (hR : u +
    2 ≤ R)
    (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW)) (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[>] u, Lam Z s S W hW oW R v ≤ Lam Z s S W hW oW R u + (v - u) * (Theta Z s S W hW oW
        u + ε)
        :=
  dini_right_of_noLens hZ hinj hpos hN hs hR hgen hu (noLens hZ hinj hpos hN hs hR hgen hu) hε

end Charts

end RouteAGL
end RSZ
