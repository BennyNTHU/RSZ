import Mathlib
import RouteA.Fiala.GermCone

/-!
# Route A, item 8, M6 bricks (e1)(e2): event levels via space-time light cones


A candidate with centre `ŝ` and offset `d` is the apex `P = (ŝ, d)` of the light cone
`Γ_P = {(y, ρ) : |y − ŝ| = ρ − d}`; its level-`ρ` circle is `Γ_P ∩ {ρ}` (`OnC P y ρ`). Two
apexes are *light-like* (`LightLike P Q`, a joint pair) when `|ŝ_P − ŝ_Q| = |d_P − d_Q|`.

Subtracting two cone equations gives a linear equation (`lin_of_onC`): with `Y = y − ŝ₁`,
`R = ρ − d₁`, `a = ŝ₂ − ŝ₁`, `δ = d₂ − d₁`,
`⟨a, Y⟩ = (|a|² − δ²)/2 + δ R`, and the constant is `≠ 0` iff the pair is not light-like.

* `finite_cramer` : two such linear equations with `a × b ≠ 0` and a nonzero constant leave
  finitely many `R` on `|Y| = |R|` (Cramer, then a nonzero quadratic in `R`).
* (e1) `line_in_cone` : a line in space-time meets a cone in finitely many points or passes
  through its apex.
* (e2)(i) `finite_triple` : three pairwise non-light-like circles share a point at finitely many
  levels.
* (e2)(ii) `opposite_level` : two circles touching with opposite normals: one level.
* (e2)(iii) `point_level` : a circle through a fixed point: one level.
* (e2)(iv) `tangent_level` : a circle tangent to a fixed line: one level.
* (e2)(v) `finite_two_line` : two circles and a line through one point: finitely many levels,
  unless the pair is light-like or `a ∥ n` with equal offsets (the mirror configuration).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Polynomial

/-- `y` lies on the level-`ρ` circle of the cone with apex `P = (ŝ, d)`. -/
def OnC (P : ℂ × ℝ) (y : ℂ) (ρ : ℝ) : Prop := ‖y - P.1‖ = ρ - P.2

/-- Two apexes are light-like (a joint pair). -/
def LightLike (P Q : ℂ × ℝ) : Prop := ‖P.1 - Q.1‖ = |P.2 - Q.2|

theorem onC_sq {P : ℂ × ℝ} {y : ℂ} {ρ : ℝ} (h : OnC P y ρ) :
    (y - P.1).re ^ 2 + (y - P.1).im ^ 2 = (ρ - P.2) ^ 2 := by
  rw [← nsq, h]

theorem onC_nonneg {P : ℂ × ℝ} {y : ℂ} {ρ : ℝ} (h : OnC P y ρ) : 0 ≤ ρ - P.2 := by
  rw [← h]; exact norm_nonneg _

/-- The difference of two cone equations is linear. -/
theorem lin_of_onC {P Q : ℂ × ℝ} {y : ℂ} {ρ : ℝ} (hP : OnC P y ρ) (hQ : OnC Q y ρ) :
    dotp (Q.1 - P.1) (y - P.1) = ((Q.1 - P.1).re ^ 2 + (Q.1 - P.1).im ^ 2
      - (Q.2 - P.2) ^ 2) / 2 + (Q.2 - P.2) * (ρ - P.2) := by
  have h1 := onC_sq hP
  have h2 := onC_sq hQ
  simp only [dotp, Complex.sub_re, Complex.sub_im] at h1 h2 ⊢
  linear_combination (h1 - h2) / 2

/-- The constant of the linear equation vanishes only for a light-like pair. -/
theorem u_ne {P Q : ℂ × ℝ} (h : ¬LightLike P Q) :
    (Q.1 - P.1).re ^ 2 + (Q.1 - P.1).im ^ 2 - (Q.2 - P.2) ^ 2 ≠ 0 := by
  intro h0
  apply h
  rw [LightLike, norm_sub_rev, abs_sub_comm]
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [nsq, sq_abs]; linarith

/-! ### The core lemma -/

/-- **Cramer.** Two independent linear equations with a nonzero constant leave finitely many
`R` on the light cone `|Y| = |R|`. -/
theorem finite_cramer {a b : ℂ} (hab : crs a b ≠ 0) {α β δa δb : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    {R : ℝ | ∃ Y : ℂ, Y.re ^ 2 + Y.im ^ 2 = R ^ 2 ∧ dotp a Y = α + δa * R ∧
      dotp b Y = β + δb * R}.Finite := by
  set κ := crs a b with hκ
  set X0 := α * b.im - β * a.im
  set X1 := δa * b.im - δb * a.im
  set W0 := a.re * β - b.re * α
  set W1 := a.re * δb - b.re * δa
  set p : ℝ[X] := C (X1 ^ 2 + W1 ^ 2 - κ ^ 2) * X ^ 2 + C (2 * (X0 * X1 + W0 * W1)) * X
    + C (X0 ^ 2 + W0 ^ 2) with hp
  have hc0 : X0 ^ 2 + W0 ^ 2 ≠ 0 := by
    intro h0
    have hX : X0 = 0 := by nlinarith [sq_nonneg X0, sq_nonneg W0]
    have hW : W0 = 0 := by nlinarith [sq_nonneg X0, sq_nonneg W0]
    have h1 : κ * α = a.re * X0 + a.im * W0 := by simp only [hκ, crs, X0, W0]; ring
    have h2 : κ * β = b.re * X0 + b.im * W0 := by simp only [hκ, crs, X0, W0]; ring
    rw [hX, hW] at h1 h2
    rcases hαβ with hα | hβ
    · exact hα (by simpa [hab] using h1)
    · exact hβ (by simpa [hab] using h2)
  have hp0 : p ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp [hp] at this
    exact hc0 this
  refine (finite_setOf_isRoot hp0).subset ?_
  rintro R ⟨Y, hY, ha, hb⟩
  have hr : κ * Y.re = X0 + R * X1 := by
    simp only [hκ, crs, X0, X1, dotp] at ha hb ⊢
    linear_combination b.im * ha - a.im * hb
  have hi : κ * Y.im = W0 + R * W1 := by
    simp only [hκ, crs, W0, W1, dotp] at ha hb ⊢
    linear_combination a.re * hb - b.re * ha
  simp only [mem_setOf_eq, IsRoot, hp, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination (-(κ * Y.re + X0 + R * X1)) * hr + (-(κ * Y.im + W0 + R * W1)) * hi
    + κ ^ 2 * hY

/-! ### (e2)(i): three circles through one point -/

/-- Three cones in relative coordinates (apex of the first at the origin). -/
theorem finite_rel3 {a b : ℂ} {δa δb : ℝ}
    (h1 : a.re ^ 2 + a.im ^ 2 - δa ^ 2 ≠ 0) (h2 : b.re ^ 2 + b.im ^ 2 - δb ^ 2 ≠ 0)
    (h3 : (b - a).re ^ 2 + (b - a).im ^ 2 - (δb - δa) ^ 2 ≠ 0) :
    {R : ℝ | ∃ Y : ℂ, Y.re ^ 2 + Y.im ^ 2 = R ^ 2 ∧
      dotp a Y = (a.re ^ 2 + a.im ^ 2 - δa ^ 2) / 2 + δa * R ∧
      dotp b Y = (b.re ^ 2 + b.im ^ 2 - δb ^ 2) / 2 + δb * R}.Finite := by
  by_cases hab : crs a b ≠ 0
  · exact finite_cramer hab (Or.inl (by intro h; exact h1 (by linarith)))
  push Not at hab
  set ua := (a.re ^ 2 + a.im ^ 2 - δa ^ 2) / 2 with hua
  set ub := (b.re ^ 2 + b.im ^ 2 - δb ^ 2) / 2 with hub
  have hua0 : ua ≠ 0 := by intro h; exact h1 (by linarith)
  set N := a.re ^ 2 + a.im ^ 2 with hN
  by_cases hN0 : N = 0
  · -- `a = 0`: the first equation alone fixes `R`
    have har : a.re = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
    have hai : a.im = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
    have hδ : δa ≠ 0 := by
      intro h; apply hua0; simp [hua, hN0, h]
    refine (finite_singleton (-ua / δa)).subset ?_
    rintro R ⟨Y, -, ha, -⟩
    simp only [dotp, har, hai, zero_mul, add_zero] at ha
    rw [mem_singleton_iff]; field_simp; linarith
  set m := dotp a b with hm
  have hbr : N * b.re = m * a.re := by
    simp only [hN, hm, dotp, crs] at hab ⊢; linear_combination (-a.im) * hab
  have hbi : N * b.im = m * a.im := by
    simp only [hN, hm, dotp, crs] at hab ⊢; linear_combination a.re * hab
  set D := N * δb - m * δa with hD
  by_cases hD0 : D ≠ 0
  · refine (finite_singleton ((m * ua - N * ub) / D)).subset ?_
    rintro R ⟨Y, -, ha, hb⟩
    have hpar := dotp_par hab Y
    rw [← hN, ← hm, ha, hb] at hpar
    rw [mem_singleton_iff, eq_div_iff hD0]; rw [hD]; linarith
  push Not at hD0
  -- degenerate direction: no common point at all
  refine (finite_empty).subset ?_
  rintro R ⟨Y, -, ha, hb⟩
  exfalso
  have hpar := dotp_par hab Y
  rw [← hN, ← hm, ha, hb] at hpar
  have hE : N * ub = m * ua := by
    have : N * δb = m * δa := by rw [hD] at hD0; linarith
    linear_combination hpar - R * this
  have hδ : N * δb = m * δa := by rw [hD] at hD0; linarith
  have hsq : N ^ 2 * ub = m ^ 2 * ua := by
    simp only [hua, hub]
    linear_combination ((N * b.re + m * a.re) * hbr + (N * b.im + m * a.im) * hbi
      - (N * δb + m * δa) * hδ) / 2
  have hkey : m * ua * (N - m) = 0 := by linear_combination hsq - N * hE
  rcases mul_eq_zero.mp hkey with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h, zero_mul] at hE
      exact h2 (by
        have : ub = 0 := (mul_eq_zero.mp hE).resolve_left hN0
        linarith)
    · exact hua0 h
  · have hNm : N = m := by linarith
    rw [← hNm] at hbr hbi hδ
    have e1 : b.re = a.re := mul_left_cancel₀ hN0 hbr
    have e2 : b.im = a.im := mul_left_cancel₀ hN0 hbi
    have e3 : δb = δa := mul_left_cancel₀ hN0 hδ
    exact h3 (by simp [e1, e2, e3])

/-- **(e2)(i)** Three pairwise non-light-like circles pass through a common point at finitely
many levels. -/
theorem finite_triple {P1 P2 P3 : ℂ × ℝ} (h12 : ¬LightLike P1 P2) (h13 : ¬LightLike P1 P3)
    (h23 : ¬LightLike P2 P3) :
    {ρ : ℝ | ∃ y, OnC P1 y ρ ∧ OnC P2 y ρ ∧ OnC P3 y ρ}.Finite := by
  have h3 := u_ne h23
  have e1 : (P3.1 - P1.1) - (P2.1 - P1.1) = P3.1 - P2.1 := by ring
  have e2 : (P3.2 - P1.2) - (P2.2 - P1.2) = P3.2 - P2.2 := by ring
  rw [← e1, ← e2] at h3
  refine ((finite_rel3 (u_ne h12) (u_ne h13) h3).image (· + P1.2)).subset ?_
  rintro ρ ⟨y, hy1, hy2, hy3⟩
  exact ⟨ρ - P1.2, ⟨y - P1.1, onC_sq hy1, lin_of_onC hy1 hy2, lin_of_onC hy1 hy3⟩,
    by simp⟩

/-! ### (e2)(v): two circles and a line through one point -/

/-- Two cones and a line in relative coordinates. -/
theorem finite_rel_line {a n : ℂ} {δa β : ℝ} (h1 : a.re ^ 2 + a.im ^ 2 - δa ^ 2 ≠ 0)
    (hn : n ≠ 0) (hgen : crs a n ≠ 0 ∨ δa ≠ 0) :
    {R : ℝ | ∃ Y : ℂ, Y.re ^ 2 + Y.im ^ 2 = R ^ 2 ∧
      dotp a Y = (a.re ^ 2 + a.im ^ 2 - δa ^ 2) / 2 + δa * R ∧ dotp n Y = β}.Finite := by
  set ua := (a.re ^ 2 + a.im ^ 2 - δa ^ 2) / 2 with hua
  have hua0 : ua ≠ 0 := by intro h; exact h1 (by linarith)
  by_cases han : crs a n ≠ 0
  · refine (finite_cramer (δa := δa) (δb := 0) (β := β) han (Or.inl hua0)).subset ?_
    rintro R ⟨Y, hY, ha, hb⟩
    exact ⟨Y, hY, ha, by simpa using hb⟩
  push Not at han
  have hδ : δa ≠ 0 := hgen.resolve_left (by simp [han])
  have hna : crs n a = 0 := by rw [crs_swap, han, neg_zero]
  have hNn : n.re ^ 2 + n.im ^ 2 ≠ 0 := by
    intro h
    apply hn
    have hr : n.re = 0 := by nlinarith [sq_nonneg n.re, sq_nonneg n.im]
    have hi : n.im = 0 := by nlinarith [sq_nonneg n.re, sq_nonneg n.im]
    exact Complex.ext hr hi
  refine (finite_singleton ((dotp n a * β / (n.re ^ 2 + n.im ^ 2) - ua) / δa)).subset ?_
  rintro R ⟨Y, -, ha, hb⟩
  have hpar := dotp_par hna Y
  rw [ha, hb] at hpar
  rw [mem_singleton_iff]
  field_simp
  linear_combination hpar

/-- **(e2)(v)** Two circles and a line `{⟨n, z⟩ = c}` share a point at finitely many levels,
unless the pair is light-like or `ŝ₂ − ŝ₁ ∥ n` with equal offsets (the mirror case). -/
theorem finite_two_line {P1 P2 : ℂ × ℝ} {n : ℂ} {c : ℝ} (h12 : ¬LightLike P1 P2)
    (hn : n ≠ 0) (hgen : crs (P2.1 - P1.1) n ≠ 0 ∨ P2.2 ≠ P1.2) :
    {ρ : ℝ | ∃ y, OnC P1 y ρ ∧ OnC P2 y ρ ∧ dotp n y = c}.Finite := by
  have hgen' : crs (P2.1 - P1.1) n ≠ 0 ∨ P2.2 - P1.2 ≠ 0 :=
    hgen.imp_right sub_ne_zero.mpr
  refine ((finite_rel_line (β := c - dotp n P1.1) (u_ne h12) hn hgen').image
    (· + P1.2)).subset ?_
  rintro ρ ⟨y, hy1, hy2, hyl⟩
  exact ⟨ρ - P1.2, ⟨y - P1.1, onC_sq hy1, lin_of_onC hy1 hy2, by rw [dotp_sub, hyl]⟩,
    by simp⟩

/-! ### (e2)(ii)–(iv): single levels -/

/-- Lagrange's identity in the plane. -/
theorem dotp_sq_add_crs_sq (u v : ℂ) :
    dotp u v ^ 2 + crs u v ^ 2 = (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by
  simp only [dotp, crs]; ring

/-- **(e2)(iii)** A circle passes through a fixed point `q` at exactly one level. -/
theorem point_level (P : ℂ × ℝ) (q : ℂ) :
    {ρ : ℝ | OnC P q ρ} = {‖q - P.1‖ + P.2} := by
  ext ρ
  simp only [mem_setOf_eq, mem_singleton_iff, OnC]
  constructor <;> intro h <;> linarith

/-- **(e2)(iv)** A circle is tangent to a fixed line `{⟨n, z⟩ = c}` (touching point `y`,
radius `∥ n`) only at the level `|c − ⟨n, ŝ⟩| / |n| + d`. -/
theorem tangent_level (P : ℂ × ℝ) {n : ℂ} (hn : n ≠ 0) (c : ℝ) :
    {ρ : ℝ | ∃ y, OnC P y ρ ∧ dotp n y = c ∧ crs (y - P.1) n = 0} ⊆
      {|c - dotp n P.1| / ‖n‖ + P.2} := by
  rintro ρ ⟨y, hy, hyl, hcr⟩
  have hR := onC_nonneg hy
  have hsq := onC_sq hy
  have hd : dotp n (y - P.1) = c - dotp n P.1 := by rw [dotp_sub, hyl]
  have hL := dotp_sq_add_crs_sq n (y - P.1)
  rw [hd, crs_swap, hcr, neg_zero, hsq, ← nsq] at hL
  have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have habs : |c - dotp n P.1| = ‖n‖ * (ρ - P.2) := by
    refine (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hR)).mp ?_
    rw [sq_abs, mul_pow]; linear_combination hL
  rw [mem_singleton_iff, habs]
  field_simp
  ring

/-- **(e2)(ii)** Two circles touching at `y` with opposite normals (`y` between the centres)
do so only at the level `(|ŝ₁ − ŝ₂| + d₁ + d₂) / 2`. -/
theorem opposite_level (P Q : ℂ × ℝ) :
    {ρ : ℝ | ∃ y, OnC P y ρ ∧ OnC Q y ρ ∧ crs (y - P.1) (y - Q.1) = 0 ∧
      dotp (y - P.1) (y - Q.1) ≤ 0} ⊆ {(‖P.1 - Q.1‖ + P.2 + Q.2) / 2} := by
  rintro ρ ⟨y, hP, hQ, hcr, hdt⟩
  set u := y - P.1 with hu
  set v := y - Q.1 with hv
  have hL := dotp_sq_add_crs_sq u v
  rw [hcr, ← nsq, ← nsq, sq, sq] at hL
  have hd : -dotp u v = ‖u‖ * ‖v‖ := by
    refine (sq_eq_sq₀ (by linarith) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    nlinarith
  have hdiff : P.1 - Q.1 = v - u := by simp only [hu, hv]; ring
  have hn : ‖P.1 - Q.1‖ = ‖u‖ + ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hdiff, nsq, add_sq, nsq, nsq]
    simp only [dotp, Complex.sub_re, Complex.sub_im] at hd ⊢
    linear_combination 2 * hd
  rw [mem_singleton_iff, hn, hP, hQ]
  ring

/-! ### (e1): a line in space-time meets a cone in finitely many points or passes through the
apex -/

/-- **(e1)** The line `t ↦ (y₀ + t v, ρ₀ + t w)` (not constant) meets the cone `Γ_P` at finitely
many parameters, or it passes through the apex `P` (it is then a light-like generator). -/
theorem line_in_cone (P : ℂ × ℝ) (y0 v : ℂ) (ρ0 w : ℝ) (hvw : v ≠ 0 ∨ w ≠ 0) :
    {t : ℝ | OnC P (y0 + t * v) (ρ0 + t * w)}.Finite ∨
      ∃ t : ℝ, y0 + t * v = P.1 ∧ ρ0 + t * w = P.2 := by
  set Y := y0 - P.1 with hY
  set R := ρ0 - P.2 with hR
  set c2 := v.re ^ 2 + v.im ^ 2 - w ^ 2
  set c1 := 2 * (dotp v Y - w * R)
  set c0 := Y.re ^ 2 + Y.im ^ 2 - R ^ 2
  have hroot : ∀ t : ℝ, OnC P (y0 + t * v) (ρ0 + t * w) → c2 * t ^ 2 + c1 * t + c0 = 0 := by
    intro t ht
    have h := onC_sq ht
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h
    simp only [c2, c1, c0, hY, hR, dotp, Complex.sub_re, Complex.sub_im]
    linear_combination h
  by_cases hc : c2 = 0 ∧ c1 = 0 ∧ c0 = 0
  · right
    obtain ⟨h2, h1, h0⟩ := hc
    have hw : w ≠ 0 := by
      rintro rfl
      rcases hvw with hv | hv
      · apply hv
        have hr : v.re = 0 := by nlinarith [sq_nonneg v.re, sq_nonneg v.im]
        have hi : v.im = 0 := by nlinarith [sq_nonneg v.re, sq_nonneg v.im]
        exact Complex.ext hr hi
      · exact hv rfl
    -- `Y = (R / w) v`: the squared distance vanishes
    have hz : (Y.re - R / w * v.re) ^ 2 + (Y.im - R / w * v.im) ^ 2 = 0 := by
      have e : (Y.re - R / w * v.re) ^ 2 + (Y.im - R / w * v.im) ^ 2
          = c0 - R / w * c1 + (R / w) ^ 2 * c2 := by
        simp only [c2, c1, c0, dotp]; field_simp; ring
      rw [e, h0, h1, h2]; ring
    have hA := sq_nonneg (Y.re - R / w * v.re)
    have hB := sq_nonneg (Y.im - R / w * v.im)
    have er : Y.re = R / w * v.re := by
      have : (Y.re - R / w * v.re) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff (n := 2) (a := Y.re - R / w * v.re) two_ne_zero |>.mp this]
    have ei : Y.im = R / w * v.im := by
      have : (Y.im - R / w * v.im) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff (n := 2) (a := Y.im - R / w * v.im) two_ne_zero |>.mp this]
    refine ⟨-(R / w), ?_, ?_⟩
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        simp only [hY, Complex.sub_re] at er; linarith
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        simp only [hY, Complex.sub_im] at ei; linarith
    · simp only [hR]; field_simp; ring
  · left
    set p : ℝ[X] := C c2 * X ^ 2 + C c1 * X + C c0 with hp
    have hp0 : p ≠ 0 := by
      intro h
      apply hc
      have e0 := congrArg (eval 0) h
      have e1 := congrArg (eval 1) h
      have e2 := congrArg (eval (-1)) h
      simp [hp] at e0 e1 e2
      refine ⟨by linarith, by linarith, e0⟩
    refine (finite_setOf_isRoot hp0).subset ?_
    intro t ht
    simp only [mem_setOf_eq, IsRoot, hp, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    exact hroot t ht

end RouteAGL
end RSZ
