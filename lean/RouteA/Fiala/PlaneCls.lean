import Mathlib
import RouteA.Fiala.Event

/-!
# Route A, item 8, M6 brick (d), part (D4): planar classification of the tangent cones


At a point `y` of the level set, every piece through `y` has one curved normal `e i` (the radius
`y − ŝ`) and flat normals `fl i` on the lattice lines through `y`. The germ `∫ τ(y)` depends only
on `TC = ⋃_i pcone {e i} (fl i)` (`tau_eq_tcone`). This file is pure plane algebra: it identifies
`TC` from the generic-level conditions (`Gen2`), the cover of the directions, and the inner ball.

* `Gen2 e fl n0` : nonzero normals; all flat normals are parallel to `n0`; normals in the same
  direction class are positively parallel; at most two classes; when a line is present, no
  normal is tangent to it and two classes are mirror images across it.
* `cls_interior` : with the cover of all directions and an open half-plane inside `TC` (inner
  ball), `TC = H(e a)` or `TC = H(e a) ∪ H(e b)` with `e a × e b ≠ 0`. The inner ball excludes
  the lens.
* `cls_edge` : on an edge (outward normal `n0` in every piece, cover of the inward directions),
  `TC = H(e c) ∩ H(n0)` for one `c`.
* `slater_gen2` : every subfamily has a Slater direction.
* `germ_interior`, `germ_edge` : the corresponding germs `0`, `−γ`, and `γ(e c, n0)`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory Real

/-! ### Plane algebra -/

theorem dotp_I (e n : ℂ) : dotp e (Complex.I * n) = crs n e := by
  simp only [dotp, crs, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

theorem nsq_pos_of_ne {a : ℂ} (ha : a ≠ 0) : 0 < a.re ^ 2 + a.im ^ 2 := by
  rw [← nsq]; exact pow_pos (norm_pos_iff.mpr ha) 2

theorem eq_zero_of_dotp_crs {n x : ℂ} (hn : n ≠ 0) (hc : crs n x = 0) (hd : dotp n x = 0) :
    x = 0 := by
  have hL := dotp_sq_add_crs_sq n x
  rw [hc, hd] at hL
  have hp := nsq_pos_of_ne hn
  have hx : x.re ^ 2 + x.im ^ 2 = 0 := by
    rcases mul_eq_zero.mp (show (n.re ^ 2 + n.im ^ 2) * (x.re ^ 2 + x.im ^ 2) = 0 by
      linarith) with h | h
    · linarith
    · exact h
  have hr : x.re = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  have hi : x.im = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  exact Complex.ext hr hi

theorem dotp_ne_of_par {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : crs a b = 0) : dotp a b ≠ 0 :=
  fun hd => hb (eq_zero_of_dotp_crs ha h hd)

theorem crs_self (a : ℂ) : crs a a = 0 := by simp only [crs]; ring

theorem neg_iff_of_par {a b : ℂ} (h : crs a b = 0) (hab : 0 < dotp a b) (ha : a ≠ 0) (v : ℂ) :
    dotp b v < 0 ↔ dotp a v < 0 := by
  have e := dotp_par h v
  have hq := nsq_pos_of_ne ha
  constructor
  · intro hb
    by_contra hp; push Not at hp
    nlinarith [mul_nonneg hab.le hp, mul_neg_of_pos_of_neg hq hb]
  · intro ha'
    by_contra hp; push Not at hp
    nlinarith [mul_nonneg hq.le hp, mul_neg_of_pos_of_neg hab ha']

/-- An open half-plane inside a closed half-plane: the normals are positively parallel. -/
theorem half_sub_half {w m : ℂ} (hw : w ≠ 0) (hm : m ≠ 0)
    (h : ∀ v, dotp w v < 0 → dotp m v ≤ 0) : crs w m = 0 ∧ 0 < dotp w m := by
  have key : ∀ t : ℝ, -dotp m w + t * crs w m ≤ 0 := by
    intro t
    have hv := h (-w + (t : ℂ) * (Complex.I * w)) (by
      have e : dotp w (-w + (t : ℂ) * (Complex.I * w)) = -(w.re ^ 2 + w.im ^ 2) := by
        simp only [dotp, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]; ring
      rw [e]; linarith [nsq_pos_of_ne hw])
    have e : dotp m (-w + (t : ℂ) * (Complex.I * w)) = -dotp m w + t * crs w m := by
      simp only [dotp, crs, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]; ring
    rw [e] at hv; exact hv
  have hc : crs w m = 0 := by
    by_contra hc
    have := key ((dotp m w + 1) / crs w m)
    rw [div_mul_cancel₀ _ hc] at this
    linarith
  refine ⟨hc, ?_⟩
  have h0 := key 0
  rw [zero_mul, add_zero] at h0
  rw [dotp_comm] at h0
  rcases (neg_nonpos.mp h0).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (eq_zero_of_dotp_crs hw hc h1.symm) hm

/-! ### Flat cones of normals parallel to one line -/

/-- The flat cone. -/
def flc (F : Finset ℂ) : Set ℂ := {v | ∀ n ∈ F, dotp n v ≤ 0}

theorem mem_pcone_single {e v : ℂ} {F : Finset ℂ} :
    v ∈ pcone {e} F ↔ dotp e v ≤ 0 ∧ v ∈ flc F := by
  simp [pcone, flc]

theorem dotp_neg_right (n v : ℂ) : dotp n (-v) = -dotp n v := by
  simp only [dotp, Complex.neg_re, Complex.neg_im]; ring

section Flat

variable {n0 : ℂ} {F : Finset ℂ} (hn0 : n0 ≠ 0) (hF : ∀ n ∈ F, n ≠ 0 ∧ crs n0 n = 0)
include hn0 hF

theorem flc_of_neg (h : -n0 ∈ flc F) {v : ℂ} (hv : dotp n0 v ≤ 0) : v ∈ flc F := by
  intro n hn
  have h1 := h n hn
  rw [dotp_neg_right, dotp_comm] at h1
  have hne := dotp_ne_of_par hn0 (hF n hn).1 (hF n hn).2
  have hpos : 0 < dotp n0 n := lt_of_le_of_ne (by linarith) (Ne.symm hne)
  have e := dotp_par (hF n hn).2 v
  have hq := nsq_pos_of_ne hn0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le hv]

theorem flc_of_pos (h : n0 ∈ flc F) {v : ℂ} (hv : 0 ≤ dotp n0 v) : v ∈ flc F := by
  intro n hn
  have h1 := h n hn
  rw [dotp_comm] at h1
  have hne := dotp_ne_of_par hn0 (hF n hn).1 (hF n hn).2
  have hneg : dotp n0 n < 0 := lt_of_le_of_ne h1 hne
  have e := dotp_par (hF n hn).2 v
  have hq := nsq_pos_of_ne hn0
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg.le hv]

theorem flc_of_line {v : ℂ} (hv : dotp n0 v = 0) : v ∈ flc F := by
  intro n hn
  have e := dotp_par (hF n hn).2 v
  rw [hv, mul_zero] at e
  have hq := nsq_pos_of_ne hn0
  rcases mul_eq_zero.mp e with h | h
  · linarith
  · rw [h]

theorem pos_of_not_neg (h : -n0 ∉ flc F) {v : ℂ} (hv : v ∈ flc F) : 0 ≤ dotp n0 v := by
  simp only [flc, mem_setOf_eq, not_forall, not_le] at h
  obtain ⟨n, hn, h1⟩ := h
  rw [dotp_neg_right, dotp_comm] at h1
  have hneg : dotp n0 n < 0 := by linarith
  have e := dotp_par (hF n hn).2 v
  have hq := nsq_pos_of_ne hn0
  by_contra hc; push Not at hc
  nlinarith [mul_pos_of_neg_of_neg hneg hc, mul_nonpos_of_nonneg_of_nonpos hq.le (hv n hn)]

theorem neg_of_not_pos (h : n0 ∉ flc F) {v : ℂ} (hv : v ∈ flc F) : dotp n0 v ≤ 0 := by
  simp only [flc, mem_setOf_eq, not_forall, not_le] at h
  obtain ⟨n, hn, h1⟩ := h
  rw [dotp_comm] at h1
  have e := dotp_par (hF n hn).2 v
  have hq := nsq_pos_of_ne hn0
  by_contra hc; push Not at hc
  nlinarith [mul_pos h1 hc, mul_nonpos_of_nonneg_of_nonpos hq.le (hv n hn)]

end Flat

/-! ### Generic data at a point of the level set -/

/-- The generic conditions on the normals of the pieces through a point. -/
structure Gen2 {ι : Type*} (e : ι → ℂ) (fl : ι → Finset ℂ) (n0 : ℂ) : Prop where
  ne : ∀ i, e i ≠ 0
  n0ne : n0 ≠ 0
  par : ∀ i, ∀ n ∈ fl i, n ≠ 0 ∧ crs n0 n = 0
  same : ∀ i j, crs (e i) (e j) = 0 → 0 < dotp (e i) (e j)
  three : ∀ i j k, crs (e i) (e j) ≠ 0 → crs (e i) (e k) ≠ 0 → crs (e j) (e k) ≠ 0 → False
  tan : (∃ i, (fl i).Nonempty) → ∀ i, crs n0 (e i) ≠ 0
  mir : (∃ i, (fl i).Nonempty) → ∀ i j, crs (e i) (e j) ≠ 0 →
    crs n0 (e i - e j) = 0 ∧ (e i).re ^ 2 + (e i).im ^ 2 = (e j).re ^ 2 + (e j).im ^ 2

section Gen

variable {ι : Type*} {e : ι → ℂ} {fl : ι → Finset ℂ} {n0 : ℂ}

theorem crs_neg_left (a b : ℂ) : crs (-a) b = -crs a b := by
  simp only [crs, Complex.neg_re, Complex.neg_im]; ring

theorem Gen2.neg (h : Gen2 e fl n0) : Gen2 e fl (-n0) where
  ne := h.ne
  n0ne := neg_ne_zero.mpr h.n0ne
  par i n hn := ⟨(h.par i n hn).1, by rw [crs_neg_left, (h.par i n hn).2, neg_zero]⟩
  same := h.same
  three := h.three
  tan hF i := by rw [crs_neg_left]; exact neg_ne_zero.mpr (h.tan hF i)
  mir hF i j hij := ⟨by rw [crs_neg_left, (h.mir hF i j hij).1, neg_zero],
    (h.mir hF i j hij).2⟩

theorem Gen2.cls (h : Gen2 e fl n0) {a b : ι} (hab : crs (e a) (e b) ≠ 0) (i : ι) :
    crs (e a) (e i) = 0 ∨ crs (e b) (e i) = 0 := by
  by_contra hc
  push Not at hc
  exact h.three a b i hab hc.1 hc.2

theorem Gen2.hiff (h : Gen2 e fl n0) {a i : ι} (hai : crs (e a) (e i) = 0) (v : ℂ) :
    dotp (e i) v ≤ 0 ↔ dotp (e a) v ≤ 0 :=
  nonpos_of_par hai (h.same a i hai) (h.ne a)

/-- Mirror data of two classes when a line is present. -/
theorem Gen2.mirror (h : Gen2 e fl n0) (hF : ∃ i, (fl i).Nonempty) {a b : ι}
    (hab : crs (e a) (e b) ≠ 0) :
    dotp n0 (e a) + dotp n0 (e b) = 0 ∧ crs n0 (e a) = crs n0 (e b) ∧ dotp n0 (e a) ≠ 0 := by
  obtain ⟨hc, hq⟩ := h.mir hF a b hab
  have hd : dotp n0 (e a - e b) ≠ 0 := by
    intro hd
    have := eq_zero_of_dotp_crs h.n0ne hc hd
    rw [sub_eq_zero] at this
    exact hab (by rw [this]; exact crs_self _)
  have e1 := dotp_par hc (e a + e b)
  have e2 : dotp (e a - e b) (e a + e b) = 0 := by
    simp only [dotp, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    linear_combination hq
  rw [e2, mul_zero] at e1
  have hs : dotp n0 (e a + e b) = 0 := by
    rcases mul_eq_zero.mp e1.symm with h1 | h1
    · exact absurd h1 hd
    · exact h1
  have hs' : dotp n0 (e a) + dotp n0 (e b) = 0 := by
    rw [← hs]; simp only [dotp, Complex.add_re, Complex.add_im]; ring
  have ht : crs n0 (e a) = crs n0 (e b) := by
    have : crs n0 (e a - e b) = crs n0 (e a) - crs n0 (e b) := by
      simp only [crs, Complex.sub_re, Complex.sub_im]; ring
    rw [this] at hc; linarith
  refine ⟨hs', ht, fun h0 => hab ?_⟩
  have h1 : dotp n0 (e b) = 0 := by linarith
  have hid : (n0.re ^ 2 + n0.im ^ 2) * crs (e a) (e b) =
      dotp n0 (e a) * crs n0 (e b) - dotp n0 (e b) * crs n0 (e a) := by
    simp only [dotp, crs]; ring
  rw [h0, h1, zero_mul, zero_mul, sub_zero] at hid
  rcases mul_eq_zero.mp hid with h2 | h2
  · exact absurd h2 (nsq_pos_of_ne h.n0ne).ne'
  · exact h2

/-- The difference of two mirror normals is normal to the line. -/
theorem mirror_diff {n0 ea eb : ℂ} (hc : crs n0 (ea - eb) = 0)
    (hs : dotp n0 ea + dotp n0 eb = 0) (v : ℂ) :
    (n0.re ^ 2 + n0.im ^ 2) * (dotp ea v - dotp eb v) = 2 * dotp n0 ea * dotp n0 v := by
  have e := dotp_par hc v
  have e1 : dotp (ea - eb) v = dotp ea v - dotp eb v := by
    simp only [dotp, Complex.sub_re, Complex.sub_im]; ring
  have e2 : dotp n0 (ea - eb) = 2 * dotp n0 ea := by
    have : dotp n0 (ea - eb) = dotp n0 ea - dotp n0 eb := by
      simp only [dotp, Complex.sub_re, Complex.sub_im]; ring
    rw [this]; linarith
  rw [e1, e2] at e; exact e

/-- All normals have the same tangential sign along the line. -/
theorem Gen2.tang (h : Gen2 e fl n0) (hF : ∃ i, (fl i).Nonempty) (i j : ι) :
    0 < crs n0 (e i) * crs n0 (e j) := by
  have hi := h.tan hF i
  by_cases hij : crs (e i) (e j) = 0
  · have e1 := dotp_par hij (Complex.I * n0)
    rw [dotp_I, dotp_I] at e1
    have hq := nsq_pos_of_ne (h.ne i)
    have hd := h.same i j hij
    have hsq : 0 < crs n0 (e i) ^ 2 := by positivity
    have h1 : ((e i).re ^ 2 + (e i).im ^ 2) * (crs n0 (e i) * crs n0 (e j)) =
        dotp (e i) (e j) * crs n0 (e i) ^ 2 := by linear_combination crs n0 (e i) * e1
    have h2 : 0 < ((e i).re ^ 2 + (e i).im ^ 2) * (crs n0 (e i) * crs n0 (e j)) := by
      rw [h1]; positivity
    exact pos_of_mul_pos_right h2 hq.le
  · have := (h.mir hF i j hij).1
    have e1 : crs n0 (e i - e j) = crs n0 (e i) - crs n0 (e j) := by
      simp only [crs, Complex.sub_re, Complex.sub_im]; ring
    rw [e1, sub_eq_zero] at this
    rw [← this]; exact mul_self_pos.mpr hi

end Gen

/-! ### The union of the tangent cones -/

section Cls

variable {ι : Type*} {e : ι → ℂ} {fl : ι → Finset ℂ} {n0 : ℂ}

theorem dotp_neg_left (n v : ℂ) : dotp (-n) v = -dotp n v := by
  simp only [dotp, Complex.neg_re, Complex.neg_im]; ring

theorem dotp_add_right (n a b : ℂ) : dotp n (a + b) = dotp n a + dotp n b := by
  simp only [dotp, Complex.add_re, Complex.add_im]; ring

theorem dotp_add_left (a b v : ℂ) : dotp (a + b) v = dotp a v + dotp b v := by
  simp only [dotp, Complex.add_re, Complex.add_im]; ring

/-- The union of the tangent cones. -/
def TCu (e : ι → ℂ) (fl : ι → Finset ℂ) : Set ℂ := ⋃ i, pcone {e i} (fl i)

theorem mem_TCu {v : ℂ} : v ∈ TCu e fl ↔ ∃ i, dotp (e i) v ≤ 0 ∧ v ∈ flc (fl i) := by
  simp only [TCu, mem_iUnion, mem_pcone_single]

/-- One direction class. -/
theorem tc_one (h : Gen2 e fl n0) {a : ι} (hall : ∀ i, crs (e a) (e i) = 0)
    (hcov : ∀ v, ∃ i, v ∈ flc (fl i)) : TCu e fl = {v | dotp (e a) v ≤ 0} := by
  ext v
  rw [mem_TCu, mem_setOf_eq]
  constructor
  · rintro ⟨i, h1, -⟩; exact (h.hiff (hall i) v).mp h1
  · intro hv
    obtain ⟨i, hi⟩ := hcov v
    exact ⟨i, (h.hiff (hall i) v).mpr hv, hi⟩

/-- Two classes and no line. -/
theorem tc_two_free (h : Gen2 e fl n0) {a b : ι} (hab : crs (e a) (e b) ≠ 0)
    (hF : ∀ i, fl i = ∅) : TCu e fl = {v | dotp (e a) v ≤ 0} ∪ {v | dotp (e b) v ≤ 0} := by
  ext v
  rw [mem_TCu, mem_union, mem_setOf_eq, mem_setOf_eq]
  constructor
  · rintro ⟨i, h1, -⟩
    rcases h.cls hab i with hi | hi
    · exact Or.inl ((h.hiff hi v).mp h1)
    · exact Or.inr ((h.hiff hi v).mp h1)
  · rintro (hv | hv)
    · exact ⟨a, hv, by simp [flc, hF]⟩
    · exact ⟨b, hv, by simp [flc, hF]⟩

/-- Comparison of two mirror classes on the two sides of the line. -/
theorem Gen2.sides (h : Gen2 e fl n0) (hF : ∃ i, (fl i).Nonempty) {a b : ι}
    (hab : crs (e a) (e b) ≠ 0) (hσ : 0 < dotp n0 (e a)) :
    (∀ v, 0 ≤ dotp n0 v → dotp (e b) v ≤ dotp (e a) v) ∧
      (∀ v, dotp n0 v ≤ 0 → dotp (e a) v ≤ dotp (e b) v) ∧
      (∀ v, dotp n0 v = 0 → dotp (e a) v = dotp (e b) v) := by
  obtain ⟨hs, -, -⟩ := h.mirror hF hab
  have hΔ := mirror_diff (h.mir hF a b hab).1 hs
  have hq := nsq_pos_of_ne h.n0ne
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · have := hΔ v
    nlinarith [mul_nonneg hσ.le hv]
  · have := hΔ v
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hσ.le hv]
  · have := hΔ v
    rw [hv, mul_zero] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · linarith

/-- Two mirror classes, the first one covering its own side. -/
theorem tc_mir_pos (h : Gen2 e fl n0) (hF : ∃ i, (fl i).Nonempty) {a b : ι}
    (hab : crs (e a) (e b) ≠ 0) (hσ : 0 < dotp n0 (e a)) (hcov : ∀ v, ∃ i, v ∈ flc (fl i))
    {ia : ι} (hia : crs (e a) (e ia) = 0) (hma : -n0 ∈ flc (fl ia)) :
    TCu e fl = {v | dotp (e a) v ≤ 0} ∪ {v | dotp (e b) v ≤ 0} ∨
      TCu e fl = {v | dotp (e a) v ≤ 0} := by
  obtain ⟨hP, hM, -⟩ := h.sides hF hab hσ
  by_cases hβ : ∃ ib, crs (e b) (e ib) = 0 ∧ n0 ∈ flc (fl ib)
  · obtain ⟨ib, hib, hpb⟩ := hβ
    left
    ext v
    rw [mem_TCu, mem_union, mem_setOf_eq, mem_setOf_eq]
    constructor
    · rintro ⟨i, h1, -⟩
      rcases h.cls hab i with hi | hi
      · exact Or.inl ((h.hiff hi v).mp h1)
      · exact Or.inr ((h.hiff hi v).mp h1)
    · rintro (hv | hv)
      · rcases le_total (dotp n0 v) 0 with hn | hn
        · exact ⟨ia, (h.hiff hia v).mpr hv, flc_of_neg h.n0ne (h.par ia) hma hn⟩
        · exact ⟨ib, (h.hiff hib v).mpr ((hP v hn).trans hv),
            flc_of_pos h.n0ne (h.par ib) hpb hn⟩
      · rcases le_total (dotp n0 v) 0 with hn | hn
        · exact ⟨ia, (h.hiff hia v).mpr ((hM v hn).trans hv),
            flc_of_neg h.n0ne (h.par ia) hma hn⟩
        · exact ⟨ib, (h.hiff hib v).mpr hv, flc_of_pos h.n0ne (h.par ib) hpb hn⟩
  · push Not at hβ
    right
    ext v
    rw [mem_TCu, mem_setOf_eq]
    constructor
    · rintro ⟨i, h1, h2⟩
      rcases h.cls hab i with hi | hi
      · exact (h.hiff hi v).mp h1
      · have hn := neg_of_not_pos h.n0ne (h.par i) (hβ i hi) h2
        exact (hM v hn).trans ((h.hiff hi v).mp h1)
    · intro hv
      rcases le_total (dotp n0 v) 0 with hn | hn
      · exact ⟨ia, (h.hiff hia v).mpr hv, flc_of_neg h.n0ne (h.par ia) hma hn⟩
      · obtain ⟨i, hi⟩ := hcov v
        rcases h.cls hab i with hc' | hc'
        · exact ⟨i, (h.hiff hc' v).mpr hv, hi⟩
        · exact ⟨i, (h.hiff hc' v).mpr ((hP v hn).trans hv), hi⟩

/-- **No lens.** Two mirror classes, each valid only on the far side of the line, leave no open
half-plane inside the cones. -/
theorem not_lens (h : Gen2 e fl n0) (hF : ∃ i, (fl i).Nonempty) {a b : ι}
    (hab : crs (e a) (e b) ≠ 0) (hσ : 0 < dotp n0 (e a))
    (hna : ∀ i, crs (e a) (e i) = 0 → -n0 ∉ flc (fl i))
    (hnb : ∀ i, crs (e b) (e i) = 0 → n0 ∉ flc (fl i))
    {w : ℂ} (hw : w ≠ 0) (hibp : ∀ v, dotp w v < 0 → v ∈ TCu e fl) : False := by
  obtain ⟨hs, ht, -⟩ := h.mirror hF hab
  obtain ⟨hP, hM, -⟩ := h.sides hF hab hσ
  have hq := nsq_pos_of_ne h.n0ne
  have hL : ∀ v ∈ TCu e fl, (0 ≤ dotp n0 v ∧ dotp (e a) v ≤ 0) ∨
      (dotp n0 v ≤ 0 ∧ dotp (e b) v ≤ 0) := by
    intro v hv
    obtain ⟨i, h1, h2⟩ := mem_TCu.mp hv
    rcases h.cls hab i with hi | hi
    · exact Or.inl ⟨pos_of_not_neg h.n0ne (h.par i) (hna i hi) h2, (h.hiff hi v).mp h1⟩
    · exact Or.inr ⟨neg_of_not_pos h.n0ne (h.par i) (hnb i hi) h2, (h.hiff hi v).mp h1⟩
  set m := e a + e b with hm
  have hmv : ∀ v ∈ TCu e fl, dotp m v ≤ 0 := by
    intro v hv
    rw [hm, dotp_add_left]
    rcases hL v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hP v h1; linarith
    · have := hM v h1; linarith
  have hm0 : m ≠ 0 := by
    intro h0
    have e1 : dotp m (Complex.I * n0) = crs n0 (e a) + crs n0 (e b) := by
      rw [dotp_I]; simp only [hm, crs, Complex.add_re, Complex.add_im]; ring
    rw [h0, ← ht] at e1
    simp only [dotp, Complex.zero_re, Complex.zero_im, zero_mul, add_zero] at e1
    exact h.tan hF a (by linarith)
  obtain ⟨hwm, hwm'⟩ := half_sub_half hw hm0 fun v hv => hmv v (hibp v hv)
  have hmn : dotp m n0 = 0 := by
    rw [hm, dotp_add_left, dotp_comm (e a), dotp_comm (e b)]; exact hs
  have hwn : dotp w n0 = 0 := by
    have hcm : crs m w = 0 := by rw [crs_swap, hwm, neg_zero]
    have e1 := dotp_par hcm n0
    rw [hmn, mul_zero] at e1
    rcases mul_eq_zero.mp e1 with h1 | h1
    · exact absurd h1 (nsq_pos_of_ne hm0).ne'
    · exact h1
  set K : ℝ := (|dotp (e a) m| + 1) / dotp n0 (e a) with hK
  have hKpos : 0 < K := div_pos (by positivity) hσ
  have hKσ : K * dotp n0 (e a) = |dotp (e a) m| + 1 := div_mul_cancel₀ _ hσ.ne'
  set v : ℂ := -m + (K : ℂ) * n0 with hv
  have hv1 : dotp w v = -dotp w m := by
    rw [hv, dotp_add_right, dotp_neg_right, dotp_real_mul, hwn, mul_zero, add_zero]
  have hvT := hibp v (by rw [hv1]; linarith)
  rcases hL v hvT with ⟨-, h2⟩ | ⟨h1, -⟩
  · have : dotp (e a) v = -dotp (e a) m + K * dotp (e a) n0 := by
      rw [hv, dotp_add_right, dotp_neg_right, dotp_real_mul]
    rw [dotp_comm (e a) n0, hKσ] at this
    have := le_abs_self (dotp (e a) m)
    linarith
  · have : dotp n0 v = -dotp n0 m + K * dotp n0 n0 := by
      rw [hv, dotp_add_right, dotp_neg_right, dotp_real_mul]
    rw [dotp_comm n0 m, hmn] at this
    have hnn : dotp n0 n0 = n0.re ^ 2 + n0.im ^ 2 := by simp only [dotp]; ring
    rw [hnn] at this
    nlinarith [mul_pos hKpos hq]

/-- **Interior classification.** -/
theorem cls_interior (h : Gen2 e fl n0) (hcov : ∀ v, ∃ i, v ∈ flc (fl i)) {w : ℂ}
    (hw : w ≠ 0) (hibp : ∀ v, dotp w v < 0 → v ∈ TCu e fl) :
    (∃ a, TCu e fl = {v | dotp (e a) v ≤ 0}) ∨
      ∃ a b, crs (e a) (e b) ≠ 0 ∧
        TCu e fl = {v | dotp (e a) v ≤ 0} ∪ {v | dotp (e b) v ≤ 0} := by
  obtain ⟨a0, -⟩ := hcov 0
  by_cases h2 : ∃ a b, crs (e a) (e b) ≠ 0
  · obtain ⟨a, b, hab⟩ := h2
    by_cases hF : ∃ i, (fl i).Nonempty
    · obtain ⟨a', b', hab', hσ⟩ : ∃ a' b', crs (e a') (e b') ≠ 0 ∧ 0 < dotp n0 (e a') := by
        obtain ⟨hs, -, hne⟩ := h.mirror hF hab
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact ⟨b, a, by rw [crs_swap]; exact neg_ne_zero.mpr hab, by linarith⟩
        · exact ⟨a, b, hab, hl⟩
      by_cases hα : ∃ i, crs (e a') (e i) = 0 ∧ -n0 ∈ flc (fl i)
      · obtain ⟨ia, hia, hma⟩ := hα
        rcases tc_mir_pos h hF hab' hσ hcov hia hma with h1 | h1
        · exact Or.inr ⟨a', b', hab', h1⟩
        · exact Or.inl ⟨a', h1⟩
      · push Not at hα
        by_cases hβ : ∃ i, crs (e b') (e i) = 0 ∧ n0 ∈ flc (fl i)
        · obtain ⟨ib, hib, hpb⟩ := hβ
          have hba : crs (e b') (e a') ≠ 0 := by rw [crs_swap]; exact neg_ne_zero.mpr hab'
          have hσ' : 0 < dotp (-n0) (e b') := by
            obtain ⟨hs, -, -⟩ := h.mirror hF hab'
            rw [dotp_neg_left]; linarith
          have hpb' : -(-n0) ∈ flc (fl ib) := by rwa [neg_neg]
          rcases tc_mir_pos h.neg hF hba hσ' hcov hib hpb' with h1 | h1
          · exact Or.inr ⟨b', a', hba, h1⟩
          · exact Or.inl ⟨b', h1⟩
        · push Not at hβ
          exact (not_lens h hF hab' hσ hα hβ hw hibp).elim
    · push Not at hF
      exact Or.inr ⟨a, b, hab, tc_two_free h hab hF⟩
  · push Not at h2
    exact Or.inl ⟨a0, tc_one h (fun i => h2 a0 i) hcov⟩

/-- **Edge classification.** Every piece has the outward edge normal `n0`; the inward
directions are covered. -/
theorem cls_edge (h : Gen2 e fl n0) (hn : ∀ i, n0 ∈ fl i)
    (hcov : ∀ v, dotp n0 v ≤ 0 → ∃ i, v ∈ flc (fl i)) (i0 : ι) :
    ∃ c, TCu e fl = {v | dotp (e c) v ≤ 0} ∩ {v | dotp n0 v ≤ 0} := by
  have hF : ∃ i, (fl i).Nonempty := ⟨i0, n0, hn i0⟩
  have hside : ∀ i, ∀ v ∈ flc (fl i), dotp n0 v ≤ 0 := fun i v hv => hv n0 (hn i)
  by_cases h2 : ∃ a b, crs (e a) (e b) ≠ 0
  · obtain ⟨a, b, hab⟩ := h2
    obtain ⟨a', b', hab', hσ⟩ : ∃ a' b', crs (e a') (e b') ≠ 0 ∧ 0 < dotp n0 (e a') := by
      obtain ⟨hs, -, hne⟩ := h.mirror hF hab
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact ⟨b, a, by rw [crs_swap]; exact neg_ne_zero.mpr hab, by linarith⟩
      · exact ⟨a, b, hab, hl⟩
    obtain ⟨-, hM, hE⟩ := h.sides hF hab' hσ
    by_cases hα : ∃ i, crs (e a') (e i) = 0 ∧ -n0 ∈ flc (fl i)
    · obtain ⟨ia, hia, hma⟩ := hα
      refine ⟨a', ?_⟩
      ext v
      rw [mem_TCu, mem_inter_iff, mem_setOf_eq, mem_setOf_eq]
      constructor
      · rintro ⟨i, h1, h2⟩
        have hn' := hside i v h2
        rcases h.cls hab' i with hi | hi
        · exact ⟨(h.hiff hi v).mp h1, hn'⟩
        · exact ⟨(hM v hn').trans ((h.hiff hi v).mp h1), hn'⟩
      · rintro ⟨hv, hn'⟩
        exact ⟨ia, (h.hiff hia v).mpr hv, flc_of_neg h.n0ne (h.par ia) hma hn'⟩
    · push Not at hα
      obtain ⟨ib, hib⟩ := hcov (-n0) (by
        rw [dotp_neg_right]; have := nsq_pos_of_ne h.n0ne
        simp only [dotp]; nlinarith)
      have hbcls : crs (e b') (e ib) = 0 := by
        rcases h.cls hab' ib with hi | hi
        · exact absurd hib (hα ib hi)
        · exact hi
      refine ⟨b', ?_⟩
      ext v
      rw [mem_TCu, mem_inter_iff, mem_setOf_eq, mem_setOf_eq]
      constructor
      · rintro ⟨i, h1, h2⟩
        have hn' := hside i v h2
        rcases h.cls hab' i with hi | hi
        · have hp := pos_of_not_neg h.n0ne (h.par i) (hα i hi) h2
          have h0 : dotp n0 v = 0 := le_antisymm hn' hp
          rw [← hE v h0]
          exact ⟨(h.hiff hi v).mp h1, hn'⟩
        · exact ⟨(h.hiff hi v).mp h1, hn'⟩
      · rintro ⟨hv, hn'⟩
        exact ⟨ib, (h.hiff hbcls v).mpr hv, flc_of_neg h.n0ne (h.par ib) hib hn'⟩
  · push Not at h2
    refine ⟨i0, ?_⟩
    ext v
    rw [mem_TCu, mem_inter_iff, mem_setOf_eq, mem_setOf_eq]
    constructor
    · rintro ⟨i, h1, h2'⟩
      exact ⟨(h.hiff (h2 i0 i) v).mp h1, hside i v h2'⟩
    · rintro ⟨hv, hn'⟩
      obtain ⟨i, hi⟩ := hcov v hn'
      exact ⟨i, (h.hiff (h2 i0 i) v).mpr hv, hi⟩

/-- Strict Cauchy–Schwarz for transversal vectors. -/
theorem dotp_gt_neg {a b : ℂ} (h : crs a b ≠ 0) : -(‖a‖ * ‖b‖) < dotp a b := by
  have hL := dotp_sq_add_crs_sq a b
  rw [← nsq, ← nsq] at hL
  have hc : 0 < crs a b ^ 2 := by positivity
  have hP : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  by_contra hn; push Not at hn
  nlinarith [mul_self_le_mul_self hP (show ‖a‖ * ‖b‖ ≤ -dotp a b by linarith)]

/-- **Slater directions** for every subfamily. -/
theorem slater_gen2 (h : Gen2 e fl n0) (J : Finset ι) (hJ : J.Nonempty) :
    Slater (J.biUnion fun i => ({e i} : Finset ℂ)) (J.biUnion fl) := by
  classical
  obtain ⟨i0, hi0⟩ := hJ
  by_cases hF : ∃ i, (fl i).Nonempty
  · refine ⟨((-crs n0 (e i0) : ℝ) : ℂ) * (Complex.I * n0), ?_, ?_⟩
    · intro o ho
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp ho
      rw [Finset.mem_singleton] at hi
      subst hi
      rw [dotp_real_mul, dotp_I]
      have := h.tang hF i0 i
      linarith
    · intro n hn
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hn
      rw [dotp_real_mul, dotp_I, (h.par i n hi).2, mul_zero]
  · push Not at hF
    have hfl : J.biUnion fl = ∅ := by
      ext n; simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i _ hn; rw [hF i] at hn; simp at hn
    rw [hfl]
    by_cases two : ∃ j ∈ J, crs (e i0) (e j) ≠ 0
    · obtain ⟨j, -, hj⟩ := two
      set w : ℂ := -((‖e j‖ : ℂ) * e i0 + (‖e i0‖ : ℂ) * e j) with hw
      have hn0 : 0 < ‖e i0‖ := norm_pos_iff.mpr (h.ne i0)
      have hn1 : 0 < ‖e j‖ := norm_pos_iff.mpr (h.ne j)
      have hd := dotp_gt_neg hj
      have hsq0 : dotp (e i0) (e i0) = ‖e i0‖ ^ 2 := by rw [nsq]; simp only [dotp]; ring
      have hsq1 : dotp (e j) (e j) = ‖e j‖ ^ 2 := by rw [nsq]; simp only [dotp]; ring
      have w0 : dotp (e i0) w < 0 := by
        rw [hw, dotp_neg_right, dotp_add_right, dotp_real_mul, dotp_real_mul, hsq0]
        nlinarith [mul_pos hn0 (show 0 < ‖e i0‖ * ‖e j‖ + dotp (e i0) (e j) by linarith)]
      have w1 : dotp (e j) w < 0 := by
        rw [hw, dotp_neg_right, dotp_add_right, dotp_real_mul, dotp_real_mul, hsq1,
          dotp_comm (e j) (e i0)]
        nlinarith [mul_pos hn1 (show 0 < ‖e i0‖ * ‖e j‖ + dotp (e i0) (e j) by linarith)]
      refine ⟨w, ?_, by simp⟩
      intro o ho
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp ho
      rw [Finset.mem_singleton] at hi
      subst hi
      rcases h.cls hj i with hc | hc
      · exact (neg_iff_of_par hc (h.same _ _ hc) (h.ne i0) w).mpr w0
      · exact (neg_iff_of_par hc (h.same _ _ hc) (h.ne j) w).mpr w1
    · push Not at two
      refine ⟨-e i0, ?_, by simp⟩
      intro o ho
      obtain ⟨i, hiJ, hi⟩ := Finset.mem_biUnion.mp ho
      rw [Finset.mem_singleton] at hi
      subst hi
      have hc := two i hiJ
      have := h.same i0 i hc
      rw [dotp_neg_right, dotp_comm]
      linarith

/-- **Interior germ**: `0` or `−γ`. -/
theorem germ_interior [Fintype ι] {K : ι → Set ℂ} {y : ℂ}
    (hK : ConeData K y (fun i => ({e i} : Finset ℂ)) fl) (h : Gen2 e fl n0)
    (hcov : ∀ v, ∃ i, v ∈ flc (fl i)) {w : ℂ} (hw : w ≠ 0)
    (hibp : ∀ v, dotp w v < 0 → v ∈ TCu e fl) :
    ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) = 0 ∨
      ∃ a b, crs (e a) (e b) ≠ 0 ∧ ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) =
        -arccos (dotp (e a) (e b) / (‖e a‖ * ‖e b‖)) := by
  rcases cls_interior h hcov hw hibp with ⟨a, ha⟩ | ⟨a, b, hab, hab'⟩
  · exact Or.inl (germ_half hK (h.ne a) ha)
  · exact Or.inr ⟨a, b, hab, germ_cross hK hab hab'⟩

/-- **Edge germ**: the angle `γ(e c, n0)` between an active normal and the edge normal. -/
theorem germ_edge [Fintype ι] {K : ι → Set ℂ} {y : ℂ}
    (hK : ConeData K y (fun i => ({e i} : Finset ℂ)) fl) (h : Gen2 e fl n0)
    (hn : ∀ i, n0 ∈ fl i) (hcov : ∀ v, dotp n0 v ≤ 0 → ∃ i, v ∈ flc (fl i)) (i0 : ι) :
    ∃ c, ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) =
      arccos (dotp (e c) n0 / (‖e c‖ * ‖n0‖)) := by
  obtain ⟨c, hc⟩ := cls_edge h hn hcov i0
  have hF : ∃ i, (fl i).Nonempty := ⟨i0, n0, hn i0⟩
  have hκ : crs (e c) n0 ≠ 0 := by rw [crs_swap]; exact neg_ne_zero.mpr (h.tan hF c)
  exact ⟨c, germ_wedge hK hκ hc⟩

end Cls

end RouteAGL
end RSZ
