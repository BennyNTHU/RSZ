import Mathlib
import RouteA.Fiala.PlaneCls

/-!
# Route A, item 8, M6 brick (d), (D1): generic levels


Candidates are apexes `P = (ŝ, d)` with `ŝ` a lattice point of the box and `d` in a finite set
of offsets; lattice lines pass through two distinct lattice points of the box. The exceptional
levels `Exc s k R Dv` are the levels of the five events of (e2):

* `ExcPt`: a circle through the meeting point of two transversal lattice lines;
* `ExcTan`: a circle tangent to a lattice line;
* `ExcOpp`: two circles with opposite normals at a common point;
* `ExcTri`: three pairwise non-light-like circles through one point;
* `ExcTwo`: two non-light-like circles and a lattice line through one point, unless the two
  apexes are a mirror pair for the line (`ŝ₂ − ŝ₁ ∥` normal, `d₁ = d₂`).

`finite_Exc`: this set is finite. At a level outside it, `gen_pt`, `gen_tan`, `gen_opp`,
`gen_tri`, `gen_mir` give (S1)–(S4) of the design.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real

/-! ### Lattice points and lines -/

/-- The lattice points of the box, as points of `ℂ`. -/
def LP (s : ℝ) (k : ℕ) (R : ℝ) : Finset ℂ := (pts s k R).image (lp s k)

/-- Lattice lines: pairs of distinct lattice points. -/
def Lines (s : ℝ) (k : ℕ) (R : ℝ) : Finset (ℂ × ℂ) := (LP s k R ×ˢ LP s k R).filter fun L => L.1 ≠
    L.2

/-- `y` lies on the line `L`. -/
def OnL (L : ℂ × ℂ) (y : ℂ) : Prop := cross L.1 L.2 y = 0

/-- A normal of the line `L`. -/
def nvL (L : ℂ × ℂ) : ℂ := nv L.1 L.2

theorem onL_iff {L : ℂ × ℂ} {y : ℂ} : OnL L y ↔ dotp (nvL L) y = dotp (nvL L) L.1 := by
  rw [OnL, cross_eq_dotp, nvL, sub_eq_zero]

theorem nvL_ne {s R : ℝ} {k : ℕ} {L : ℂ × ℂ} (hL : L ∈ Lines s k R) : nvL L ≠ 0 :=
  nv_ne (Finset.mem_filter.mp hL).2

theorem mem_Lines {s R : ℝ} {k : ℕ} {L : ℂ × ℂ} :
    L ∈ Lines s k R ↔ L.1 ∈ LP s k R ∧ L.2 ∈ LP s k R ∧ L.1 ≠ L.2 := by
  simp only [Lines, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Two transversal lines meet in at most one point. -/
theorem eq_of_two_lines {n n' x : ℂ} (h : crs n n' ≠ 0) (h1 : dotp n x = 0)
    (h2 : dotp n' x = 0) : x = 0 := by
  have e1 : crs n n' * x.re = n'.im * dotp n x - n.im * dotp n' x := by
    simp only [crs, dotp]; ring
  have e2 : crs n n' * x.im = n.re * dotp n' x - n'.re * dotp n x := by
    simp only [crs, dotp]; ring
  rw [h1, h2] at e1 e2
  apply Complex.ext
  · simpa [h] using e1
  · simpa [h] using e2

/-- A light-like pair of circles through `y` has parallel normals at `y`. -/
theorem crs_of_lightLike {P Q : ℂ × ℝ} {y : ℂ} {ρ : ℝ} (hP : OnC P y ρ) (hQ : OnC Q y ρ)
    (h : LightLike P Q) : crs (y - P.1) (y - Q.1) = 0 := by
  set a := y - P.1 with ha
  set b := y - Q.1 with hb
  have hd : P.2 - Q.2 = ‖b‖ - ‖a‖ := by unfold OnC at hP hQ; linarith
  have h1 : ‖P.1 - Q.1‖ ^ 2 = (‖b‖ - ‖a‖) ^ 2 := by rw [h, sq_abs, hd]
  rw [nsq] at h1
  have hre : (P.1 - Q.1).re = b.re - a.re := by simp [ha, hb]
  have him : (P.1 - Q.1).im = b.im - a.im := by simp [ha, hb]
  rw [hre, him] at h1
  have na := nsq a
  have nb := nsq b
  have key : dotp a b = ‖a‖ * ‖b‖ := by
    simp only [dotp]
    linear_combination (-1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * na - (1 / 2 : ℝ) * nb
  have hL := dotp_sq_add_crs_sq a b
  rw [key, ← nsq, ← nsq] at hL
  have : crs a b ^ 2 = 0 := by nlinarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-! ### The exceptional levels -/

/-- Circle through the meeting point of two transversal lattice lines. -/
def ExcPt (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : Set ℝ :=
  {ρ | ∃ P ∈ LP s k R ×ˢ Dv, ∃ L ∈ Lines s k R, ∃ L' ∈ Lines s k R, crs (nvL L) (nvL L') ≠ 0 ∧
    ∃ y, OnL L y ∧ OnL L' y ∧ OnC P y ρ}

/-- Circle tangent to a lattice line. -/
def ExcTan (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : Set ℝ :=
  {ρ | ∃ P ∈ LP s k R ×ˢ Dv, ∃ L ∈ Lines s k R, ∃ y, OnC P y ρ ∧ OnL L y ∧
    crs (y - P.1) (nvL L) = 0}

/-- Opposite normals. -/
def ExcOpp (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : Set ℝ :=
  {ρ | ∃ P ∈ LP s k R ×ˢ Dv, ∃ Q ∈ LP s k R ×ˢ Dv, ∃ y, OnC P y ρ ∧ OnC Q y ρ ∧
    crs (y - P.1) (y - Q.1) = 0 ∧ dotp (y - P.1) (y - Q.1) ≤ 0}

/-- Three pairwise non-light-like circles through a point. -/
def ExcTri (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : Set ℝ :=
  {ρ | ∃ P ∈ LP s k R ×ˢ Dv, ∃ Q ∈ LP s k R ×ˢ Dv, ∃ Q' ∈ LP s k R ×ˢ Dv,
    ¬LightLike P Q ∧ ¬LightLike P Q' ∧ ¬LightLike Q Q' ∧
    ∃ y, OnC P y ρ ∧ OnC Q y ρ ∧ OnC Q' y ρ}

/-- Two non-light-like circles and a lattice line through a point, not a mirror pair. -/
def ExcTwo (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : Set ℝ :=
  {ρ | ∃ P ∈ LP s k R ×ˢ Dv, ∃ Q ∈ LP s k R ×ˢ Dv, ∃ L ∈ Lines s k R, ¬LightLike P Q ∧
    (crs (Q.1 - P.1) (nvL L) ≠ 0 ∨ Q.2 ≠ P.2) ∧ ∃ y, OnC P y ρ ∧ OnC Q y ρ ∧ OnL L y}

/-- **The exceptional levels.** -/
def Exc (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : Set ℝ :=
  ExcPt s k R Dv ∪ ExcTan s k R Dv ∪ ExcOpp s k R Dv ∪ ExcTri s k R Dv ∪ ExcTwo s k R Dv

theorem finite_ex {α : Type*} (S : Finset α) (F : α → Set ℝ) (hF : ∀ a ∈ S, (F a).Finite) :
    {ρ | ∃ a ∈ S, ρ ∈ F a}.Finite := by
  refine (S.finite_toSet.biUnion hF).subset ?_
  rintro ρ ⟨a, ha, h⟩
  exact mem_iUnion₂.mpr ⟨a, ha, h⟩

theorem finite_ExcPt (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : (ExcPt s k R Dv).Finite := by
  classical
  refine (finite_ex ((LP s k R ×ˢ Dv) ×ˢ Lines s k R ×ˢ Lines s k R)
    (fun x => {ρ | crs (nvL x.2.1) (nvL x.2.2) ≠ 0 ∧
      ∃ y, OnL x.2.1 y ∧ OnL x.2.2 y ∧ OnC x.1 y ρ}) ?_).subset ?_
  · rintro ⟨P, L, L'⟩ -
    refine Set.Subsingleton.finite ?_
    rintro ρ ⟨h, y, h1, h2, h3⟩ ρ' ⟨-, y', h1', h2', h3'⟩
    have hy : y - y' = 0 := eq_of_two_lines h
      (by rw [dotp_sub, (onL_iff.mp h1), (onL_iff.mp h1'), sub_self])
      (by rw [dotp_sub, (onL_iff.mp h2), (onL_iff.mp h2'), sub_self])
    rw [sub_eq_zero] at hy
    subst hy
    unfold OnC at h3 h3'
    linarith
  · rintro ρ ⟨P, hP, L, hL, L', hL', h⟩
    exact ⟨(P, L, L'), Finset.mem_product.mpr ⟨hP, Finset.mem_product.mpr ⟨hL, hL'⟩⟩, h⟩

theorem finite_ExcTan (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : (ExcTan s k R Dv).Finite := by
  classical
  refine (finite_ex ((LP s k R ×ˢ Dv) ×ˢ Lines s k R)
    (fun x => {ρ | ∃ y, OnC x.1 y ρ ∧ OnL x.2 y ∧ crs (y - x.1.1) (nvL x.2) = 0}) ?_).subset ?_
  · rintro ⟨P, L⟩ hx
    have hL := (Finset.mem_product.mp hx).2
    refine (Set.finite_singleton
      (|dotp (nvL L) L.1 - dotp (nvL L) P.1| / ‖nvL L‖ + P.2)).subset ?_
    rintro ρ ⟨y, h1, h2, h3⟩
    exact tangent_level P (nvL_ne hL) _ ⟨y, h1, onL_iff.mp h2, h3⟩
  · rintro ρ ⟨P, hP, L, hL, h⟩
    exact ⟨(P, L), Finset.mem_product.mpr ⟨hP, hL⟩, h⟩

theorem finite_ExcOpp (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : (ExcOpp s k R Dv).Finite := by
  classical
  refine (finite_ex ((LP s k R ×ˢ Dv) ×ˢ (LP s k R ×ˢ Dv))
    (fun x => {ρ | ∃ y, OnC x.1 y ρ ∧ OnC x.2 y ρ ∧ crs (y - x.1.1) (y - x.2.1) = 0 ∧
      dotp (y - x.1.1) (y - x.2.1) ≤ 0}) ?_).subset ?_
  · rintro ⟨P, Q⟩ -
    exact (Set.finite_singleton _).subset (opposite_level P Q)
  · rintro ρ ⟨P, hP, Q, hQ, h⟩
    exact ⟨(P, Q), Finset.mem_product.mpr ⟨hP, hQ⟩, h⟩

theorem finite_ExcTri (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : (ExcTri s k R Dv).Finite := by
  classical
  refine (finite_ex ((LP s k R ×ˢ Dv) ×ˢ (LP s k R ×ˢ Dv) ×ˢ (LP s k R ×ˢ Dv))
    (fun x => {ρ | ¬LightLike x.1 x.2.1 ∧ ¬LightLike x.1 x.2.2 ∧ ¬LightLike x.2.1 x.2.2 ∧
      ∃ y, OnC x.1 y ρ ∧ OnC x.2.1 y ρ ∧ OnC x.2.2 y ρ}) ?_).subset ?_
  · rintro ⟨P, Q, Q'⟩ -
    by_cases h : ¬LightLike P Q ∧ ¬LightLike P Q' ∧ ¬LightLike Q Q'
    · refine (finite_triple h.1 h.2.1 h.2.2).subset ?_
      rintro ρ ⟨-, -, -, hy⟩
      exact hy
    · refine Set.finite_empty.subset ?_
      rintro ρ ⟨h1, h2, h3, -⟩
      exact h ⟨h1, h2, h3⟩
  · rintro ρ ⟨P, hP, Q, hQ, Q', hQ', h⟩
    exact ⟨(P, Q, Q'), Finset.mem_product.mpr ⟨hP, Finset.mem_product.mpr ⟨hQ, hQ'⟩⟩, h⟩

theorem finite_ExcTwo (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : (ExcTwo s k R Dv).Finite := by
  classical
  refine (finite_ex ((LP s k R ×ˢ Dv) ×ˢ (LP s k R ×ˢ Dv) ×ˢ Lines s k R)
    (fun x => {ρ | ¬LightLike x.1 x.2.1 ∧ (crs (x.2.1.1 - x.1.1) (nvL x.2.2) ≠ 0 ∨
      x.2.1.2 ≠ x.1.2) ∧ ∃ y, OnC x.1 y ρ ∧ OnC x.2.1 y ρ ∧ OnL x.2.2 y}) ?_).subset ?_
  · rintro ⟨P, Q, L⟩ hx
    have hL := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2
    by_cases h : ¬LightLike P Q ∧ (crs (Q.1 - P.1) (nvL L) ≠ 0 ∨ Q.2 ≠ P.2)
    · refine (finite_two_line (c := dotp (nvL L) L.1) h.1 (nvL_ne hL) h.2).subset ?_
      rintro ρ ⟨-, -, y, h1, h2, h3⟩
      exact ⟨y, h1, h2, onL_iff.mp h3⟩
    · refine Set.finite_empty.subset ?_
      rintro ρ ⟨h1, h2, -⟩
      exact h ⟨h1, h2⟩
  · rintro ρ ⟨P, hP, Q, hQ, L, hL, h⟩
    exact ⟨(P, Q, L), Finset.mem_product.mpr ⟨hP, Finset.mem_product.mpr ⟨hQ, hL⟩⟩, h⟩

/-- **The exceptional levels are finite.** -/
theorem finite_Exc (s : ℝ) (k : ℕ) (R : ℝ) (Dv : Finset ℝ) : (Exc s k R Dv).Finite :=
  ((((finite_ExcPt s k R Dv).union (finite_ExcTan s k R Dv)).union (finite_ExcOpp s k R Dv)).union
    (finite_ExcTri s k R Dv)).union (finite_ExcTwo s k R Dv)

/-! ### Generic levels: (S1)–(S4) -/

section Gen

variable {s R ρ : ℝ} {k : ℕ} {Dv : Finset ℝ} (hρ : ρ ∉ Exc s k R Dv)
include hρ

/-- **(S1)** Lattice lines through a point of a candidate circle are parallel. -/
theorem gen_pt {P : ℂ × ℝ} (hP : P ∈ LP s k R ×ˢ Dv) {y : ℂ} (hy : OnC P y ρ) {L L' : ℂ × ℂ}
    (hL : L ∈ Lines s k R) (hL' : L' ∈ Lines s k R) (h1 : OnL L y) (h2 : OnL L' y) :
    crs (nvL L) (nvL L') = 0 := by
  by_contra h
  exact hρ (Or.inl (Or.inl (Or.inl (Or.inl ⟨P, hP, L, hL, L', hL', h, y, h1, h2, hy⟩))))

/-- **(S3)** No candidate circle is tangent to a lattice line. -/
theorem gen_tan {P : ℂ × ℝ} (hP : P ∈ LP s k R ×ˢ Dv) {y : ℂ} (hy : OnC P y ρ) {L : ℂ × ℂ}
    (hL : L ∈ Lines s k R) (h1 : OnL L y) : crs (y - P.1) (nvL L) ≠ 0 := by
  intro h
  exact hρ (Or.inl (Or.inl (Or.inl (Or.inr ⟨P, hP, L, hL, y, hy, h1, h⟩))))

/-- **(S2a)** Parallel normals point the same way. -/
theorem gen_opp {P Q : ℂ × ℝ} (hP : P ∈ LP s k R ×ˢ Dv) (hQ : Q ∈ LP s k R ×ˢ Dv) {y : ℂ}
    (hy : OnC P y ρ) (hy' : OnC Q y ρ) (h : crs (y - P.1) (y - Q.1) = 0) :
    0 < dotp (y - P.1) (y - Q.1) := by
  by_contra h'
  push Not at h'
  exact hρ (Or.inl (Or.inl (Or.inr ⟨P, hP, Q, hQ, y, hy, hy', h, h'⟩)))

/-- **(S2b)** No three pairwise transversal normals. -/
theorem gen_tri {P Q Q' : ℂ × ℝ} (hP : P ∈ LP s k R ×ˢ Dv) (hQ : Q ∈ LP s k R ×ˢ Dv)
    (hQ' : Q' ∈ LP s k R ×ˢ Dv) {y : ℂ} (h1 : OnC P y ρ) (h2 : OnC Q y ρ) (h3 : OnC Q' y ρ)
    (t12 : crs (y - P.1) (y - Q.1) ≠ 0) (t13 : crs (y - P.1) (y - Q'.1) ≠ 0)
    (t23 : crs (y - Q.1) (y - Q'.1) ≠ 0) : False :=
  hρ (Or.inl (Or.inr ⟨P, hP, Q, hQ, Q', hQ', fun h => t12 (crs_of_lightLike h1 h2 h),
    fun h => t13 (crs_of_lightLike h1 h3 h), fun h => t23 (crs_of_lightLike h2 h3 h),
    y, h1, h2, h3⟩))

/-- **(S4)** Two transversal normals and a lattice line: a mirror pair. -/
theorem gen_mir {P Q : ℂ × ℝ} (hP : P ∈ LP s k R ×ˢ Dv) (hQ : Q ∈ LP s k R ×ˢ Dv) {y : ℂ}
    (h1 : OnC P y ρ) (h2 : OnC Q y ρ) (t : crs (y - P.1) (y - Q.1) ≠ 0) {L : ℂ × ℂ}
    (hL : L ∈ Lines s k R) (h3 : OnL L y) :
    crs (Q.1 - P.1) (nvL L) = 0 ∧ Q.2 = P.2 := by
  by_contra h
  rw [not_and_or] at h
  exact hρ (Or.inr ⟨P, hP, Q, hQ, L, hL, fun h' => t (crs_of_lightLike h1 h2 h'),
    h.imp_right fun h' => h', y, h1, h2, h3⟩)

end Gen

end RouteAGL
end RSZ
