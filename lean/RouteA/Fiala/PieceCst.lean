import Mathlib
import RouteA.Fiala.TopLoc
import RouteA.Fiala.PieceSurf

/-!
# Route A, item 8, M6 brick (c2b): the pieces of brick (a) are half-planes ∩ disc


* `mem_halfX` : `{σ · cross u v · ≤ 0}` is a constraint `halfX u v σ` of `RouteATopLoc`.
* `Tcl_eq` : the closed flat triangle is three such half-planes.
* `shadow_eq` : if `A` is off the line `pq`, `shadow A [p, q]` is three such half-planes
  (far side of `pq`, and the two sides of the cone at `A`).
* `piece_eq_interC` : at a level `u` with `u ≠ f(Z j)` for all `j`, every piece of brick (a) is
  `⋂_{c ∈ pieceC i} c`, with one disc in each `pieceC i`. Empty pieces use `emptyC`.
* `two_pi_chiN_pieces` : **(c2b)** (c1) + (c2) for the pieces of brick (a):
  `2π χ_N(pieces) = Σ_k ∫_0^{2π} τ(ℓ_k(θ), θ) dθ`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory Real ChandlerSpec
open scoped RealInnerProductSpace

/-! ### Half-planes given by `cross` -/

/-- The normal of the line `uv` in `cross u v`. -/
def nv (u v : ℂ) : ℂ := ⟨(v - u).im, -(v - u).re⟩

theorem cross_eq_dotp (u v z : ℂ) : cross u v z = dotp (nv u v) z - dotp (nv u v) u := by
  simp only [cross, dotp, nv, Complex.sub_re, Complex.sub_im]; ring

theorem nv_ne {u v : ℂ} (h : u ≠ v) : nv u v ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp only [nv, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at h1 h2
  apply Complex.ext <;> linarith

/-- The half-plane `{σ · cross u v · ≤ 0}`. -/
def halfX (u v : ℂ) (σ : ℝ) : Cst := Cst.half ((σ : ℂ) * nv u v) (σ * dotp (nv u v) u)

theorem mem_halfX {u v z : ℂ} {σ : ℝ} : z ∈ (halfX u v σ).set ↔ σ * cross u v z ≤ 0 := by
  show dotp ((σ : ℂ) * nv u v) z ≤ σ * dotp (nv u v) u ↔ _
  have e : dotp ((σ : ℂ) * nv u v) z - σ * dotp (nv u v) u = σ * cross u v z := by
    rw [cross_eq_dotp]
    simp only [dotp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  constructor <;> intro h <;> linarith

theorem ok_halfX {u v : ℂ} (h : u ≠ v) {σ : ℝ} (hσ : σ ≠ 0) : (halfX u v σ).ok :=
  mul_ne_zero (by exact_mod_cast hσ) (nv_ne h)

theorem cross_cyc (u v z : ℂ) : cross u v z = cross v z u := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

theorem cross_swap (u v z : ℂ) : cross u v z = -cross u z v := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

@[simp] theorem cross_self_left (u v : ℂ) : cross u v u = 0 := by
  simp only [cross, sub_self, Complex.zero_re, Complex.zero_im]; ring

@[simp] theorem cross_self_right (u v : ℂ) : cross u v v = 0 := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

theorem ne_of_cross_ne {u v z : ℂ} (h : cross u v z ≠ 0) : u ≠ v ∧ u ≠ z ∧ v ≠ z := by
  refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
  · subst e; simp only [cross, sub_self, Complex.zero_re, Complex.zero_im]; ring
  · subst e; simp
  · subst e; simp

/-- A point on the line `pq` is `p + l (q − p)`. -/
theorem line_param {p q P : ℂ} (hpq : p ≠ q) (h : cross p q P = 0) :
    ∃ l : ℝ, P = p + l * (q - p) := by
  have hN : (q - p).re ^ 2 + (q - p).im ^ 2 ≠ 0 := by
    intro h0
    apply hpq
    have h1 : (q - p).re = 0 := by nlinarith [sq_nonneg (q - p).re, sq_nonneg (q - p).im]
    have h2 : (q - p).im = 0 := by nlinarith [sq_nonneg (q - p).re, sq_nonneg (q - p).im]
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    apply Complex.ext <;> linarith
  refine ⟨((P - p).re * (q - p).re + (P - p).im * (q - p).im) /
    ((q - p).re ^ 2 + (q - p).im ^ 2), ?_⟩
  simp only [cross] at h
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    field_simp
    simp only [Complex.sub_re, Complex.sub_im] at h ⊢
    linear_combination (q.im - p.im) * h
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    field_simp
    simp only [Complex.sub_re, Complex.sub_im] at h ⊢
    linear_combination -(q.re - p.re) * h

/-! ### The triangle and the shadows -/

theorem Tcl_eq {s : ℝ} (hs : 0 < s) :
    Tcl s = (halfX (flatPos s 0 0) (flatPos s 1 0) 1).set ∩
      (halfX (flatPos s 1 0) (flatPos s 0 1) 1).set ∩
      (halfX (flatPos s 0 1) (flatPos s 0 0) 1).set := by
  have hk : 0 < s ^ 2 * √3 / 2 := by positivity
  ext z
  have e1 : cross (flatPos s 0 0) (flatPos s 1 0) z = -(s ^ 2 * √3 / 2) * coB s z := by
    have := cross_flatPos3 s 0 0 1 0 (coA s z) (coB s z)
    rw [flatPos_co hs.ne'] at this
    rw [this]; ring
  have e2 : cross (flatPos s 1 0) (flatPos s 0 1) z =
      -(s ^ 2 * √3 / 2) * (1 - coA s z - coB s z) := by
    have := cross_flatPos3 s 1 0 0 1 (coA s z) (coB s z)
    rw [flatPos_co hs.ne'] at this
    rw [this]; ring
  have e3 : cross (flatPos s 0 1) (flatPos s 0 0) z = -(s ^ 2 * √3 / 2) * coA s z := by
    have := cross_flatPos3 s 0 1 0 0 (coA s z) (coB s z)
    rw [flatPos_co hs.ne'] at this
    rw [this]; ring
  simp only [Tcl, mem_setOf_eq, mem_inter_iff, mem_halfX, one_mul, e1, e2, e3]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith

theorem cross_flatPos_corners {s : ℝ} (hs : 0 < s) :
    cross (flatPos s 0 0) (flatPos s 1 0) (flatPos s 0 1) ≠ 0 := by
  rw [cross_flatPos3]
  have : 0 < s ^ 2 * √3 / 2 := by positivity
  nlinarith

/-- **Shadows are three half-planes** when `A` is off the line `pq`. -/
theorem shadow_eq {A p q : ℂ} (h : cross p q A ≠ 0) :
    shadow A (segP p q) = (halfX p q (cross p q A)).set ∩ (halfX A p (-cross p q A)).set ∩
      (halfX A q (cross p q A)).set := by
  set c0 := cross p q A with hc0
  have hpq := (ne_of_cross_ne h).1
  have hApq : cross A p q = c0 := by rw [hc0, cross_cyc]
  have hAqp : cross A q p = -c0 := by rw [cross_swap, hApq]
  -- the three crossings along `[A, y]` and along `[p, q]`
  have key : ∀ (y : ℂ) (t l : ℝ), p + (l : ℂ) * (q - p) = A + (t : ℂ) * (y - A) →
      c0 + t * (cross p q y - c0) = 0 ∧ t * cross A p y = l * c0 ∧
        t * cross A q y = -((1 - l) * c0) := by
    intro y t l he
    have a1 := cross_affine p q A y t
    have a2 := cross_affine A p A y t
    have a3 := cross_affine A q A y t
    have b2 := cross_affine A p p q l
    have b3 := cross_affine A q p q l
    rw [← he, cross_edge] at a1
    rw [← he] at a2 a3
    rw [b2] at a2
    rw [b3] at a3
    simp only [cross_self_left, cross_self_right] at a2 a3
    refine ⟨a1.symm, ?_, ?_⟩
    · rw [hApq] at a2; linarith
    · rw [hAqp] at a3; linarith
  ext y
  simp only [mem_inter_iff, mem_halfX]
  constructor
  · rintro ⟨t, ht0, ht1, l, ⟨hl0, hl1⟩, he⟩
    obtain ⟨k1, k2, k3⟩ := key y t l he
    have htp : 0 < t := by
      rcases ht0.lt_or_eq with h' | h'
      · exact h'
      · exfalso; apply h; rw [← h'] at k1; linarith
    have hc2 : 0 < c0 ^ 2 := by positivity
    have q1 : t * (c0 * cross p q y) = c0 ^ 2 * (t - 1) := by linear_combination c0 * k1
    have q2 : t * (-c0 * cross A p y) = -(l * c0 ^ 2) := by linear_combination -c0 * k2
    have q3 : t * (c0 * cross A q y) = -((1 - l) * c0 ^ 2) := by linear_combination c0 * k3
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hc; push Not at hc
      nlinarith [mul_pos htp hc, mul_nonneg (sub_nonneg.mpr ht1) hc2.le]
    · by_contra hc; push Not at hc
      nlinarith [mul_pos htp hc, mul_nonneg hl0 hc2.le]
    · by_contra hc; push Not at hc
      nlinarith [mul_pos htp hc, mul_nonneg (sub_nonneg.mpr hl1) hc2.le]
  · rintro ⟨⟨h3, h1⟩, h2⟩
    have hc2 : 0 < c0 ^ 2 := by positivity
    set E := c0 ^ 2 - c0 * cross p q y with hE
    have hEpos : 0 < E := by linarith
    set t := c0 ^ 2 / E with ht
    have ht0 : 0 < t := div_pos hc2 hEpos
    have ht1 : t ≤ 1 := (div_le_one hEpos).mpr (by linarith)
    have htE : t * E = c0 ^ 2 := by rw [ht]; field_simp
    have hon : cross p q (A + (t : ℂ) * (y - A)) = 0 := by
      rw [cross_affine]
      have : c0 * (c0 + t * (cross p q y - c0)) = 0 := by linear_combination -htE
      exact (mul_eq_zero.mp this).resolve_left h
    obtain ⟨l, hl⟩ := line_param hpq hon
    obtain ⟨-, k2, k3⟩ := key y t l hl.symm
    have q2 : l * c0 ^ 2 = t * (c0 * cross A p y) := by linear_combination -c0 * k2
    have q3 : (1 - l) * c0 ^ 2 = -(t * (c0 * cross A q y)) := by linear_combination c0 * k3
    have hl0 : 0 ≤ l := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg ht0.le (show 0 ≤ c0 * cross A p y by linarith)]
    have hl1 : l ≤ 1 := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_iff.mpr (Or.inl ⟨ht0.le, h2⟩)]
    exact ⟨t, ht0.le, ht1, l, ⟨hl0, hl1⟩, hl.symm⟩

/-! ### Constraint sets of the pieces -/

open Classical in
/-- The three half-planes of the closed triangle. -/
def tclC (s : ℝ) : Finset Cst :=
  {halfX (flatPos s 0 0) (flatPos s 1 0) 1, halfX (flatPos s 1 0) (flatPos s 0 1) 1,
    halfX (flatPos s 0 1) (flatPos s 0 0) 1}

open Classical in
/-- The three half-planes of a shadow. -/
def shC (A p q : ℂ) : Finset Cst :=
  {halfX p q (cross p q A), halfX A p (-cross p q A), halfX A q (cross p q A)}

open Classical in
/-- An empty intersection that contains a disc. -/
def emptyC : Finset Cst := {Cst.disc 0 1, Cst.half 1 0, Cst.half (-1) (-1)}

theorem interC_insert (c : Cst) (F : Finset Cst) [DecidableEq Cst] :
    interC (insert c F) = c.set ∩ interC F := by
  ext z
  simp [interC]

theorem interC_union (F F' : Finset Cst) [DecidableEq Cst] :
    interC (F ∪ F') = interC F ∩ interC F' := by
  ext z
  simp only [interC, mem_iInter, mem_inter_iff, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · exact h1 c hc
    · exact h2 c hc

theorem interC_biUnion {κ : Type*} (E : Finset κ) (g : κ → Finset Cst) [DecidableEq Cst] :
    interC (E.biUnion g) = ⋂ e ∈ E, interC (g e) := by
  ext z
  simp only [interC, mem_iInter, Finset.mem_biUnion]
  constructor
  · intro h e he c hc
    exact h c ⟨e, he, hc⟩
  · rintro h c ⟨e, he, hc⟩
    exact h e he c hc

theorem interC_three (a b c : Cst) [DecidableEq Cst] :
    interC {a, b, c} = a.set ∩ b.set ∩ c.set := by
  ext z
  simp [interC, and_assoc]

theorem interC_tclC {s : ℝ} (hs : 0 < s) : interC (tclC s) = Tcl s := by
  classical
  rw [tclC, interC_three, Tcl_eq hs]

theorem interC_shC {A p q : ℂ} (h : cross p q A ≠ 0) :
    interC (shC A p q) = shadow A (segP p q) := by
  classical
  rw [shC, interC_three, shadow_eq h]

theorem interC_emptyC : interC emptyC = ∅ := by
  classical
  rw [emptyC, interC_three]
  ext z
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨_, h1⟩ h2
  change dotp 1 z ≤ 0 at h1
  change dotp (-1) z ≤ -1 at h2
  simp only [dotp, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im] at h1 h2
  linarith

theorem ok_emptyC : ∀ c ∈ emptyC, c.ok := by
  classical
  intro c hc
  simp only [emptyC, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · show (0 : ℝ) < 1; norm_num
  · show (1 : ℂ) ≠ 0; norm_num
  · show (-1 : ℂ) ≠ 0; norm_num

theorem ok_tclC {s : ℝ} (hs : 0 < s) : ∀ c ∈ tclC s, c.ok := by
  classical
  have h := ne_of_cross_ne (cross_flatPos_corners hs)
  intro c hc
  simp only [tclC, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact ok_halfX h.1 one_ne_zero
  · exact ok_halfX h.2.2 one_ne_zero
  · exact ok_halfX (Ne.symm h.2.1) one_ne_zero

theorem ok_shC {A p q : ℂ} (h : cross p q A ≠ 0) : ∀ c ∈ shC A p q, c.ok := by
  classical
  have h' := ne_of_cross_ne h
  intro c hc
  simp only [shC, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact ok_halfX h'.1 h
  · exact ok_halfX (Ne.symm h'.2.1) (neg_ne_zero.mpr h)
  · exact ok_halfX (Ne.symm h'.2.2) h

/-- The piece indices at level `u`, as a type. -/
abbrev PI (M : ℕ) (s : ℝ) (k : ℕ) (u : ℝ) : Type := {i // i ∈ pidx M s k (u + 1)}

instance (M : ℕ) (s : ℝ) (k : ℕ) (u : ℝ) : Fintype (PI M s k u) := Finset.Subtype.fintype _

section Surf

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

open Classical in
variable (Z s) in
/-- The constraints of the piece `i` at level `u`. -/
def pieceC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N
    × Fin N × Fin N)
    (u : ℝ)
    (i : PIdx S.M) : Finset Cst :=
  if GoodP Z s S T i ∧ NDp s S.k i ∧ 0 < u - fW Z s S W hW oW (S.Y i.1) then
    insert (Cst.disc (lp s S.k i.2.1) (u - fW Z s S W hW oW (S.Y i.1)))
      (tclC s ∪ i.2.2.biUnion fun e => shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2))
  else emptyC

include hs in
theorem piece_eq_interC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) (T : Fin N ×
    Fin N × Fin N)
    {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) (i : PIdx S.M) :
    piece Z s S W hW oW T u i = interC (pieceC Z s S W hW oW T u i) := by
  classical
  unfold piece pieceC
  by_cases hg : GoodP Z s S T i ∧ NDp s S.k i
  · rw [if_pos hg]
    by_cases hr : 0 < u - fW Z s S W hW oW (S.Y i.1)
    · rw [if_pos ⟨hg.1, hg.2, hr⟩, interC_insert, interC_union, interC_biUnion,
        interC_tclC hs]
      have e : (⋂ e ∈ i.2.2, interC (shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2))) =
          ⋂ e ∈ i.2.2, shadow (lp s S.k i.2.1) (segP (lp s S.k e.1) (lp s S.k e.2)) :=
        iInter₂_congr fun e he => interC_shC (hg.2 e he)
      rw [e, Kp, pieceK, inter_comm]
      rfl
    · rw [if_neg (fun h => hr h.2.2), interC_emptyC]
      have hr' : u - fW Z s S W hW oW (S.Y i.1) < 0 :=
        lt_of_le_of_ne (not_lt.mp hr) (sub_ne_zero.mpr (hu i.1))
      rw [Metric.closedBall_eq_empty.mpr hr', inter_empty]
  · rw [if_neg hg, if_neg (fun h => hg ⟨h.1, h.2.1⟩), interC_emptyC]

include hs in
theorem ok_pieceC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T :
    Fin N × Fin N ×
    Fin N) (u : ℝ)
    (i : PIdx S.M) : ∀ c ∈ pieceC Z s S W hW oW T u i, c.ok := by
  classical
  unfold pieceC
  split_ifs with hg
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hg.2.2
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ok_tclC hs c hc
    · obtain ⟨e, he, hc⟩ := Finset.mem_biUnion.mp hc
      exact ok_shC (hg.2.1 e he) c hc
  · exact ok_emptyC

theorem disc_mem_pieceC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ) (i : PIdx S.M) : ∃ c r, Cst.disc c r ∈ pieceC Z s S W hW oW T u i := by
  classical
  unfold pieceC
  split_ifs
  · exact ⟨_, _, Finset.mem_insert_self _ _⟩
  · exact ⟨0, 1, by simp [emptyC]⟩

open Classical in
variable (Z s) in
/-- All constraints at level `u`. -/
def allC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ) :
    Finset Cst :=
  (pidx S.M s S.k (u + 1)).biUnion (pieceC Z s S W hW oW T u)

/-- The disc parameters of a constraint. -/
def discP : Cst → Finset (ℂ × ℝ)
  | Cst.half _ _ => ∅
  | Cst.disc c r => {(c, r)}

open Classical in
variable (Z s) in
/-- The circles at level `u`. -/
def circC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ) :
    Finset (ℂ × ℝ) :=
  (allC Z s S W hW oW T u).biUnion discP

open Classical in
variable (Z s) in
/-- The fixed points at level `u`: `Xset` and the corners of the triangle. -/
def fixC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ) :
    Finset ℂ :=
  (finite_Xset (allC Z s S W hW oW T u)).toFinset ∪ {flatPos s 0 0, flatPos s 1 0, flatPos s 0 1}

theorem mem_circC {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N} {u : ℝ}
    {p : ℂ × ℝ} : p ∈ circC Z s S W hW oW T u ↔ Cst.disc p.1 p.2 ∈ allC Z s S W hW oW T u := by
  classical
  unfold circC
  constructor
  · intro h
    obtain ⟨c, hc, hp⟩ := Finset.mem_biUnion.mp h
    rcases c with ⟨n, c⟩ | ⟨c, r⟩
    · simp [discP] at hp
    · simp only [discP, Finset.mem_singleton] at hp
      rw [hp]; exact hc
  · intro h
    exact Finset.mem_biUnion.mpr ⟨_, h, by simp [discP]⟩

include hs in
theorem ok_allC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T :
    Fin N × Fin N ×
    Fin N) (u : ℝ) :
    ∀ c ∈ allC Z s S W hW oW T u, c.ok := by
  classical
  intro c hc
  obtain ⟨i, -, hc⟩ := Finset.mem_biUnion.mp hc
  exact ok_pieceC hs S W hW oW T u i c hc

include hs in
theorem circC_ne {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N} {u : ℝ} :
    ∀ p ∈ circC Z s S W hW oW T u, p.2 ≠ 0 := fun p hp =>
  (show (0 : ℝ) < p.2 from ok_allC hs S W hW oW T u _ (mem_circC.mp hp)).ne'

theorem pieceC_sub (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    (T : Fin N × Fin N
    × Fin N) (u : ℝ)
    (i : PI S.M s S.k u) : pieceC Z s S W hW oW T u i.1 ⊆ allC Z s S W hW oW T u := by
  classical
  intro c hc
  exact Finset.mem_biUnion.mpr ⟨i.1, i.2, hc⟩

theorem Xset_sub_fixC (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    (T : Fin N × Fin
    N × Fin N)
    (u : ℝ) : Xset (allC Z s S W hW oW T u) ⊆ fixC Z s S W hW oW T u := by
  classical
  intro y hy
  simp only [fixC, Finset.coe_union, Set.Finite.coe_toFinset]
  exact Or.inl hy

include hs in
/-- **(c2b).** (c1) + (c2) for the pieces of brick (a) at a level `u` with `u ≠ f(Z j)`. -/
theorem two_pi_chiN_pieces (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M →
    NNReal) (T : Fin N
    × Fin N × Fin N)
    {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) :
    2 * π * (chiN (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) : ℝ) =
      ∑ k, ∫ θ in Ioc 0 (2 * π),
        (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ
          (ell (circC Z s S W hW oW T u) (fixC Z s S W hW oW T u) k θ) : ℝ) := by
  have e : (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) =
      fun i => interC (pieceC Z s S W hW oW T u i.1) :=
    funext fun i => piece_eq_interC hs S W hW oW T hu i.1
  rw [e]
  exact two_pi_chiN_cst (allC Z s S W hW oW T u) (ok_allC hs S W hW oW T u) _
    (pieceC_sub S W hW oW T u) (fun i => disc_mem_pieceC S W hW oW T u i.1) _
    (Xset_sub_fixC S W hW oW T u) _ (fun c r h => mem_circC.mpr h) (circC_ne hs)

end Surf

end RouteAGL
end RSZ
