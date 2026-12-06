import Mathlib
import RouteA.Surface.Last

/-!
# Route A, item 8, milestone M4: candidate functions for `d_L` from a vertex


Every triangle of `g_L` is equilateral of side `s`, so reflecting an apex across the opposite
side is `W ↦ X + Y − W` (`refl_equi`). The unfolded vertex positions of a strip therefore stay
on the triangular lattice `s (ℤ + ℤ ω)` (`JunData.pos_lat`). In a lattice triangle every
lattice point has integer coordinates (`lat_coords`, Cramer with determinant `±1`).

A vertex lying on a triangle of `𝒯` is one of its corners (`vertex_corner`). With
`last_source`, this gives the candidate form of `d_L` from a vertex `Z j₀` at an interior point
`x` of `T ∈ 𝒯` with coordinates `(a, b)`:

* `cand_of_chain` : every chain `Z j₀ → x` costs at least `d_L(Z j₀, Z j) + |(a, b) − (α, β)|_s`
  for some vertex `Z j` and integers `α, β`, with `d_L(Z j, x) ≤ |(a, b) − (α, β)|_s`;
* `dL_vertex_min` : the infimum is attained, so `d_L(Z j₀, x)` equals one such candidate, and
  every candidate valid at `x` is `≥ d_L(Z j₀, x)` (triangle inequality). Candidates with
  value `≤ R` have `|α|, |β| ≤ 2R/s + 1`, so on each triangle `d_L` is a minimum of
  finitely many functions `d + s‖(a, b) − (α, β)‖` (paper Step 2).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec ComplexConjugate
open scoped RealInnerProductSpace

section Lattice

/-- The triangular lattice `s (ℤ + ℤ ω)`. -/
def Lat (s : ℝ) : Set ℂ := {z | ∃ m n : ℤ, z = (s : ℂ) * ((m : ℂ) + (n : ℂ) * omega6)}

theorem lat_add_sub {s : ℝ} {X Y W : ℂ} (hX : X ∈ Lat s) (hY : Y ∈ Lat s) (hW : W ∈ Lat s) :
    X + Y - W ∈ Lat s := by
  obtain ⟨a, b, rfl⟩ := hX
  obtain ⟨c, d, rfl⟩ := hY
  obtain ⟨e, f, rfl⟩ := hW
  exact ⟨a + c - e, b + d - f, by push_cast; ring⟩

/-- Reflecting the apex of an equilateral triangle across the opposite side. -/
theorem refl_equi {X Y W : ℂ} (hXY : X ≠ Y) (h1 : ‖W - X‖ = ‖Y - X‖)
    (h2 : ‖W - Y‖ = ‖Y - X‖) : refl X Y W = X + Y - W := by
  have hd : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  have hn : ‖Y - X‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  set w := (W - X) / (Y - X) with hw
  have hW : W = X + (Y - X) * w := by rw [hw]; field_simp; ring
  have n1 : ‖w‖ = 1 := by
    rw [hW, add_sub_cancel_left, norm_mul] at h1
    exact (mul_eq_left₀ hn).mp h1
  have n2 : ‖w - 1‖ = 1 := by
    rw [show W - Y = (Y - X) * (w - 1) by rw [hW]; ring, norm_mul] at h2
    exact (mul_eq_left₀ hn).mp h2
  have e1 := sq_norm_eq w
  have e2 := sq_norm_eq (w - 1)
  rw [n1] at e1
  rw [n2] at e2
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at e2
  have hre : w.re = 1 / 2 := by linear_combination (e2 - e1) / 2
  have hc : conj w = 1 - w := Complex.ext (by simp [hre]; norm_num) (by simp)
  rw [refl, ← hw, hc]
  rw [hW]
  ring

/-- In a lattice equilateral triangle, every lattice point has integer coordinates. -/
theorem lat_coords {ι : Type*} {s : ℝ} (hs : 0 < s) {P : ι → ℂ} {t : ι × ι × ι}
    (hE : Equi s P t) (h1 : P t.1 ∈ Lat s) (h2 : P t.2.1 ∈ Lat s) (h3 : P t.2.2 ∈ Lat s)
    {W : ℂ} (hW : W ∈ Lat s) : ∃ α β : ℤ, W = placeOf P t α β := by
  have hc := equi_cross_sq hE
  obtain ⟨m1, n1, e1⟩ := h1
  obtain ⟨m2, n2, e2⟩ := h2
  obtain ⟨m3, n3, e3⟩ := h3
  obtain ⟨m, n, rfl⟩ := hW
  rw [e1, e2, e3] at hc
  have hor : omega6.re = 1 / 2 := rfl
  have hoi : omega6.im = √3 / 2 := rfl
  have hcr : cross ((s : ℂ) * ((m1 : ℂ) + (n1 : ℂ) * omega6)) ((s : ℂ) * ((m2 : ℂ) + (n2 : ℂ) * omega6))
      ((s : ℂ) * ((m3 : ℂ) + (n3 : ℂ) * omega6)) =
      -(s ^ 2 * (√3 / 2) * (((m2 - m1) * (n3 - n1) - (m3 - m1) * (n2 - n1) : ℤ) : ℝ)) := by
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, hor, hoi]
    push_cast
    ring
  rw [hcr] at hc
  set e : ℤ := (m2 - m1) * (n3 - n1) - (m3 - m1) * (n2 - n1) with he
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs4 : (3 / 4 * s ^ 4) * ((e : ℝ) ^ 2 - 1) = 0 := by
    linear_combination hc - (s ^ 4 * (e : ℝ) ^ 2 / 4) * h3
  have hee : e * e = 1 := by
    have : (e : ℝ) ^ 2 - 1 = 0 :=
      (mul_eq_zero.mp hs4).resolve_left (by positivity)
    have : (e : ℝ) * e = 1 := by linear_combination this
    exact_mod_cast this
  refine ⟨e * ((m - m1) * (n3 - n1) - (n - n1) * (m3 - m1)),
    e * ((m2 - m1) * (n - n1) - (n2 - n1) * (m - m1)), ?_⟩
  have hA : e * ((m - m1) * (n3 - n1) - (n - n1) * (m3 - m1)) * (m2 - m1) +
      e * ((m2 - m1) * (n - n1) - (n2 - n1) * (m - m1)) * (m3 - m1) = m - m1 := by
    rw [he] at hee ⊢; linear_combination (m - m1) * hee
  have hB : e * ((m - m1) * (n3 - n1) - (n - n1) * (m3 - m1)) * (n2 - n1) +
      e * ((m2 - m1) * (n - n1) - (n2 - n1) * (m - m1)) * (n3 - n1) = n - n1 := by
    rw [he] at hee ⊢; linear_combination (n - n1) * hee
  have hA' : ((e * ((m - m1) * (n3 - n1) - (n - n1) * (m3 - m1)) * (m2 - m1) +
      e * ((m2 - m1) * (n - n1) - (n2 - n1) * (m - m1)) * (m3 - m1) : ℤ) : ℂ) =
      ((m - m1 : ℤ) : ℂ) := by rw [hA]
  have hB' : ((e * ((m - m1) * (n3 - n1) - (n - n1) * (m3 - m1)) * (n2 - n1) +
      e * ((m2 - m1) * (n - n1) - (n2 - n1) * (m - m1)) * (n3 - n1) : ℤ) : ℂ) =
      ((n - n1 : ℤ) : ℂ) := by rw [hB]
  push_cast at hA' hB'
  simp only [placeOf, e1, e2, e3]
  push_cast
  linear_combination (-(s : ℂ)) * hA' + (-(s : ℂ) * omega6) * hB'

end Lattice

namespace JunData

variable {N : ℕ} {D : JunData N} {Z : Fin N → Space}

/-- The unfolded vertex positions lie on the triangular lattice. -/
theorem pos_lat (hD : D.Valid Z) {s : ℝ} (hs : 0 < s) :
    ∀ k ≤ D.n, ∀ x, D.pos s k x ∈ Lat s := by
  intro k
  induction k with
  | zero =>
    intro _ x
    simp only [pos]
    split_ifs
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | succ k ih =>
    intro hk x
    have hk' : k < D.n := by omega
    by_cases hx : x = D.O' k
    · rw [hx, pos_succ_O']
      have hE := equi_pos hD hs k hk'.le
      rw [st_lt hk'] at hE
      obtain ⟨f1, f2, f3⟩ := hE
      have hXY : D.pos s k (D.I k) ≠ D.pos s k (D.J k) := by
        intro h
        rw [h, sub_self, norm_zero] at f1
        linarith
      rw [refl_equi hXY (by rw [f2, f1]) (by rw [f3, f1])]
      exact lat_add_sub (ih hk'.le _) (ih hk'.le _) (ih hk'.le _)
    · rw [pos_succ_of_ne s k hx]
      exact ih hk'.le x

end JunData

section Corner

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

/-- **A vertex lying on a triangle of `𝒯` is one of its corners.** -/
theorem vertex_corner {t : Fin N × Fin N × Fin N}
    (ht : strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2) {j : Fin N} {a b : ℝ}
    (h : OnTri Z t (Z j) a b) : a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by
  obtain ⟨u, hu1, hu2, hu0, hle⟩ := weakExposed_of_triple ((generic_props hZ hinj hpos).2.2.2.2
    _ _ _ (weak_of_strict (generic_props hZ hinj hpos).2.2.1 (has4_fin hN) ht))
  obtain ⟨d12, d23, d13, -⟩ := ht
  obtain ⟨ha, hb, hab, hq⟩ := h
  set B := Bary Z t a b with hBdef
  have hBle : ‖B‖ ≤ 1 := norm_Bary_le hZ t ha hb hab
  have huB : ⟪u, B⟫ = ⟪u, Z t.1⟫ := by rw [hBdef, inner_Bary, hu1, hu2]; ring
  have hB0 : B ≠ 0 := by
    intro h0
    have := hZ j
    rw [hq, h0, smul_zero, norm_zero] at this
    norm_num at this
  have hBn : 0 < ‖B‖ := norm_pos_iff.mpr hB0
  have hB1 : ‖B‖ = 1 := by
    have h1 := hle j
    rw [hq, real_inner_smul_right, huB] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hBn.le
    rw [← mul_assoc, mul_inv_cancel₀ hBn.ne', one_mul] at h2
    have : 1 ≤ ‖B‖ := le_of_mul_le_mul_right (by linarith) hu0
    linarith
  have hBB : ⟪B, B⟫ = (1 - a - b) * ⟪B, Z t.1⟫ + a * ⟪B, Z t.2.1⟫ + b * ⟪B, Z t.2.2⟫ :=
    inner_Bary B t a b
  have key : (1 - a - b) * ‖Z t.1 - B‖ ^ 2 + a * ‖Z t.2.1 - B‖ ^ 2 + b * ‖Z t.2.2 - B‖ ^ 2 =
      1 - ‖B‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hZ, hZ, hZ,
      real_inner_comm B (Z t.1), real_inner_comm B (Z t.2.1), real_inner_comm B (Z t.2.2)]
    rw [← real_inner_self_eq_norm_sq]
    linear_combination 2 * hBB
  rw [hB1] at key
  have t1 : 0 ≤ (1 - a - b) * ‖Z t.1 - B‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have t2 : 0 ≤ a * ‖Z t.2.1 - B‖ ^ 2 := mul_nonneg ha (sq_nonneg _)
  have t3 : 0 ≤ b * ‖Z t.2.2 - B‖ ^ 2 := mul_nonneg hb (sq_nonneg _)
  have z1 : (1 - a - b) * ‖Z t.1 - B‖ ^ 2 = 0 := by linarith
  have z2 : a * ‖Z t.2.1 - B‖ ^ 2 = 0 := by linarith
  have z3 : b * ‖Z t.2.2 - B‖ ^ 2 = 0 := by linarith
  have pt : ∀ {w : ℝ} {y : Space}, 0 < w → w * ‖y - B‖ ^ 2 = 0 → y = B := fun hw h =>
    sub_eq_zero.mp (norm_eq_zero.mp
      ((pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h).resolve_left hw.ne')))
  rcases (show 0 ≤ 1 - a - b by linarith).lt_or_eq with h0 | h0
  · have e1 := pt h0 z1
    have ha0 : a = 0 := by
      by_contra hne
      exact d12 (hinj (e1.trans (pt (lt_of_le_of_ne ha (Ne.symm hne)) z2).symm))
    have hb0 : b = 0 := by
      by_contra hne
      exact d13 (hinj (e1.trans (pt (lt_of_le_of_ne hb (Ne.symm hne)) z3).symm))
    exact Or.inl ⟨ha0, hb0⟩
  · rcases ha.lt_or_eq with ha' | ha'
    · have e2 := pt ha' z2
      have hb0 : b = 0 := by
        by_contra hne
        exact d23 (hinj (e2.trans (pt (lt_of_le_of_ne hb (Ne.symm hne)) z3).symm))
      exact Or.inr (Or.inl ⟨by linarith, hb0⟩)
    · exact Or.inr (Or.inr ⟨ha'.symm, by linarith⟩)

/-- The placement of a vertex lying on a triangle of `𝒯` is a corner position. -/
theorem vertex_placeOf {t : Fin N × Fin N × Fin N}
    (ht : strictExposedTriple (genericRescale Z) t.1 t.2.1 t.2.2) {j : Fin N} {a b : ℝ}
    (h : OnTri Z t (Z j) a b) (P : Fin N → ℂ) :
    placeOf P t a b = P t.1 ∨ placeOf P t a b = P t.2.1 ∨ placeOf P t a b = P t.2.2 := by
  rcases vertex_corner hZ hinj hpos hN ht h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [placeOf]

end Corner

section Cand

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

omit hZ hinj hpos hN in
/-- Chains for one scale give chains for any other scale (lengths scale by `s / s'`). -/
theorem Chain.rescale {s' : ℝ} (hs' : 0 < s') {Tri : Finset (Fin N × Fin N × Fin N)} {y z : Space}
    (c : Chain Z Tri s' y z) : Nonempty (Chain Z Tri s y z) := by
  refine ⟨⟨c.m, c.pt, c.tri, fun k => s / s' * c.len k, c.start, c.stop, c.mem, fun k hk => ?_⟩⟩
  obtain ⟨a, b, a', b', h1, h2, hl⟩ := c.step k hk
  refine ⟨a, b, a', b', h1, h2, ?_⟩
  rw [hl]
  unfold refSq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le,
    Real.sqrt_sq hs'.le]
  field_simp

/-- **`𝒯` is connected**: any two unit vectors are joined by a chain. -/
theorem surf_chain_nonempty {y z : Space} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    Nonempty (Chain Z (surfTri Z) s y z) := by
  have hs' : 0 < min s 0.02 := lt_min hs (by norm_num)
  obtain ⟨c⟩ := chain_nonempty hZ hs' (min_le_right _ _)
    (fun t ht => (surfTri_weak hZ hinj hpos hN ht).nonDeg) (fun p hp => surf_cover hZ hinj hpos hN hp)
    hy hz
  exact Chain.rescale hs hs' c

/-- **Candidate lower bound.** At an interior point `x` (coordinates `(a, b)`) of `T ∈ 𝒯`,
every chain from a vertex `Z j₀` costs at least `d_L(Z j₀, Z j) + |(a, b) − (α, β)|_s` for a
vertex `Z j` and integers `α, β` with `d_L(Z j, x) ≤ |(a, b) − (α, β)|_s`. -/
theorem cand_of_chain {j₀ : Fin N} {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {x : Space}
    {a b : ℝ} (hx : OnTri Z T x a b) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (c : Chain Z (surfTri Z) s (Z j₀) x) :
    ∃ (j : Fin N) (α β : ℤ), Nonempty (Chain Z (surfTri Z) s (Z j₀) (Z j)) ∧
      Nonempty (Chain Z (surfTri Z) s (Z j) x) ∧
      dL Z (surfTri Z) s (Z j) x ≤ √(refSq s (a - α) (b - β)) ∧
      dL Z (surfTri Z) s (Z j₀) (Z j) + √(refSq s (a - α) (b - β)) ≤ c.cost := by
  obtain ⟨w, hw, c₁, c₂, hcost, h⟩ := last_source hZ hinj hpos hN hs c
  obtain ⟨j, rfl⟩ : ∃ j, w = Z j := by
    rcases hw with rfl | h
    · exact ⟨j₀, rfl⟩
    · exact h
  rcases h with ⟨rfl, -⟩ | ⟨S, ⟨D, hD, rfl⟩, J, W, B, hJ, hW, hB, -, hc₂⟩
  · rcases vertex_corner hZ hinj hpos hN (mem_surfTri.mp hT).2.2 hx with
      ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith
  change J ≤ D.n at hJ
  change D.plc Z s J W (Z j) at hW
  change D.plc Z s D.n B x at hB
  obtain ⟨a', b', hW1, rfl⟩ := hW
  have hWL : placeOf (D.pos s J) (D.st J) a' b' ∈ Lat s := by
    rcases vertex_placeOf hZ hinj hpos hN (JunData.st_spec hD hJ).2 hW1 (D.pos s J) with
      e | e | e <;> rw [e] <;> exact JunData.pos_lat hD hs J hJ _
  have hP : Perm3 (D.st D.n) (D.T D.n) :=
    perm3_symm (JunData.dist3' (hD.1 D.n le_rfl)) (JunData.st_spec hD le_rfl).1
  have hB' := hB
  obtain ⟨a₁, b₁, hx1, -⟩ := hB'
  obtain ⟨a₂, b₂, hx2, -⟩ := permRel_of_perm3 hP x a₁ b₁ hx1
  have hTn : D.T D.n = T := surfTri_int hZ hinj hpos hN hT _ (hD.1 D.n le_rfl) hx ha hb hab hx2
  have hxn : OnTri Z (D.T D.n) x a b := by rw [hTn]; exact hx
  have hBe := JunData.placed_eq hD hZ hinj hpos hN le_rfl hB hxn
  have hE : Equi s (D.pos s D.n) (D.T D.n) :=
    equi_of_perm3 hP (JunData.equi_pos hD hs D.n le_rfl)
  obtain ⟨α, β, hαβ⟩ := lat_coords hs hE (JunData.pos_lat hD hs _ le_rfl _)
    (JunData.pos_lat hD hs _ le_rfl _) (JunData.pos_lat hD hs _ le_rfl _) hWL
  have hlen : c₂.cost = √(refSq s (a - α) (b - β)) := by
    rw [hc₂, hBe, hαβ, norm_placeOf_sub hE]
  refine ⟨j, α, β, ⟨c₁⟩, ⟨c₂⟩, ?_, ?_⟩
  · exact (dL_le c₂).trans_eq hlen
  · have := dL_le c₁
    linarith

/-- **`d_L` from a vertex is a minimum of finitely many candidates** (paper Step 2). At an
interior point `x` of `T ∈ 𝒯`, `d_L(Z j₀, x) = d_L(Z j₀, Z j) + |(a, b) − (α, β)|_s` for a
vertex `Z j` and integers `α, β` such that the candidate is valid at `x`
(`d_L(Z j, x) ≤ |(a, b) − (α, β)|_s`); every valid candidate is `≥ d_L(Z j₀, x)`. Chains exist
by `surf_chain_nonempty`. -/
theorem dL_vertex_min {j₀ : Fin N} {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {x : Space}
    {a b : ℝ} (hx : OnTri Z T x a b) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1) :
    ∃ (j : Fin N) (α β : ℤ), Nonempty (Chain Z (surfTri Z) s (Z j₀) (Z j)) ∧
      Nonempty (Chain Z (surfTri Z) s (Z j) x) ∧
      dL Z (surfTri Z) s (Z j) x ≤ √(refSq s (a - α) (b - β)) ∧
      dL Z (surfTri Z) s (Z j₀) x =
        dL Z (surfTri Z) s (Z j₀) (Z j) + √(refSq s (a - α) (b - β)) := by
  classical
  have hxu : ‖x‖ = 1 := region_unit (surfTri_weak hZ hinj hpos hN hT).nonDeg ⟨a, b, hx⟩
  obtain ⟨c₀⟩ := surf_chain_nonempty hZ hinj hpos hN hs (hZ j₀) hxu
  set R := c₀.cost + 1 with hR
  have hR0 : 0 < R := by have := c₀.cost_nonneg; linarith
  -- a candidate below `R` has small integer coordinates
  have hbd : ∀ {u v : ℝ}, √(refSq s u v) < R → |u| ≤ 2 * R / s := by
    intro u v h
    have hq : refSq s u v < R ^ 2 := by
      have h0 := Real.sqrt_nonneg (refSq s u v)
      have := Real.sq_sqrt (refSq_nonneg s u v)
      nlinarith
    have hq' : (u * s) ^ 2 ≤ (2 * R) ^ 2 := by
      unfold refSq at hq
      nlinarith [sq_nonneg (u + 2 * v), sq_nonneg s]
    rw [le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul]
    exact abs_le_of_sq_le_sq hq' (by linarith)
  set K : ℕ := ⌈2 * R / s⌉₊ + 1 with hK
  have hint : ∀ {r : ℝ} {α : ℤ}, 0 ≤ r → r ≤ 1 → |r - α| ≤ 2 * R / s →
      α ∈ Finset.Icc (-(K : ℤ)) K := by
    intro r α h0 h1 h
    have hc := Nat.le_ceil (2 * R / s)
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have : (-(K : ℝ)) ≤ α := by rw [hK]; push_cast; linarith
      exact_mod_cast this
    · have : (α : ℝ) ≤ K := by rw [hK]; push_cast; linarith
      exact_mod_cast this
  let F : Finset (Fin N × ℤ × ℤ) :=
    (Finset.univ ×ˢ (Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K)).filter fun e =>
      Nonempty (Chain Z (surfTri Z) s (Z j₀) (Z e.1)) ∧
        Nonempty (Chain Z (surfTri Z) s (Z e.1) x) ∧
        dL Z (surfTri Z) s (Z e.1) x ≤ √(refSq s (a - e.2.1) (b - e.2.2))
  let g : Fin N × ℤ × ℤ → ℝ := fun e =>
    dL Z (surfTri Z) s (Z j₀) (Z e.1) + √(refSq s (a - e.2.1) (b - e.2.2))
  have hmem : ∀ c : Chain Z (surfTri Z) s (Z j₀) x, c.cost < R → ∃ e ∈ F, g e ≤ c.cost := by
    intro c hc
    obtain ⟨j, α, β, h1, h2, h3, h4⟩ := cand_of_chain hZ hinj hpos hN hs hT hx ha hb hab c
    refine ⟨(j, α, β), ?_, h4⟩
    have hd := dL_nonneg (V := Z) (Tri := surfTri Z) (s := s) (Z j₀) (Z j)
    have hsq : √(refSq s (a - α) (b - β)) < R := by linarith
    have hsq' : √(refSq s (b - β) (a - α)) < R := by
      rw [show refSq s (b - β) (a - α) = refSq s (a - α) (b - β) by unfold refSq; ring]
      exact hsq
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨⟨hint ha.le (by linarith) (hbd hsq), hint hb.le (by linarith) (hbd hsq')⟩, h1, h2, h3⟩
  obtain ⟨e₀, he₀, hg₀⟩ := hmem c₀ (by linarith)
  obtain ⟨e, he, hmin⟩ := F.exists_min_image g ⟨e₀, he₀⟩
  have hle : g e ≤ dL Z (surfTri Z) s (Z j₀) x := by
    refine le_csInf ⟨_, c₀, rfl⟩ ?_
    rintro _ ⟨c, rfl⟩
    by_cases hc : c.cost < R
    · obtain ⟨e', he', hg'⟩ := hmem c hc
      exact (hmin e' he').trans hg'
    · exact (hmin e₀ he₀).trans (hg₀.trans (by linarith))
  simp only [F, Finset.mem_filter] at he
  obtain ⟨-, h1, h2, h3⟩ := he
  refine ⟨e.1, e.2.1, e.2.2, h1, h2, h3, le_antisymm ?_ hle⟩
  exact (dL_triangle h1 h2).trans (add_le_add_right h3 _)

end Cand

end RouteAGL
end RSZ
