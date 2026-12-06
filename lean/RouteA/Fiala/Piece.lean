import Mathlib
import RouteA.Surface.Strip

/-!
# Route A, item 8, M6 brick (a): convex pieces — planar part


The sublevel set of `f` in a flat triangle is cut into pieces
`K ∩ B̄(ŝ, r)`, with `K = C ∩ ⋂_{e ∈ E} shadow(ŝ, e)`, where `shadow(A, e)` is the set of
points `y` such that the segment `[A, y]` meets `e`. This file has the planar facts.

* `convex_shadow`, `isCompact_inter_shadow` : `shadow(A, e)` is convex for convex `e`, and
  meets a compact set in a compact set when `e` is closed.
* `convex_pieceK`, `isCompact_pieceK` : the same for `C ∩ ⋂_{e ∈ E} shadow(A, seg e)`.
* `Strip.near_of_generic` : for the straight segment `[W, B]` given by the last source
  (`Strip.taut`), when `B` is on no line of a glued edge, the start `W` lies strictly on the
  near side of every glued edge.
* `Strip.realize` : **realizability.** If `W` lies strictly on the near side of every glued edge
  and `[W, B]` meets every glued edge, then there is a chain of cost `|B − W|`. No order of the
  crossings is assumed: it follows from the strip sides.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec

/-! ## Shadows -/

/-- Points `y` such that the segment `[A, y]` meets `e`. -/
def shadow (A : ℂ) (e : Set ℂ) : Set ℂ :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ A + (t : ℂ) * (y - A) ∈ e}

theorem convex_shadow (A : ℂ) {e : Set ℂ} (he : Convex ℝ e) : Convex ℝ (shadow A e) := by
  intro y₁ ⟨t₁, h0₁, h1₁, hP₁⟩ y₂ ⟨t₂, h0₂, h1₂, hP₂⟩ a b ha hb hab
  rcases h0₁.eq_or_lt with rfl | ht₁
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hP₁⟩
  rcases h0₂.eq_or_lt with rfl | ht₂
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hP₂⟩
  have e1 : a ≤ a / t₁ := le_div_self ha ht₁ h1₁
  have e2 : b ≤ b / t₂ := le_div_self hb ht₂ h1₂
  set Λ := a / t₁ + b / t₂ with hΛ
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨1 / Λ, by positivity, (div_le_one hΛ0).2 (by linarith), ?_⟩
  have hc := he hP₁ hP₂ (show 0 ≤ a / t₁ / Λ by positivity) (show 0 ≤ b / t₂ / Λ by positivity)
    (by rw [← add_div, div_self hΛ0.ne'])
  have k1 : a / t₁ / Λ * t₁ = a * (1 / Λ) := by field_simp
  have k2 : b / t₂ / Λ * t₂ = b * (1 / Λ) := by field_simp
  have k3 : a / t₁ / Λ + b / t₂ / Λ = 1 := by rw [← add_div, div_self hΛ0.ne']
  have k1' : ((a / t₁ / Λ : ℝ) : ℂ) * t₁ = a * ((1 / Λ : ℝ) : ℂ) := by exact_mod_cast k1
  have k2' : ((b / t₂ / Λ : ℝ) : ℂ) * t₂ = b * ((1 / Λ : ℝ) : ℂ) := by exact_mod_cast k2
  have k3' : ((a / t₁ / Λ : ℝ) : ℂ) + ((b / t₂ / Λ : ℝ) : ℂ) = 1 := by exact_mod_cast k3
  have kab : (a : ℂ) + b = 1 := by exact_mod_cast hab
  convert hc using 1
  simp only [Complex.real_smul]
  linear_combination (-A) * k3' - (y₁ - A) * k1' - (y₂ - A) * k2' + A * ((1 / Λ : ℝ) : ℂ) * kab

theorem isCompact_inter_shadow {C : Set ℂ} (hC : IsCompact C) (A : ℂ) {e : Set ℂ}
    (he : IsClosed e) : IsCompact (C ∩ shadow A e) := by
  have hK : IsCompact ((C ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℂ × ℝ | A + (p.2 : ℂ) * (p.1 - A) ∈ e}) :=
    (hC.prod isCompact_Icc).inter_right (he.preimage (by fun_prop))
  convert hK.image continuous_fst using 1
  ext y
  constructor
  · rintro ⟨hy, t, h0, h1, ht⟩
    exact ⟨(y, t), ⟨⟨hy, h0, h1⟩, ht⟩, rfl⟩
  · rintro ⟨⟨y, t⟩, ⟨⟨hy, h0, h1⟩, ht⟩, rfl⟩
    exact ⟨hy, t, h0, h1, ht⟩

/-- The segment `[p, q]`, parametrized as in `Strip`. -/
def segP (p q : ℂ) : Set ℂ := (fun l : ℝ => p + (l : ℂ) * (q - p)) '' Icc 0 1

theorem segP_eq (p q : ℂ) : segP p q = segment ℝ p q := by
  rw [segment_eq_image']
  simp only [segP, Complex.real_smul]

theorem convex_segP (p q : ℂ) : Convex ℝ (segP p q) := by
  rw [segP_eq]; exact convex_segment p q

theorem isClosed_segP (p q : ℂ) : IsClosed (segP p q) :=
  (isCompact_Icc.image (by fun_prop)).isClosed

/-- A convex piece: `C ∩ ⋂_{e ∈ E} shadow(A, seg e)`. -/
def pieceK {κ : Type*} (C : Set ℂ) (A : ℂ) (E : Finset κ) (seg : κ → Set ℂ) : Set ℂ :=
  C ∩ ⋂ e ∈ E, shadow A (seg e)

theorem convex_pieceK {κ : Type*} {C : Set ℂ} (hC : Convex ℝ C) (A : ℂ) (E : Finset κ)
    {seg : κ → Set ℂ} (hseg : ∀ e, Convex ℝ (seg e)) : Convex ℝ (pieceK C A E seg) :=
  hC.inter (convex_iInter₂ fun e _ => convex_shadow A (hseg e))

theorem isCompact_pieceK {κ : Type*} {C : Set ℂ} (hC : IsCompact C) (A : ℂ) (E : Finset κ)
    {seg : κ → Set ℂ} (hseg : ∀ e, IsClosed (seg e)) : IsCompact (pieceK C A E seg) := by
  have : pieceK C A E seg = C ∩ ⋂ e ∈ E, (C ∩ shadow A (seg e)) := by
    ext y
    simp only [pieceK, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hy, h⟩; exact ⟨hy, fun e he => ⟨hy, h e he⟩⟩
    · rintro ⟨hy, h⟩; exact ⟨hy, fun e he => (h e he).2⟩
  rw [this]
  exact hC.inter_right
    (isClosed_biInter fun e _ => (isCompact_inter_shadow hC A (hseg e)).isClosed)

/-! ## Crossings of a strip -/

theorem cross_lineMap (u v W B : ℂ) (t : ℝ) :
    cross u v (W + (t : ℂ) * (B - W)) = cross u v W + t * (cross u v B - cross u v W) := by
  simp only [cross, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
  ring

theorem cross_edge (u v : ℂ) (l : ℝ) : cross u v (u + (l : ℂ) * (v - u)) = 0 := by
  simp only [cross, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
  ring

theorem wbtw_param {W P B : ℂ} (h : Wbtw ℝ W P B) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ P = W + (t : ℂ) * (B - W) := by
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  refine ⟨t, h0, h1, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, add_comm]

section Strip

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ} (S : Strip V Tri s)

/-- If `W` is strictly on the near side of the glued edge `k + 1`, the crossings of
`[W, B]` with the glued edges `k` and `k + 1` come in order. -/
theorem Strip.cross_mono {J : ℕ} {W B : ℂ} {t l : ℕ → ℝ}
    (hnear : ∀ k, J ≤ k → k < S.n → cross (S.u k) (S.v k) W < 0)
    (ht : ∀ k, J ≤ k → k < S.n → 0 ≤ t k)
    (hl : ∀ k, J ≤ k → k < S.n → 0 ≤ l k ∧ l k ≤ 1)
    (hP : ∀ k, J ≤ k → k < S.n →
      W + (t k : ℂ) * (B - W) = S.u k + (l k : ℂ) * (S.v k - S.u k)) :
    ∀ k, J ≤ k → k + 1 < S.n → t k ≤ t (k + 1) := by
  intro k hJ hk
  obtain ⟨q, -, hq⟩ := S.edge k (by omega) (l k) (hl k hJ (by omega)).1 (hl k hJ (by omega)).2
  have h1 := S.side_le (k + 1) hk _ _ hq
  rw [← hP k hJ (by omega), cross_lineMap] at h1
  have h2 := cross_edge (S.u (k + 1)) (S.v (k + 1)) (l (k + 1))
  rw [← hP (k + 1) (by omega) hk, cross_lineMap] at h2
  have h3 := hnear (k + 1) (by omega) hk
  have h4 := ht (k + 1) (by omega) hk
  set a := cross (S.u (k + 1)) (S.v (k + 1)) W
  set σ := cross (S.u (k + 1)) (S.v (k + 1)) B - a
  have hσ : 0 < σ := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos h4 h
    linarith
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_right hc hσ
  linarith

/-- **Realizability.** If `W` (placed in triangle `J`) lies strictly on the near side of every
later glued edge, and `[W, B]` meets every later glued edge, then the straight segment is a
chain of cost `|B − W|`. -/
theorem Strip.realize {J : ℕ} (hJ : J ≤ S.n) {W B : ℂ} {w b : Space}
    (hW : S.plc J W w) (hB : S.plc S.n B b)
    (hnear : ∀ k, J ≤ k → k < S.n → cross (S.u k) (S.v k) W < 0)
    (hmeet : ∀ k, J ≤ k → k < S.n → ∃ t l : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ l ∧ l ≤ 1 ∧
      W + (t : ℂ) * (B - W) = S.u k + (l : ℂ) * (S.v k - S.u k)) :
    ∃ c : Chain V Tri s w b, c.cost = ‖B - W‖ := by
  classical
  choose! t l ht0 ht1 hl0 hl1 hP using hmeet
  have hmono := S.cross_mono hnear ht0 (fun k h1 h2 => ⟨hl0 k h1 h2, hl1 k h1 h2⟩) hP
  obtain ⟨t₀, -, -⟩ := S.step J hJ _ _ _ _ hW hW
  let τ : ℕ → ℝ := fun m => if m ≤ J then 0 else if m ≤ S.n then t (m - 1) else 1
  let P : ℕ → ℂ := fun m => W + (τ m : ℂ) * (B - W)
  have hPe : ∀ k, J ≤ k → k < S.n → P (k + 1) = S.u k + (l k : ℂ) * (S.v k - S.u k) := by
    intro k h1 h2
    have : τ (k + 1) = t k := by
      simp only [τ, if_neg (show ¬ k + 1 ≤ J by omega), if_pos (show k + 1 ≤ S.n by omega),
        Nat.add_sub_cancel]
    simp only [P, this]
    exact hP k h1 h2
  have hq : ∀ k, J ≤ k → k < S.n → ∃ q, S.plc k (P (k + 1)) q ∧ S.plc (k + 1) (P (k + 1)) q := by
    intro k h1 h2
    rw [hPe k h1 h2]
    exact S.edge k h2 (l k) (hl0 k h1 h2) (hl1 k h1 h2)
  choose! qe hqe using hq
  let q : ℕ → Space := fun m => if m ≤ J then w else if m ≤ S.n then qe (m - 1) else b
  have hPJ : P J = W := by simp [P, τ]
  have hPn : P (S.n + 1) = B := by
    simp only [P, τ, if_neg (show ¬ S.n + 1 ≤ J by omega), if_neg (show ¬ S.n + 1 ≤ S.n by omega)]
    push_cast; ring
  have hqs : ∀ k, J ≤ k → k < S.n → q (k + 1) = qe k := by
    intro k h1 h2
    simp only [q, if_neg (show ¬ k + 1 ≤ J by omega), if_pos (show k + 1 ≤ S.n by omega),
      Nat.add_sub_cancel]
  have hqn : q (S.n + 1) = b := by
    simp only [q, if_neg (show ¬ S.n + 1 ≤ J by omega), if_neg (show ¬ S.n + 1 ≤ S.n by omega)]
  have hL : J + (S.n - J + 1) = S.n + 1 := by omega
  obtain ⟨c, hc⟩ := S.chain_pieces P q J (S.n - J + 1) (x := w) (y := b) (by simp [q])
    (by rw [hL]; exact hqn) t₀
    (by
      intro k hk
      refine ⟨by omega, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp only [add_zero, hPJ]
          simpa [q] using hW
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [← add_assoc, hqs (J + k') (by omega) (by omega)]
          exact (hqe (J + k') (by omega) (by omega)).2
      · rcases lt_or_eq_of_le (show J + k ≤ S.n by omega) with h | h
        · rw [hqs (J + k) (by omega) h]
          exact (hqe (J + k) (by omega) h).1
        · rw [h, hPn, hqn]
          exact hB)
  refine ⟨c, ?_⟩
  rw [hc]
  have hτm : ∀ k < S.n - J + 1, τ (J + k) ≤ τ (J + k + 1) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [τ, add_zero, le_refl, if_true, if_neg (show ¬ J + 1 ≤ J by omega)]
      split_ifs
      · exact ht0 J le_rfl (by omega)
      · exact zero_le_one
    · have e1 : τ (J + k) = t (J + k - 1) := by
        simp only [τ, if_neg (show ¬ J + k ≤ J by omega), if_pos (show J + k ≤ S.n by omega)]
      rw [e1]
      simp only [τ, if_neg (show ¬ J + k + 1 ≤ J by omega)]
      split_ifs with h
      · have := hmono (J + k - 1) (by omega) (by omega)
        rwa [show J + k - 1 + 1 = J + k + 1 - 1 by omega] at this
      · exact ht1 _ (by omega) (by omega)
  have hterm : ∀ k ∈ Finset.range (S.n - J + 1),
      ‖P (J + k) - P (J + k + 1)‖ = (τ (J + (k + 1)) - τ (J + k)) * ‖B - W‖ := by
    intro k hk
    rw [Finset.mem_range] at hk
    have e : P (J + k) - P (J + k + 1) = ((τ (J + k) - τ (J + k + 1) : ℝ) : ℂ) * (B - W) := by
      simp only [P]; push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith [hτm k hk]), ← add_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    Finset.sum_range_sub (fun k => τ (J + k)), hL]
  simp only [τ, add_zero, le_refl, if_true, if_neg (show ¬ S.n + 1 ≤ J by omega),
    if_neg (show ¬ S.n + 1 ≤ S.n by omega)]
  ring

/-- **The last-source segment starts on the near side.** For the straight segment `[W, B]` of
`Strip.taut` (crossing every later glued edge in its relative interior), if `B` is on no line
of a later glued edge and `W` is not the crossing with the first one, then `W` is strictly on
the near side of every later glued edge. -/
theorem Strip.near_of_generic {J : ℕ} {W B : ℂ} {b : Space} (hB : S.plc S.n B b)
    (hrun : ∀ k, J ≤ k → k < S.n → ∃ l : ℝ, 0 < l ∧ l < 1 ∧
      Wbtw ℝ W (S.u k + (l : ℂ) * (S.v k - S.u k)) B)
    (hgen : ∀ k, J ≤ k → k < S.n → cross (S.u k) (S.v k) B ≠ 0)
    (hJ : J < S.n → ∀ l : ℝ, 0 < l → l < 1 → W ≠ S.u J + (l : ℂ) * (S.v J - S.u J)) :
    ∀ k, J ≤ k → k < S.n → cross (S.u k) (S.v k) W < 0 := by
  classical
  choose! l hl0 hl1 hbt using hrun
  have hpar : ∀ k, J ≤ k → k < S.n → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      S.u k + (l k : ℂ) * (S.v k - S.u k) = W + (t : ℂ) * (B - W) :=
    fun k h1 h2 => wbtw_param (hbt k h1 h2)
  choose! t ht0 ht1 hP using hpar
  let c : ℕ → ℂ → ℝ := fun k z => cross (S.u k) (S.v k) z
  let σ : ℕ → ℝ := fun k => c k B - c k W
  -- the crossing `k` is on the line of the edge `k`
  have F1 : ∀ k, J ≤ k → k < S.n → c k W + t k * σ k = 0 := by
    intro k h1 h2
    have := cross_edge (S.u k) (S.v k) (l k)
    rwa [hP k h1 h2, cross_lineMap] at this
  -- the crossing `k + 1` is placed by triangle `k + 1`
  have F2 : ∀ k, J ≤ k → k + 1 < S.n → 0 ≤ c k W + t (k + 1) * σ k := by
    intro k h1 h2
    obtain ⟨q, hq, -⟩ := S.edge (k + 1) h2 (l (k + 1)) (hl0 _ (by omega) h2).le
      (hl1 _ (by omega) h2).le
    have := S.side_ge k (by omega) _ _ hq
    rwa [hP (k + 1) (by omega) h2, cross_lineMap] at this
  -- the crossing `k` is placed by triangle `k + 1`
  have F3 : ∀ k, J ≤ k → k + 1 < S.n → c (k + 1) W + t k * σ (k + 1) ≤ 0 := by
    intro k h1 h2
    obtain ⟨q, -, hq⟩ := S.edge k (by omega) (l k) (hl0 _ h1 (by omega)).le
      (hl1 _ h1 (by omega)).le
    have := S.side_le (k + 1) h2 _ _ hq
    rwa [hP k h1 (by omega), cross_lineMap] at this
  -- consecutive crossings are distinct
  have F5 : ∀ k, J ≤ k → k + 1 < S.n → t k ≠ t (k + 1) := by
    intro k h1 h2 he
    have e : S.u k + (l k : ℂ) * (S.v k - S.u k) =
        S.u (k + 1) + (l (k + 1) : ℂ) * (S.v (k + 1) - S.u (k + 1)) := by
      rw [hP k h1 (by omega), hP (k + 1) (by omega) h2, he]
    have := S.adj k h2 _ _ (hl0 _ h1 (by omega)).le (hl1 _ h1 (by omega)).le
      (hl0 _ (by omega) h2).le (hl1 _ (by omega) h2).le e
    rcases this.1 with h | h
    · linarith [hl0 k h1 (by omega)]
    · linarith [hl1 k h1 (by omega)]
  -- the edge lines are crossed transversally
  have F6 : ∀ k, J ≤ k → k < S.n → σ k ≠ 0 := by
    intro k h1 h2 h0
    have e := F1 k h1 h2
    rw [h0, mul_zero, add_zero] at e
    exact hgen k h1 h2 (by have : σ k = c k B - c k W := rfl; simp only [c] at e this ⊢; linarith)
  -- step: a positive slope propagates backwards, and the crossings increase
  have step : ∀ k, J ≤ k → k + 1 < S.n → 0 < σ (k + 1) → t k < t (k + 1) ∧ 0 < σ k := by
    intro k h1 h2 hσ
    have e1 := F1 (k + 1) (by omega) h2
    have e3 := F3 k h1 h2
    have hle : t k ≤ t (k + 1) := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc hσ
      linarith
    have hlt : t k < t (k + 1) := lt_of_le_of_ne hle (F5 k h1 h2)
    refine ⟨hlt, ?_⟩
    have e0 := F1 k h1 (by omega)
    have e2 := F2 k h1 h2
    have hge : 0 ≤ (t (k + 1) - t k) * σ k := by nlinarith
    have hnn : 0 ≤ σ k := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_pos_of_neg (sub_pos.2 hlt) hc
      linarith
    exact lt_of_le_of_ne hnn (F6 k h1 (by omega)).symm
  -- base: the last slope is positive
  have base : ∀ k, J ≤ k → k + 1 = S.n → 0 < σ k := by
    intro k h1 h2
    have hBk : 0 ≤ c k B := S.side_ge k (by omega) _ _ (by rw [h2]; exact hB)
    have hB0 : c k B ≠ 0 := hgen k h1 (by omega)
    have e0 := F1 k h1 (by omega)
    have h3 := ht1 k h1 (by omega)
    have hprod : 0 < σ k * (1 - t k) := by
      have : σ k * (1 - t k) = c k B := by simp only [σ] at e0 ⊢; linarith
      rw [this]; exact lt_of_le_of_ne hBk (Ne.symm hB0)
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc (show 0 ≤ 1 - t k by linarith)
    linarith
  have hσ : ∀ d k, J ≤ k → k + 1 + d = S.n → 0 < σ k := by
    intro d
    induction d with
    | zero => intro k h1 h2; exact base k h1 h2
    | succ d ih =>
      intro k h1 h2
      exact (step k h1 (by omega) (ih (k + 1) (by omega) (by omega))).2
  have hσ' : ∀ k, J ≤ k → k < S.n → 0 < σ k :=
    fun k h1 h2 => hσ (S.n - (k + 1)) k h1 (by omega)
  have hmono : ∀ k, J ≤ k → k < S.n → t J ≤ t k := by
    intro k h1 h2
    induction k, h1 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact (ih (by omega)).trans (step k hk h2 (hσ' (k + 1) (by omega) h2)).1.le
  intro k h1 h2
  have htJ : 0 < t J := by
    rcases (ht0 J le_rfl (by omega)).eq_or_lt with h | h
    · exfalso
      apply hJ (by omega) (l J) (hl0 J le_rfl (by omega)) (hl1 J le_rfl (by omega))
      rw [hP J le_rfl (by omega), ← h]
      simp
    · exact h
  have e0 := F1 k h1 h2
  have := mul_pos (htJ.trans_le (hmono k h1 h2)) (hσ' k h1 h2)
  show c k W < 0
  linarith

end Strip

end RouteAGL
end RSZ
