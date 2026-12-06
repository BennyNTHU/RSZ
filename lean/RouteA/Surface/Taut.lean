import Mathlib

/-!
# Route A, item 8, milestone M3: taut strings in a strip


Planar geometry in `ℂ`, independent of the sphere. A path from `A` to `B` crosses the segments
`[u k, v k]` (`k < m`) in order, at the points `u k + λ_k (v k − u k)`, `λ ∈ [0, 1]^m`.

* `cross u v z` : the signed area of `(u, v, z)`; zero exactly on the line `uv`.
* `bend_straight` : **local optimality at an edge.** If `P` and `Q` lie on opposite closed sides
  of the line `uv`, and `t₀` is a local minimum of `t ↦ |P − c(t)| + |c(t) − Q|` with
  `c(t) = u + t (v − u)`, then the value at `t₀` is `|P − Q|`: the path is straight there.
* `taut_string` : **a shortest path through the segments exists, and at every segment it either
  passes through an end point or goes straight through**, provided consecutive path points lie
  on opposite closed sides of each segment's line.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set

/-- Twice the signed area of the triangle `(u, v, z)`. -/
def cross (u v z : ℂ) : ℝ := (z - u).re * (v - u).im - (z - u).im * (v - u).re

theorem cross_affine (u v P Q : ℂ) (τ : ℝ) :
    cross u v (P + (τ : ℂ) * (Q - P)) = cross u v P + τ * (cross u v Q - cross u v P) := by
  simp only [cross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A point on the line `uv` is `u + t (v − u)`. -/
theorem on_line {u v z : ℂ} (huv : u ≠ v) (hz : cross u v z = 0) :
    ∃ t : ℝ, z = u + (t : ℂ) * (v - u) := by
  set w := v - u with hw
  set d := z - u with hd
  have hw0 : w ≠ 0 := sub_ne_zero.mpr huv.symm
  have hn : 0 < w.re ^ 2 + w.im ^ 2 := by
    rcases (Complex.ext_iff.not.mp hw0) with h
    push Not at h
    by_contra hc
    push Not at hc
    have h1 : w.re = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    have h2 : w.im = 0 := by nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact h (by simp [h1]) (by simp [h2])
  refine ⟨(d.re * w.re + d.im * w.im) / (w.re ^ 2 + w.im ^ 2), ?_⟩
  have hc : d.re * w.im - d.im * w.re = 0 := hz
  have hzd : z = u + d := by rw [hd]; ring
  rw [hzd]
  congr 1
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
    linear_combination w.im * hc
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp
    linear_combination (-w.re) * hc

/-- **Local optimality at an edge.** -/
theorem bend_straight {u v P Q : ℂ} (huv : u ≠ v) (hP : cross u v P ≤ 0) (hQ : 0 ≤ cross u v Q)
    {t₀ : ℝ}
    (hmin : IsLocalMin (fun t : ℝ => ‖P - (u + (t : ℂ) * (v - u))‖ +
      ‖(u + (t : ℂ) * (v - u)) - Q‖) t₀) :
    ‖P - (u + (t₀ : ℂ) * (v - u))‖ + ‖(u + (t₀ : ℂ) * (v - u)) - Q‖ = ‖P - Q‖ := by
  set g : ℝ → ℝ := fun t => ‖P - (u + (t : ℂ) * (v - u))‖ + ‖(u + (t : ℂ) * (v - u)) - Q‖
  -- `g` is convex
  have hconv : ConvexOn ℝ univ g := by
    have aff : ∀ z : ℂ, ConvexOn ℝ univ (fun t : ℝ => ‖(u + (t : ℂ) * (v - u)) - z‖) := by
      intro z
      have := (convexOn_univ_dist z).comp_affineMap
        (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] ℂ)
      refine this.congr fun t _ => ?_
      simp only [Function.comp_apply, AffineMap.lineMap_apply_module', dist_eq_norm]
      congr 1
      rw [Complex.real_smul]; ring
    have h1 := aff P
    have h2 := aff Q
    refine (h1.add h2).congr fun t _ => ?_
    simp only [g, Pi.add_apply]
    rw [norm_sub_rev P]
  have hglob := IsMinOn.of_isLocalMin_of_convex_univ hmin hconv
  -- the crossing point of `[P, Q]` with the line
  obtain ⟨τ, hτ0, hτ1, hτ⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ cross u v (P + (τ : ℂ) * (Q - P)) = 0 := by
    by_cases he : cross u v Q - cross u v P = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      linarith
    · have hpos : 0 < cross u v Q - cross u v P := lt_of_le_of_ne (by linarith) (Ne.symm he)
      refine ⟨-cross u v P / (cross u v Q - cross u v P), div_nonneg (by linarith) hpos.le,
        (div_le_one hpos).mpr (by linarith), ?_⟩
      rw [cross_affine]
      field_simp
      ring
  obtain ⟨t', ht'⟩ := on_line huv hτ
  have hval : g t' = ‖P - Q‖ := by
    simp only [g]
    rw [← ht']
    have e1 : P - (P + (τ : ℂ) * (Q - P)) = (τ : ℂ) * (P - Q) := by ring
    have e2 : P + (τ : ℂ) * (Q - P) - Q = ((1 - τ : ℝ) : ℂ) * (P - Q) := by push_cast; ring
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hτ0, abs_of_nonneg (by linarith)]
    ring
  apply le_antisymm
  · have := hglob t'
    simp only [g] at this hval
    linarith
  · calc ‖P - Q‖ = ‖(P - (u + (t₀ : ℂ) * (v - u))) + ((u + (t₀ : ℂ) * (v - u)) - Q)‖ := by
          congr 1; ring
      _ ≤ _ := norm_add_le _ _

/-! ## Taut strings -/

section Taut

variable (A B : ℂ) (u v : ℕ → ℂ) {m : ℕ}

/-- The path points: `A`, then `u k + λ_k (v k − u k)` for `k < m`, then `B`. -/
def tautPt (lam : Fin m → ℝ) (j : ℕ) : ℂ :=
  if j = 0 then A else if h : j - 1 < m then u (j - 1) + (lam ⟨j - 1, h⟩ : ℂ) * (v (j - 1) - u (j - 1))
  else B

/-- The length of the path. -/
def tautLen (lam : Fin m → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ‖tautPt A B u v lam (j + 1) - tautPt A B u v lam j‖

/-- The parameter cube. -/
def cube (m : ℕ) : Set (Fin m → ℝ) := Set.pi univ fun _ => Icc 0 1

variable {A B u v}

theorem tautPt_succ (lam : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    tautPt A B u v lam (k + 1) = u k + (lam ⟨k, hk⟩ : ℂ) * (v k - u k) := by
  simp [tautPt, hk]

theorem continuous_tautPt (j : ℕ) : Continuous fun lam : Fin m → ℝ => tautPt A B u v lam j := by
  unfold tautPt
  split_ifs with h0 h1
  · exact continuous_const
  · exact continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_apply _)).mul continuous_const)
  · exact continuous_const

theorem tautPt_update (lam : Fin m → ℝ) {k : ℕ} (hk : k < m) (t : ℝ) {j : ℕ} (hj : j ≠ k + 1) :
    tautPt A B u v (Function.update lam ⟨k, hk⟩ t) j = tautPt A B u v lam j := by
  unfold tautPt
  split_ifs with h0 h1
  · rfl
  · rw [Function.update_of_ne]
    intro e
    apply hj
    have := congrArg Fin.val e
    simp only at this
    omega
  · rfl

/-- **Taut strings.** If consecutive path points lie on opposite closed sides of each segment's
line, a shortest path exists, and at each segment it passes through an end point or goes
straight through. -/
theorem taut_string (huv : ∀ k < m, u k ≠ v k)
    (hside : ∀ lam ∈ cube m, ∀ k (_ : k < m),
      cross (u k) (v k) (tautPt A B u v lam k) ≤ 0 ∧
        0 ≤ cross (u k) (v k) (tautPt A B u v lam (k + 2))) :
    ∃ lam ∈ cube m, (∀ lam' ∈ cube m, tautLen A B u v lam ≤ tautLen A B u v lam') ∧
      ∀ k (hk : k < m), lam ⟨k, hk⟩ = 0 ∨ lam ⟨k, hk⟩ = 1 ∨
        ‖tautPt A B u v lam k - tautPt A B u v lam (k + 1)‖ +
          ‖tautPt A B u v lam (k + 1) - tautPt A B u v lam (k + 2)‖ =
            ‖tautPt A B u v lam k - tautPt A B u v lam (k + 2)‖ := by
  have hcpt : IsCompact (cube m) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (cube m).Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  have hcont : Continuous (tautLen A B u v (m := m)) := by
    unfold tautLen
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_tautPt (j + 1)).sub (continuous_tautPt j)).norm
  obtain ⟨lam, hlam, hmin⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
  refine ⟨lam, hlam, fun lam' h' => hmin h', fun k hk => ?_⟩
  by_cases h0 : lam ⟨k, hk⟩ = 0
  · exact Or.inl h0
  by_cases h1 : lam ⟨k, hk⟩ = 1
  · exact Or.inr (Or.inl h1)
  right; right
  have hl := hlam ⟨k, hk⟩ (mem_univ _)
  have hl0 : 0 < lam ⟨k, hk⟩ := lt_of_le_of_ne hl.1 (Ne.symm h0)
  have hl1 : lam ⟨k, hk⟩ < 1 := lt_of_le_of_ne hl.2 h1
  set P := tautPt A B u v lam k
  set Q := tautPt A B u v lam (k + 2)
  set g : ℝ → ℝ := fun t => ‖P - (u k + (t : ℂ) * (v k - u k))‖ +
    ‖(u k + (t : ℂ) * (v k - u k)) - Q‖ with hg
  -- the length of the updated path
  have hupd : ∀ t, tautLen A B u v (Function.update lam ⟨k, hk⟩ t) =
      tautLen A B u v lam + (g t - g (lam ⟨k, hk⟩)) := by
    intro t
    set lam' := Function.update lam ⟨k, hk⟩ t
    have pk : tautPt A B u v lam' k = P := tautPt_update lam hk t (by omega)
    have pk2 : tautPt A B u v lam' (k + 2) = Q := tautPt_update lam hk t (by omega)
    have pk1 : tautPt A B u v lam' (k + 1) = u k + (t : ℂ) * (v k - u k) := by
      rw [tautPt_succ lam' hk]; simp [lam']
    have pk1' : tautPt A B u v lam (k + 1) = u k + (lam ⟨k, hk⟩ : ℂ) * (v k - u k) :=
      tautPt_succ lam hk
    unfold tautLen
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_add k (k + 1) (by omega)]
    · simp only [hg]
      rw [pk, pk1, pk1', show k + 1 + 1 = k + 2 by ring, pk2, norm_sub_rev (u k + _) P,
        norm_sub_rev (u k + (lam ⟨k, hk⟩ : ℂ) * _) P, norm_sub_rev Q, norm_sub_rev Q]
      ring
    · intro c _ hc
      rw [tautPt_update lam hk t (by omega), tautPt_update lam hk t (by omega), sub_self]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hloc : IsLocalMin g (lam ⟨k, hk⟩) := by
    filter_upwards [Icc_mem_nhds hl0 hl1] with t ht
    have hmem : Function.update lam ⟨k, hk⟩ t ∈ cube m := by
      intro i _
      by_cases hi : i = ⟨k, hk⟩
      · subst hi; simp [ht.1, ht.2]
      · rw [Function.update_of_ne hi]; exact hlam i (mem_univ _)
    have := hmin hmem
    simp only [mem_setOf_eq, hupd t] at this
    linarith
  have hst := bend_straight (huv k hk) (hside lam hlam k hk).1 (hside lam hlam k hk).2 hloc
  rw [tautPt_succ lam hk]
  exact hst

/-- **Straight runs merge.** If a polygonal path is straight at each interior point of a run
(`P (j+1)` between `P j` and `P (j+2)`) and consecutive points differ (except possibly the first
pair), the run has the length of the segment joining its ends. Without distinctness this fails:
`0, 1, 1, 0`. -/
theorem merge_straight (P : ℕ → ℂ) (a : ℕ) :
    ∀ n, 1 ≤ n →
      (∀ j, a ≤ j → j + 1 < a + n →
        dist (P j) (P (j + 1)) + dist (P (j + 1)) (P (j + 2)) = dist (P j) (P (j + 2))) →
      (∀ j, a < j → j + 1 < a + n → P j ≠ P (j + 1)) →
      ∑ j ∈ Finset.Ico a (a + n), dist (P j) (P (j + 1)) = dist (P a) (P (a + n)) ∧
        Wbtw ℝ (P a) (P (a + n - 1)) (P (a + n)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    intro hstr hne
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [wbtw_self_left]
    obtain ⟨hs, hw⟩ := ih hn0 (fun j h1 h2 => hstr j h1 (by omega))
      (fun j h1 h2 => hne j h1 (by omega))
    have hj := hstr (a + n - 1) (by omega) (by omega)
    rw [show a + n - 1 + 1 = a + n by omega, show a + n - 1 + 2 = a + n + 1 by omega,
      dist_add_dist_eq_iff] at hj
    have w2 : Wbtw ℝ (P a) (P (a + n)) (P (a + n + 1)) := by
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · have hj' := hne (a + n - 1) (by omega) (by omega)
        rw [show a + n - 1 + 1 = a + n by omega] at hj'
        exact hw.trans_expand_right hj hj'
      · obtain rfl : n = 1 := by omega
        rwa [show a + 1 - 1 = a by omega] at hj
    refine ⟨?_, by rwa [show a + (n + 1) - 1 = a + n by omega,
      show a + (n + 1) = a + n + 1 by omega]⟩
    rw [show a + (n + 1) = a + n + 1 by omega, Finset.sum_Ico_succ_top (by omega), hs,
      w2.dist_add_dist]

end Taut

end RouteAGL
end RSZ
