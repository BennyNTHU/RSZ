import Mathlib
import problem
import RouteA.Skeleton.Rate
import Bridge.ChandlerBridge

/-!
# Route A, Lemma Cov-weak (missing item 5): variational core and asymptotic tail

Lemma Cov-weak: for a global minimiser `X*` and every `y ∈ S²`,
`dist(y, X*) ≤ ρ_N (1 + o(1))`, `ρ_N = (32 log N / N)^{1/4}`.

Its proof has three parts:

1. **Variational inequality (formalized here).** Moving `x_i` to `y` cannot lower the
   energy, so `Σ_{j≠i} log 1/|y − x_j| ≥ Σ_{j≠i} log 1/|x_i − x_j|`. Summing over `i`,
   `2 V(X*) ≤ (N − 1) U(y)` with `U(y) = Σ_j log 1/|y − x_j|`
   (`two_V_le_potential`).
2. **Potential theory on `S²` (not formalized; hypotheses).** `∫ (U − m) dσ ≤ ½ log N + c`
   with `m = 2V*/(N−1)`, and an empty cap of radius `r` gives `∫ (U − m) dσ ≥ N r⁴/64`
   (spherical mean-value identity). These need integration on the sphere and the
   Laplace–Beltrami operator, which Mathlib does not provide in usable form.
3. **Asymptotic tail (formalized here).** `N r⁴/64 ≤ ½ log N + c` implies
   `r ≤ ρ_N (1 + ε)` eventually, for every `ε > 0` (`cov_tail`). Together with
   `RouteA.cov_factor_two` and `RouteA.floor_absorbs_cov` this feeds Lemma B′.
-/

open Finset Filter Real

namespace RSZ
namespace RouteACov

/-! ## 1. Variational inequality -/

/-- Ordered pair energy `E(Z) = Σ_k Σ_{j≠k} log 1/|z_k − z_j|`. -/
noncomputable def E {N : ℕ} (Z : Config N) : ℝ :=
  ∑ k, ∑ j ∈ univ.erase k, Real.log (1 / ‖Z k - Z j‖)

theorem E_eq_two_V {N : ℕ} (Z : Config N) : E Z = 2 * V N Z := by
  unfold E V
  exact ChandlerSpec.sum_erase_eq_two_mul_sum_lt (fun k j => Real.log (1 / ‖Z k - Z j‖))
    (fun k j => by rw [norm_sub_rev])

/-- Split off the row and column of index `i`. -/
theorem E_split {N : ℕ} (Z : Config N) (i : Fin N) :
    E Z = ∑ j ∈ univ.erase i, Real.log (1 / ‖Z i - Z j‖)
      + ∑ k ∈ univ.erase i, Real.log (1 / ‖Z k - Z i‖)
      + ∑ k ∈ univ.erase i, ∑ j ∈ (univ.erase k).erase i, Real.log (1 / ‖Z k - Z j‖) := by
  unfold E
  rw [← Finset.add_sum_erase univ _ (mem_univ i)]
  have h : ∀ k ∈ univ.erase i, ∑ j ∈ univ.erase k, Real.log (1 / ‖Z k - Z j‖)
      = Real.log (1 / ‖Z k - Z i‖) + ∑ j ∈ (univ.erase k).erase i, Real.log (1 / ‖Z k - Z j‖) := by
    intro k hk
    have hik : i ∈ univ.erase k := mem_erase.mpr ⟨(ne_of_mem_erase hk).symm, mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hik]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ring

/-- Energy change when `x_i` is moved to `y`. -/
theorem E_update {N : ℕ} (X : Config N) (i : Fin N) (y : R3) :
    E (Function.update X i y) - E X
      = 2 * (∑ j ∈ univ.erase i, Real.log (1 / ‖y - X j‖)
        - ∑ j ∈ univ.erase i, Real.log (1 / ‖X i - X j‖)) := by
  rw [E_split _ i, E_split X i]
  have hrow : ∀ j ∈ univ.erase i, Function.update X i y j = X j := fun j hj =>
    Function.update_of_ne (ne_of_mem_erase hj) _ _
  have h1 : ∑ j ∈ univ.erase i, Real.log (1 / ‖Function.update X i y i - Function.update X i y j‖)
      = ∑ j ∈ univ.erase i, Real.log (1 / ‖y - X j‖) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_self, hrow j hj]
  have h2 : ∑ k ∈ univ.erase i, Real.log (1 / ‖Function.update X i y k - Function.update X i y i‖)
      = ∑ j ∈ univ.erase i, Real.log (1 / ‖y - X j‖) :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_self, hrow k hk, norm_sub_rev]
  have h2' : ∑ k ∈ univ.erase i, Real.log (1 / ‖X k - X i‖)
      = ∑ j ∈ univ.erase i, Real.log (1 / ‖X i - X j‖) :=
    Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
  have h3 : ∑ k ∈ univ.erase i, ∑ j ∈ (univ.erase k).erase i,
        Real.log (1 / ‖Function.update X i y k - Function.update X i y j‖)
      = ∑ k ∈ univ.erase i, ∑ j ∈ (univ.erase k).erase i, Real.log (1 / ‖X k - X j‖) :=
    Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj => by
      rw [hrow k hk, Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h1, h2, h2', h3]
  ring

theorem adm_update {N : ℕ} {X : Config N} (hX : Adm N X) (i : Fin N) {y : R3}
    (hy : ‖y‖ = 1) (hyX : ∀ j, y ≠ X j) : Adm N (Function.update X i y) := by
  refine ⟨fun k => ?_, fun k l hkl => ?_⟩
  · by_cases hk : k = i
    · subst hk; rw [Function.update_self]; exact hy
    · rw [Function.update_of_ne hk]; exact hX.1 k
  · by_cases hk : k = i <;> by_cases hl : l = i
    · rw [hk, hl]
    · subst hk
      rw [Function.update_self, Function.update_of_ne hl] at hkl
      exact absurd hkl (hyX l)
    · subst hl
      rw [Function.update_self, Function.update_of_ne hk] at hkl
      exact absurd hkl.symm (hyX k)
    · rw [Function.update_of_ne hk, Function.update_of_ne hl] at hkl
      exact hX.2 hkl

/-- **Variational inequality** for a minimiser. -/
theorem variational {N : ℕ} {X : Config N} (hX : Adm N X)
    (hmin : ∀ Y, Adm N Y → V N X ≤ V N Y) (i : Fin N) {y : R3}
    (hy : ‖y‖ = 1) (hyX : ∀ j, y ≠ X j) :
    ∑ j ∈ univ.erase i, Real.log (1 / ‖X i - X j‖)
      ≤ ∑ j ∈ univ.erase i, Real.log (1 / ‖y - X j‖) := by
  have h := hmin _ (adm_update hX i hy hyX)
  have hE := E_update X i y
  rw [E_eq_two_V, E_eq_two_V] at hE
  linarith

/-- **Summed form:** `2 V(X*) ≤ (N − 1) Σ_j log 1/|y − x_j|`. -/
theorem two_V_le_potential {N : ℕ} {X : Config N} (hX : Adm N X)
    (hmin : ∀ Y, Adm N Y → V N X ≤ V N Y) {y : R3}
    (hy : ‖y‖ = 1) (hyX : ∀ j, y ≠ X j) :
    2 * V N X ≤ ((N : ℝ) - 1) * ∑ j, Real.log (1 / ‖y - X j‖) := by
  have hsum := Finset.sum_le_sum (s := univ) fun i _ => variational hX hmin i hy hyX
  have hL : ∑ i : Fin N, ∑ j ∈ univ.erase i, Real.log (1 / ‖X i - X j‖) = 2 * V N X := by
    rw [← E_eq_two_V]; rfl
  have hR : ∑ i : Fin N, ∑ j ∈ univ.erase i, Real.log (1 / ‖y - X j‖)
      = ((N : ℝ) - 1) * ∑ j, Real.log (1 / ‖y - X j‖) := by
    simp_rw [Finset.sum_erase_eq_sub (mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hL, hR] at hsum
  exact hsum

/-- A minimiser attains `V*`. -/
theorem V_eq_Vstar {N : ℕ} {X : Config N} (hX : Adm N X)
    (hmin : ∀ Y, Adm N Y → V N X ≤ V N Y) : V N X = Vstar N := by
  unfold Vstar
  refine (IsLeast.csInf_eq (s := V N '' {X : Config N | Adm N X}) ⟨⟨X, hX, rfl⟩, ?_⟩).symm
  rintro _ ⟨Y, hY, rfl⟩
  exact hmin Y hY

/-! ## 3. Asymptotic tail -/

/-- If `N r_N⁴ / 64 ≤ ½ log N + c` eventually, then `r_N ≤ (1 + ε) ρ_N` eventually for every
`ε > 0`. -/
theorem cov_tail (r : ℕ → ℝ) (c : ℝ)
    (h : ∀ᶠ N : ℕ in atTop, (N : ℝ) * r N ^ 4 / 64 ≤ Real.log N / 2 + c) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, r N ≤ (1 + ε) * RouteA.rhoN N := by
  intro ε hε
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- (1+ε)^4 ≥ 1 + 4ε, and 64|c| ≤ 128 ε log N eventually
  filter_upwards [h, hlog.eventually_ge_atTop (max 1 (|c| / (2 * ε))),
    eventually_ge_atTop 2] with N hN hL hN2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ Real.log N := le_trans (le_max_left _ _) hL
  have hLc : |c| / (2 * ε) ≤ Real.log N := le_trans (le_max_right _ _) hL
  have hcε : c ≤ 2 * ε * Real.log N := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * ε)).mp hLc
    linarith [le_abs_self c]
  -- r⁴ ≤ 32 log N (1+ε)^4 / N
  have harg : 0 < 32 * Real.log N / N := by positivity
  have hρ4 : RouteA.rhoN N ^ 4 = 32 * Real.log N / N := by
    unfold RouteA.rhoN
    rw [← Real.rpow_natCast, ← Real.rpow_mul harg.le]
    norm_num
  have hρ0 : 0 ≤ RouteA.rhoN N := by unfold RouteA.rhoN; positivity
  have h1ε : 1 + 4 * ε ≤ (1 + ε) ^ 4 := by nlinarith [sq_nonneg ε, pow_pos hε 3, pow_pos hε 4]
  have hr4 : r N ^ 4 ≤ ((1 + ε) * RouteA.rhoN N) ^ 4 := by
    rw [mul_pow, hρ4]
    have hb : r N ^ 4 ≤ 64 * (Real.log N / 2 + c) / N := by
      rw [le_div_iff₀ hNpos]; linarith
    calc r N ^ 4 ≤ 64 * (Real.log N / 2 + c) / N := hb
      _ ≤ (1 + 4 * ε) * (32 * Real.log N / N) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hNpos]; nlinarith
      _ ≤ (1 + ε) ^ 4 * (32 * Real.log N / N) :=
          mul_le_mul_of_nonneg_right h1ε harg.le
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hr4

end RouteACov
end RSZ
