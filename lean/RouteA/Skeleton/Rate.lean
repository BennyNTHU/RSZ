import Mathlib
import problem

/-!
# Route A: the counting and asymptotic skeleton of Theorem A_rate

This file formalizes the parts of Theorem A_rate
that are pure combinatorics and real analysis:

1. `branching`: the iterated form of Lemma B′. If every charged group above the floor
   scale either triggers the global alternative `P` (in the application `M ≥ K/2`) or
   contains two disjoint charged subgroups at thresholds `≥ τ / Lr`, then after `n` levels
   either `P` holds or the group contains at least `2^n` points.
2. `depth_scale`: the depth `d = ⌊log(τ_top/τ_floor) / log Lr⌋` fits below `τ_top`.
3. `eventually_depth_bound`, `rate_of_alternative`: with `log K = √(log N)/4`,
   `L₂ = 175K²`, `τ_floor = 250·K·ρ_N`, `ρ_N = (32 log N / N)^{1/4}` and `τ_top = 1/100`,
   the alternative `K ≤ 2M ∨ 2^{d+1} ≤ M` forces `M ≥ ½·exp((log 2/8)·√(log N))`.
   The exponent `log 2/8 ≈ 0.087` is weaker than the hand value `0.29` (it does not
   balance `K` optimally), but any positive exponent suffices for the conclusion.
4. `routeA_rate`: assembly with Chandler's reduction (A1) and gap (v), giving
   `(V*_N − A_N) / log N → ∞`.
5. `not_RSZ_of_tendsto`, `routeA_refutes_RSZ`: together with the Bétermin–Sandier bound
   `V*_N ≤ A_N + o(N)`, this refutes the Rakhmanov–Saff–Zhou (1994) Conjecture 4.1 at α = 0,
   `V*_N = (κ/2)N² − ¼N log N + BN + C log N + O(1)`.

`ErrorControl/RouteAGroups.lean` derives the group hypotheses `hne`, `hcard`, `htop` and `hB`
from Euler's count, `#S ≤ M` and Lemma R_F.

Status: FORMALIZED for the implications stated here.
The geometric inputs are **hypotheses** of `routeA_rate`, so the theorem as a whole is
CONDITIONAL on them:
* `hA1`: Chandler's reduction, D_N ≥ (η₁/4)(N_bad^box − 12) − 2408953.4 (Lemma A1; depends on
  Chandler's numerical certificate);
* `hgap`: gap (v), N_bad^{η_box} ≤ 13·N_bad^box;
* `hB`: Lemma B′ (via Lemma R_F, hence the flat-cone Fiala inequality and Cov-weak);
* `htop`: G4 (some 1/100-group has nonzero charge; Euler's Σ(6 − z_i) = 12);
* `hne`, `hcard`: charged groups are nonempty and have at most `M` points.
-/

namespace RSZ
namespace RouteA

open Filter Real

/-! ## 1. Branching (iterated Lemma B′) -/

/-- Iterated branching. `charged W τ` means that `W` is a charged group at threshold `τ`.
`P` is the global alternative of Lemma B′. -/
theorem branching {α : Type*} [DecidableEq α] (charged : Finset α → ℝ → Prop) (P : Prop)
    (τmin τtop Lr : ℝ) (hτmin : 0 ≤ τmin) (hL : 1 ≤ Lr)
    (hne : ∀ W τ, charged W τ → W.Nonempty)
    (hsplit : ∀ W τ, charged W τ → τmin * Lr ≤ τ → τ ≤ τtop →
      P ∨ ∃ W₁ ⊆ W, ∃ W₂ ⊆ W, Disjoint W₁ W₂ ∧
        (∃ τ₁, τ / Lr ≤ τ₁ ∧ τ₁ ≤ τ ∧ charged W₁ τ₁) ∧
        (∃ τ₂, τ / Lr ≤ τ₂ ∧ τ₂ ≤ τ ∧ charged W₂ τ₂)) :
    ∀ n : ℕ, ∀ W τ, charged W τ → τmin * Lr ^ n ≤ τ → τ ≤ τtop → P ∨ 2 ^ n ≤ W.card := by
  intro n
  induction n with
  | zero =>
    intro W τ hW _ _
    right
    simpa using (hne W τ hW).card_pos
  | succ n ih =>
    intro W τ hW hτ htop
    have hLpos : 0 < Lr := by linarith
    have h1 : τmin * Lr ≤ τ :=
      calc τmin * Lr ≤ τmin * Lr ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ hL (Nat.succ_ne_zero n)) hτmin
        _ ≤ τ := hτ
    rcases hsplit W τ hW h1 htop with hP | ⟨W₁, hW₁, W₂, hW₂, hd, ⟨τ₁, hτ₁, hτ₁', c₁⟩,
      ⟨τ₂, hτ₂, hτ₂', c₂⟩⟩
    · exact Or.inl hP
    have hdiv : τmin * Lr ^ n ≤ τ / Lr := by
      rw [le_div_iff₀ hLpos]
      calc τmin * Lr ^ n * Lr = τmin * Lr ^ (n + 1) := by ring
        _ ≤ τ := hτ
    rcases ih W₁ τ₁ c₁ (hdiv.trans hτ₁) (hτ₁'.trans htop) with hP | h₁
    · exact Or.inl hP
    rcases ih W₂ τ₂ c₂ (hdiv.trans hτ₂) (hτ₂'.trans htop) with hP | h₂
    · exact Or.inl hP
    right
    have hu : (W₁ ∪ W₂).card = W₁.card + W₂.card := Finset.card_union_of_disjoint hd
    have hs : (W₁ ∪ W₂).card ≤ W.card := Finset.card_le_card (Finset.union_subset hW₁ hW₂)
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-! ## 2. Depth -/

theorem depth_scale {τ' τtop Lr : ℝ} (h0 : 0 < τ') (hτ : τ' ≤ τtop) (hL : 1 < Lr) :
    τ' * Lr ^ (⌊Real.log (τtop / τ') / Real.log Lr⌋₊) ≤ τtop := by
  have hlogL : 0 < Real.log Lr := Real.log_pos hL
  have hratio : 1 ≤ τtop / τ' := by rw [le_div_iff₀ h0]; linarith
  have hx : 0 ≤ Real.log (τtop / τ') / Real.log Lr :=
    div_nonneg (Real.log_nonneg hratio) hlogL.le
  have hd : ((⌊Real.log (τtop / τ') / Real.log Lr⌋₊ : ℕ) : ℝ)
      ≤ Real.log (τtop / τ') / Real.log Lr := Nat.floor_le hx
  rw [le_div_iff₀ hlogL] at hd
  have hpos : 0 < Lr ^ (⌊Real.log (τtop / τ') / Real.log Lr⌋₊) := pow_pos (by linarith) _
  have hpow : Lr ^ (⌊Real.log (τtop / τ') / Real.log Lr⌋₊) ≤ τtop / τ' := by
    rw [← Real.log_le_log_iff hpos (lt_of_lt_of_le one_pos hratio), Real.log_pow]
    exact hd
  calc τ' * Lr ^ (⌊Real.log (τtop / τ') / Real.log Lr⌋₊) ≤ τ' * (τtop / τ') :=
        mul_le_mul_of_nonneg_left hpow h0.le
    _ = τtop := by field_simp

/-! ## 3. Parameters of Theorem A_rate -/

/-- Cov-weak radius `ρ_N = (32 log N / N)^{1/4}`. -/
noncomputable def rhoN (N : ℕ) : ℝ := (32 * Real.log N / N) ^ ((1 : ℝ) / 4)

/-- The free parameter `K = ⌈exp(√(log N)/4)⌉`. -/
noncomputable def Kpar (N : ℕ) : ℕ := ⌈Real.exp (√(Real.log N) / 4)⌉₊

/-- Scale ratio `L₂ = 175 K²` of Lemma B′. -/
noncomputable def ratioL (N : ℕ) : ℝ := 175 * (Kpar N : ℝ) ^ 2

/-- Floor scale `c K ρ_N` with a free constant `c > 0`. Any fixed `c` gives the same rate;
this absorbs the `(1 + o(1))` factor of Cov-weak (see `floor_absorbs_cov`). -/
noncomputable def tauFloorC (c : ℝ) (N : ℕ) : ℝ := c * (Kpar N : ℝ) * rhoN N

/-- Floor scale `250 K ρ_N` (Lemma B′ needs `τ₁ = τ/(25K) ≥ 10 ρ_N`). -/
noncomputable def tauFloor (N : ℕ) : ℝ := tauFloorC 250 N

/-- Depth `d = ⌊log(τ_top / τ_floor) / log L₂⌋` with `τ_top = 1/100`, floor constant `c`. -/
noncomputable def depthC (c : ℝ) (N : ℕ) : ℕ :=
  ⌊Real.log ((1 / 100) / tauFloorC c N) / Real.log (ratioL N)⌋₊

/-- Depth for the floor `250 K ρ_N`. -/
noncomputable def depth (N : ℕ) : ℕ := depthC 250 N

lemma tendsto_sqrt_atTop' : Tendsto (fun x : ℝ => √x) atTop atTop := by
  refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  rw [Real.sqrt_eq_rpow]

lemma Kpar_bounds (N : ℕ) :
    Real.exp (√(Real.log N) / 4) ≤ Kpar N ∧
      Real.log (Kpar N) ≤ Real.log 2 + √(Real.log N) / 4 := by
  have hE1 : 1 ≤ Real.exp (√(Real.log N) / 4) := Real.one_le_exp (by positivity)
  have h1 : Real.exp (√(Real.log N) / 4) ≤ Kpar N := Nat.le_ceil _
  have h2 : (Kpar N : ℝ) < Real.exp (√(Real.log N) / 4) + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨h1, ?_⟩
  have hKpos : 0 < (Kpar N : ℝ) := lt_of_lt_of_le (by linarith) h1
  calc Real.log (Kpar N) ≤ Real.log (2 * Real.exp (√(Real.log N) / 4)) :=
        Real.log_le_log hKpos (by linarith)
    _ = Real.log 2 + √(Real.log N) / 4 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

/-- For large `N`: `0 < τ_floor ≤ 1/100`, `L₂ > 1`, and the depth ratio is at least
`√(log N)/8` (any floor constant `c > 0`). -/
lemma eventually_depth_boundC (c : ℝ) (hc : 0 < c) : ∀ᶠ N : ℕ in atTop,
    0 < tauFloorC c N ∧ tauFloorC c N ≤ 1 / 100 ∧ 1 < ratioL N ∧
      √(Real.log N) / 8 ≤ Real.log ((1 / 100) / tauFloorC c N) / Real.log (ratioL N) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun N : ℕ => √(Real.log N)) atTop atTop :=
    tendsto_sqrt_atTop'.comp hlog
  filter_upwards [hsq.eventually_ge_atTop
      (max 16 (max (|Real.log c| + Real.log 2 + Real.log 32 / 4 + Real.log 100)
        (2 * (Real.log 175 + 2 * Real.log 2)))), eventually_ge_atTop 2] with N hs hN
  have hs16 : 16 ≤ √(Real.log N) := le_trans (le_max_left _ _) hs
  have hsc0 : |Real.log c| + Real.log 2 + Real.log 32 / 4 + Real.log 100 ≤ √(Real.log N) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hsc1 : 2 * (Real.log 175 + 2 * Real.log 2) ≤ √(Real.log N) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos hN1
  have hsL : √(Real.log N) ^ 2 = Real.log N := Real.sq_sqrt hL.le
  obtain ⟨hK1, hK2⟩ := Kpar_bounds N
  have hE1 : 1 ≤ Real.exp (√(Real.log N) / 4) := Real.one_le_exp (by positivity)
  have hKpos : 0 < (Kpar N : ℝ) := by linarith
  have hKlog : √(Real.log N) / 4 ≤ Real.log (Kpar N) := by
    rw [← Real.log_exp (√(Real.log N) / 4)]
    exact Real.log_le_log (Real.exp_pos _) hK1
  -- ρ_N
  have harg : 0 < 32 * Real.log N / N := div_pos (by positivity) hNpos
  have hρ : 0 < rhoN N := Real.rpow_pos_of_pos harg _
  have hlogρ : Real.log (rhoN N) =
      (1 / 4) * (Real.log 32 + Real.log (Real.log N) - Real.log N) := by
    unfold rhoN
    rw [Real.log_rpow harg, Real.log_div (by positivity) hNpos.ne',
      Real.log_mul (by norm_num) hL.ne']
  -- log log N ≤ 2 √(log N)
  have hsqpos : 0 < √(Real.log N) := Real.sqrt_pos.mpr hL
  have hloglog : Real.log (Real.log N) ≤ 2 * √(Real.log N) := by
    have h1 : Real.log (√(Real.log N)) = Real.log (Real.log N) / 2 := Real.log_sqrt hL.le
    have h2 := Real.log_le_sub_one_of_pos hsqpos
    linarith
  -- τ_floor
  have hτpos : 0 < tauFloorC c N := by
    unfold tauFloorC; exact mul_pos (mul_pos hc hKpos) hρ
  have hlogτ : Real.log (tauFloorC c N) =
      Real.log c + Real.log (Kpar N) + Real.log (rhoN N) := by
    unfold tauFloorC
    rw [Real.log_mul (by positivity) hρ.ne', Real.log_mul hc.ne' hKpos.ne']
  have hcabs := le_abs_self (Real.log c)
  have h100 : Real.log (1 / 100 : ℝ) = -Real.log 100 := by
    rw [one_div, Real.log_inv]
  have hnum : Real.log ((1 / 100) / tauFloorC c N) = -Real.log 100 - Real.log (tauFloorC c N) := by
    rw [Real.log_div (by norm_num) hτpos.ne', h100]
  have hnum_lb : √(Real.log N) ^ 2 / 8 ≤ Real.log ((1 / 100) / tauFloorC c N) := by
    rw [hnum, hlogτ, hlogρ]
    nlinarith
  -- L₂
  have hratio : Real.log (ratioL N) = Real.log 175 + 2 * Real.log (Kpar N) := by
    unfold ratioL
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hlog175 : 0 < Real.log 175 := Real.log_pos (by norm_num)
  have hKlog0 : 0 ≤ Real.log (Kpar N) := le_trans (by positivity) hKlog
  have hden_pos : 0 < Real.log (ratioL N) := by rw [hratio]; linarith
  have hden_ub : Real.log (ratioL N) ≤ √(Real.log N) := by rw [hratio]; linarith
  have hL1 : 1 < ratioL N := by
    by_contra h
    rw [not_lt] at h
    have hr0 : 0 < ratioL N := by unfold ratioL; positivity
    have := Real.log_nonpos hr0.le h
    linarith
  refine ⟨hτpos, ?_, hL1, ?_⟩
  · by_contra h
    rw [not_le] at h
    have hle : (1 / 100) / tauFloorC c N ≤ 1 := by rw [div_le_one hτpos]; linarith
    have := Real.log_nonpos (by positivity) hle
    nlinarith
  · rw [le_div_iff₀ hden_pos]
    calc √(Real.log N) / 8 * Real.log (ratioL N) ≤ √(Real.log N) / 8 * √(Real.log N) :=
          mul_le_mul_of_nonneg_left hden_ub (by positivity)
      _ = √(Real.log N) ^ 2 / 8 := by ring
      _ ≤ _ := hnum_lb

lemma eventually_depth_bound : ∀ᶠ N : ℕ in atTop,
    0 < tauFloor N ∧ tauFloor N ≤ 1 / 100 ∧ 1 < ratioL N ∧
      √(Real.log N) / 8 ≤ Real.log ((1 / 100) / tauFloor N) / Real.log (ratioL N) :=
  eventually_depth_boundC 250 (by norm_num)

/-- Either alternative of the branching count gives `M ≥ ½ exp((log 2/8) √(log N))`. -/
lemma rate_of_alternativeC {c : ℝ} {N : ℕ}
    (hdep : 0 < tauFloorC c N ∧ tauFloorC c N ≤ 1 / 100 ∧ 1 < ratioL N ∧
      √(Real.log N) / 8 ≤ Real.log ((1 / 100) / tauFloorC c N) / Real.log (ratioL N))
    {m : ℝ} (h : (Kpar N : ℝ) ≤ 2 * m ∨ (2 : ℝ) ^ (depthC c N + 1) ≤ m) :
    (1 / 2) * Real.exp (Real.log 2 / 8 * √(Real.log N)) ≤ m := by
  have hexp := Real.exp_pos (Real.log 2 / 8 * √(Real.log N))
  rcases h with h | h
  · have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; norm_num at this; linarith
    have hl2' : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hle : Real.log 2 / 8 * √(Real.log N) ≤ √(Real.log N) / 4 := by
      have := Real.sqrt_nonneg (Real.log N)
      nlinarith
    have := Real.exp_le_exp.mpr hle
    have := (Kpar_bounds N).1
    linarith
  · have hx : Real.log ((1 / 100) / tauFloorC c N) / Real.log (ratioL N)
        ≤ (((depthC c N + 1 : ℕ)) : ℝ) := by
      unfold depthC; push_cast; exact (Nat.lt_floor_add_one _).le
    have h1 : (2 : ℝ) ^ (√(Real.log N) / 8) ≤ (2 : ℝ) ^ (((depthC c N + 1 : ℕ)) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (hdep.2.2.2.trans hx)
    rw [Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)] at h1
    have h2 : Real.log 2 * (√(Real.log N) / 8) = Real.log 2 / 8 * √(Real.log N) := by ring
    rw [h2] at h1
    linarith

lemma rate_of_alternative {N : ℕ}
    (hdep : 0 < tauFloor N ∧ tauFloor N ≤ 1 / 100 ∧ 1 < ratioL N ∧
      √(Real.log N) / 8 ≤ Real.log ((1 / 100) / tauFloor N) / Real.log (ratioL N))
    {m : ℝ} (h : (Kpar N : ℝ) ≤ 2 * m ∨ (2 : ℝ) ^ (depth N + 1) ≤ m) :
    (1 / 2) * Real.exp (Real.log 2 / 8 * √(Real.log N)) ≤ m :=
  rate_of_alternativeC (c := 250) hdep h

/-! ## 3b. The `(1 + o(1))` factor of Cov-weak (missing item 11)

Cov-weak gives a covering radius `r_N ≤ ρ_N (1 + o(1))`. Lemma B′ needs
`τ₁ = τ/(25K) ≥ 10 r_N`. With the floor constant `c = 500` this holds for all large `N`.
Since `routeA_rateC` works for every floor constant, the `(1 + o(1))` factor costs nothing. -/

/-- `r_N ≤ ρ_N (1 + o(1))` implies `r_N ≤ 2 ρ_N` eventually. -/
theorem cov_factor_two (r : ℕ → ℝ)
    (hr : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, r N ≤ (1 + ε) * rhoN N) :
    ∀ᶠ N : ℕ in atTop, r N ≤ 2 * rhoN N := by
  filter_upwards [hr 1 one_pos] with N hN
  linarith

/-- With floor `500 K ρ_N`, every `τ` above the floor has `τ/(25K) ≥ 10 r_N`
whenever `r_N ≤ 2 ρ_N`. -/
theorem floor_absorbs_cov (r : ℕ → ℝ) (hr : ∀ᶠ N : ℕ in atTop, r N ≤ 2 * rhoN N) :
    ∀ᶠ N : ℕ in atTop, ∀ τ, tauFloorC 500 N ≤ τ → 10 * r N ≤ τ / (25 * Kpar N) := by
  filter_upwards [hr] with N hN τ hτ
  have hK : (0 : ℝ) < Kpar N :=
    lt_of_lt_of_le (Real.exp_pos _) (Kpar_bounds N).1
  rw [le_div_iff₀ (by positivity)]
  unfold tauFloorC at hτ
  nlinarith

/-! ## 4. Asymptotics -/

lemma tendsto_exp_sqrt_div (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun x : ℝ => Real.exp (γ * √x) / x) atTop atTop := by
  have h := (tendsto_exp_mul_div_rpow_atTop 2 γ hγ).comp tendsto_sqrt_atTop'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp, Real.rpow_two, Real.sq_sqrt hx]

lemma tendsto_div_log_of_exp_sqrt (f : ℕ → ℝ) (a b γ : ℝ) (ha : 0 < a) (hγ : 0 < γ)
    (hf : ∀ᶠ N : ℕ in atTop, a * Real.exp (γ * √(Real.log N)) - b ≤ f N) :
    Tendsto (fun N : ℕ => f N / Real.log N) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun N : ℕ => Real.exp (γ * √(Real.log N)) / Real.log N) atTop atTop :=
    (tendsto_exp_sqrt_div γ hγ).comp hlog
  have hg' : Tendsto
      (fun N : ℕ => a * (Real.exp (γ * √(Real.log N)) / Real.log N) + -|b|) atTop atTop :=
    tendsto_atTop_add_const_right _ (-|b|) (hg.const_mul_atTop ha)
  refine tendsto_atTop_mono' atTop ?_ hg'
  filter_upwards [hf, hlog.eventually_ge_atTop 1] with N hN h1
  have hpos : 0 < Real.log N := by linarith
  rw [le_div_iff₀ hpos]
  have hb : b ≤ |b| * Real.log N := by nlinarith [le_abs_self b, abs_nonneg b]
  have e : (a * (Real.exp (γ * √(Real.log N)) / Real.log N) + -|b|) * Real.log N
      = a * Real.exp (γ * √(Real.log N)) - |b| * Real.log N := by
    field_simp
    ring
  rw [e]
  linarith

/-! ## 5. Assembly -/

/-- **Theorem A_rate (assembly).** Under the geometric hypotheses listed in the module
docstring, `(V*_N − A_N) / log N → ∞`. -/
theorem routeA_rateC {α : Type*} [DecidableEq α] (c : ℝ) (hc : 0 < c) (Nbox : ℕ → ℝ)
    (M : ℕ → ℕ) (η₁ : ℝ) (hη : 0 < η₁) (charged : ℕ → Finset α → ℝ → Prop)
    (hne : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → W.Nonempty)
    (hcard : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → W.card ≤ M N)
    (htop : ∀ᶠ N : ℕ in atTop, ∃ W, charged N W (1 / 100))
    (hB : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → tauFloorC c N ≤ τ → τ ≤ 1 / 100 →
        (Kpar N : ℝ) ≤ 2 * M N ∨ ∃ W₁ ⊆ W, ∃ W₂ ⊆ W, Disjoint W₁ W₂ ∧
          (∃ τ₁, τ / ratioL N ≤ τ₁ ∧ τ₁ ≤ τ ∧ charged N W₁ τ₁) ∧
          (∃ τ₂, τ / ratioL N ≤ τ₂ ∧ τ₂ ≤ τ ∧ charged N W₂ τ₂))
    (hgap : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ 13 * Nbox N)
    (hA1 : ∀ᶠ N : ℕ in atTop, η₁ / 4 * (Nbox N - 12) - 24089534 / 10 ≤ Vstar N - AN N) :
    Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop := by
  have hM : ∀ᶠ N : ℕ in atTop,
      (1 / 2) * Real.exp (Real.log 2 / 8 * √(Real.log N)) ≤ (M N : ℝ) := by
    filter_upwards [hne, hcard, htop, hB, eventually_depth_boundC c hc]
      with N hne hcard htop hB hdep
    have hτpos := hdep.1
    have hτle := hdep.2.1
    have hL1 := hdep.2.2.1
    have hLpos : 0 < ratioL N := by linarith
    have hbr := branching (charged N) ((Kpar N : ℝ) ≤ 2 * M N) (tauFloorC c N / ratioL N)
      (1 / 100) (ratioL N) (div_nonneg hτpos.le hLpos.le) hL1.le hne
      (fun W τ hW h1 h2 => hB W τ hW (by rwa [div_mul_cancel₀ _ hLpos.ne'] at h1) h2)
      (depthC c N + 1)
    obtain ⟨W, hW⟩ := htop
    have hsc : tauFloorC c N / ratioL N * ratioL N ^ (depthC c N + 1) ≤ 1 / 100 := by
      have hds : tauFloorC c N * ratioL N ^ depthC c N ≤ 1 / 100 := depth_scale hτpos hτle hL1
      calc tauFloorC c N / ratioL N * ratioL N ^ (depthC c N + 1)
          = tauFloorC c N * ratioL N ^ depthC c N := by
            rw [pow_succ]; field_simp
        _ ≤ 1 / 100 := hds
    rcases hbr W (1 / 100) hW hsc le_rfl with h | h
    · exact rate_of_alternativeC hdep (Or.inl h)
    · refine rate_of_alternativeC hdep (Or.inr ?_)
      have : 2 ^ (depthC c N + 1) ≤ M N := h.trans (hcard W _ hW)
      exact_mod_cast this
  refine tendsto_div_log_of_exp_sqrt (fun N => Vstar N - AN N) (η₁ / 104)
    (η₁ / 4 * 12 + 24089534 / 10) (Real.log 2 / 8) (by positivity)
    (div_pos (Real.log_pos one_lt_two) (by norm_num)) ?_
  filter_upwards [hM, hgap, hA1] with N hM hgap hA1
  nlinarith [mul_le_mul_of_nonneg_left hgap hη.le, mul_le_mul_of_nonneg_left hM hη.le]

/-- **Theorem A_rate (assembly).** Floor `250 K ρ_N`. -/
theorem routeA_rate {α : Type*} [DecidableEq α] (Nbox : ℕ → ℝ) (M : ℕ → ℕ) (η₁ : ℝ)
    (hη : 0 < η₁) (charged : ℕ → Finset α → ℝ → Prop)
    (hne : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → W.Nonempty)
    (hcard : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → W.card ≤ M N)
    (htop : ∀ᶠ N : ℕ in atTop, ∃ W, charged N W (1 / 100))
    (hB : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → tauFloor N ≤ τ → τ ≤ 1 / 100 →
        (Kpar N : ℝ) ≤ 2 * M N ∨ ∃ W₁ ⊆ W, ∃ W₂ ⊆ W, Disjoint W₁ W₂ ∧
          (∃ τ₁, τ / ratioL N ≤ τ₁ ∧ τ₁ ≤ τ ∧ charged N W₁ τ₁) ∧
          (∃ τ₂, τ / ratioL N ≤ τ₂ ∧ τ₂ ≤ τ ∧ charged N W₂ τ₂))
    (hgap : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ 13 * Nbox N)
    (hA1 : ∀ᶠ N : ℕ in atTop, η₁ / 4 * (Nbox N - 12) - 24089534 / 10 ≤ Vstar N - AN N) :
    Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop :=
  routeA_rateC 250 (by norm_num) Nbox M η₁ hη charged hne hcard htop hB hgap hA1

/-! ## 6. Consequence: the Rakhmanov–Saff–Zhou conjecture fails -/

/-- If `(V*_N − A_N)/log N → ∞` and `V*_N ≤ A_N + o(N)` (Bétermin–Sandier: `C_log ≤ C_BHS`),
then the Rakhmanov–Saff–Zhou conjecture is false. -/
theorem not_RSZ_of_tendsto
    (hBS : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, Vstar N - AN N ≤ ε * N)
    (hD : Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop) :
    ¬ RSZConjecture := by
  rintro ⟨B, C, R, hR⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `V* − A_N = e + b N + C log N` with `|e| ≤ R`
  have hid : ∀ N : ℕ, Vstar N - AN N =
      (Vstar N - (kappa / 2 * (N : ℝ) ^ 2 - (1 / 4) * N * Real.log N + B * N
        + C * Real.log N)) + (B - CBHS / 2) * N + C * Real.log N := by
    intro N; unfold AN; ring
  have hbig := hD.eventually_ge_atTop (|C| + R + 1)
  rcases le_or_gt (B - CBHS / 2) 0 with hb | hb
  · obtain ⟨N, hN1, hN2, hN3⟩ :=
      (hR.and (hbig.and (hlog.eventually_ge_atTop 1))).exists
    have hlpos : 0 < Real.log N := by linarith
    have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hN1
    have h1 := (le_div_iff₀ hlpos).1 hN2
    have he := (abs_le.1 hN1).2
    have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hC := le_abs_self C
    rw [hid N] at h1
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hb hNn, mul_le_mul_of_nonneg_right hC hlpos.le]
  · have hsq : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop'.comp tendsto_natCast_atTop_atTop
    set b := B - CBHS / 2 with hbdef
    obtain ⟨N, hN1, hN2, hN3, hN4⟩ := (hR.and ((hBS (b / 2) (by linarith)).and
      ((hsq.eventually_ge_atTop (2 * (2 * |C| + R + 1) / b + 1)).and
        (eventually_ge_atTop 1)))).exists
    have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hN1
    have he := (abs_le.1 hN1).1
    have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN4
    set s := √(N : ℝ) with hs
    have hs2 : s ^ 2 = N := Real.sq_sqrt (by linarith)
    have hs1 : 1 ≤ s := by
      have : (0 : ℝ) ≤ 2 * (2 * |C| + R + 1) / b :=
        div_nonneg (by positivity) hb.le
      linarith
    -- log N ≤ 2 s
    have hlogN : Real.log N ≤ 2 * s := by
      have h1 : Real.log s = Real.log N / 2 := Real.log_sqrt (by linarith)
      have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
      linarith
    have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1'
    have hbs : 2 * |C| + R + 1 ≤ b / 2 * s := by
      have h := hN3
      have : b / 2 * (2 * (2 * |C| + R + 1) / b) = 2 * |C| + R + 1 := by
        field_simp
      nlinarith
    rw [hid N] at hN2
    have hCl : C * Real.log N ≥ -(|C| * Real.log N) := by
      nlinarith [neg_abs_le C]
    nlinarith [mul_le_mul_of_nonneg_left hlogN (abs_nonneg C)]

/-- **Corollary.** Under the hypotheses of `routeA_rate` and the Bétermin–Sandier upper
bound, the Rakhmanov–Saff–Zhou conjecture (α = 0) is false. -/
theorem routeA_refutes_RSZ {α : Type*} [DecidableEq α] (Nbox : ℕ → ℝ) (M : ℕ → ℕ)
    (η₁ : ℝ) (hη : 0 < η₁) (charged : ℕ → Finset α → ℝ → Prop)
    (hne : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → W.Nonempty)
    (hcard : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → W.card ≤ M N)
    (htop : ∀ᶠ N : ℕ in atTop, ∃ W, charged N W (1 / 100))
    (hB : ∀ᶠ N : ℕ in atTop, ∀ W τ, charged N W τ → tauFloor N ≤ τ → τ ≤ 1 / 100 →
        (Kpar N : ℝ) ≤ 2 * M N ∨ ∃ W₁ ⊆ W, ∃ W₂ ⊆ W, Disjoint W₁ W₂ ∧
          (∃ τ₁, τ / ratioL N ≤ τ₁ ∧ τ₁ ≤ τ ∧ charged N W₁ τ₁) ∧
          (∃ τ₂, τ / ratioL N ≤ τ₂ ∧ τ₂ ≤ τ ∧ charged N W₂ τ₂))
    (hgap : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ 13 * Nbox N)
    (hA1 : ∀ᶠ N : ℕ in atTop, η₁ / 4 * (Nbox N - 12) - 24089534 / 10 ≤ Vstar N - AN N)
    (hBS : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, Vstar N - AN N ≤ ε * N) :
    ¬ RSZConjecture :=
  not_RSZ_of_tendsto hBS
    (routeA_rate Nbox M η₁ hη charged hne hcard htop hB hgap hA1)

end RouteA
end RSZ
