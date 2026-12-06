/-
Route A, item 6 (gap (v), neighbour bound), proved against Chandler's Lean development
`spherical-log-energy`, and compiled in this project together with it (`Chandler/`).

No hypotheses beyond separation.

* `physNbr X i` : owners of the physical facets of cell `i`.
* `physNbr_dist` : if all facets of `i` have `d ∈ [0.5372, 0.5374]`, a physical neighbour `j`
  satisfies `1.0744/ρ·(1 − 0.1444/ρ²) ≤ |x_i − x_j| ≤ 1.0748/ρ`, `ρ = √(N/4π)`
  (exact chart formula `|x_i − x_j| = 2t/√(1 + t²)`, `t = d/ρ`).
* `nbr_bound` : for `N ≥ 12000` and `2/√N`-separated `X`, every cell is a physical neighbour of
  at most `12` such cells (angular packing, angular packing on `S²`).
-/
import SphericalFacetCount

noncomputable section
open Set Finset Real
open scoped RealInnerProductSpace

namespace SphericalLogEnergy
namespace RouteAExt
namespace GapV

theorem exists_basis {y : Space} (hy : ‖y‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = y := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).restrict (fun _ : Fin 3 => y)) := by
    constructor
    · intro i; simpa using hy
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

theorem norm_sq_eq (b : OrthonormalBasis (Fin 3) ℝ Space) (v : Space) :
    ‖v‖ ^ 2 = ⟪b 0, v⟫ ^ 2 + ⟪b 1, v⟫ ^ 2 + ⟪b 2, v⟫ ^ 2 := by
  rw [← b.sum_sq_inner_right v, Fin.sum_univ_three]

theorem norm_b0 (b : OrthonormalBasis (Fin 3) ℝ Space) : ‖b 0‖ = 1 := b.orthonormal.1 0

theorem norm_b0_sub_sq (b : OrthonormalBasis (Fin 3) ℝ Space) {x : Space} (hx : ‖x‖ = 1) :
    ‖b 0 - x‖ ^ 2 = 2 - 2 * ⟪b 0, x⟫ := by
  rw [norm_sub_sq_real, norm_b0 b, hx]; ring

/-- **Pigeonhole on arguments.** -/
theorem exists_close_args {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ℕ) (hk : 0 < k)
    (hs : k < s.card) :
    ∃ l ∈ s, ∃ m ∈ s, l ≠ m ∧ |Complex.arg (c l) - Complex.arg (c m)| < 2 * π / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hπ := pi_pos
  let u : ι → ℝ := fun l => (Complex.arg (c l) + π) * k / (2 * π)
  have hu0 : ∀ l, 0 < u l := fun l => by
    have := Complex.neg_pi_lt_arg (c l)
    have : 0 < Complex.arg (c l) + π := by linarith
    positivity
  have huk : ∀ l, u l ≤ k := fun l => by
    have := Complex.arg_le_pi (c l)
    show (Complex.arg (c l) + π) * k / (2 * π) ≤ k
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  let f : ι → ℕ := fun l => ⌈u l⌉₊ - 1
  have hmaps : ∀ l ∈ s, f l ∈ Finset.range k := by
    intro l _
    simp only [Finset.mem_range, f]
    have h2 : ⌈u l⌉₊ ≤ k := Nat.ceil_le.mpr (huk l)
    have h3 : 0 < ⌈u l⌉₊ := Nat.ceil_pos.mpr (hu0 l)
    omega
  obtain ⟨l, hl, m, hm, hlm, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hs) hmaps
  refine ⟨l, hl, m, hm, hlm, ?_⟩
  have hc : ⌈u l⌉₊ = ⌈u m⌉₊ := by
    have h3 : 0 < ⌈u l⌉₊ := Nat.ceil_pos.mpr (hu0 l)
    have h4 : 0 < ⌈u m⌉₊ := Nat.ceil_pos.mpr (hu0 m)
    simp only [f] at hf
    omega
  have a1 := Nat.ceil_lt_add_one (hu0 l).le
  have a2 := Nat.le_ceil (u l)
  have a3 := Nat.ceil_lt_add_one (hu0 m).le
  have a4 := Nat.le_ceil (u m)
  rw [hc] at a1 a2
  have hdiff : |u l - u m| < 1 := by
    rw [abs_sub_lt_iff]; constructor <;> linarith
  have heq : Complex.arg (c l) - Complex.arg (c m) = (u l - u m) * (2 * π / k) := by
    simp only [u]; field_simp; ring
  rw [heq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π / k)]
  calc |u l - u m| * (2 * π / k) < 1 * (2 * π / k) :=
        mul_lt_mul_of_pos_right hdiff (by positivity)
    _ = 2 * π / k := one_mul _

theorem norm_exp_sub_exp_le (α β : ℝ) :
    ‖Complex.exp (α * Complex.I) - Complex.exp (β * Complex.I)‖ ≤ |α - β| := by
  have h : Complex.exp (α * Complex.I) - Complex.exp (β * Complex.I)
      = Complex.exp (β * Complex.I) * (Complex.exp (Complex.I * ↑(α - β)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := α - β)

/-! ## Tangential coordinates -/

variable (b : OrthonormalBasis (Fin 3) ℝ Space)

/-- Tangential part of `y` in the frame `b`, as a complex number. -/
noncomputable def tang (y : Space) : ℂ := ⟨⟪b 1, y⟫, ⟪b 2, y⟫⟩

theorem height_eq {y : Space} (hy : ‖y‖ = 1) :
    ⟪b 0, y⟫ = 1 - ‖y - b 0‖ ^ 2 / 2 := by
  have h1 := norm_b0_sub_sq b hy
  rw [norm_sub_rev] at h1
  linarith

theorem tang_sq {y : Space} (hy : ‖y‖ = 1) :
    ‖tang b y‖ ^ 2 = ‖y - b 0‖ ^ 2 * (1 - ‖y - b 0‖ ^ 2 / 4) := by
  have h2 := norm_sq_eq b y
  rw [hy, height_eq b hy] at h2
  rw [Complex.sq_norm, Complex.normSq_mk, tang]
  dsimp only
  nlinarith

theorem tang_le {y : Space} (hy : ‖y‖ = 1) {R : ℝ} (hR0 : 0 ≤ R) (hd : ‖y - b 0‖ ≤ R) :
    ‖tang b y‖ ≤ R := by
  have hc := tang_sq b hy
  set d := ‖y - b 0‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have h2 : d ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hd0 hd 2
  have : ‖tang b y‖ ^ 2 ≤ R ^ 2 := by rw [hc]; nlinarith [sq_nonneg d, sq_nonneg (d ^ 2)]
  exact le_of_pow_le_pow_left₀ two_ne_zero hR0 this

theorem tang_ge {y : Space} (hy : ‖y‖ = 1) {R1 R : ℝ} (hR1 : 0 < R1) (hR : R ≤ 1)
    (hd1 : R1 ≤ ‖y - b 0‖) (hd2 : ‖y - b 0‖ ≤ R) : √3 / 2 * R1 ≤ ‖tang b y‖ := by
  have hc := tang_sq b hy
  set d := ‖y - b 0‖
  have hd0 : 0 < d := lt_of_lt_of_le hR1 hd1
  have hd2' : d ^ 2 ≤ 1 := by nlinarith
  have hR1d : R1 ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hR1.le hd1 2
  have : (√3 / 2 * R1) ^ 2 ≤ ‖tang b y‖ ^ 2 := by
    rw [hc, mul_pow, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) this

theorem sq_gap {d e R1 R : ℝ} (hR1 : 0 < R1) (hd1 : R1 ≤ d) (hd2 : d ≤ R) (he1 : R1 ≤ e)
    (he2 : e ≤ R) : |d ^ 2 - e ^ 2| ≤ 2 * R * (R - R1) := by
  have e1 : R1 ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hR1.le hd1 2
  have e2 : d ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hR1.le.trans hd1) hd2 2
  have e3 : R1 ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hR1.le he1 2
  have e4 : e ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hR1.le.trans he1) he2 2
  rw [abs_le]; constructor <;> nlinarith

theorem rad_diff {y y' : Space} (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) {R1 R : ℝ} (hR1 : 0 < R1)
    (hR : R ≤ 1) (hd1 : R1 ≤ ‖y - b 0‖) (hd2 : ‖y - b 0‖ ≤ R) (he1 : R1 ≤ ‖y' - b 0‖)
    (he2 : ‖y' - b 0‖ ≤ R) :
    |‖tang b y‖ - ‖tang b y'‖| ≤ 2 * R * (R - R1) / (√3 * R1) := by
  have hc := tang_sq b hy
  have hc' := tang_sq b hy'
  have g1 := tang_ge b hy hR1 hR hd1 hd2
  have g2 := tang_ge b hy' hR1 hR he1 he2
  have hsq := sq_gap hR1 hd1 hd2 he1 he2
  set d := ‖y - b 0‖
  set e := ‖y' - b 0‖
  set u := ‖tang b y‖
  set v := ‖tang b y'‖
  have hd0 : 0 < d := lt_of_lt_of_le hR1 hd1
  have he0 : 0 < e := lt_of_lt_of_le hR1 he1
  have hd2' : d ^ 2 ≤ 1 := by nlinarith
  have he2' : e ^ 2 ≤ 1 := by nlinarith
  have hsum : √3 * R1 ≤ u + v := by linarith
  have hprod : |u - v| * (u + v) ≤ 2 * R * (R - R1) := by
    have ee : |u - v| * (u + v) = |u ^ 2 - v ^ 2| := by
      rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ u + v), ← abs_mul]
      congr 1
      ring
    rw [ee, hc, hc']
    have e2 : d ^ 2 * (1 - d ^ 2 / 4) - e ^ 2 * (1 - e ^ 2 / 4)
        = (d ^ 2 - e ^ 2) * (1 - (d ^ 2 + e ^ 2) / 4) := by ring
    rw [e2, abs_mul, abs_of_nonneg (by nlinarith : (0:ℝ) ≤ 1 - (d ^ 2 + e ^ 2) / 4)]
    have : 1 - (d ^ 2 + e ^ 2) / 4 ≤ 1 := by nlinarith [sq_nonneg d, sq_nonneg e]
    calc _ ≤ |d ^ 2 - e ^ 2| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hsq
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc |u - v| * (√3 * R1) ≤ |u - v| * (u + v) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ ≤ _ := hprod

theorem ang_diff (c c' : ℂ) {R δ ε : ℝ} (hc : ‖c‖ ≤ R)
    (harg : |Complex.arg c - Complex.arg c'| ≤ δ) (hr : |‖c‖ - ‖c'‖| ≤ ε) :
    ‖c - c'‖ ≤ R * δ + ε := by
  set t := Complex.exp (Complex.arg c * Complex.I)
  set t' := Complex.exp (Complex.arg c' * Complex.I)
  have el : (‖c‖ : ℂ) * t = c := Complex.norm_mul_exp_arg_mul_I c
  have em : (‖c'‖ : ℂ) * t' = c' := Complex.norm_mul_exp_arg_mul_I c'
  have hsplit : c - c' = (‖c‖ : ℂ) * (t - t') + ((‖c‖ : ℂ) - ‖c'‖) * t' := by
    linear_combination (-1 : ℂ) * el + em
  rw [hsplit]
  have ht' : ‖t'‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have htt : ‖t - t'‖ ≤ δ := (norm_exp_sub_exp_le _ _).trans harg
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hc
  calc ‖(‖c‖ : ℂ) * (t - t') + ((‖c‖ : ℂ) - ‖c'‖) * t'‖
      ≤ ‖(‖c‖ : ℂ) * (t - t')‖ + ‖((‖c‖ : ℂ) - ‖c'‖) * t'‖ := norm_add_le _ _
    _ = ‖c‖ * ‖t - t'‖ + |‖c‖ - ‖c'‖| := by
        rw [norm_mul, norm_mul, ht', mul_one, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ R * δ + ε := add_le_add (mul_le_mul hc htt (norm_nonneg _) hR0) hr

theorem dist_split (y y' : Space) :
    ‖y - y'‖ ≤ |⟪b 0, y⟫ - ⟪b 0, y'⟫| + ‖tang b y - tang b y'‖ := by
  have hyy : ‖y - y'‖ ^ 2 = (⟪b 0, y⟫ - ⟪b 0, y'⟫) ^ 2 + ‖tang b y - tang b y'‖ ^ 2 := by
    rw [norm_sq_eq b, inner_sub_right, inner_sub_right, inner_sub_right,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [tang, Complex.sub_re, Complex.sub_im]
    ring
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [hyy, add_sq, sq_abs]
  nlinarith [abs_nonneg (⟪b 0, y⟫ - ⟪b 0, y'⟫), norm_nonneg (tang b y - tang b y')]

theorem height_gap {y y' : Space} (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) {R1 R : ℝ} (hR1 : 0 < R1)
    (hd1 : R1 ≤ ‖y - b 0‖) (hd2 : ‖y - b 0‖ ≤ R) (he1 : R1 ≤ ‖y' - b 0‖)
    (he2 : ‖y' - b 0‖ ≤ R) : |⟪b 0, y⟫ - ⟪b 0, y'⟫| ≤ R * (R - R1) := by
  rw [height_eq b hy, height_eq b hy']
  have hsq := sq_gap hR1 hd1 hd2 he1 he2
  rw [show 1 - ‖y - b 0‖ ^ 2 / 2 - (1 - ‖y' - b 0‖ ^ 2 / 2)
      = -(‖y - b 0‖ ^ 2 - ‖y' - b 0‖ ^ 2) / 2 by ring, abs_div, abs_neg, abs_two]
  linarith

/-- **Angular packing.** -/
theorem packing_card_le {x : Space} (hx : ‖x‖ = 1) {ι : Type*} (s : Finset ι) (y : ι → Space)
    (hy : ∀ l ∈ s, ‖y l‖ = 1) {R1 R σ : ℝ} (hR1 : 0 < R1) (hR : R ≤ 1)
    (hd : ∀ l ∈ s, R1 ≤ ‖y l - x‖ ∧ ‖y l - x‖ ≤ R)
    (hsep : ∀ l ∈ s, ∀ m ∈ s, l ≠ m → σ ≤ ‖y l - y m‖) (k : ℕ) (hk : 0 < k)
    (hcond : 2 * π * R / k + (R - R1) * (R + 2 * R / (√3 * R1)) < σ) :
    s.card ≤ k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := exists_basis hx
  subst hb
  obtain ⟨l, hl, m, hm, hlm, harg⟩ := exists_close_args s (fun j => tang b (y j)) k hk hcon
  obtain ⟨hdl1, hdl2⟩ := hd l hl
  obtain ⟨hdm1, hdm2⟩ := hd m hm
  have hR0 : 0 ≤ R := hR1.le.trans (hdl1.trans hdl2)
  have hA := height_gap b (hy l hl) (hy m hm) hR1 hdl1 hdl2 hdm1 hdm2
  have hrad := rad_diff b (hy l hl) (hy m hm) hR1 hR hdl1 hdl2 hdm1 hdm2
  have hang := ang_diff (tang b (y l)) (tang b (y m)) (tang_le b (hy l hl) hR0 hdl2)
    harg.le hrad
  have hsplit := dist_split b (y l) (y m)
  have hsepl := hsep l hl m hm hlm
  have hid : (R - R1) * (R + 2 * R / (√3 * R1))
      = R * (R - R1) + 2 * R * (R - R1) / (√3 * R1) := by ring
  have hRR : R * (2 * π / k) = 2 * π * R / k := by ring
  linarith


/-! ## Gap (v): the neighbour bound for Chandler's physical facets -/

open scoped Classical in
/-- Physical neighbours of `i`: the owners of the physical facets of cell `i`. -/
def physNbr {N : ℕ} (X : Configuration N) (i : Fin N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter fun j => j ≠ i ∧ ∃ w : ℂ, chartPoint (-(X i)) w = X j ∧
    effectiveSite (densityScale N) w ∈ physicalFacets X i

theorem densityScale_mul_sqrt_pi (N : ℕ) : densityScale N * √π = √N / 2 := by
  unfold densityScale
  rw [← Real.sqrt_mul (by positivity)]
  have : (N : ℝ) / (4 * π) * π = N / 4 := by field_simp
  rw [this, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Chordal distance to a physical neighbour of a cell whose facets have `d ∈ [0.5372, 0.5374]`. -/
theorem physNbr_dist {N : ℕ} (hN : 0 < N) {X : Configuration N} {i j : Fin N}
    (hj : j ∈ physNbr X i)
    (hbox : ∀ a ∈ physicalFacets X i, 0.5372 ≤ ‖a‖ / 2 ∧ ‖a‖ / 2 ≤ 0.5374) :
    1.0744 / densityScale N * (1 - 0.1444 / densityScale N ^ 2) ≤ dist (X i) (X j) ∧
      dist (X i) (X j) ≤ 1.0748 / densityScale N := by
  classical
  obtain ⟨-, w, hw, ha⟩ := (Finset.mem_filter.mp hj).2
  set ρ := densityScale N with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; unfold densityScale; positivity
  obtain ⟨h1, h2⟩ := hbox _ ha
  have hna : ‖effectiveSite ρ w‖ = 2 * ρ * ‖w‖ := by
    rw [effectiveSite, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hna] at h1 h2
  set t := ‖w‖ with ht
  have ht1 : 0.5372 / ρ ≤ t := by rw [div_le_iff₀ hρ]; linarith
  have ht2 : t ≤ 0.5374 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hdist : dist (X i) (X j) = 2 * t / √(1 + t ^ 2) := by
    have h0 : chartPoint (-(X i)) 0 = X i := by simp [chartPoint_zero]
    rw [← h0, ← hw, chartPoint_dist, chartScale, chartScale, norm_zero, zero_sub, norm_neg]
    simp
    ring
  rw [hdist]
  have hs1 : 1 ≤ √(1 + t ^ 2) := Real.one_le_sqrt.mpr (by nlinarith)
  have hs2 : √(1 + t ^ 2) ≤ 1 + t ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (t ^ 2)]
  have hspos : 0 < √(1 + t ^ 2) := by positivity
  constructor
  · -- 2t/√(1+t²) ≥ 2t/(1+t²/2) ≥ 2t(1 − t²/2) ≥ 2 t₁ (1 − t₂²/2)
    have e1 : 2 * t * (1 - t ^ 2 / 2) ≤ 2 * t / √(1 + t ^ 2) := by
      rw [le_div_iff₀ hspos]
      have : (1 - t ^ 2 / 2) * √(1 + t ^ 2) ≤ 1 := by
        rcases le_or_gt (1 - t ^ 2 / 2) 0 with hneg | hpos
        · nlinarith
        · calc (1 - t ^ 2 / 2) * √(1 + t ^ 2) ≤ (1 - t ^ 2 / 2) * (1 + t ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left hs2 hpos.le
            _ ≤ 1 := by nlinarith [sq_nonneg (t ^ 2)]
      nlinarith
    have ht2sq : t ^ 2 / 2 ≤ 0.1444 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have htr : t * ρ ≤ 0.5374 := by rw [le_div_iff₀ hρ] at ht2; linarith
      have : (t * ρ) ^ 2 ≤ 0.5374 ^ 2 := pow_le_pow_left₀ (by positivity) htr 2
      nlinarith
    have hq : 0 ≤ 1 - 0.1444 / ρ ^ 2 ∨ 1 - 0.1444 / ρ ^ 2 < 0 := le_or_gt 0 _
    rcases hq with hq | hq
    · calc 1.0744 / ρ * (1 - 0.1444 / ρ ^ 2) ≤ 2 * t * (1 - 0.1444 / ρ ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hq
            have : 1.0744 / ρ = 2 * (0.5372 / ρ) := by ring
            rw [this]; linarith
        _ ≤ 2 * t * (1 - t ^ 2 / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ ≤ _ := e1
    · have : 1.0744 / ρ * (1 - 0.1444 / ρ ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hq
      have : 0 ≤ 2 * t / √(1 + t ^ 2) := by positivity
      linarith
  · rw [div_le_iff₀ hspos]
    have : 2 * t ≤ 1.0748 / ρ := by
      have : 1.0748 / ρ = 2 * (0.5374 / ρ) := by ring
      rw [this]; linarith
    calc 2 * t ≤ 1.0748 / ρ := this
      _ = 1.0748 / ρ * 1 := (mul_one _).symm
      _ ≤ 1.0748 / ρ * √(1 + t ^ 2) := mul_le_mul_of_nonneg_left hs1 (by positivity)

/-- The numerical packing condition with `k = 12`, for `r = 1/ρ ≤ 1/30`. -/
theorem nbr_numeric {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 30) :
    2 * π * (1.0748 * r) / 12
      + (1.0748 * r - 1.0744 * r * (1 - 0.1444 * r ^ 2))
        * (1.0748 * r + 2 * (1.0748 * r) / (√3 * (1.0744 * r * (1 - 0.1444 * r ^ 2))))
      < r / √π := by
  have hπ := Real.pi_lt_d6
  have hr2 : r ^ 2 ≤ 1 / 900 := by
    have := pow_le_pow_left₀ hr0.le hr 2; norm_num at this ⊢; linarith
  set q := 1 - 0.1444 * r ^ 2 with hq
  have hq1 : 0.9998 ≤ q := by rw [hq]; nlinarith
  have hq2 : q ≤ 1 := by rw [hq]; nlinarith [sq_nonneg r]
  have h3 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsπ : √π ≤ 1.77246 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hsπ0 : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hT : 2 * (1.0748 * r) / (√3 * (1.0744 * r * q)) ≤ 1.1555 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1.732 * (1.0744 * q) ≤ √3 * (1.0744 * q) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    nlinarith
  have hD : 1.0748 * r - 1.0744 * r * q ≤ 0.000573 * r := by
    rw [hq]; nlinarith
  have hD0 : 0 ≤ 1.0748 * r - 1.0744 * r * q := by nlinarith
  have hS : 1.0748 * r + 2 * (1.0748 * r) / (√3 * (1.0744 * r * q)) ≤ 1.1914 := by
    have : 1.0748 * r ≤ 0.0359 := by linarith
    linarith
  have hprod : (1.0748 * r - 1.0744 * r * q)
      * (1.0748 * r + 2 * (1.0748 * r) / (√3 * (1.0744 * r * q))) ≤ 0.000683 * r := by
    calc _ ≤ (0.000573 * r) * 1.1914 :=
          mul_le_mul hD hS (by positivity) (by positivity)
      _ ≤ 0.000683 * r := by nlinarith
  have hpi : 2 * π * (1.0748 * r) / 12 ≤ 0.562765 * r := by nlinarith
  have hlow : 0.56418 * r < r / √π := by
    rw [lt_div_iff₀ hsπ0]
    have := mul_le_mul_of_nonneg_left hsπ (by positivity : (0:ℝ) ≤ 0.56418 * r)
    linarith
  linarith

/-- **Gap (v), neighbour bound.** For `N ≥ 12000` and a `2/√N`-separated configuration, a
cell `j` is a physical neighbour of at most `12` cells whose physical facets all have
`d ∈ [0.5372, 0.5374]` (in particular of at most 12 box-good cells). -/
theorem nbr_bound {N : ℕ} (hN : 12000 ≤ N) {X : Configuration N} (hs : Separated X (2 / √N))
    (G : Finset (Fin N))
    (hG : ∀ i ∈ G, ∀ a ∈ physicalFacets X i, 0.5372 ≤ ‖a‖ / 2 ∧ ‖a‖ / 2 ≤ 0.5374)
    (j : Fin N) : (G.filter fun i => j ∈ physNbr X i).card ≤ 12 := by
  have hN0 : 0 < N := by omega
  have hNr : (12000 : ℝ) ≤ N := by exact_mod_cast hN
  set ρ := densityScale N with hρdef
  have hρ30 : 30 ≤ ρ := by
    rw [hρdef]; unfold densityScale
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    have := Real.pi_lt_d6
    nlinarith
  have hρ : 0 < ρ := by linarith
  set r := 1 / ρ with hr
  have hr0 : 0 < r := by positivity
  have hr30 : r ≤ 1 / 30 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) hρ30
  have hσ : 2 / √N = r / √π := by
    have := densityScale_mul_sqrt_pi N
    rw [← hρdef] at this
    have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN0)
    have hsπ : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    rw [hr, div_div, div_eq_div_iff hsN.ne' (by positivity)]
    linarith
  have hXj : ‖(X j : Space)‖ = 1 := by simp
  refine packing_card_le hXj (G.filter fun i => j ∈ physNbr X i) (fun i => (X i : Space))
    (fun _ _ => by simp) (R1 := 1.0744 * r * (1 - 0.1444 * r ^ 2)) (R := 1.0748 * r)
    (σ := 2 / √N) ?_ ?_ ?_ ?_ 12 (by norm_num) ?_
  · have : 0.9998 ≤ 1 - 0.1444 * r ^ 2 := by
      have := pow_le_pow_left₀ hr0.le hr30 2; norm_num at this; nlinarith
    positivity
  · linarith
  · intro i hi
    have hi' := mem_filter.mp hi
    have hd := physNbr_dist hN0 hi'.2 (hG i hi'.1)
    rw [← dist_eq_norm, ← Subtype.dist_eq]
    have e1 : 1.0744 / ρ * (1 - 0.1444 / ρ ^ 2) = 1.0744 * r * (1 - 0.1444 * r ^ 2) := by
      rw [hr]; field_simp
    have e2 : 1.0748 / ρ = 1.0748 * r := by rw [hr]; field_simp
    rw [e1, e2] at hd
    exact hd
  · intro l hl m hm hlm
    rw [← dist_eq_norm, ← Subtype.dist_eq]
    exact hs l m hlm
  · rw [hσ]
    exact nbr_numeric hr0 hr30

end GapV
end RouteAExt
end SphericalLogEnergy
