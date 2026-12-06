import Mathlib
import problem
import RouteA.Skeleton.Rate
import RouteA.Skeleton.Groups

/-!
# Bridge to Chandler's `spherical-log-energy` statements (missing items 1 and 2)

Chandler's Lean project (`xttglobal/spherical-log-energy`, same Lean `v4.32.0` and the same
Mathlib revision `81a5d257…` as ours) proves, with standard axioms only,
`SphericalLogEnergy.beterminSandierUpper : SphericalLogEnergy.BeterminSandierUpper`
(the Bétermin–Sandier upper bound, ordered-pair chordal normalization).

This file copies the needed definitions **verbatim** (namespace `ChandlerSpec`, `Space`, `Point`,
`Configuration`, `orderedEnergy`, `minimumEnergy`, `background`, `bhs`, `baseline`,
`normalizedCoefficient`, `BeterminSandierUpper`, `TheoremB`) and proves:

1. `minimumEnergy_eq_two_Vstar` : `minimumEnergy N = 2 * Vstar N` for every `N`
   (ordered vs. unordered pairs, `Point`-valued vs. `Adm` configurations).
2. `hBS_of_beterminSandierUpper` : `BeterminSandierUpper` implies the hypothesis `hBS`
   of `routeA_refutes_RSZ` / `routeA_groups_refutes_RSZ`.
3. `lower_of_theoremB` : Chandler's Theorem B gives `V*_N − A_N ≥ −2.5·10⁶` (`N ≥ 3`).
4. `routeA_groups_refutes_RSZ_BS` : the RSZ corollary with `hBS` replaced by
   `BeterminSandierUpper`.

The copies are definitionally equal to Chandler's constants. The three statements consumed by
`RouteAFinal.routeA_main_final` (`GapVStatement`, `EulerStatement`, `BeterminSandierUpper`) are
proved for Chandler's own definitions in `ChandlerExt/` and in Chandler's development.
-/

noncomputable section

namespace RSZ
namespace ChandlerSpec

open Finset Filter Real Metric
open scoped Pointwise

/-! ## Verbatim copies of Chandler's definitions -/

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Point := sphere (0 : Space) 1
abbrev Configuration (N : ℕ) := Fin N → Point

def orderedEnergy {N : ℕ} (X : Configuration N) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, -Real.log (dist (X i) (X j))

def minimumEnergy (N : ℕ) : ℝ :=
  sInf {e | ∃ X : Configuration N, Function.Injective X ∧ orderedEnergy X = e}

def background : ℝ := 1 / 2 - log 2

def bhs : ℝ := 2 * log 2 + log (2 / 3) / 2 + 3 * log (sqrt π / Gamma (1 / 3))

def baseline (N : ℕ) : ℝ := background * N ^ 2 - N / 2 * log N + bhs * N

/-- Manuscript Theorem B (Chandler). -/
def TheoremB : Prop := ∀ N : ℕ, 3 ≤ N → baseline N - 5000000 ≤ minimumEnergy N

def normalizedCoefficient (N : ℕ) : ℝ :=
  (minimumEnergy N - background * N^2 + N/2 * log N) / N

/-- The asymptotic input of Bétermin–Sandier, Theorem 1.5 and §7.3,
in ordered-pair normalization (Chandler proves this). -/
def BeterminSandierUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, normalizedCoefficient N < bhs + ε

/-- `η₁ = 10⁻¹⁰ − 1.9·10⁻¹³` (Chandler's certified margin outside `localBox`). -/
def eta1 : ℝ := 1/10^10 - 19/10^14

/-- **Proposition A1** in Chandler's normalization, for a cell-count function `Nbox`.
Proved in `ChandlerExt/RouteAA1.lean` (`A1_statement`, on top of Chandler's
project) for `Nbox N =` number of non-box-good cells of a chosen minimiser, conditional only
on Chandler's `OriginalNumericalCertificate`. -/
def A1Statement (Nbox : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 3 ≤ N → eta1/2 * (Nbox N - 12) - 4817906.771 ≤ minimumEnergy N - baseline N

open scoped InnerProductSpace in
/-- Chandler's strict exposed pair (`SphericalExposedStability.lean`, verbatim). -/
def strictExposedPair {ι : Type*} (X : ι → Space) (i j : ι) :=
  i≠j ∧ X i≠X j ∧ ∃ u : Space, ⟪u,X i⟫_ℝ=⟪u,X j⟫_ℝ ∧
    ∀ k, k≠i → k≠j → ⟪u,X k⟫_ℝ<⟪u,X i⟫_ℝ

open scoped Classical in
/-- Strict Delaunay degree (as in `ChandlerExt/RouteAEulerExt.lean`). -/
def delaunayDeg {N : ℕ} (Z : Fin N → Space) (i : Fin N) : ℕ :=
  (univ.filter fun j => strictExposedPair Z i j).card

/-- Euler's inequality for the strict Delaunay graph; proved without hypotheses in
`ChandlerExt/RouteAEulerExt.lean` (`delaunay_euler`). -/
def EulerStatement : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∀ Z : Fin N → Space, ∑ i, delaunayDeg Z i ≤ 6 * N - 12

/-- Chandler's minimiser (`EnergyMinimum.lean`, verbatim). -/
def IsMinimizer {N : ℕ} (X : Configuration N) : Prop :=
  Function.Injective X ∧ ∀ Y : Configuration N, Function.Injective Y → orderedEnergy X ≤ orderedEnergy Y

open scoped InnerProductSpace in
/-- Strictly exposed triple (a strict Delaunay triangle), as in
`ChandlerExt/RouteAHcov.lean`. -/
def strictExposedTriple {ι : Type*} (Z : ι → Space) (i j k : ι) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ∃ u : Space, ⟪u, Z i⟫_ℝ = ⟪u, Z j⟫_ℝ ∧ ⟪u, Z i⟫_ℝ = ⟪u, Z k⟫_ℝ ∧
    ∀ m, m ≠ i → m ≠ j → m ≠ k → ⟪u, Z m⟫_ℝ < ⟪u, Z i⟫_ℝ

/-- `|L(x,y)|²` for the linear part `L` of the affine map from the equilateral triangle of
side `s` with vertices `(0,0), (s,0), (s/2, s√3/2)` onto the triangle `xi, xj, xk`. -/
def triForm (s : ℝ) (xi xj xk : Space) (x y : ℝ) : ℝ :=
  ‖((x - y / √3) / s) • (xj - xi) + ((2 * y / √3) / s) • (xk - xi)‖ ^ 2

/-- `0.01`-good: the singular values of `L` lie in `[e^{-0.01}, e^{0.01}]`. -/
def triGood (s : ℝ) (xi xj xk : Space) : Prop :=
  ∀ x y : ℝ, exp (-0.02) * (x ^ 2 + y ^ 2) ≤ triForm s xi xj xk x y ∧
    triForm s xi xj xk x y ≤ exp 0.02 * (x ^ 2 + y ^ 2)

/-- Side of the equilateral lattice triangle of density `N/(4π)`. -/
def aN (N : ℕ) : ℝ := √(8 * π / (√3 * N))

open scoped Classical in
/-- Bad triangles: strict Delaunay triangles that are `0.01`-good in no vertex order. -/
def badTri {N : ℕ} (Z : Fin N → Space) (s : ℝ) : Finset (Finset (Fin N)) :=
  univ.filter fun t => (∃ i j k, t = {i, j, k} ∧ strictExposedTriple Z i j k) ∧
    ¬ ∃ i j k, t = {i, j, k} ∧ triGood s (Z i) (Z j) (Z k)

open scoped InnerProductSpace in
/-- Weakly exposed triple: three distinct points on a supporting plane `⟪u, ·⟫ = h > 0` of the
hull (a face of the hull, possibly with further points on the same plane), as in
`ChandlerExt/RouteAHcov.lean`. -/
def weakExposedTriple {ι : Type*} (Z : ι → Space) (i j k : ι) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ∃ u : Space, ⟪u, Z j⟫_ℝ = ⟪u, Z i⟫_ℝ ∧ ⟪u, Z k⟫_ℝ = ⟪u, Z i⟫_ℝ ∧
    0 < ⟪u, Z i⟫_ℝ ∧ ∀ m, ⟪u, Z m⟫_ℝ ≤ ⟪u, Z i⟫_ℝ

open scoped Classical in
/-- Weak bad triangles: weakly exposed triples that are, in no vertex order, both strictly
exposed and `0.01`-good. -/
def weakBadTri {N : ℕ} (Z : Fin N → Space) (s : ℝ) : Finset (Finset (Fin N)) :=
  univ.filter fun t => (∃ i j k, t = {i, j, k} ∧ weakExposedTriple Z i j k) ∧
    ¬ ∃ i j k, t = {i, j, k} ∧ strictExposedTriple Z i j k ∧ triGood s (Z i) (Z j) (Z k)

/-- **Gap (v) with Proposition A1, for minimisers.** Minimisers exist, and every family of
minimisers has a set `boxBad` of cells (Chandler's non-box-good cells) and neighbourhoods
`nbr` with: Proposition A1 for `|boxBad|`; at most `12` neighbours per box-bad cell; and
every cell with strict Delaunay degree `≠ 6`, on a bad triangle, or on a weak bad triangle is
box-bad or a neighbour of a box-bad cell. Proved in `ChandlerExt/RouteAGapVMain.lean`
(`gapV_statement`) from Chandler's `OriginalNumericalCertificate`. -/
def GapVStatement : Prop :=
  (∀ N : ℕ, ∃ X : Configuration N, IsMinimizer X) ∧
  ∀ X : ∀ N : ℕ, Configuration N, (∀ N, 3 ≤ N → IsMinimizer (X N)) →
    ∃ (boxBad : ∀ N, Finset (Fin N)) (nbr : ∀ N, Fin N → Finset (Fin N)),
      A1Statement (fun N => ((boxBad N).card : ℝ)) ∧
      (∀ᶠ N : ℕ in atTop, ∀ i ∈ boxBad N, (nbr N i).card ≤ 12) ∧
      (∀ᶠ N : ℕ in atTop, ∀ i : Fin N,
        (delaunayDeg (fun m => (X N m : Space)) i ≠ 6 ∨
          (∃ t ∈ badTri (fun m => (X N m : Space)) (aN N), i ∈ t) ∨
          ∃ t ∈ weakBadTri (fun m => (X N m : Space)) (aN N), i ∈ t) →
        i ∈ boxBad N ∨ ∃ j ∈ boxBad N, i ∈ nbr N j)

/-! ## Constants agree -/

theorem background_eq_kappa : background = kappa := by
  unfold background kappa; ring

theorem bhs_eq_CBHS : bhs = CBHS := by
  unfold bhs CBHS; ring

/-! ## Ordered sums of a symmetric kernel -/

theorem sum_erase_eq_two_mul_sum_lt {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ univ.erase i, f i j
      = 2 * ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
  have hL : ∀ i, ∑ j ∈ univ.erase i, f i j
      = ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    intro i
    rw [← Finset.filter_ne', Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.mpr h.le]
  have hR : ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2
      = ∑ i, ∑ j, (if i < j then f i j else 0) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hswap : ∑ i, ∑ j, (if j < i then f i j else 0)
      = ∑ i, ∑ j, (if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
  simp_rw [hL, Finset.sum_add_distrib]
  rw [hswap, hR]; ring

/-! ## Bridge: `minimumEnergy N = 2 * Vstar N` -/

theorem orderedEnergy_eq {N : ℕ} (X : Configuration N) :
    orderedEnergy X = 2 * V N (fun i => (X i : R3)) := by
  unfold orderedEnergy V
  rw [sum_erase_eq_two_mul_sum_lt (fun i j => -Real.log (dist (X i) (X j)))
    (fun i j => by rw [dist_comm])]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Subtype.dist_eq, dist_eq_norm, one_div, Real.log_inv]

theorem energy_set_eq (N : ℕ) :
    {e | ∃ X : Configuration N, Function.Injective X ∧ orderedEnergy X = e}
      = (2 : ℝ) • (V N '' {X : Config N | Adm N X}) := by
  ext e
  rw [← Set.image_smul]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨V N (fun i => (X i : R3)), ⟨fun i => (X i : R3), ⟨fun i => ?_, ?_⟩, rfl⟩, ?_⟩
    · simp
    · exact Subtype.val_injective.comp hX
    · simp only [orderedEnergy_eq, smul_eq_mul]
  · intro he
    obtain ⟨v, ⟨Y, ⟨hYn, hYi⟩, rfl⟩, rfl⟩ := he
    refine ⟨fun i => ⟨Y i, by simp [hYn i]⟩, fun i j h => hYi (congrArg Subtype.val h), ?_⟩
    simp only [orderedEnergy_eq, smul_eq_mul]

theorem minimumEnergy_eq_two_Vstar (N : ℕ) : minimumEnergy N = 2 * Vstar N := by
  unfold minimumEnergy Vstar
  rw [energy_set_eq, Real.sInf_smul_of_nonneg (by norm_num), smul_eq_mul]

/-! ## Item 2: the Bétermin–Sandier upper bound gives `hBS` -/

theorem hBS_of_beterminSandierUpper (hu : BeterminSandierUpper) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, Vstar N - AN N ≤ ε * N := by
  intro ε hε
  filter_upwards [hu (2 * ε) (by positivity), eventually_ge_atTop 1] with N h hN
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold normalizedCoefficient at h
  rw [div_lt_iff₀ hn, minimumEnergy_eq_two_Vstar, background_eq_kappa, bhs_eq_CBHS] at h
  unfold AN
  nlinarith

/-- Chandler's Theorem B in our normalization: `V*_N − A_N ≥ −2.5·10⁶` for `N ≥ 3`. -/
theorem lower_of_theoremB (hB : TheoremB) {N : ℕ} (hN : 3 ≤ N) :
    -2500000 ≤ Vstar N - AN N := by
  have h := hB N hN
  rw [minimumEnergy_eq_two_Vstar] at h
  unfold baseline at h
  rw [background_eq_kappa, bhs_eq_CBHS] at h
  unfold AN
  linarith

/-! ## Item 3: Proposition A1 gives `hA1` -/

theorem hA1_of_A1Statement {Nbox : ℕ → ℝ} (hA : A1Statement Nbox) :
    ∀ᶠ N : ℕ in atTop, eta1 / 4 * (Nbox N - 12) - 24089534 / 10 ≤ Vstar N - AN N := by
  filter_upwards [eventually_ge_atTop 3] with N hN
  have h := hA N hN
  rw [minimumEnergy_eq_two_Vstar] at h
  unfold baseline at h
  rw [background_eq_kappa, bhs_eq_CBHS] at h
  unfold AN
  linarith

theorem eta1_pos : 0 < eta1 := by unfold eta1; norm_num

/-! ## The RSZ corollary with `hBS` discharged by Bétermin–Sandier -/

open RouteA in
/-- `routeA_groups_refutes_RSZ` with `hBS` replaced by Chandler's (proved)
`BeterminSandierUpper`. Remaining hypotheses: Euler count `hq`, `|S| ≤ M`, Lemma R_F,
gap (v), A1. -/
theorem routeA_groups_refutes_RSZ_BS {α : Type*} [MetricSpace α] [DecidableEq α]
    (S : ℕ → Finset α) (q : ℕ → α → ℤ) (Nbox : ℕ → ℝ)
    (M : ℕ → ℕ) (η₁ : ℝ) (hη : 0 < η₁)
    (hq : ∀ᶠ N : ℕ in atTop, 12 ≤ ∑ i ∈ S N, q N i)
    (hSM : ∀ᶠ N : ℕ in atTop, (S N).card ≤ M N)
    (hRF : ∀ᶠ N : ℕ in atTop, ∀ τ, tauFloor N ≤ τ → τ ≤ 1 / 100 →
      ∀ x' ∈ S N, (grp (S N) (τ / (25 * Kpar N)) x').card < Kpar N →
      Q (q N) (grp (S N) (τ / (25 * Kpar N)) x') ≠ 0 →
      (Kpar N : ℝ) ≤ 2 * M N ∨ ∃ y ∈ S N, y ∉ grp (S N) (τ / (25 * Kpar N)) x' ∧
        dist x' y ≤ 21 * Kpar N * (τ / (25 * Kpar N)) ∧
        Q (q N) (grp (S N) (τ / (175 * (Kpar N : ℝ) ^ 2)) y) ≠ 0)
    (hgap : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ 13 * Nbox N)
    (hA1 : ∀ᶠ N : ℕ in atTop, η₁ / 4 * (Nbox N - 12) - 24089534 / 10 ≤ Vstar N - AN N)
    (hu : BeterminSandierUpper) :
    ¬ RSZConjecture :=
  routeA_groups_refutes_RSZ S q Nbox M η₁ hη hq hSM hRF hgap hA1
    (hBS_of_beterminSandierUpper hu)

open RouteA in
/-- **RSZ corollary with both of Chandler's inputs as named statements.**
`hu` is proved by Chandler (`beterminSandierUpper`); `hA` is proved in
`ChandlerExt/RouteAA1.lean` from his `OriginalNumericalCertificate`.
Remaining geometric hypotheses: Euler count, `|S| ≤ M`, Lemma R_F, gap (v). -/
theorem routeA_groups_refutes_RSZ_chandler {α : Type*} [MetricSpace α] [DecidableEq α]
    (S : ℕ → Finset α) (q : ℕ → α → ℤ) (Nbox : ℕ → ℝ) (M : ℕ → ℕ)
    (hq : ∀ᶠ N : ℕ in atTop, 12 ≤ ∑ i ∈ S N, q N i)
    (hSM : ∀ᶠ N : ℕ in atTop, (S N).card ≤ M N)
    (hRF : ∀ᶠ N : ℕ in atTop, ∀ τ, tauFloor N ≤ τ → τ ≤ 1 / 100 →
      ∀ x' ∈ S N, (grp (S N) (τ / (25 * Kpar N)) x').card < Kpar N →
      Q (q N) (grp (S N) (τ / (25 * Kpar N)) x') ≠ 0 →
      (Kpar N : ℝ) ≤ 2 * M N ∨ ∃ y ∈ S N, y ∉ grp (S N) (τ / (25 * Kpar N)) x' ∧
        dist x' y ≤ 21 * Kpar N * (τ / (25 * Kpar N)) ∧
        Q (q N) (grp (S N) (τ / (175 * (Kpar N : ℝ) ^ 2)) y) ≠ 0)
    (hgap : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ 13 * Nbox N)
    (hA : A1Statement Nbox) (hu : BeterminSandierUpper) :
    ¬ RSZConjecture :=
  routeA_groups_refutes_RSZ_BS S q Nbox M eta1 eta1_pos hq hSM hRF hgap
    (hA1_of_A1Statement hA) hu

/-- Euler's inequality in charge form: `Σ (6 − zᵢ) ≥ 12` for the strict Delaunay degree. -/
theorem heul_of_EulerStatement (hE : EulerStatement) (X : ∀ N : ℕ, Fin N → Space) :
    ∀ᶠ N : ℕ in atTop, 12 ≤ ∑ i, (6 - (delaunayDeg (X N) i : ℤ)) := by
  filter_upwards [eventually_ge_atTop 3] with N hN
  have h := hE N hN (X N)
  have h2 : (∑ i, delaunayDeg (X N) i) + 12 ≤ 6 * N := by omega
  have h' : ((∑ i, delaunayDeg (X N) i : ℕ) : ℤ) + 12 ≤ 6 * N := by exact_mod_cast h2
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast at h' ⊢
  linarith

end ChandlerSpec
end RSZ
