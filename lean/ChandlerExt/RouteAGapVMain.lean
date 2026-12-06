/-
Route A, item 6 assembled: `ChandlerSpec.GapVStatement` (gap (v) with Proposition A1,
for minimisers) proved against Chandler's Lean development `spherical-log-energy`, from his
numeric premise `OriginalNumericalCertificate` only.

The block `RSZCopy` is a verbatim copy of the statement block of
`Bridge/ChandlerBridge.lean` (from `abbrev Space` to `GapVStatement`), so
`gapV_statement` proves the Prop that `RouteAFinal.routeA_main_final` consumes.
-/
import ChandlerExt.RouteAA1
import ChandlerExt.RouteAGapV
import ChandlerExt.RouteAHcov

noncomputable section

namespace RSZCopy

open Finset Filter Real Metric
open scoped Pointwise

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

end RSZCopy

namespace SphericalLogEnergy.RouteAExt.GapVMain

open SphericalLogEnergy SphericalLogEnergy.RouteAExt
open Set Finset Real Filter
open scoped RealInnerProductSpace

theorem sep_of_min {N : ℕ} (hN : 3 ≤ N) {X : Configuration N} (hm : IsMinimizer X) :
    Separated X (2 / √N) := by
  intro i j hij
  apply le_trans _ (minimizer_separation hN hm i j hij)
  apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr ?_)
    (Real.sqrt_le_sqrt (by linarith))
  have : (3:ℝ) ≤ N := by exact_mod_cast hN
  linarith

theorem boxGood_iff {N : ℕ} (X : Configuration N) (i : Fin N) :
    Hcov.boxGood X i ↔ i ∉ notGood X := by
  classical
  constructor
  · rintro ⟨h6, hb⟩ hmem
    rcases (Finset.mem_filter.mp hmem).2 with h | ⟨a, ha⟩
    · exact h h6
    · exact (Finset.mem_filter.mp ha).2 (hb a (Finset.mem_filter.mp ha).1)
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra h6
      exact h (Finset.mem_filter.mpr ⟨mem_univ _, Or.inl h6⟩)
    · intro a ha
      by_contra hc
      exact h (Finset.mem_filter.mpr ⟨mem_univ _, Or.inr ⟨a, Finset.mem_filter.mpr ⟨ha, hc⟩⟩⟩)

theorem physNbr_eq {N : ℕ} (X : Configuration N) (i : Fin N) :
    Hcov.physNbr X i = GapV.physNbr X i := rfl

theorem aN_spec {N : ℕ} (hN : 0 < N) :
    0 < RSZCopy.aN N ∧ RSZCopy.aN N ^ 2 * densityScale N ^ 2 = 2 / √3 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : 0 < √3 := by positivity
  refine ⟨by unfold RSZCopy.aN; positivity, ?_⟩
  unfold RSZCopy.aN densityScale
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- **Item 6 assembled.** -/
theorem gapV_statement (hnum : OriginalNumericalCertificate) : RSZCopy.GapVStatement := by
  classical
  refine ⟨fun N => exists_minimizer N, ?_⟩
  intro X hX
  refine ⟨fun N => notGood (X N),
    fun N j => (univ.filter fun i => i ∉ notGood (X N)).filter fun i => j ∈ GapV.physNbr (X N) i,
    ?_, ?_, ?_⟩
  · intro N hN
    exact minimumEnergy_A1 hnum hN (hX N hN)
  · filter_upwards [eventually_ge_atTop 12000] with N hN j _
    have hs := sep_of_min (by omega) (hX N (by omega))
    apply GapV.nbr_bound hN hs
    intro i hi a ha
    have hg := (boxGood_iff (X N) i).mpr (Finset.mem_filter.mp hi).2
    obtain ⟨h1, h2, -, -, -, -⟩ := hg.2 a ha
    norm_num [Sector.localBox] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · filter_upwards [eventually_ge_atTop 60000] with N hN i hi
    have hs := sep_of_min (by omega) (hX N (by omega))
    have hx : Function.Injective (X N) := (hX N (by omega)).1
    by_cases hb : Hcov.boxGood (X N) i
    · by_cases hc : ∀ j ∈ Hcov.physNbr (X N) i, Hcov.boxGood (X N) j
      · exfalso
        have hcore : Hcov.coreGood (X N) i := ⟨hb, hc⟩
        obtain ⟨hs0, hsρ⟩ := aN_spec (N := N) (by omega)
        rcases hi with hd | ⟨t, ht, hit⟩ | ⟨t, ht, hit⟩
        · exact hd (Hcov.delaunayDeg_eq_six (by omega) hx hs hcore)
        · obtain ⟨⟨a, b, c, rfl, hex⟩, hng⟩ := (Finset.mem_filter.mp ht).2
          have hex' : Hcov.strictExposedTriple (fun m => (X N m : Space)) a b c := hex
          simp only [Finset.mem_insert, Finset.mem_singleton] at hit
          rcases hit with rfl | rfl | rfl
          · exact hng ⟨i, b, c, rfl, Hcov.triangle_good hN hs hcore hex' hs0 hsρ⟩
          · refine hng ⟨i, a, c, Finset.insert_comm _ _ _,
              Hcov.triangle_good hN hs hcore (Hcov.triple_swap12 hex') hs0 hsρ⟩
          · refine hng ⟨i, a, b, ?_,
              Hcov.triangle_good hN hs hcore
                (Hcov.triple_swap12 (Hcov.triple_swap23 hex')) hs0 hsρ⟩
            ext m; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨⟨a, b, c, rfl, hex⟩, hng⟩ := (Finset.mem_filter.mp ht).2
          have hex' : Hcov.weakExposedTriple (fun m => (X N m : Space)) a b c := hex
          simp only [Finset.mem_insert, Finset.mem_singleton] at hit
          rcases hit with rfl | rfl | rfl
          · exact hng ⟨i, b, c, rfl, Hcov.weak_strict hN hs hcore hex',
              Hcov.weak_triangle_good hN hs hcore hex' hs0 hsρ⟩
          · have h2 := Hcov.weak_swap12 hex'
            exact hng ⟨i, a, c, Finset.insert_comm _ _ _, Hcov.weak_strict hN hs hcore h2,
              Hcov.weak_triangle_good hN hs hcore h2 hs0 hsρ⟩
          · have h3 := Hcov.weak_swap12 (Hcov.weak_swap23 hex')
            refine hng ⟨i, a, b, ?_, Hcov.weak_strict hN hs hcore h3,
              Hcov.weak_triangle_good hN hs hcore h3 hs0 hsρ⟩
            ext m; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · push Not at hc
        obtain ⟨j, hj, hjb⟩ := hc
        right
        refine ⟨j, Classical.byContradiction fun h => hjb ((boxGood_iff (X N) j).mpr h), ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _,
          (boxGood_iff (X N) i).mp hb⟩, hj⟩
    · left
      exact Classical.byContradiction fun h => hb ((boxGood_iff (X N) i).mpr h)

end SphericalLogEnergy.RouteAExt.GapVMain
