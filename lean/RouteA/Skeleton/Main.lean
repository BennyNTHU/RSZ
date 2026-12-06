import Mathlib
import problem
import RouteA.Skeleton.Rate
import RouteA.Skeleton.Groups
import RouteA.Skeleton.Count
import RouteA.Skeleton.Box
import Bridge.ChandlerBridge
import RouteA.Surface.Generic

/-!
# Route A: the main theorem with every remaining input named

This file wires the Route A modules into one statement about configurations
`X N : Config N` (points of `ℝ³`) with abstract triangulation data. The conclusion is
both `(V*_N − A_N)/log N → ∞` and the failure of the Rakhmanov–Saff–Zhou conjecture.

Inputs that remain hypotheses (each is a geometric or external statement):

* `heul` : Euler's inequality `Σ (6 − zᵢ) ≥ 12` (`RouteAEuler.euler_charge` gives equality from
  `V − E + F = 2`; for `zᵢ` the strict Delaunay degree it is proved from Chandler's polyhedral
  count, see `routeA_main_delaunay`);
* `hnbr`, `hcov` : the adjacency facts of gap (v) (every η-bad cell is box-bad or adjacent
  to a box-bad cell; box-bad cells have at most 12 neighbours);
* `hRF` : Lemma R_F at each threshold (its sweep contradictions are in `RouteARF`);
* `hA` : Proposition A1 for the box-bad count (proved against Chandler's Lean in
  `ChandlerExt/RouteAA1.lean` from his numerical certificate);
* `hu` : the Bétermin–Sandier upper bound (proved by Chandler, `beterminSandierUpper`).

Already proved and used here: `RouteACount` (`|S| ≤ M`, charge of `S`),
`RouteABox.card_bad_le_thirteen` (gap (v) counting), `RouteAGroups` (groups, Lemma B′,
branching), `RouteARate` (rate), `ChandlerBridge` (normalizations).
-/

open Finset Filter

namespace RSZ
namespace RouteAMain

open RouteA RouteACount

variable (X : ∀ N : ℕ, Config N) (z : ∀ N : ℕ, Fin N → ℕ)

/-- Cone points as points of `ℝ³`. -/
noncomputable def Spts (N : ℕ) : Finset R3 := (S (z N)).image (X N)

/-- Charge of a point of `ℝ³`: `6 − zᵢ` at `X N i`, `0` elsewhere. -/
noncomputable def qpt (N : ℕ) (x : R3) : ℤ :=
  by classical exact if h : ∃ i, X N i = x then 6 - (z N h.choose : ℤ) else 0

theorem qpt_apply {N : ℕ} (hinj : Function.Injective (X N)) (i : Fin N) :
    qpt X z N (X N i) = 6 - (z N i : ℤ) := by
  classical
  have h : ∃ j, X N j = X N i := ⟨i, rfl⟩
  have hc : h.choose = i := hinj h.choose_spec
  simp only [qpt, dif_pos h, hc]

theorem sum_Spts {N : ℕ} (hinj : Function.Injective (X N))
    (heul : 12 ≤ ∑ i, (6 - (z N i : ℤ))) :
    12 ≤ ∑ x ∈ Spts X z N, qpt X z N x := by
  classical
  unfold Spts
  rw [Finset.sum_image (fun i _ j _ h => hinj h)]
  simp_rw [qpt_apply X z hinj]
  exact sum_S_charge (z N) heul

theorem card_Spts_le {N : ℕ} {τ : Type*} [Fintype τ] [DecidableEq τ] (vert : τ → Finset (Fin N))
    (B : Finset τ) : (Spts X z N).card ≤ (badCells vert (z N) B).card :=
  (Finset.card_image_le).trans (card_S_le vert (z N) B)

/-- **Route A main theorem (assembled).** -/
theorem routeA_main (τ : ℕ → Type) [∀ N, Fintype (τ N)] [∀ N, DecidableEq (τ N)]
    (vert : ∀ N, τ N → Finset (Fin N)) (B : ∀ N, Finset (τ N))
    (boxBad : ∀ N, Finset (Fin N)) (nbr : ∀ N, Fin N → Finset (Fin N))
    (hinj : ∀ᶠ N : ℕ in atTop, Function.Injective (X N))
    (heul : ∀ᶠ N : ℕ in atTop, 12 ≤ ∑ i, (6 - (z N i : ℤ)))
    (hnbr : ∀ᶠ N : ℕ in atTop, ∀ i ∈ boxBad N, (nbr N i).card ≤ 12)
    (hcov : ∀ᶠ N : ℕ in atTop, ∀ i ∈ badCells (vert N) (z N) (B N),
      i ∈ boxBad N ∨ ∃ j ∈ boxBad N, i ∈ nbr N j)
    (hRF : ∀ᶠ N : ℕ in atTop, ∀ τ', tauFloor N ≤ τ' → τ' ≤ 1 / 100 →
      ∀ x' ∈ Spts X z N, (grp (Spts X z N) (τ' / (25 * Kpar N)) x').card < Kpar N →
      Q (qpt X z N) (grp (Spts X z N) (τ' / (25 * Kpar N)) x') ≠ 0 →
      (Kpar N : ℝ) ≤ 2 * (badCells (vert N) (z N) (B N)).card ∨
        ∃ y ∈ Spts X z N, y ∉ grp (Spts X z N) (τ' / (25 * Kpar N)) x' ∧
          dist x' y ≤ 21 * Kpar N * (τ' / (25 * Kpar N)) ∧
          Q (qpt X z N) (grp (Spts X z N) (τ' / (175 * (Kpar N : ℝ) ^ 2)) y) ≠ 0)
    (hA : ChandlerSpec.A1Statement (fun N => ((boxBad N).card : ℝ)))
    (hu : ChandlerSpec.BeterminSandierUpper) :
    Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop ∧ ¬ RSZConjecture := by
  have hq : ∀ᶠ N : ℕ in atTop, 12 ≤ ∑ x ∈ Spts X z N, qpt X z N x := by
    filter_upwards [hinj, heul] with N h1 h2 using sum_Spts X z h1 h2
  have hSM : ∀ᶠ N : ℕ in atTop,
      (Spts X z N).card ≤ (badCells (vert N) (z N) (B N)).card :=
    Eventually.of_forall fun N => card_Spts_le X z (vert N) (B N)
  have hgap : ∀ᶠ N : ℕ in atTop,
      ((badCells (vert N) (z N) (B N)).card : ℝ) ≤ 13 * ((boxBad N).card : ℝ) := by
    filter_upwards [hnbr, hcov] with N h1 h2
    exact_mod_cast RouteABox.card_bad_le_thirteen _ (boxBad N) (nbr N) h1 h2
  have hA1 := ChandlerSpec.hA1_of_A1Statement hA
  refine ⟨routeA_rate_groups (Spts X z) (qpt X z) (fun N => ((boxBad N).card : ℝ))
      (fun N => (badCells (vert N) (z N) (B N)).card) ChandlerSpec.eta1 ChandlerSpec.eta1_pos
      hq hSM hRF hgap hA1, ?_⟩
  exact routeA_groups_refutes_RSZ (Spts X z) (qpt X z) (fun N => ((boxBad N).card : ℝ))
    (fun N => (badCells (vert N) (z N) (B N)).card) ChandlerSpec.eta1 ChandlerSpec.eta1_pos
    hq hSM hRF hgap hA1 (ChandlerSpec.hBS_of_beterminSandierUpper hu)

/-- **Route A main theorem, Delaunay form.** As `routeA_main` with `zᵢ` the strict Delaunay
degree; Euler's inequality is no longer a hypothesis but Chandler-checked `EulerStatement`. -/
theorem routeA_main_delaunay (X : ∀ N : ℕ, Config N) (τ : ℕ → Type) [∀ N, Fintype (τ N)]
    [∀ N, DecidableEq (τ N)]
    (vert : ∀ N, τ N → Finset (Fin N)) (B : ∀ N, Finset (τ N))
    (boxBad : ∀ N, Finset (Fin N)) (nbr : ∀ N, Fin N → Finset (Fin N))
    (hinj : ∀ᶠ N : ℕ in atTop, Function.Injective (X N))
    (hE : ChandlerSpec.EulerStatement)
    (hnbr : ∀ᶠ N : ℕ in atTop, ∀ i ∈ boxBad N, (nbr N i).card ≤ 12)
    (hcov : ∀ᶠ N : ℕ in atTop, ∀ i ∈ badCells (vert N)
      (fun i => ChandlerSpec.delaunayDeg (X N) i) (B N),
      i ∈ boxBad N ∨ ∃ j ∈ boxBad N, i ∈ nbr N j)
    (hRF : ∀ᶠ N : ℕ in atTop, ∀ τ', tauFloor N ≤ τ' → τ' ≤ 1 / 100 →
      ∀ x' ∈ Spts X (fun N i => ChandlerSpec.delaunayDeg (X N) i) N,
      (grp (Spts X (fun N i => ChandlerSpec.delaunayDeg (X N) i) N) (τ' / (25 * Kpar N)) x').card
        < Kpar N →
      Q (qpt X (fun N i => ChandlerSpec.delaunayDeg (X N) i) N)
        (grp (Spts X (fun N i => ChandlerSpec.delaunayDeg (X N) i) N) (τ' / (25 * Kpar N)) x')
          ≠ 0 →
      (Kpar N : ℝ) ≤ 2 * (badCells (vert N) (fun i => ChandlerSpec.delaunayDeg (X N) i)
          (B N)).card ∨
        ∃ y ∈ Spts X (fun N i => ChandlerSpec.delaunayDeg (X N) i) N,
          y ∉ grp (Spts X (fun N i => ChandlerSpec.delaunayDeg (X N) i) N)
            (τ' / (25 * Kpar N)) x' ∧
          dist x' y ≤ 21 * Kpar N * (τ' / (25 * Kpar N)) ∧
          Q (qpt X (fun N i => ChandlerSpec.delaunayDeg (X N) i) N)
            (grp (Spts X (fun N i => ChandlerSpec.delaunayDeg (X N) i) N)
              (τ' / (175 * (Kpar N : ℝ) ^ 2)) y) ≠ 0)
    (hA : ChandlerSpec.A1Statement (fun N => ((boxBad N).card : ℝ)))
    (hu : ChandlerSpec.BeterminSandierUpper) :
    Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop ∧ ¬ RSZConjecture :=
  routeA_main X (fun N i => ChandlerSpec.delaunayDeg (X N) i) τ vert B boxBad nbr hinj
    (ChandlerSpec.heul_of_EulerStatement hE X) hnbr hcov hRF hA hu

/-- Lemma R_F for the Delaunay data of `Y`. The degree `zᵢ` is `RouteAGL.surfDeg`: the vertex
degree of the surface triangulation `𝒯` (the faces of a generic radial rescaling of `Y N`,
`RouteAGeneric`), whose cone angles are `zᵢ π/3`. It agrees with the strict Delaunay degree
except at vertices of polygonal faces, which lie on weak bad triangles. The triangles are
`Finset (Fin N)`, and the bad triangles are `badTri ∪ weakBadTri`: strict bad triangles, and
weakly exposed hull triangles that are not strict-and-good in any vertex order.

With the strict Delaunay degree the statement would be wrong for geometric reasons: a
cocircular quadrilateral face gives two strict charges `+1` but no curvature in `g_L`. -/
def RFStatement (Y : ∀ N : ℕ, Config N) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ τ', tauFloor N ≤ τ' → τ' ≤ 1 / 100 →
    ∀ x' ∈ Spts Y (fun N i => RouteAGL.surfDeg (Y N) i) N,
    (grp (Spts Y (fun N i => RouteAGL.surfDeg (Y N) i) N) (τ' / (25 * Kpar N)) x').card
      < Kpar N →
    Q (qpt Y (fun N i => RouteAGL.surfDeg (Y N) i) N)
      (grp (Spts Y (fun N i => RouteAGL.surfDeg (Y N) i) N) (τ' / (25 * Kpar N)) x')
        ≠ 0 →
    (Kpar N : ℝ) ≤ 2 * (badCells (fun t : Finset (Fin N) => t)
        (fun i => RouteAGL.surfDeg (Y N) i)
        (ChandlerSpec.badTri (Y N) (ChandlerSpec.aN N) ∪
          ChandlerSpec.weakBadTri (Y N) (ChandlerSpec.aN N))).card ∨
      ∃ y ∈ Spts Y (fun N i => RouteAGL.surfDeg (Y N) i) N,
        y ∉ grp (Spts Y (fun N i => RouteAGL.surfDeg (Y N) i) N)
          (τ' / (25 * Kpar N)) x' ∧
        dist x' y ≤ 21 * Kpar N * (τ' / (25 * Kpar N)) ∧
        Q (qpt Y (fun N i => RouteAGL.surfDeg (Y N) i) N)
          (grp (Spts Y (fun N i => RouteAGL.surfDeg (Y N) i) N)
            (τ' / (175 * (Kpar N : ℝ) ^ 2)) y) ≠ 0

/-- **Route A main theorem, minimiser form.** For minimisers, with `zᵢ = surfDeg` and bad
triangles `badTri ∪ weakBadTri`: Euler (`hE`, applied to the rescaled configuration), gap (v)
with A1 (`hG`) and Bétermin–Sandier (`hu`) are Chandler-checked statements. The only remaining
input is Lemma R_F for every family of minimisers. -/
theorem routeA_main_gapV (hG : ChandlerSpec.GapVStatement) (hE : ChandlerSpec.EulerStatement)
    (hu : ChandlerSpec.BeterminSandierUpper)
    (hRF : ∀ X : ∀ N : ℕ, ChandlerSpec.Configuration N,
      (∀ N, 3 ≤ N → ChandlerSpec.IsMinimizer (X N)) → RFStatement (fun N m => (X N m : R3))) :
    Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop ∧ ¬ RSZConjecture := by
  classical
  choose Xc hXc using hG.1
  obtain ⟨boxBad, nbr, hA, hnbr, hcov⟩ := hG.2 Xc (fun N _ => hXc N)
  have hunit : ∀ N (m : Fin N), ‖(Xc N m : R3)‖ = 1 := fun N m => by
    simp
  have hinj : ∀ N, Function.Injective (fun m => (Xc N m : R3)) := fun N =>
    Subtype.val_injective.comp (hXc N).1
  refine routeA_main (fun N m => (Xc N m : R3))
    (fun N i => RouteAGL.surfDeg (fun m => (Xc N m : R3)) i) (fun N => Finset (Fin N))
    (fun N t => t) (fun N => ChandlerSpec.badTri (fun m => (Xc N m : R3)) (ChandlerSpec.aN N) ∪
      ChandlerSpec.weakBadTri (fun m => (Xc N m : R3)) (ChandlerSpec.aN N))
    boxBad nbr (Eventually.of_forall hinj) ?_ hnbr ?_ (hRF Xc (fun N _ => hXc N)) hA hu
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have h := RouteAGL.surfDeg_euler hE hN (fun m => (Xc N m : R3))
    have h2 : (∑ i, RouteAGL.surfDeg (fun m => (Xc N m : R3)) i) + 12 ≤ 6 * N := by omega
    have h' : ((∑ i, RouteAGL.surfDeg (fun m => (Xc N m : R3)) i : ℕ) : ℤ) + 12 ≤ 6 * N := by
      exact_mod_cast h2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast at h' ⊢
    linarith
  · filter_upwards [hcov, eventually_ge_atTop 4] with N hN hN4 i hi
    rcases (Finset.mem_filter.mp hi).2 with h | ⟨t, ht, hit⟩
    · rcases RouteAGL.surfDeg_ne6 (hunit N) (hinj N) hN4 (ChandlerSpec.aN N) h with h' | h'
      · exact hN i (Or.inl h')
      · exact hN i (Or.inr (Or.inr h'))
    · rcases Finset.mem_union.mp ht with h1 | h1
      · exact hN i (Or.inr (Or.inl ⟨t, h1, hit⟩))
      · exact hN i (Or.inr (Or.inr ⟨t, h1, hit⟩))

end RouteAMain
end RSZ
