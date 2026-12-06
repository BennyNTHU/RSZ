import problem
import RouteA.Skeleton.Final
import ChandlerExt.RouteAGapVMain
import ChandlerExt.RouteAEulerExt
import UpperLatitudeCoefficient

/-!
# Theorem 1.1: the proof

`RSZ.theorem_1_1` proves the statement `Theorem_1_1` of `problem.lean`. Its only hypothesis is
Chandler's numerical premise `SphericalLogEnergy.OriginalNumericalCertificate`, the same premise
as his Theorems A and B.

`RouteAFinal.routeA_main_final` proves the statement from three inputs, stated in
`Bridge/ChandlerBridge.lean` with verbatim copies of Chandler's definitions. They are closed
here by theorems about Chandler's own definitions: gap (v) with Proposition A1
(`gapV_statement`, from the premise), Euler's inequality (`delaunay_euler`), and the
Bétermin–Sandier upper bound (Chandler's `beterminSandierUpper`). The copies are
definitionally equal to Chandler's definitions, so each proof term is accepted as is.
-/

namespace RSZ

/-- Gap (v) with Proposition A1, from Chandler's numerical premise. -/
theorem gapV_of_certificate (h : SphericalLogEnergy.OriginalNumericalCertificate) :
    ChandlerSpec.GapVStatement :=
  SphericalLogEnergy.RouteAExt.GapVMain.gapV_statement h

/-- Euler's inequality for the strict Delaunay degrees. -/
theorem euler_statement : ChandlerSpec.EulerStatement :=
  fun _ hN Z => SphericalLogEnergy.RouteAExt.delaunay_euler hN Z

/-- The Bétermin–Sandier upper bound (Chandler). -/
theorem bs_upper : ChandlerSpec.BeterminSandierUpper :=
  SphericalLogEnergy.beterminSandierUpper

/-- **Theorem 1.1**, from Chandler's numerical premise:
`(V*_N − A_N) / log N → ∞`, and the Rakhmanov–Saff–Zhou conjecture is false. -/
theorem theorem_1_1 (h : SphericalLogEnergy.OriginalNumericalCertificate) : Theorem_1_1 :=
  RouteAFinal.routeA_main_final (gapV_of_certificate h) euler_statement bs_upper

end RSZ
