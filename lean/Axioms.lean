import Main

/-!
Prints the axioms of Theorem 1.1 and of the theorems that prove it. Not part of the default
target; run `lake env lean Axioms.lean` after `lake build`.

* `theorem_1_1`: `Theorem_1_1` from Chandler's `OriginalNumericalCertificate` (`Main.lean`).
* `routeA_main_final`: `Theorem_1_1` from `GapVStatement`, `EulerStatement` and
  `BeterminSandierUpper` (statements in `Bridge/ChandlerBridge.lean`).
* `gapV_statement`: `GapVStatement` from Chandler's `OriginalNumericalCertificate`.
* `delaunay_euler`: Euler's inequality (`EulerStatement`).
* `beterminSandierUpper`: Chandler's Bétermin–Sandier upper bound.
-/

#print axioms RSZ.theorem_1_1
#print axioms RSZ.RouteAFinal.routeA_main_final
#print axioms SphericalLogEnergy.RouteAExt.GapVMain.gapV_statement
#print axioms SphericalLogEnergy.RouteAExt.delaunay_euler
#print axioms SphericalLogEnergy.beterminSandierUpper
