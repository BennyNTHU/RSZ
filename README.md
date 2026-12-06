# On the Rakhmanov–Saff–Zhou conjecture for the logarithmic energy on the sphere

## Result

Let `V*_N` be the minimal logarithmic energy of `N` points on the unit sphere `S² ⊂ ℝ³`, the
quantity in Smale's seventh problem [5], and let `A_N` be the three-term Brauchart–Hardin–Saff
expression [3]. We prove `(V*_N − A_N) / log N → ∞` as `N → ∞`. Hence the
Rakhmanov–Saff–Zhou conjecture [2], which predicts
`V*_N = (κ/2) N² − ¼ N log N + B N + C log N + O(1)` with constants `B` and `C`, is false. The
proof is formalised in Lean 4. Its only hypothesis is the numerical premise of Chandler's lower
bound [1], which his interval-arithmetic certificate checks.

## Building

Requirements: Lean `v4.32.0` (pinned in `lean/lean-toolchain`, installed by `elan`) and Mathlib
at commit `81a5d257c8e410db227a6665ed08f64fea08e997` (pinned in `lean/lake-manifest.json`).
There are no other dependencies.

```sh
cd lean
lake exe cache get        # download the compiled Mathlib
lake build                # compile the project
lake env lean Axioms.lean # print the axioms of the main theorem
```

`lake build` also compiles the 3,465 modules of Chandler's development that the proof imports,
most of them generated arithmetic witnesses. This takes several CPU-hours, and the largest
witnesses need several GB of memory each; `LEAN_NUM_THREADS=4 lake build` limits parallelism.

The main theorem is

```lean
theorem RSZ.theorem_1_1 (h : SphericalLogEnergy.OriginalNumericalCertificate) :
    Theorem_1_1
```

in `lean/Main.lean`. `lake env lean Axioms.lean` reports that it depends only on the three
standard axioms `propext`, `Classical.choice` and `Quot.sound`. Chandler's premise
`OriginalNumericalCertificate` is a hypothesis, not an axiom: it states a positive lower bound
for a finite sector action on each of 6,886 numerical boxes. His C++ interval checker verifies
all boxes, and his Lean development checks 152 of them; see [1]. `Main.lean` combines
`RSZ.RouteAFinal.routeA_main_final`, which proves the statement of `Theorem_1_1` from three
statements about minimisers, with their proofs: `gapV_statement` (from Chandler's premise),
`delaunay_euler`, and Chandler's `beterminSandierUpper` (the Bétermin–Sandier upper bound [4]).

## Sources

- `lean/problem.lean`: the statement. It defines `V*_N`, `A_N` and the Rakhmanov–Saff–Zhou
  conjecture, and states `Theorem_1_1`. It imports only Mathlib.
- `lean/Main.lean`: the proof of `Theorem_1_1` from Chandler's premise.
- `lean/Chandler/`: the files of Chandler's Lean development [1] that the proof imports,
  directly or indirectly, copied verbatim (Apache License 2.0; see `lean/Chandler/LICENSE` and
  `lean/Chandler/CITATION.cff`). They include part of the LeanCert library in
  `lean/Chandler/sector-replay/LeanCert/`, with its own license. They are taken from the version
  of his repository recorded in his `VERIFY.md` (source hash `40683a9e…`).
- `lean/Bridge/ChandlerBridge.lean`: verbatim copies of the definitions of Chandler that our
  statements use, together with our statements in his normalisation.
- Our original work: `lean/RouteA/` and `lean/ChandlerExt/`, and `lean/problem.lean`,
  `lean/Main.lean`, `lean/Bridge/`, `lean/Axioms.lean`. The files in `lean/ChandlerExt/` are
  proved on top of Chandler's definitions.

## Notes and references

- In Lean, `V*_N` counts each unordered pair once; Chandler's energy counts ordered pairs and
  equals `2 V*_N`.

1. J. Chandler, *Spherical logarithmic energy is at least the Brauchart–Hardin–Saff prediction
   minus a constant*, preprint with Lean formalisation, 2026.
   doi:[10.5281/zenodo.24700039](https://doi.org/10.5281/zenodo.24700039),
   <https://github.com/xttglobal/spherical-log-energy>.
2. E. A. Rakhmanov, E. B. Saff and Y. M. Zhou, Minimal discrete energy on the sphere,
   *Math. Res. Lett.* 1 (1994), 647–662.
3. J. S. Brauchart, D. P. Hardin and E. B. Saff, The next-order term for optimal Riesz and
   logarithmic energy asymptotics on the sphere, *Contemp. Math.* 578 (2012), 31–61.
4. L. Bétermin and E. Sandier, Renormalized energy and asymptotic expansion of optimal
   logarithmic energy on the sphere, *Constr. Approx.* 47 (2018), 39–74.
5. S. Smale, Mathematical problems for the next century, *Math. Intelligencer* 20 (1998), 7–15.
