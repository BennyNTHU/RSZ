import Mathlib

/-!
# Theorem 1.1: the statement

The minimal logarithmic energy `V*_N` of `N` points on the unit sphere `S² ⊂ ℝ³` satisfies
`(V*_N − A_N) / log N → ∞`, where `A_N` is the three-term Brauchart–Hardin–Saff expression.
Hence the Rakhmanov–Saff–Zhou conjecture is false.

This file contains only definitions and the statement `Theorem_1_1`. It imports nothing but
Mathlib.
-/

open Finset Filter

namespace RSZ

/-- Ambient space `ℝ³` with the Euclidean norm. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- `N` points of `ℝ³`. -/
abbrev Config (N : ℕ) := Fin N → R3

/-- Admissible configurations: every point lies exactly on the unit sphere and the points are
pairwise distinct. -/
def Adm (N : ℕ) (X : Config N) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧ Function.Injective X

/-- Logarithmic energy `V_N(X) = ∑_{i<j} log (1 / ‖xᵢ − xⱼ‖)`: natural logarithm, Euclidean
chordal distance, each unordered pair counted once. -/
noncomputable def V (N : ℕ) (X : Config N) : ℝ :=
  ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
    Real.log (1 / ‖X p.1 - X p.2‖)

/-- The minimal energy `V*_N = inf { V_N(Y) | Y admissible }`. -/
noncomputable def Vstar (N : ℕ) : ℝ :=
  sInf (V N '' {X : Config N | Adm N X})

/-- The Brauchart–Hardin–Saff constant
`C_BHS = 2 log 2 + ½ log(2/3) + 3 log(√π / Γ(1/3))`. -/
noncomputable def CBHS : ℝ :=
  2 * Real.log 2 + (1 / 2) * Real.log (2 / 3) + 3 * Real.log (√Real.pi / Real.Gamma (1 / 3))

/-- `κ = 1/2 − log 2`. -/
noncomputable def kappa : ℝ := 1 / 2 - Real.log 2

/-- The three-term Brauchart–Hardin–Saff expression, in the unordered-pair normalization of `V`:
`A_N = (κ/2) N² − ¼ N log N + (C_BHS/2) N`. -/
noncomputable def AN (N : ℕ) : ℝ :=
  kappa / 2 * (N : ℝ) ^ 2 - (1 / 4) * N * Real.log N + CBHS / 2 * N

/-- The Rakhmanov–Saff–Zhou conjecture (Math. Res. Lett. 1 (1994), Conjecture 4.1 at `α = 0`),
in the unordered-pair normalization of `V*_N`:
`V*_N = (κ/2) N² − ¼ N log N + B N + C log N + O(1)` for some constants `B`, `C`. -/
def RSZConjecture : Prop :=
  ∃ B C R : ℝ, ∀ᶠ N : ℕ in atTop,
    |Vstar N - (kappa / 2 * (N : ℝ) ^ 2 - (1 / 4) * N * Real.log N + B * N
      + C * Real.log N)| ≤ R

/-- **Theorem 1.1.** `(V*_N − A_N) / log N → ∞` as `N → ∞`, and the Rakhmanov–Saff–Zhou
conjecture is false. -/
def Theorem_1_1 : Prop :=
  Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop ∧ ¬ RSZConjecture

end RSZ
