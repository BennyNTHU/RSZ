import Mathlib
import RouteA.Fiala.Nerve

/-!
# Route A, item 8, M6 brick (c1): Euler characteristic by averaging top points


For a direction `θ`, a point `x` is a *top* of `D ⊆ ℂ` if it lies in `D` and maximizes the
height `⟨·, e^{iθ}⟩` there (`IsTop`). A nonempty member of the nerve with a unique top
contributes exactly one top point. Grouping the nerve sum by top points gives the counts
`τ(x, θ) = Σ_J (−1)^{|J|+1} [x is a top of ⋂_J K]` (`tau`).

* `chiN_eq_sum_tau` : for one direction, if every nonempty `⋂_J K` has a unique top, and the top is
  one of finitely many distinct points `ℓ k`, then `χ_N(K) = Σ_k τ(ℓ k, θ)`.
* `two_pi_chiN` : **(c1)** if this holds for almost every `θ ∈ (0, 2π]`, with points
  `ℓ k θ` depending continuously on `θ`, then `2π χ_N(K) = Σ_k ∫_0^{2π} τ(ℓ k θ, θ) dθ`.

No convexity is used. Bricks (c2)–(c4) check the hypotheses and compute the integrals for the
pieces of brick (a).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory Real

/-- Height in direction `θ`: `⟨z, e^{iθ}⟩`. -/
def hgt (θ : ℝ) (z : ℂ) : ℝ := z.re * cos θ + z.im * sin θ

/-- `x` is a top of `D` in direction `θ`. -/
def IsTop (D : Set ℂ) (θ : ℝ) (x : ℂ) : Prop := x ∈ D ∧ ∀ y ∈ D, hgt θ y ≤ hgt θ x

theorem isClosed_isTop {D : Set ℂ} (hD : IsClosed D) {ℓ : ℝ → ℂ} (hℓ : Continuous ℓ) :
    IsClosed {θ | IsTop D θ (ℓ θ)} := by
  have e : {θ | IsTop D θ (ℓ θ)} = (ℓ ⁻¹' D) ∩ ⋂ y ∈ D, {θ | hgt θ y ≤ hgt θ (ℓ θ)} := by
    ext θ
    simp only [IsTop, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
  rw [e]
  exact (hD.preimage hℓ).inter (isClosed_biInter fun y _ =>
    isClosed_le (by unfold hgt; fun_prop) (by unfold hgt; fun_prop))

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The top count `τ(x, θ) = Σ_{∅ ≠ J} (−1)^{|J|+1} [x is a top of ⋂_J K]`. -/
def tau (K : ι → Set ℂ) (θ : ℝ) (x : ℂ) : ℤ :=
  ∑ J ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
    (-1) ^ (J.card + 1) * (if IsTop (interJ K J) θ x then 1 else 0)

/-- **One direction.** If every nonempty `⋂_J K` has a unique top in direction `θ`, and that top
is one of the distinct points `ℓ k`, then `χ_N(K) = Σ_k τ(ℓ k, θ)`. -/
theorem chiN_eq_sum_tau {κ : Type*} [Fintype κ] (K : ι → Set ℂ) (ℓ : κ → ℂ) (θ : ℝ)
    (hd : Pairwise fun k k' => ℓ k ≠ ℓ k')
    (ht : ∀ J : Finset ι, J.Nonempty → (interJ K J).Nonempty →
      ∃ k, IsTop (interJ K J) θ (ℓ k) ∧ ∀ y, IsTop (interJ K J) θ y → y = ℓ k) :
    chiN K = ∑ k, tau K θ (ℓ k) := by
  classical
  unfold chiN tau
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hne : (interJ K J).Nonempty
  · obtain ⟨k₀, hk₀, huniq⟩ := ht J (Finset.mem_filter.mp hJ).2 hne
    rw [if_pos hne, Finset.sum_eq_single k₀]
    · rw [if_pos hk₀]
    · intro k _ hk
      rw [if_neg]
      intro h
      exact hd hk (huniq _ h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hne]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    intro h
    exact hne ⟨_, h.1⟩

open Classical in
theorem tau_real (K : ι → Set ℂ) (θ : ℝ) (x : ℂ) :
    (tau K θ x : ℝ) = ∑ J ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
      (Set.indicator {θ' | IsTop (interJ K J) θ' x} fun _ => ((-1) ^ (J.card + 1) : ℝ)) θ := by
  unfold tau
  push_cast
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases h : IsTop (interJ K J) θ x
  · rw [if_pos h, Set.indicator_of_mem (show θ ∈ {θ' | IsTop (interJ K J) θ' x} from h)]
    ring
  · rw [if_neg h, Set.indicator_of_notMem (show θ ∉ {θ' | IsTop (interJ K J) θ' x} from h)]
    ring

/-- **(c1): `2π χ_N` is the integral of the top counts.** -/
theorem two_pi_chiN {κ : Type*} [Fintype κ] (K : ι → Set ℂ) (hK : ∀ i, IsClosed (K i))
    (ℓ : κ → ℝ → ℂ) (hℓ : ∀ k, Continuous (ℓ k))
    (hgen : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))),
      (Pairwise fun k k' => ℓ k θ ≠ ℓ k' θ) ∧
      ∀ J : Finset ι, J.Nonempty → (interJ K J).Nonempty →
        ∃ k, IsTop (interJ K J) θ (ℓ k θ) ∧ ∀ y, IsTop (interJ K J) θ y → y = ℓ k θ) :
    2 * π * (chiN K : ℝ) = ∑ k, ∫ θ in Ioc 0 (2 * π), (tau K θ (ℓ k θ) : ℝ) := by
  classical
  have hcl : ∀ J : Finset ι, IsClosed (interJ K J) := fun J => isClosed_biInter fun i _ => hK i
  have hint : ∀ k, IntegrableOn (fun θ => (tau K θ (ℓ k θ) : ℝ)) (Ioc 0 (2 * π)) := by
    intro k
    have e : (fun θ => (tau K θ (ℓ k θ) : ℝ)) = fun θ =>
        ∑ J ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
          (Set.indicator {θ' | IsTop (interJ K J) θ' (ℓ k θ')}
            fun _ => ((-1) ^ (J.card + 1) : ℝ)) θ := by
      funext θ
      rw [tau_real]
      rfl
    rw [e]
    refine integrable_finsetSum _ fun J _ => ?_
    exact (integrableOn_const measure_Ioc_lt_top.ne).indicator
      (isClosed_isTop (hcl J) (hℓ k)).measurableSet
  rw [← integral_finsetSum _ fun k _ => hint k]
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))),
      (chiN K : ℝ) = ∑ k, (tau K θ (ℓ k θ) : ℝ) := by
    filter_upwards [hgen] with θ h
    rw [chiN_eq_sum_tau K (fun k => ℓ k θ) θ h.1 h.2]
    push_cast
    rfl
  rw [← integral_congr_ae hae, setIntegral_const, measureReal_def, Real.volume_Ioc, smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), sub_zero]

end RouteAGL
end RSZ
