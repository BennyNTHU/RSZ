import Mathlib
import RouteA.Fiala.LocMod

/-!
# Route A, item 8, M6 brick (f), (f3): windows and rates


Near a special angle of a circle, the alive angles at level `w` form an interval whose moving end
is `θ₀ ± ψ(w)` for an explicit angle `ψ`: `cornerAng` at a corner, `edgeAng` at an edge point.

* `vol_window`: the measure of a window cut by `cos(θ − θ₀) ≤ cos ψ` is `β + η − ψ`.
* `slope_bound`: a one-sided difference quotient bound from a derivative.
* `hasDerivAt_edgeAng`: `ψ'(u) = cot β / r_u` at an edge point.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory

section Window

/-- A set squeezed between two intervals with the same ends. -/
theorem vol_sandwich {S : Set ℝ} {a b : ℝ} (hab : a ≤ b) (h1 : Ioo a b ⊆ S)
    (h2 : S ⊆ Icc a b) : volume.real S = b - a := by
  have hfin : volume S ≠ ⊤ := ((measure_mono h2).trans_lt measure_Icc_lt_top).ne
  apply le_antisymm
  · calc volume.real S ≤ volume.real (Icc a b) := measureReal_mono h2 (by simp)
      _ = b - a := Real.volume_real_Icc_of_le hab
  · calc b - a = volume.real (Ioo a b) := (Real.volume_real_Ioo_of_le hab).symm
      _ ≤ volume.real S := measureReal_mono h1 hfin

/-- **Window measure.** In the window of half-width `η` around `θ₀ + σβ`, a set cut out by the
condition `cos(θ − θ₀) ≤ cos ψ` (up to the boundary) has measure `β + η − ψ`. -/
theorem vol_window {θ₀ β η ψ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : 0 ≤ β - η) (h2 : β + η ≤ π)
    (hψ1 : β - η ≤ ψ) (hψ2 : ψ ≤ β + η) {S : Set ℝ}
    (hSW : S ⊆ Ioo (θ₀ + σ * β - η) (θ₀ + σ * β + η))
    (hlt : ∀ θ ∈ Ioo (θ₀ + σ * β - η) (θ₀ + σ * β + η), cos (θ - θ₀) < cos ψ → θ ∈ S)
    (hle : ∀ θ ∈ S, cos (θ - θ₀) ≤ cos ψ) :
    volume.real S = β + η - ψ := by
  have hψ0 : ψ ∈ Icc 0 π := ⟨by linarith, by linarith⟩
  rcases hσ with rfl | rfl
  · rw [show β + η - ψ = θ₀ + 1 * β + η - (θ₀ + ψ) by ring]
    refine vol_sandwich (by linarith) (fun θ hθ => hlt θ ⟨by linarith [hθ.1], hθ.2⟩ ?_)
      fun θ hθ => ?_
    · have ht : θ - θ₀ ∈ Icc 0 π := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact strictAntiOn_cos hψ0 ht (by linarith [hθ.1])
    · have hw := hSW hθ
      have ht : θ - θ₀ ∈ Icc 0 π := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      have := (Real.strictAntiOn_cos.le_iff_ge ht hψ0).mp (hle θ hθ)
      exact ⟨by linarith, hw.2.le⟩
  · rw [show β + η - ψ = θ₀ - ψ - (θ₀ + -1 * β - η) by ring]
    refine vol_sandwich (by linarith) (fun θ hθ => hlt θ ⟨hθ.1, by linarith [hθ.2]⟩ ?_)
      fun θ hθ => ?_
    · have ht : θ₀ - θ ∈ Icc 0 π := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
      rw [show θ - θ₀ = -(θ₀ - θ) by ring, cos_neg]
      exact strictAntiOn_cos hψ0 ht (by linarith [hθ.2])
    · have hw := hSW hθ
      have ht : θ₀ - θ ∈ Icc 0 π := ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have h := hle θ hθ
      rw [show θ - θ₀ = -(θ₀ - θ) by ring, cos_neg] at h
      have := (Real.strictAntiOn_cos.le_iff_ge ht hψ0).mp h
      exact ⟨hw.1.le, by linarith⟩

/-- **One-sided slope bound** from a derivative. -/
theorem slope_bound {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v ∈ Ioo x (x + δ), (v - x) * (f' - ε) ≤ f v - f x := by
  have h := hf.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), f' - ε < t⁻¹ • (f (x + t) - f x) :=
    h.eventually (lt_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun v hv => ?_⟩
  have ht : (0 : ℝ) < v - x := sub_pos.mpr hv.1
  have h1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; linarith [hv.2]) ht
  rw [smul_eq_mul, add_sub_cancel] at h1
  have h2 := mul_lt_mul_of_pos_left h1 ht
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2
  linarith

/-- The angle from the edge normal to the in-triangle end of the arc at level `w`. -/
def edgeAng (k d w : ℝ) : ℝ := arccos (k / (w - d))

theorem edgeAng_self {β d u : ℝ} (hr : 0 < u - d) (hβ0 : 0 ≤ β) (hβπ : β ≤ π) :
    edgeAng ((u - d) * cos β) d u = β := by
  rw [edgeAng, mul_div_cancel_left₀ _ hr.ne', arccos_cos hβ0 hβπ]

/-- **The edge rate**: `ψ'(u) = cot β / r_u`. -/
theorem hasDerivAt_edgeAng {β d u : ℝ} (hr : 0 < u - d) (hβ0 : 0 < β) (hβπ : β < π) :
    HasDerivAt (edgeAng ((u - d) * cos β) d) (cos β / ((u - d) * sin β)) u := by
  set k := (u - d) * cos β with hk
  have hx : k / (u - d) = cos β := by rw [hk, mul_div_cancel_left₀ _ hr.ne']
  have hc1 : cos β < 1 := by
    have := strictAntiOn_cos (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 π)
      (⟨hβ0.le, hβπ.le⟩ : β ∈ Icc 0 π) hβ0
    rwa [cos_zero] at this
  have hc2 : -1 < cos β := by
    have := strictAntiOn_cos (⟨hβ0.le, hβπ.le⟩ : β ∈ Icc 0 π)
      (⟨pi_pos.le, le_rfl⟩ : π ∈ Icc 0 π) hβπ
    rwa [cos_pi] at this
  have hsin : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 hβπ
  have h1 : HasDerivAt (fun w => w - d) 1 u := (hasDerivAt_id' u).sub_const d
  have h2 : HasDerivAt (fun w => k / (w - d)) ((0 * (u - d) - k * 1) / (u - d) ^ 2) u :=
    (hasDerivAt_const u k).div h1 hr.ne'
  have hA := (hasDerivAt_arccos (x := k / (u - d)) (by rw [hx]; exact hc2.ne')
    (by rw [hx]; exact hc1.ne)).comp u h2
  have hs : √(1 - (k / (u - d)) ^ 2) = sin β := by
    rw [hx, sin_eq_sqrt_one_sub_cos_sq hβ0.le hβπ.le]
  refine hA.congr_deriv ?_
  rw [hs, hk]
  field_simp
  ring

end Window

section Periodic

/-- A set of angles invariant under the integer multiples of `2π`. -/
def PerSet (S : Set ℝ) : Prop := ∀ θ (k : ℤ), θ ∈ S → θ + k * (2 * π) ∈ S

theorem perSet_of {f : ℝ → Prop} (hf : ∀ θ (k : ℤ), f (θ + k * (2 * π)) = f θ) :
    PerSet {θ | f θ} := fun θ k h => by
  show f (θ + k * (2 * π)); rw [hf]; exact h

/-- **Periodic shift.** -/
theorem vol_shift {S : Set ℝ} (hS : MeasurableSet S) (hP : PerSet S) (a b : ℝ) :
    volume.real (S ∩ Ioc a (a + 2 * π)) = volume.real (S ∩ Ioc b (b + 2 * π)) := by
  have hper : Function.Periodic (S.indicator (1 : ℝ → ℝ)) (2 * π) := by
    intro x
    by_cases hx : x ∈ S
    · have h1 : x + 2 * π ∈ S := by simpa using hP x 1 hx
      rw [indicator_of_mem hx, indicator_of_mem h1]
      rfl
    · have h1 : x + 2 * π ∉ S := fun h => hx (by simpa using hP _ (-1) h)
      rw [indicator_of_notMem hx, indicator_of_notMem h1]
  have key : ∀ t, ∫ x in t..t + 2 * π, S.indicator (1 : ℝ → ℝ) x =
      volume.real (S ∩ Ioc t (t + 2 * π)) := by
    intro t
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_indicator_one hS,
      measureReal_restrict_apply hS]
  rw [← key, ← key, hper.intervalIntegral_add_eq]

theorem vol_Ioo_eq_Ioc (S : Set ℝ) (a b : ℝ) :
    volume.real (S ∩ Ioo a b) = volume.real (S ∩ Ioc a b) := by
  simp only [measureReal_def]
  rw [measure_congr ((ae_eq_refl S).inter Ioo_ae_eq_Ioc)]

/-- A periodic set with finitely many points per period is null. -/
theorem null_of_per {P : Set ℝ} (hP : PerSet P)
    (hfin : {θ | θ ∈ Ioc 0 (2 * π) ∧ θ ∈ P}.Finite) : volume P = 0 := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine Set.Countable.measure_zero ?_ _
  refine (Set.countable_iUnion fun k : ℤ =>
    (hfin.image (fun θ => θ + k * (2 * π))).countable).mono ?_
  intro θ hθ
  refine mem_iUnion.mpr ⟨toIocDiv hp 0 θ, toIocMod hp 0 θ, ⟨?_, ?_⟩, ?_⟩
  · simpa using toIocMod_mem_Ioc hp 0 θ
  · rw [← self_sub_toIocDiv_zsmul hp 0 θ, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul,
      ← Int.cast_neg]
    exact hP θ _ hθ
  · show toIocMod hp 0 θ + (toIocDiv hp 0 θ : ℝ) * (2 * π) = θ
    rw [← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]

/-- **Window sum.** If off a finite family of disjoint windows of one period the alive set does not
grow (up to a null set), the change of its measure is the sum of the changes in the windows. -/
theorem window_sum {Su Sv N : Set ℝ} (hu : MeasurableSet Su) (hv : MeasurableSet Sv)
    (hPu : PerSet Su) (hPv : PerSet Sv) (hN : volume N = 0) {a η : ℝ} {ι : Type*}
    (K : Finset ι) (t : ι → ℝ) (hin : ∀ k ∈ K, Ioo (t k - η) (t k + η) ⊆ Ioc a (a + 2 * π))
    (hdisj : ∀ k ∈ K, ∀ l ∈ K, k ≠ l →
      Disjoint (Ioo (t k - η) (t k + η)) (Ioo (t l - η) (t l + η)))
    (hloc : ∀ θ ∈ Ioc a (a + 2 * π), (∀ k ∈ K, θ ∉ Ioo (t k - η) (t k + η)) → θ ∈ Sv →
      θ ∈ Su ∨ θ ∈ N) :
    volume.real (Sv ∩ Ioo (-π) π) - volume.real (Su ∩ Ioo (-π) π) ≤
      ∑ k ∈ K, (volume.real (Sv ∩ Ioo (t k - η) (t k + η)) -
        volume.real (Su ∩ Ioo (t k - η) (t k + η))) := by
  classical
  set I := Ioc a (a + 2 * π) with hI
  set U := ⋃ k ∈ K, Ioo (t k - η) (t k + η) with hU
  have hUI : U ⊆ I := iUnion₂_subset fun k hk => hin k hk
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ioo
  have hfin : ∀ X : Set ℝ, X ⊆ I → volume X ≠ ⊤ := fun X hX =>
    ((measure_mono hX).trans_lt measure_Ioc_lt_top).ne
  have hsplit : ∀ S : Set ℝ, MeasurableSet S → volume.real (S ∩ I) =
      volume.real (S ∩ (I \ U)) + ∑ k ∈ K, volume.real (S ∩ Ioo (t k - η) (t k + η)) := by
    intro S hS
    have e1 : S ∩ I = (S ∩ (I \ U)) ∪ (S ∩ U) := by
      ext θ; simp only [mem_inter_iff, mem_union, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; by_cases h3 : θ ∈ U
        · exact Or.inr ⟨h1, h3⟩
        · exact Or.inl ⟨h1, h2, h3⟩
      · rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, hUI h2⟩
    have e2 : S ∩ U = ⋃ k ∈ K, (S ∩ Ioo (t k - η) (t k + η)) := by
      rw [hU, inter_iUnion₂]
    rw [e1, measureReal_union (disjoint_left.mpr fun θ h1 h2 => h1.2.2 h2.2) (hS.inter hUm)
      (hfin _ fun θ h => h.2.1) (hfin _ fun θ h => hUI h.2), e2,
      measureReal_biUnion_finset (fun k hk l hl hkl => (hdisj k hk l hl hkl).mono
        inter_subset_right inter_subset_right) (fun k _ => hS.inter measurableSet_Ioo)
      (fun k hk => hfin _ fun θ h => hin k hk h.2)]
  have hshift : ∀ S : Set ℝ, MeasurableSet S → PerSet S →
      volume.real (S ∩ Ioo (-π) π) = volume.real (S ∩ I) := by
    intro S hS hP
    rw [vol_Ioo_eq_Ioc, hI, vol_shift hS hP a (-π), show -π + 2 * π = π by ring]
  have hle : volume.real (Sv ∩ (I \ U)) ≤ volume.real (Su ∩ (I \ U)) := by
    calc volume.real (Sv ∩ (I \ U)) ≤ volume.real (Su ∩ (I \ U) ∪ N ∩ I) := by
          refine measureReal_mono (fun θ ⟨h1, h2, h3⟩ => ?_) ?_
          · rcases hloc θ h2 (fun k hk h => h3 (mem_iUnion₂.mpr ⟨k, hk, h⟩)) h1 with h | h
            · exact Or.inl ⟨h, h2, h3⟩
            · exact Or.inr ⟨h, h2⟩
          · exact hfin _ fun θ h => h.elim (fun h => h.2.1) fun h => h.2
      _ ≤ volume.real (Su ∩ (I \ U)) + volume.real (N ∩ I) :=
          measureReal_union_le _ _
      _ = volume.real (Su ∩ (I \ U)) := by
          have : volume.real (N ∩ I) = 0 := by
            rw [measureReal_def, measure_mono_null inter_subset_left hN, ENNReal.toReal_zero]
          rw [this, add_zero]
  rw [hshift Sv hv hPv, hshift Su hu hPu, hsplit Sv hv, hsplit Su hu, Finset.sum_sub_distrib]
  linarith

end Periodic

end RouteAGL
end RSZ
