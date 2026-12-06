import Mathlib
import RouteA.Fiala.TopLoc
import RouteA.Fiala.Hadwiger

/-!
# Route A, item 8, M6 brick (c4a): the top count is local


For a finite family `K` of compact convex sets, the top count `τ_K(y, θ)` depends only on the
union `⋃ K` near `y` (`tau_local`).

Proof (a Morse formula). For a closed convex `D` and small `ε`, then small `η`,
`[y is a top of D] = [D ∩ C₁ ≠ ∅] − [D ∩ C₂ ≠ ∅]`, where
`C₁ = B̄(y, ε) ∩ {h_θ ≥ h_θ(y)}` and `C₂ = B̄(y, ε) ∩ {h_θ ≥ h_θ(y) + η}` (`top_morse`).
Summing over the nerve gives `τ_K(y, θ) = χ_N(K ∩ C₁) − χ_N(K ∩ C₂)` (`tau_eq_morse`). By
brick (b) (`chiN_plane_congr`), each `χ_N(K ∩ Cᵢ)` depends only on `(⋃ K) ∩ Cᵢ`.

* `tau_eq_zero_of_notMem` : `τ_K(y, θ) = 0` if `y ∉ ⋃ K`.
* `tau_single` : near `y`, if `⋃ K` agrees with one compact convex set `C₀`, then
  `τ_K(y, θ) = [y is a top of C₀]`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Filter Topology

/-- The upper cap `B̄(y, ε) ∩ {h_θ ≥ h_θ(y) + η}`. -/
def cap (θ : ℝ) (y : ℂ) (ε η : ℝ) : Set ℂ :=
  Metric.closedBall y ε ∩ {z | hgt θ y + η ≤ hgt θ z}

theorem isClosed_cap (θ : ℝ) (y : ℂ) (ε η : ℝ) : IsClosed (cap θ y ε η) :=
  Metric.isClosed_closedBall.inter (isClosed_le continuous_const (continuous_hgt θ))

theorem convex_cap (θ : ℝ) (y : ℂ) (ε η : ℝ) : Convex ℝ (cap θ y ε η) :=
  (convex_closedBall y ε).inter (convex_halfSpace_ge (hgtL θ).isLinear _)

theorem hgt_sub (θ : ℝ) (a b : ℂ) : hgt θ (a - b) = hgt θ a - hgt θ b := by
  simp only [hgt, Complex.sub_re, Complex.sub_im]; ring

open Classical in
/-- **Morse formula for one closed convex set.** -/
theorem top_morse {D : Set ℂ} (hD : IsClosed D) (hDc : Convex ℝ D) (y : ℂ) (θ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (if IsTop D θ y then (1 : ℤ) else 0) =
        (if (D ∩ cap θ y ε 0).Nonempty then 1 else 0) -
          (if (D ∩ cap θ y ε η).Nonempty then 1 else 0) := by
  classical
  by_cases hy : y ∈ D
  · have h1 : ∀ ε, 0 < ε → (D ∩ cap θ y ε 0).Nonempty := fun ε hε =>
      ⟨y, hy, Metric.mem_closedBall_self hε.le, by simp⟩
    by_cases ht : IsTop D θ y
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      have h2 : ¬ (D ∩ cap θ y ε η).Nonempty := by
        rintro ⟨z, hz, -, hz2⟩
        have := ht.2 z hz
        simp only [mem_setOf_eq] at hz2
        linarith
      rw [if_pos ht, if_pos (h1 ε hε), if_neg h2]
      norm_num
    · have : ∃ z ∈ D, hgt θ y < hgt θ z := by
        by_contra hc
        push Not at hc
        exact ht ⟨hy, hc⟩
      obtain ⟨z, hz, hzy⟩ := this
      have hne : z ≠ y := fun e => by rw [e] at hzy; exact lt_irrefl _ hzy
      have hd : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      set t := min 1 (ε / ‖z - y‖) with htdef
      have ht0 : 0 < t := lt_min one_pos (div_pos hε hd)
      have ht1 : t ≤ 1 := min_le_left _ _
      set z' := y + (t : ℂ) * (z - y) with hz'def
      have hz' : z' ∈ D := by
        have := hDc.add_smul_sub_mem hy hz ⟨ht0.le, ht1⟩
        rwa [Complex.real_smul] at this
      have hdist : ‖z' - y‖ ≤ ε := by
        rw [show z' - y = (t : ℂ) * (z - y) by rw [hz'def]; ring, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht0]
        calc t * ‖z - y‖ ≤ ε / ‖z - y‖ * ‖z - y‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
          _ = ε := div_mul_cancel₀ _ hd.ne'
      have hgain : hgt θ z' = hgt θ y + t * (hgt θ z - hgt θ y) := by
        rw [hz'def, hgt_add, hgt_real_mul, hgt_sub]
      have hg0 : 0 < t * (hgt θ z - hgt θ y) := mul_pos ht0 (by linarith)
      filter_upwards [Ioo_mem_nhdsGT hg0] with η hη
      have h2 : (D ∩ cap θ y ε η).Nonempty := by
        refine ⟨z', hz', ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm]; exact hdist
        · simp only [mem_setOf_eq]; rw [hgain]; linarith [hη.2]
      rw [if_neg ht, if_pos (h1 ε hε), if_pos h2]
      norm_num
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hD.isOpen_compl y hy
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    refine Filter.Eventually.of_forall fun η => ?_
    have h0 : ∀ η', ¬ (D ∩ cap θ y ε η').Nonempty := by
      rintro η' ⟨z, hz, hzb, -⟩
      exact hball (Metric.closedBall_subset_ball hε.2 hzb) hz
    rw [if_neg (fun h : IsTop D θ y => hy h.1), if_neg (h0 0), if_neg (h0 η)]
    norm_num

theorem interJ_inter {ι X : Type*} (K : ι → Set X) (C : Set X) {J : Finset ι}
    (hJ : J.Nonempty) : interJ (fun i => K i ∩ C) J = interJ K J ∩ C := by
  ext z
  simp only [interJ, mem_iInter, mem_inter_iff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hJ
    exact ⟨fun j hj => (h j hj).1, (h i hi).2⟩
  · rintro ⟨h, hc⟩ j hj
    exact ⟨h j hj, hc⟩

/-- **Morse formula for the nerve.** `τ_K(y, θ) = χ_N(K ∩ C₁) − χ_N(K ∩ C₂)`. -/
theorem tau_eq_morse {ι : Type*} [Fintype ι] (K : ι → Set ℂ) (hc : ∀ i, IsClosed (K i))
    (hv : ∀ i, Convex ℝ (K i)) (y : ℂ) (θ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      tau K θ y = chiN (fun i => K i ∩ cap θ y ε 0) - chiN (fun i => K i ∩ cap θ y ε η) := by
  classical
  have hJ : ∀ J : Finset ι, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (if IsTop (interJ K J) θ y then (1 : ℤ) else 0) =
        (if (interJ K J ∩ cap θ y ε 0).Nonempty then 1 else 0) -
          (if (interJ K J ∩ cap θ y ε η).Nonempty then 1 else 0) :=
    fun J => top_morse (isClosed_biInter fun i _ => hc i) (convex_iInter₂ fun i _ => hv i) y θ
  filter_upwards [Filter.eventually_all.mpr hJ] with ε hε
  filter_upwards [Filter.eventually_all.mpr hε] with η hη
  unfold tau chiN
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J hJn => ?_
  have hJne := (Finset.mem_filter.mp hJn).2
  rw [interJ_inter _ _ hJne, interJ_inter _ _ hJne, ← mul_sub]
  congr 1
  convert hη J using 2

/-- **(c4a) Locality.** The top count at `y` depends only on the union near `y`. -/
theorem tau_local {ι ι' : Type*} [Fintype ι] [Fintype ι'] (K : ι → Set ℂ) (K' : ι' → Set ℂ)
    (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i)) (hc' : ∀ i, IsCompact (K' i))
    (hv' : ∀ i, Convex ℝ (K' i)) {y : ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : (⋃ i, K i) ∩ Metric.closedBall y ε = (⋃ i, K' i) ∩ Metric.closedBall y ε) (θ : ℝ) :
    tau K θ y = tau K' θ y := by
  obtain ⟨ε', ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((tau_eq_morse K (fun i => (hc i).isClosed) hv y θ).and
    (tau_eq_morse K' (fun i => (hc' i).isClosed) hv' y θ)).and (Ioo_mem_nhdsGT hε)).and
    self_mem_nhdsWithin).exists
  obtain ⟨η, hη1, hη2⟩ := (h1.and h2).exists
  rw [hη1, hη2]
  have hsub : ∀ η', cap θ y ε' η' ⊆ Metric.closedBall y ε := fun η' z hz =>
    Metric.closedBall_subset_closedBall h3.2.le hz.1
  have hU : ∀ η', ⋃ i, K i ∩ cap θ y ε' η' = ⋃ i, K' i ∩ cap θ y ε' η' := by
    intro η'
    rw [← iUnion_inter, ← iUnion_inter, ← inter_eq_right.mpr (hsub η'), ← inter_assoc,
      ← inter_assoc, h]
  congr 1
  · exact chiN_plane_congr _ _ (fun i => (hc i).inter_right (isClosed_cap θ y ε' 0))
      (fun i => (hv i).inter (convex_cap θ y ε' 0))
      (fun i => (hc' i).inter_right (isClosed_cap θ y ε' 0))
      (fun i => (hv' i).inter (convex_cap θ y ε' 0)) (hU 0)
  · exact chiN_plane_congr _ _ (fun i => (hc i).inter_right (isClosed_cap θ y ε' η))
      (fun i => (hv i).inter (convex_cap θ y ε' η))
      (fun i => (hc' i).inter_right (isClosed_cap θ y ε' η))
      (fun i => (hv' i).inter (convex_cap θ y ε' η)) (hU η)

/-- No top count away from the union. -/
theorem tau_eq_zero_of_notMem {ι : Type*} [Fintype ι] (K : ι → Set ℂ) {y : ℂ}
    (hy : y ∉ ⋃ i, K i) (θ : ℝ) : tau K θ y = 0 := by
  classical
  unfold tau
  refine Finset.sum_eq_zero fun J hJ => ?_
  obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hJ).2
  rw [if_neg, mul_zero]
  intro ht
  exact hy (mem_iUnion.mpr ⟨i, mem_iInter₂.mp ht.1 i hi⟩)

theorem tau_unit (C₀ : Set ℂ) (θ : ℝ) (y : ℂ) :
    open Classical in
    tau (fun _ : Unit => C₀) θ y = if IsTop C₀ θ y then 1 else 0 := by
  classical
  have e : (Finset.univ : Finset (Finset Unit)).filter Finset.Nonempty = {Finset.univ} := by
    decide
  unfold tau
  rw [e, Finset.sum_singleton]
  have : interJ (fun _ : Unit => C₀) Finset.univ = C₀ := by
    ext z; simp [interJ]
  rw [this]
  simp

/-- If the union agrees near `y` with one compact convex set `C₀`, the top count is that of
`C₀`. -/
theorem tau_single {ι : Type*} [Fintype ι] (K : ι → Set ℂ) (hc : ∀ i, IsCompact (K i))
    (hv : ∀ i, Convex ℝ (K i)) {C₀ : Set ℂ} (hC : IsCompact C₀) (hCv : Convex ℝ C₀) {y : ℂ}
    {ε : ℝ} (hε : 0 < ε)
    (h : (⋃ i, K i) ∩ Metric.closedBall y ε = C₀ ∩ Metric.closedBall y ε) (θ : ℝ) :
    open Classical in
    tau K θ y = if IsTop C₀ θ y then 1 else 0 := by
  rw [tau_local K (fun _ : Unit => C₀) hc hv (fun _ => hC) (fun _ => hCv) hε
    (by rw [h, iUnion_const]) θ, tau_unit]

end RouteAGL
end RSZ
