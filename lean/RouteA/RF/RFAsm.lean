import Mathlib
import RouteA.RF.Outer
import RouteA.Skeleton.Count

/-!
# Route A, brick (m7b): the triangle geometry of a configuration with small covering radius

Lemma R_F is applied to minimisers, whose covering radius is `≤ (1 + ε) ρ_N` (`cov_weak`).
Here `ρc` is any covering radius: every unit vector is within chord distance `ρc` of a point.

* `region_near_center` : a weakly exposed triangle lies in the closed cap of chord radius `ρc`
  about the centre of its empty cap. Hence any two points of `region t` are within `2ρc`
  (`region_diam`), and every point of `region t` is within angle `π ρc` of its first vertex
  (`region_angle`).
* `pos_of_cover` : if `ρc < √2`, every open hemisphere contains a point (`hpos`).
* `angle_le_mul_dist` : `∠(x, y) ≤ (π/2)·|x − y|` for unit vectors (Jordan).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

/-- **Jordan.** For unit vectors, `∠(x, y) ≤ (π/2)·|x − y|`. -/
theorem angle_le_mul_dist {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ π / 2 * ‖x - y‖ := by
  set θ := angle x y with hθ
  have h0 : 0 ≤ θ := angle_nonneg _ _
  have hπ : θ ≤ π := angle_le_pi _ _
  have hcos : cos θ = ⟪x, y⟫ := by
    have := cos_angle x y
    rw [hx, hy, mul_one, div_one] at this
    exact this
  have hsq : ‖x - y‖ ^ 2 = 4 * sin (θ / 2) ^ 2 := by
    rw [norm_sub_sq_real, hx, hy, ← hcos]
    have h1 := cos_sq (θ / 2)
    have e : 2 * (θ / 2) = θ := by ring
    rw [e] at h1
    have h2 := sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hs0 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hj := mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  have hp := pi_pos
  have hle : 2 * θ / π ≤ ‖x - y‖ := by
    have hn : ‖x - y‖ = 2 * sin (θ / 2) := by
      have : ‖x - y‖ ^ 2 = (2 * sin (θ / 2)) ^ 2 := by rw [hsq]; ring
      exact (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).mp this
    rw [hn]
    have : 2 / π * (θ / 2) = θ / π := by ring
    rw [this] at hj
    have : 2 * θ / π = 2 * (θ / π) := by ring
    rw [this]
    linarith
  rw [div_le_iff₀ hp] at hle
  nlinarith

section Cover

variable {ι : Type*} {Z : ι → Space} {ρc : ℝ}

/-- **Empty cap.** A weakly exposed triangle lies within chord distance `ρc` of a unit vector
(the centre of its empty cap), if every unit vector is within `ρc` of a point of `Z`. -/
theorem region_near_center (hZ : ∀ i, ‖Z i‖ = 1)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ j, ‖y - Z j‖ ≤ ρc) {t : ι × ι × ι}
    (ht : WeakExposed Z t) : ∃ c : Space, ‖c‖ = 1 ∧ ∀ p ∈ region Z t, ‖c - p‖ ≤ ρc := by
  obtain ⟨u, h21, h22, hpos, hmax⟩ := ht
  set h := ⟪u, Z t.1⟫ with hhd
  have hu0 : u ≠ 0 := by
    intro h0; rw [hhd, h0, inner_zero_left] at hpos; exact lt_irrefl _ hpos
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set c := ‖u‖⁻¹ • u with hcd
  have hc : ‖c‖ = 1 := by rw [hcd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
  have hcin : ∀ v : Space, ⟪c, v⟫ = ‖u‖⁻¹ * ⟪u, v⟫ := fun v => by
    rw [hcd, real_inner_smul_left]
  set h' := ‖u‖⁻¹ * h with hh'
  obtain ⟨j, hj⟩ := hcov c hc
  have hj2 : ‖c - Z j‖ ^ 2 = 2 - 2 * ⟪c, Z j⟫ := by
    rw [norm_sub_sq_real, hc, hZ]; ring
  have hcj : ⟪c, Z j⟫ ≤ h' := by
    rw [hcin]; exact mul_le_mul_of_nonneg_left (hmax j) (inv_nonneg.mpr (norm_nonneg _))
  have hρ0 : 0 ≤ ρc := (norm_nonneg _).trans hj
  have hkey : 2 - 2 * h' ≤ ρc ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hj 2
    linarith
  refine ⟨c, hc, fun p hp => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hpe⟩ := hp
  have hB : ⟪u, Bary Z t a b⟫ = h := by
    rw [inner_Bary, h21, h22]; ring
  have hBn : ‖Bary Z t a b‖ ≤ 1 := norm_Bary_le hZ t ha hb hab
  have hB0 : Bary Z t a b ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hB; linarith
  have hBpos : 0 < ‖Bary Z t a b‖ := norm_pos_iff.mpr hB0
  have hp1 : ‖p‖ = 1 := by
    rw [hpe, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hBpos.ne']
  have hcp : h' ≤ ⟪c, p⟫ := by
    rw [hpe, real_inner_smul_right, hcin, hB, hh']
    have hh0 : 0 ≤ ‖u‖⁻¹ * h := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hpos.le
    have : ‖u‖⁻¹ * h ≤ ‖Bary Z t a b‖⁻¹ * (‖u‖⁻¹ * h) :=
      le_mul_of_one_le_left hh0 (one_le_inv₀ hBpos |>.mpr hBn)
    linarith
  have hp2 : ‖c - p‖ ^ 2 = 2 - 2 * ⟪c, p⟫ := by
    rw [norm_sub_sq_real, hc, hp1]; ring
  have : ‖c - p‖ ^ 2 ≤ ρc ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0 two_ne_zero).mp this

/-- Two points of a weakly exposed triangle are within `2ρc`. -/
theorem region_diam (hZ : ∀ i, ‖Z i‖ = 1)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ j, ‖y - Z j‖ ≤ ρc) {t : ι × ι × ι}
    (ht : WeakExposed Z t) {p q : Space} (hp : p ∈ region Z t) (hq : q ∈ region Z t) :
    ‖p - q‖ ≤ 2 * ρc := by
  obtain ⟨c, -, hc⟩ := region_near_center hZ hcov ht
  calc ‖p - q‖ = ‖(c - q) - (c - p)‖ := by congr 1; abel
    _ ≤ ‖c - q‖ + ‖c - p‖ := norm_sub_le _ _
    _ ≤ 2 * ρc := by linarith [hc p hp, hc q hq]

/-- Every point of a weakly exposed triangle is within angle `π ρc` of its first vertex. -/
theorem region_angle (hZ : ∀ i, ‖Z i‖ = 1)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ j, ‖y - Z j‖ ≤ ρc) {t : ι × ι × ι}
    (ht : WeakExposed Z t) {p : Space} (hp : p ∈ region Z t) :
    angle (Z t.1) p ≤ π * ρc := by
  have hp1 : ‖p‖ = 1 := by
    obtain ⟨a, b, ha, hb, hab, hpe⟩ := hp
    obtain ⟨u, h21, h22, hpos, -⟩ := ht
    have hB : ⟪u, Bary Z t a b⟫ = ⟪u, Z t.1⟫ := by rw [inner_Bary, h21, h22]; ring
    have hB0 : Bary Z t a b ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hB; linarith
    rw [hpe, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hB0).ne']
  have hd := region_diam hZ hcov ht (vertex_mem_region hZ t) hp
  have := angle_le_mul_dist (hZ t.1) hp1
  nlinarith [pi_pos]

/-- If `ρc < √2`, every open hemisphere contains a point of `Z`. -/
theorem pos_of_cover (hZ : ∀ i, ‖Z i‖ = 1)
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ j, ‖y - Z j‖ ≤ ρc) (hρ : ρc < 1) :
    ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫ := by
  intro v hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set y := ‖v‖⁻¹ • v with hyd
  have hy : ‖y‖ = 1 := by rw [hyd, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  obtain ⟨j, hj⟩ := hcov y hy
  refine ⟨j, ?_⟩
  have h2 : ‖y - Z j‖ ^ 2 = 2 - 2 * ⟪y, Z j⟫ := by rw [norm_sub_sq_real, hy, hZ]; ring
  have h0 : 0 ≤ ρc := (norm_nonneg _).trans hj
  have : ‖y - Z j‖ ^ 2 < 1 := by nlinarith [norm_nonneg (y - Z j)]
  have hyj : 0 < ⟪y, Z j⟫ := by linarith
  rw [hyd, real_inner_smul_left] at hyj
  exact pos_of_mul_pos_right hyj (inv_nonneg.mpr (norm_nonneg _))

end Cover

/-! ## (m7c) Escape counts -/

section Escape

variable {N : ℕ}

/-- Euler's inequality for the charges `q_j = 6 − surfDeg`. -/
theorem qR_sum_ge (hE : EulerStatement) (hN : 3 ≤ N) (Z : Fin N → Space) :
    12 ≤ ∑ i, qR Z i := by
  have he := surfDeg_euler hE hN Z
  have he' : (∑ i, surfDeg Z i) + 12 ≤ 6 * N := by omega
  have he'' : ((∑ i, surfDeg Z i : ℕ) : ℝ) + 12 ≤ 6 * N := by exact_mod_cast he'
  simp only [qR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast at he''
  linarith

/-- **Charge escape.** With Euler's inequality `Σ_j q_j ≥ 12` and `q_j ≤ 6`, the absolute charge
of any set of vertices is at most `12 |S|`, where `S` are the cone points (`surfDeg ≠ 6`). -/
theorem sum_abs_qR_le (hE : EulerStatement) (hN : 3 ≤ N) (Z : Fin N → Space)
    (A : Finset (Fin N)) :
    ∑ i ∈ A, |qR Z i| ≤ 12 * ((Finset.univ.filter fun i => surfDeg Z i ≠ 6).card : ℝ) := by
  classical
  have hq12 := qR_sum_ge hE hN Z
  have habs : ∀ i, |qR Z i| = 2 * max (qR Z i) 0 - qR Z i := fun i => by
    rcases le_total 0 (qR Z i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  have hmax : ∀ i, max (qR Z i) 0 ≤ 6 * (if surfDeg Z i ≠ 6 then 1 else 0) := fun i => by
    by_cases h6 : surfDeg Z i = 6
    · simp only [h6, ne_eq, not_true_eq_false, if_false, mul_zero, qR]; norm_num
    · simp only [ne_eq, h6, not_false_eq_true, if_true, mul_one, qR]
      exact max_le (by linarith [(Nat.cast_nonneg (surfDeg Z i) : (0:ℝ) ≤ _)]) (by norm_num)
  have hcard : ∑ i, (6 * (if surfDeg Z i ≠ 6 then (1:ℝ) else 0)) =
      6 * ((Finset.univ.filter fun i => surfDeg Z i ≠ 6).card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_boole]
  calc ∑ i ∈ A, |qR Z i| ≤ ∑ i, |qR Z i| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => abs_nonneg _)
    _ = 2 * ∑ i, max (qR Z i) 0 - ∑ i, qR Z i := by
        rw [Finset.sum_congr rfl fun i _ => habs i, Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ 2 * (6 * ((Finset.univ.filter fun i => surfDeg Z i ≠ 6).card : ℝ)) - 12 := by
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hmax i
        rw [hcard] at this
        linarith
    _ ≤ 12 * ((Finset.univ.filter fun i => surfDeg Z i ≠ 6).card : ℝ) := by linarith

/-- **Bad vertices are bad cells.** The first vertex of a triangle of `𝒯` that is not `0.01`-good
in its order lies on a weak bad triangle. -/
theorem badV_mem_badCells {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1)
    (hinj : Function.Injective Z) (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫)
    (hN : 4 ≤ N) {s : ℝ} (hs : s ≠ 0) {t : Fin N × Fin N × Fin N} (ht : t ∈ surfTri Z)
    (hng : ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2)) :
    t.1 ∈ RouteACount.badCells (fun T : Finset (Fin N) => T) (surfDeg Z)
      (badTri Z s ∪ weakBadTri Z s) := by
  classical
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp ht
  have hw := surfTri_weak hZ hinj hpos hN ht
  simp only [RouteACount.badCells, Finset.mem_filter, Finset.mem_univ, true_and]
  right
  refine ⟨{t.1, t.2.1, t.2.2}, Finset.mem_union_right _ ?_, by simp⟩
  simp only [weakBadTri, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨⟨t.1, t.2.1, t.2.2, rfl, h1.ne, h2.ne, (h1.trans h2).ne, hw⟩, ?_⟩
  rintro ⟨i, j, k, hset, hst, hg⟩
  exact hng (triGood_perm hs hst.1 hst.2.1 hst.2.2.1 hset.symm hg)

end Escape

/-! ## (m7e) The two sweeps from group data -/

section Sweeps

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N)
include hZ hinj hpos hN

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Brick (m7e): both sweeps from group data.** Let `B` be a set of fewer than `K/2` vertices
containing the first vertex of every triangle that is not `0.01`-good, with total absolute
charge `< 6K`. Let `W ∋ a₀` (fewer than `K/2` vertices, within chord `λ/2` of `Z a₀`) be
connected by steps of chord `≤ λ/K`, with charge `≠ 0`, and let `G` be disjoint groups of
charge `0` and chord diameter `≤ λ/(14K)`, disjoint from `W`, covering the charged vertices
within angle `20λ` of `Z a₀` off `W`. With covering radius `ρc ≤ λ/(8K)` and
`1000 s K² ≤ λ ≤ 4·10⁻⁴`, this is contradictory (inner sweep if `Q ≥ 1`, outer if `Q ≤ −1`). -/
theorem rf_sweeps (hE : EulerStatement) {ρc : ℝ}
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ j, ‖y - Z j‖ ≤ ρc)
    {K : ℕ} (hK : 2 ≤ K) {lam s : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 4e-4)
    (hρK : 8 * K * ρc ≤ lam) (hs : 0 < s) (hsK : 1000 * s * K ^ 2 ≤ lam)
    (B : Finset (Fin N)) (hBK : 2 * B.card < K)
    (hB : ∀ t ∈ surfTri Z, ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) → t.1 ∈ B)
    (habs : ∑ i, |qR Z i| < 6 * K)
    (W : Finset (Fin N)) {a₀ : Fin N} (ha₀ : a₀ ∈ W) (hWcard : 2 * W.card < K)
    (hWx : ∀ a ∈ W, ‖Z a₀ - Z a‖ ≤ lam / 2)
    (hconn : ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen
      (fun a b => a ∈ W ∧ b ∈ W ∧ ‖Z a - Z b‖ ≤ lam / K) a b)
    (G : Finset (Finset (Fin N))) (hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hGW : ∀ g ∈ G, Disjoint g W)
    (hGd : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, ‖Z j - Z k‖ ≤ lam / (14 * K))
    (hzero : ∀ g ∈ G, ∑ j ∈ g, qR Z j = 0)
    (hGc : ∀ j, j ∉ W → angle (Z a₀) (Z j) < 20 * lam → qR Z j ≠ 0 → ∃ g ∈ G, j ∈ g)
    (hQ : 1 ≤ ∑ j ∈ W, qR Z j ∨ ∑ j ∈ W, qR Z j ≤ -1) : False := by
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  have he := RouteARF.exp_eta_le (η := 0.011) le_rfl
  have he0 := exp_pos (0.011 : ℝ)
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set nb := B.card with hnbd
  have hBK' : 2 * (nb : ℝ) < K := by exact_mod_cast hBK
  have hWK' : 2 * (W.card : ℝ) < K := by exact_mod_cast hWcard
  have hnb0 : (0 : ℝ) ≤ nb := Nat.cast_nonneg _
  have hρc0 : 0 ≤ ρc := by
    obtain ⟨j, hj⟩ := hcov (Z a₀) (hZ a₀); exact (norm_nonneg _).trans hj
  have hsK1 : 1000 * s * K ≤ lam := by
    have : 1000 * s * K ≤ 1000 * s * K ^ 2 := by
      have : (K : ℝ) ≤ K ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hs1 : s ≤ 0.02 := by
    have : 1000 * s ≤ 1000 * s * K := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  -- bad vertices
  set badV : Fin N → Prop := fun v => ∃ t ∈ surfTri Z, t.1 = v ∧
    ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) with hbadV
  have hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2) :=
    fun t ht h => by by_contra hng; exact h ⟨t, ht, rfl, hng⟩
  have hBV : ∀ v, badV v → v ∈ B := fun v ⟨t, ht, htv, hng⟩ => htv ▸ hB t ht hng
  have hcnt : ∀ (P : Fin N → Prop) (inst : DecidablePred P), (∀ v, P v → badV v) →
      (@Finset.filter _ P inst Finset.univ).card ≤ nb := fun P inst hP =>
    Finset.card_le_card fun v hv => hBV v (hP v (Finset.mem_filter.mp hv).2)
  set r := π * ρc with hrd
  have hr : 0 ≤ r := by positivity
  have hρc' : 16 * ρc ≤ lam := by nlinarith
  have hr1 : r ≤ lam / 2 := by rw [hrd]; nlinarith
  have hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r :=
    fun t ht _ p hp => region_angle hZ hcov (surfTri_weak hZ hinj hpos hN ht) hp
  have hbudget : 2 * r * nb ≤ 0.02 * 20 * lam := by
    have h1 : 2 * r * nb ≤ r * K := by nlinarith
    have h2 : r * K ≤ π * lam / 8 := by rw [hrd]; nlinarith
    nlinarith
  have hbud : 2 * s * nb < 0.01 * 20 * lam := by
    have h1 : 2 * s * nb < s * K := by nlinarith
    nlinarith
  have hnd : ∀ t ∈ surfTri Z, NonDeg Z t := fun t ht => (surfTri_weak hZ hinj hpos hN ht).nonDeg
  -- `d_L` between close vertices
  have hdL : ∀ j k : Fin N, ∀ c : ℝ, ‖Z j - Z k‖ ≤ c →
      dL Z (surfTri Z) s (Z j) (Z k) ≤ exp 0.011 * (π / 2 * c) + 2 * s * nb := by
    intro j k c hc
    have h := dL_upper_v hZ hs hs1 badV hnd hgood
      (fun p hp => surf_cover hZ hinj hpos hN hp) (hZ j) (hZ k)
    have ha := angle_le_mul_dist (hZ j) (hZ k)
    refine h.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left
        (ha.trans (mul_le_mul_of_nonneg_left hc (by positivity))) he0.le
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcnt _ _ fun v hv => hv.1))
        (by positivity)
  set δ := exp 0.011 * (π / 2 * (lam / (14 * K))) + 2 * s * nb with hδd
  set v := (exp 0.011 * (π / 2 * (lam / K)) + 2 * s * nb) / 2 with hvd
  have hδ0 : 0 ≤ δ := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hdiam : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, dL Z (surfTri Z) s (Z j) (Z k) ≤ δ :=
    fun g hg j hj k hk => hdL j k _ (hGd g hg j hj k hk)
  have hconn' : ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen
      (fun a b => a ∈ W ∧ b ∈ W ∧ dL Z (surfTri Z) s (Z a) (Z b) ≤ 2 * v) a b :=
    fun a ha b hb => by
      have h := hconn a ha b hb
      clear hb
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        exact Relation.ReflTransGen.tail ih ⟨hbc.1, hbc.2.1, by
          have := hdL _ _ _ hbc.2.2; rw [hvd]; linarith⟩
  have hWx' : ∀ a ∈ W, angle (Z a₀) (Z a) ≤ lam := fun a ha =>
    (angle_le_mul_dist (hZ a₀) (hZ a)).trans (by nlinarith [hWx a ha])
  -- the swallowing budget
  have hAG0 : 0 ≤ ∑ g ∈ G, AG Z g :=
    Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hAG : ∑ g ∈ G, AG Z g ≤ ∑ i, |qR Z i| := by
    have : ∑ g ∈ G, AG Z g = ∑ j ∈ G.biUnion id, |qR Z j| := by
      rw [Finset.sum_biUnion hdisj]; rfl
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => abs_nonneg _)
  have hKδ : (K : ℝ) * δ ≤ 0.7167 * lam / (2 * π) + s * K ^ 2 := by
    have e1 : (K : ℝ) * (lam / (14 * K)) = lam / 14 := by field_simp
    have h1 : (K : ℝ) * δ = exp 0.011 * (π / 2 * (lam / 14)) + 2 * s * nb * K := by
      rw [hδd, mul_add, ← e1]; ring
    have h2 : 2 * s * nb * K ≤ s * K ^ 2 := by
      have := mul_le_mul_of_nonneg_left hBK'.le (by positivity : (0:ℝ) ≤ s * K)
      nlinarith [this]
    have h3 : exp 0.011 * (π / 2 * (lam / 14)) ≤ 0.7167 * lam / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have : exp 0.011 * (π / 2 * (lam / 14)) * (2 * π) = exp 0.011 * π ^ 2 * lam / 14 := by
        ring
      rw [this]
      have hpi2 : π ^ 2 ≤ 9.9225 := by nlinarith
      have : exp 0.011 * π ^ 2 ≤ 1.0112 * 9.9225 :=
        mul_le_mul he hpi2 (by positivity) (by norm_num)
      nlinarith
    linarith
  have hnumG : π / 3 * δ * ∑ g ∈ G, AG Z g ≤ 0.73 * lam := by
    have h1 : π / 3 * δ * ∑ g ∈ G, AG Z g ≤ π / 3 * δ * (6 * K) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : π / 3 * δ * (6 * K) = 2 * π * (K * δ) := by ring
    have h3 := mul_le_mul_of_nonneg_left hKδ (by positivity : (0:ℝ) ≤ 2 * π)
    have h4 : 2 * π * (0.7167 * lam / (2 * π) + s * K ^ 2) = 0.7167 * lam + 2 * π * (s * K ^ 2) :=
      by field_simp
    have h5 : 2 * π * (s * K ^ 2) ≤ 0.0064 * lam := by nlinarith
    linarith
  rcases hQ with hQ1 | hQm
  · -- inner sweep
    have hcover : ∀ u ∈ Set.Ioo 0 (17 * lam), ∀ j, j ∉ W →
        fW Z s (Src.self Z) W ⟨a₀, ha₀⟩ 0 (Z j) < u → qR Z j ≠ 0 → ∃ g ∈ G, j ∈ g := by
      intro u hu j hj hf hq
      have hcon := omega_sub_U hZ hinj hpos hN hs (Sr := Src.self Z) (W := W)
        (hW := ⟨a₀, ha₀⟩) (oW := 0) hs1 badV hgood r hr hrad (fun a _ => by simp) (Z a₀) hlam
        (ℓ := 20) le_rfl hWx' nb (hcnt _ _ fun v hv => hv.1) hbudget (hZ j)
        (by linarith [hu.2])
      exact hGc j hj hcon hq
    have hnum : 2 * π * ((W.card : ℝ) - 1) * v + π / 3 * δ * ∑ g ∈ G, AG Z g ≤
        (π * exp 0.011 + 0.07 + 0.99) * lam := by
      have h1 : 2 * π * ((W.card : ℝ) - 1) * v ≤ π * K * v := by
        have : (W.card : ℝ) - 1 ≤ K / 2 := by linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * π)
        nlinarith
      have e1 : (K : ℝ) * (lam / K) = lam := by field_simp
      have h2 : π * K * v = π / 2 * (exp 0.011 * (π / 2 * lam)) + π * s * nb * K := by
        rw [hvd]; field_simp
      have h3 : π * s * nb * K ≤ π * s * K ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_left hBK'.le (by positivity : (0:ℝ) ≤ π * s * K)
        nlinarith [this]
      have h4 : π / 2 * (exp 0.011 * (π / 2 * lam)) ≤ 2.51 * lam := by
        have : π / 2 * (exp 0.011 * (π / 2 * lam)) = exp 0.011 * π ^ 2 * lam / 4 := by ring
        rw [this]
        have hpi2 : π ^ 2 ≤ 9.9225 := by nlinarith
        have : exp 0.011 * π ^ 2 ≤ 1.0112 * 9.9225 :=
          mul_le_mul he hpi2 (by positivity) (by norm_num)
        nlinarith
      have h5 : π * s * K ^ 2 / 2 ≤ 0.002 * lam := by nlinarith
      have h6 : 3.14 ≤ π * exp 0.011 := by
        have : π * 1 ≤ π * exp 0.011 :=
          mul_le_mul_of_nonneg_left (one_le_exp (by norm_num)) (by positivity)
        linarith
      nlinarith
    exact inner_sweep_final hZ hinj hpos hN hs (W := W) (hW := ⟨a₀, ha₀⟩) (oW := 0) hs1
      (ℓ := 20) ⟨le_rfl, by norm_num⟩ hlam (by linarith) (R := 17 * lam + 2) le_rfl
      (fun a _ => by simp) ha₀ hWx' badV hgood r hr hr1 hrad nb (hcnt _ _ fun v hv => hv.1)
      hbudget hbud hv0 hδ0 hconn' G hdisj hGW hdiam hzero hQ1 hcover hnum
  · -- outer sweep
    have hD : ∀ t ∈ surfTri Z, ∀ p ∈ region Z t, ∀ q ∈ region Z t, ‖p - q‖ ≤ lam :=
      fun t ht p hp q hq => (region_diam hZ hcov (surfTri_weak hZ hinj hpos hN ht) hp hq).trans
        (by linarith)
    have hnT : ((surfTri Z).filter (fun t : Fin N × Fin N × Fin N =>
        ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) ∧
          ∃ p ∈ region Z t, angle (Z a₀) p = 20 * lam)).card ≤ 9 * K := by
      have hsub : (surfTri Z).filter (fun t : Fin N × Fin N × Fin N =>
          ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) ∧
            ∃ p ∈ region Z t, angle (Z a₀) p = 20 * lam) ⊆ B.biUnion (triAt Z) := by
        intro t ht
        obtain ⟨htT, hng, -⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_biUnion.mpr ⟨t.1, hB t htT hng,
          Finset.mem_filter.mpr ⟨htT, Or.inl rfl⟩⟩
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : ((∑ v ∈ B, (triAt Z v).card : ℕ) : ℝ) ≤ 6 * nb + ∑ i, |qR Z i| := by
        push_cast
        rw [Finset.sum_congr rfl fun v _ => card_triAt hZ hinj hpos hN v]
        have : ∀ v ∈ B, (surfDeg Z v : ℝ) ≤ 6 + |qR Z v| := fun v _ => by
          have := neg_abs_le (qR Z v); unfold qR at this ⊢; linarith
        calc ∑ v ∈ B, (surfDeg Z v : ℝ) ≤ ∑ v ∈ B, (6 + |qR Z v|) := Finset.sum_le_sum this
          _ = 6 * nb + ∑ v ∈ B, |qR Z v| := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 6 * nb + ∑ i, |qR Z i| := by
              have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => |qR Z i|)
                (Finset.subset_univ B) (fun i _ _ => abs_nonneg (qR Z i))
              linarith
      have h3 : ((∑ v ∈ B, (triAt Z v).card : ℕ) : ℝ) ≤ 9 * K := by linarith
      have h4 : (∑ v ∈ B, (triAt Z v).card : ℕ) ≤ 9 * K := by exact_mod_cast h3
      exact h1.trans h4
    have hnTb : s * (6 * ((9 * K : ℕ) : ℝ) + 1) ≤ 0.01 * 20 * lam := by
      push_cast
      have : 54 * (K : ℝ) + 1 ≤ 55 * K ^ 2 := by nlinarith
      nlinarith
    exact outer_sweep_final hZ hinj hpos hN hs hs1 (ℓ := 20) ⟨le_rfl, by norm_num⟩ hlam
      (by linarith) (hZ a₀) W hWx' badV hgood r hr hr1 hrad nb (hcnt _ _ fun v hv => hv.1)
      hbudget hbud hD (9 * K) hnT hnTb hδ0 G hdisj hGW hdiam hzero hQm
      (qR_sum_ge hE (by omega) Z) hGc (by linarith)

end Sweeps

end RouteAGL
end RSZ
