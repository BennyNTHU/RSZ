import Mathlib
import RouteA.RF.RFAsm
import RouteA.Skeleton.Main
import RouteA.Skeleton.Sphere


/-!
# Route A, brick (m7): Lemma R_F for minimisers, and the main theorem without `hRF`

* `rf_core` : Lemma R_F at one `N` and one threshold `τ'`, for a configuration with covering
  radius `ρc`, from `rf_sweeps`. The cone points `Spts` and their groups are pulled back to
  vertex sets (`preIm`); the bad-cell escape gives `B`, the absolute charge bound, and the size
  bounds of all groups; the failure of the right alternative gives charge-zero groups `G`.
* `aK_small`, `two_le_Kpar` : `100 a_N K ≤ ρ_N` and `K ≥ 2` eventually.
* `rfStatement_of_A1` : `RFStatement` for every family of minimisers, given A1 (which gives the
  covering radius `1.01 ρ_N` through `cov_weak_of_A1`).
* `routeA_main_final` : the Route A main theorem with Chandler-checked inputs only:
  gap (v) with A1, Euler, and Bétermin–Sandier.
-/

noncomputable section

namespace RSZ
namespace RouteAFinal

open Real Filter Finset ChandlerSpec InnerProductGeometry RouteA RouteACount RouteAMain RouteAGL
open scoped RealInnerProductSpace

/-- Chord is at most angle for unit vectors: `|x − y| = 2 sin(θ/2) ≤ θ`. -/
theorem norm_sub_le_angle {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ≤ angle x y := by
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
  have hsle : sin (θ / 2) ≤ θ / 2 := sin_le (by linarith)
  have hn : ‖x - y‖ = 2 * sin (θ / 2) := by
    have : ‖x - y‖ ^ 2 = (2 * sin (θ / 2)) ^ 2 := by rw [hsq]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).mp this
  rw [hn]
  linarith

/-! ## Pulling point sets back to vertex sets -/

section Pre

variable {N : ℕ} {Z : Fin N → Space}

/-- The vertices whose points lie in `T`. -/
def preIm (Z : Fin N → Space) (T : Finset Space) : Finset (Fin N) := by
  classical exact Finset.univ.filter (fun i => Z i ∈ T)

theorem mem_preIm {T : Finset Space} {i : Fin N} : i ∈ preIm Z T ↔ Z i ∈ T := by
  classical
  simp [preIm]

theorem card_preIm (hinj : Function.Injective Z) {T : Finset Space}
    (hT : ∀ y ∈ T, ∃ i, Z i = y) : (preIm Z T).card = T.card := by
  classical
  have himg : (preIm Z T).image Z = T := by
    ext y
    simp only [Finset.mem_image, mem_preIm]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hy; obtain ⟨i, rfl⟩ := hT y hy; exact ⟨i, hy, rfl⟩
  conv_rhs => rw [← himg]
  exact (Finset.card_image_of_injective _ hinj).symm

theorem sum_preIm (hinj : Function.Injective Z) {T : Finset Space}
    (hT : ∀ y ∈ T, ∃ i, Z i = y) {q : Space → ℤ} (hq : ∀ i, q (Z i) = 6 - (surfDeg Z i : ℤ)) :
    ∑ i ∈ preIm Z T, qR Z i = ((Q q T : ℤ) : ℝ) := by
  classical
  have himg : (preIm Z T).image Z = T := by
    ext y
    simp only [Finset.mem_image, mem_preIm]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hy; obtain ⟨i, rfl⟩ := hT y hy; exact ⟨i, hy, rfl⟩
  have h1 : ∑ x ∈ (preIm Z T).image Z, q x = ∑ i ∈ preIm Z T, q (Z i) :=
    Finset.sum_image (fun i _ j _ h => hinj h)
  rw [himg] at h1
  unfold Q
  rw [h1]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq i]
  simp [qR]

end Pre

/-! ## (m7f) Lemma R_F at one scale -/

set_option maxHeartbeats 1600000 in
/-- **Brick (m7f): Lemma R_F at one `N` and one threshold.** For unit, injective `Z` with
covering radius `ρc < 1`, cone points `Sp` with charges `q`, `K ≥ 2`, `λ = τ'/25 ≤ 4·10⁻⁴`,
`8Kρc ≤ λ` and `1000 s K² ≤ λ`: a charged `τ'/(25K)`-group forces either `K ≤ 2·#badCells`
or a charged `τ'/(175K²)`-group of a cone point `y` outside it with `|x′ − y| ≤ 21λ`. -/
theorem rf_core (hE : EulerStatement) {N : ℕ} (hN : 4 ≤ N) {Z : Fin N → Space}
    (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z) {ρc : ℝ}
    (hcov : ∀ y : Space, ‖y‖ = 1 → ∃ j, ‖y - Z j‖ ≤ ρc) (hρc1 : ρc < 1)
    {Sp : Finset Space} (hSp : Sp = (RouteACount.S (surfDeg Z)).image Z)
    {q : Space → ℤ} (hq : ∀ i, q (Z i) = 6 - (surfDeg Z i : ℤ))
    {K : ℕ} (hK : 2 ≤ K) {s : ℝ} (hs : 0 < s) {τ' : ℝ} (hτ0 : 0 < τ') (hτ1 : τ' ≤ 1 / 100)
    (hρK : 8 * K * ρc ≤ τ' / 25) (hsK : 1000 * s * (K : ℝ) ^ 2 ≤ τ' / 25)
    {x' : Space} (hx' : x' ∈ Sp) (hQ : Q q (grp Sp (τ' / (25 * K)) x') ≠ 0) :
    (K : ℝ) ≤ 2 * (badCells (fun t : Finset (Fin N) => t) (surfDeg Z)
        (badTri Z s ∪ weakBadTri Z s)).card ∨
      ∃ y ∈ Sp, y ∉ grp Sp (τ' / (25 * K)) x' ∧ dist x' y ≤ 21 * K * (τ' / (25 * K)) ∧
        Q q (grp Sp (τ' / (175 * (K : ℝ) ^ 2)) y) ≠ 0 := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  obtain ⟨lam, hlamd⟩ : ∃ lam, lam = τ' / 25 := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamd]; positivity
  have hlam1 : lam ≤ 4e-4 := by rw [hlamd]; norm_num; linarith
  rw [← hlamd] at hρK hsK
  have hτ1e : τ' / (25 * K) = lam / K := by rw [hlamd]; ring
  have hτRe : τ' / (175 * (K : ℝ) ^ 2) = lam / (7 * K ^ 2) := by rw [hlamd]; ring
  rw [hτ1e, hτRe]
  rw [hτ1e] at hQ
  obtain ⟨τ₁, hτ₁d⟩ : ∃ τ₁, τ₁ = lam / K := ⟨_, rfl⟩
  obtain ⟨τR, hτRd⟩ : ∃ τR, τR = lam / (7 * K ^ 2) := ⟨_, rfl⟩
  rw [← hτ₁d, ← hτRd]
  rw [← hτ₁d] at hQ
  have hτ₁0 : 0 < τ₁ := by rw [hτ₁d]; positivity
  have hτR0 : 0 < τR := by rw [hτRd]; positivity
  have hτRτ₁ : τR ≤ τ₁ := by
    rw [hτRd, hτ₁d, div_le_div_iff₀ (by positivity) hK0]
    have : (K : ℝ) ≤ 7 * K ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hlam.le
  set B := badCells (fun t : Finset (Fin N) => t) (surfDeg Z)
    (badTri Z s ∪ weakBadTri Z s) with hBd
  by_cases hbc : (K : ℝ) ≤ 2 * B.card
  · exact Or.inl hbc
  right
  have hBK' : 2 * (B.card : ℝ) < K := lt_of_not_ge hbc
  have hBK : 2 * B.card < K := by exact_mod_cast hBK'
  by_contra hno
  have hno' : ∀ y ∈ Sp, y ∉ grp Sp τ₁ x' → dist x' y ≤ 21 * K * τ₁ →
      Q q (grp Sp τR y) = 0 := by
    intro y hy h1 h2
    by_contra h3
    exact hno ⟨y, hy, h1, h2, h3⟩
  -- cone points
  have hmemSp : ∀ i, Z i ∈ Sp ↔ surfDeg Z i ≠ 6 := fun i => by
    rw [hSp, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hji⟩
      rw [← hinj hji]
      simpa [RouteACount.S] using hj
    · intro h
      exact ⟨i, by simpa [RouteACount.S] using h, rfl⟩
  have hSpZ : ∀ y ∈ Sp, ∃ i, Z i = y := fun y hy => by
    rw [hSp, Finset.mem_image] at hy
    obtain ⟨i, -, hi⟩ := hy
    exact ⟨i, hi⟩
  have hSpB : Sp.card ≤ B.card := by
    rw [hSp]
    exact Finset.card_image_le.trans (card_S_le _ _ _)
  have hgrpSp : ∀ τ y, ∀ w ∈ grp Sp τ y, ∃ i, Z i = w := fun τ y w hw =>
    hSpZ w (grp_subset _ _ _ hw)
  have hgrpK : ∀ τ y, 2 * ((grp Sp τ y).card : ℝ) ≤ K := fun τ y => by
    have h1 : (grp Sp τ y).card ≤ B.card := (Finset.card_le_card (grp_subset _ _ _)).trans hSpB
    have h2 : ((grp Sp τ y).card : ℝ) ≤ B.card := by exact_mod_cast h1
    linarith
  obtain ⟨a₀, rfl⟩ := hSpZ x' hx'
  -- the group `W`
  obtain ⟨W', hW'd⟩ : ∃ W', W' = grp Sp τ₁ (Z a₀) := ⟨_, rfl⟩
  rw [← hW'd] at hQ hno'
  set W := preIm Z W' with hWd
  have hW'Z : ∀ y ∈ W', ∃ i, Z i = y := fun y hy => hgrpSp τ₁ (Z a₀) y (hW'd ▸ hy)
  have hmW : ∀ a ∈ W, (tauGraph Sp τ₁).Reachable (Z a₀) (Z a) := fun a ha => by
    have := mem_preIm.mp ha
    rw [hW'd, mem_grp] at this
    exact this.2
  have ha₀ : a₀ ∈ W := mem_preIm.mpr (hW'd ▸ self_mem_grp hx')
  have hWcard : 2 * W.card < K := by
    have h1 : W.card ≤ B.card := by
      rw [hWd, card_preIm hinj hW'Z, hW'd]
      exact (Finset.card_le_card (grp_subset _ _ _)).trans hSpB
    omega
  have hWx : ∀ a ∈ W, ‖Z a₀ - Z a‖ ≤ lam / 2 := fun a ha => by
    have h1 := dist_le_of_mem_grp hτ₁0.le hx' (hW'd ▸ mem_preIm.mp ha)
    rw [← hW'd, dist_eq_norm] at h1
    have h2 : 2 * (W'.card : ℝ) ≤ K := hW'd ▸ hgrpK τ₁ (Z a₀)
    refine h1.trans ?_
    rw [hτ₁d, mul_div_assoc', div_le_iff₀ hK0]
    nlinarith
  have hwalk : ∀ (u v : Space) (p : (tauGraph Sp τ₁).Walk u v), u ∈ W' →
      ∀ a b, Z a = u → Z b = v → Relation.ReflTransGen
        (fun a b => a ∈ W ∧ b ∈ W ∧ ‖Z a - Z b‖ ≤ lam / K) a b := by
    intro u v p
    induction p with
    | nil =>
      intro _ a b ha hb
      rw [hinj (ha.trans hb.symm)]
    | @cons u w v hadj p ih =>
      intro hu a b ha hb
      subst ha
      obtain ⟨-, -, hw, hd⟩ := tauGraph_adj.1 hadj
      obtain ⟨c, rfl⟩ := hSpZ _ hw
      have hwW : Z c ∈ W' := by
        rw [hW'd, mem_grp] at hu ⊢
        exact ⟨hw, hu.2.trans hadj.reachable⟩
      refine Relation.ReflTransGen.head ⟨mem_preIm.mpr hu, mem_preIm.mpr hwW, ?_⟩
        (ih hwW c b rfl hb)
      rw [← dist_eq_norm, ← hτ₁d]
      exact hd
  have hconn : ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen
      (fun a b => a ∈ W ∧ b ∈ W ∧ ‖Z a - Z b‖ ≤ lam / K) a b := fun a ha b hb => by
    obtain ⟨p⟩ := (hmW a ha).symm.trans (hmW b hb)
    exact hwalk _ _ p (mem_preIm.mp ha) a b rfl rfl
  -- the neutral groups `G`
  classical
  set G : Finset (Finset (Fin N)) :=
    (Sp.filter (fun y => y ∉ W' ∧ angle (Z a₀) y < 20 * lam)).image
      (fun y => preIm Z (grp Sp τR y)) with hGd
  have hmemG : ∀ g ∈ G, ∃ y ∈ Sp, y ∉ W' ∧ angle (Z a₀) y < 20 * lam ∧
      g = preIm Z (grp Sp τR y) := fun g hg => by
    rw [hGd, Finset.mem_image] at hg
    obtain ⟨y, hy, rfl⟩ := hg
    rw [Finset.mem_filter] at hy
    exact ⟨y, hy.1, hy.2.1, hy.2.2, rfl⟩
  have hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro g1 hg1 g2 hg2 hne
    obtain ⟨y1, -, -, -, rfl⟩ := hmemG g1 hg1
    obtain ⟨y2, -, -, -, rfl⟩ := hmemG g2 hg2
    change Disjoint _ _
    refine Finset.disjoint_left.mpr fun i hi1 hi2 => hne ?_
    have e1 := grp_eq_of_mem (mem_preIm.mp hi1)
    have e2 := grp_eq_of_mem (mem_preIm.mp hi2)
    rw [← e1, e2]
  have hGW : ∀ g ∈ G, Disjoint g W := fun g hg => by
    obtain ⟨y, hy, hyW, -, rfl⟩ := hmemG g hg
    refine Finset.disjoint_left.mpr fun i hi hiW => hyW ?_
    have h1 := grp_eq_of_mem (grp_mono hτRτ₁ (mem_preIm.mp hi))
    have h2 := mem_preIm.mp hiW
    rw [hW'd] at h2 ⊢
    have h3 := grp_eq_of_mem h2
    have h4 := self_mem_grp (S := Sp) (τ := τ₁) hy
    rw [← h1, h3] at h4
    exact h4
  have hGdiam : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, ‖Z j - Z k‖ ≤ lam / (14 * K) := by
    intro g hg j hj k hk
    obtain ⟨y, -, -, -, rfl⟩ := hmemG g hg
    have hj' := mem_preIm.mp hj
    have hk' := mem_preIm.mp hk
    have e := grp_eq_of_mem hj'
    rw [← e] at hk'
    have hjS : Z j ∈ Sp := grp_subset _ _ _ hj'
    have h1 := dist_le_of_mem_grp hτR0.le hjS hk'
    rw [dist_eq_norm] at h1
    refine h1.trans ?_
    have h2 := hgrpK τR (Z j)
    set c := ((grp Sp τR (Z j)).card : ℝ) with hc
    rw [hτRd, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 7 * K * lam)
    nlinarith
  have hzero : ∀ g ∈ G, ∑ j ∈ g, qR Z j = 0 := fun g hg => by
    obtain ⟨y, hy, hyW, hya, rfl⟩ := hmemG g hg
    rw [sum_preIm hinj (hgrpSp τR y) hq]
    obtain ⟨i, rfl⟩ := hSpZ y hy
    have hd : dist (Z a₀) (Z i) ≤ 21 * K * τ₁ := by
      rw [dist_eq_norm]
      have h1 := norm_sub_le_angle (hZ a₀) (hZ i)
      have h2 : 21 * K * τ₁ = 21 * lam := by rw [hτ₁d]; field_simp
      rw [h2]
      linarith
    rw [hno' _ hy hyW hd]
    simp
  have hGc : ∀ j, j ∉ W → angle (Z a₀) (Z j) < 20 * lam → qR Z j ≠ 0 → ∃ g ∈ G, j ∈ g := by
    intro j hjW hja hq0
    have hj6 : surfDeg Z j ≠ 6 := fun h => hq0 (by simp [qR, h])
    have hjS := (hmemSp j).mpr hj6
    refine ⟨preIm Z (grp Sp τR (Z j)), ?_, mem_preIm.mpr (self_mem_grp hjS)⟩
    rw [hGd]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨hjS, fun h => hjW (mem_preIm.mpr h), hja⟩)
  have hQ' : 1 ≤ ∑ j ∈ W, qR Z j ∨ ∑ j ∈ W, qR Z j ≤ -1 := by
    rw [hWd, sum_preIm hinj hW'Z hq]
    rcases lt_or_gt_of_ne hQ with h | h
    · right
      have : Q q W' ≤ -1 := by omega
      exact_mod_cast this
    · left
      have : 1 ≤ Q q W' := by omega
      exact_mod_cast this
  -- escape data
  have hpos := pos_of_cover hZ hcov hρc1
  have hB : ∀ t ∈ surfTri Z, ¬ triGood s (Z t.1) (Z t.2.1) (Z t.2.2) → t.1 ∈ B :=
    fun t ht hng => badV_mem_badCells hZ hinj hpos hN hs.ne' ht hng
  have habs : ∑ i, |qR Z i| < 6 * K := by
    have h1 := sum_abs_qR_le hE (by omega) Z Finset.univ
    have h2 : (Finset.univ.filter fun i => surfDeg Z i ≠ 6).card ≤ B.card :=
      card_S_le (fun t : Finset (Fin N) => t) (surfDeg Z) _
    have h3 : ((Finset.univ.filter fun i => surfDeg Z i ≠ 6).card : ℝ) ≤ B.card := by
      exact_mod_cast h2
    linarith
  exact rf_sweeps hZ hinj hpos hN hE hcov hK hlam hlam1 hρK hs hsK B hBK hB habs W ha₀ hWcard
    hWx hconn G hdisj hGW hGdiam hzero hGc hQ'

/-! ## (m7g) Asymptotics -/

/-- `K = ⌈exp(√(log N)/4)⌉ ≥ 2` for `N ≥ 2`. -/
theorem two_le_Kpar {N : ℕ} (hN : 2 ≤ N) : 2 ≤ Kpar N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hs : 0 < √(Real.log N) / 4 := by positivity
  have he := Real.add_one_lt_exp hs.ne'
  have h1 : (1 : ℝ) < Real.exp (√(Real.log N) / 4) := by linarith
  have h2 : 1 < Kpar N := by
    unfold Kpar
    exact Nat.lt_ceil.mpr (by exact_mod_cast h1)
  omega

/-- `100 a_N K ≤ ρ_N` eventually: `(100 a_N K)⁴ ≲ 10¹² / N` while `ρ_N⁴ = 32 log N / N`. -/
theorem aK_small : ∀ᶠ N : ℕ in atTop, 100 * ChandlerSpec.aN N * Kpar N ≤ rhoN N := by
  have hlogT : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogT.eventually_ge_atTop 2e11, eventually_ge_atTop 7] with N hL hN
  have hN' : (7 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLd
  have hsq : √L ≤ L := by
    have h1 : √L ≤ √(L ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hK1 := (Kpar_bounds N).1
  have hK2 : (Kpar N : ℝ) < Real.exp (√L / 4) + 1 := by
    unfold Kpar
    exact Nat.ceil_lt_add_one (by positivity)
  have he1 : 1 ≤ Real.exp (√L / 4) := Real.one_le_exp (by positivity)
  have hK3 : (Kpar N : ℝ) ≤ 2 * Real.exp (√L / 4) := by linarith
  have hK0 : (0 : ℝ) ≤ Kpar N := Nat.cast_nonneg _
  have hK4 : (Kpar N : ℝ) ^ 4 ≤ 16 * N := by
    have h1 : (Kpar N : ℝ) ^ 4 ≤ (2 * Real.exp (√L / 4)) ^ 4 := pow_le_pow_left₀ hK0 hK3 4
    have h2 : Real.exp (√L / 4) ^ 4 = Real.exp √L := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : Real.exp √L ≤ N := by
      rw [← Real.exp_log hNpos]; exact Real.exp_le_exp.mpr hsq
    have h4 : (2 * Real.exp (√L / 4)) ^ 4 = 16 * Real.exp (√L / 4) ^ 4 := by ring
    rw [h4, h2] at h1
    linarith
  have h3 : (√3) ^ 2 = 3 := sq_sqrt (by norm_num)
  have ha0 : 0 ≤ ChandlerSpec.aN N := sqrt_nonneg _
  have hr0 : 0 ≤ rhoN N := by unfold rhoN; positivity
  have harg : 0 < 32 * L / N := by
    have : 0 < L := by linarith
    positivity
  have hρ4 : rhoN N ^ 4 = 32 * L / N := by
    unfold rhoN
    rw [← Real.rpow_natCast, ← Real.rpow_mul harg.le]
    norm_num
  have ha4 : ChandlerSpec.aN N ^ 4 = 64 * π ^ 2 / (3 * N ^ 2) := by
    unfold ChandlerSpec.aN
    have : √(8 * π / (√3 * N)) ^ 4 = (√(8 * π / (√3 * N)) ^ 2) ^ 2 := by ring
    rw [this, sq_sqrt (by positivity), div_pow, mul_pow, mul_pow, h3]
    ring
  have hle : (100 * ChandlerSpec.aN N * Kpar N) ^ 4 ≤ rhoN N ^ 4 := by
    have e : (100 * ChandlerSpec.aN N * Kpar N) ^ 4 =
        100 ^ 4 * ChandlerSpec.aN N ^ 4 * (Kpar N : ℝ) ^ 4 := by ring
    rw [e, ha4, hρ4]
    rw [show (100 : ℝ) ^ 4 * (64 * π ^ 2 / (3 * N ^ 2)) * (Kpar N : ℝ) ^ 4 =
      (100 ^ 4 * 64 * (π ^ 2 * (Kpar N : ℝ) ^ 4)) / (3 * N ^ 2) by ring]
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have hpi := pi_lt_d2
    have hpi0 := pi_pos
    have hpi2 : π ^ 2 ≤ 10 := by nlinarith
    have hA : π ^ 2 * (Kpar N : ℝ) ^ 4 ≤ 10 * (16 * N) :=
      mul_le_mul hpi2 hK4 (by positivity) (by norm_num)
    have hB := mul_le_mul_of_nonneg_right hA hNpos.le
    have hC : 2e11 * (N * N) ≤ L * (N * N) := mul_le_mul_of_nonneg_right hL (by positivity)
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num) hr0 hle

/-! ## (m7h) Minimisers and the main theorem -/

/-- A Chandler minimiser is admissible and minimises `V`. -/
theorem adm_min_of_isMinimizer {N : ℕ} {X : Configuration N} (hX : IsMinimizer X) :
    Adm N (fun i => (X i : R3)) ∧ ∀ Y, Adm N Y → V N (fun i => (X i : R3)) ≤ V N Y := by
  refine ⟨⟨fun i => by simp, Subtype.val_injective.comp hX.1⟩, fun Y hY => ?_⟩
  set Y' : Configuration N := fun i => ⟨Y i, by simp [hY.1 i]⟩ with hY'
  have hinj : Function.Injective Y' := fun i j h => hY.2 (congrArg Subtype.val h)
  have h := hX.2 Y' hinj
  rw [orderedEnergy_eq, orderedEnergy_eq] at h
  have e : (fun i => (Y' i : R3)) = Y := rfl
  rw [e] at h
  linarith

/-- **Lemma R_F for minimisers.** Given A1 (through `cov_weak_of_A1`: covering radius
`1.01 ρ_N`) and Euler, every family of minimisers satisfies `RFStatement`. -/
theorem rfStatement_of_A1 (hE : EulerStatement) {Nbox : ℕ → ℝ} (hNbox : ∀ N, 0 ≤ Nbox N)
    (hA : A1Statement Nbox) (X : ∀ N : ℕ, Configuration N)
    (hX : ∀ N, 3 ≤ N → IsMinimizer (X N)) : RFStatement (fun N m => (X N m : R3)) := by
  have hcovF := RouteASphere.cov_weak_of_A1 hNbox hA 0.01 (by norm_num)
  filter_upwards [hcovF, eventually_ge_atTop 4, RouteASphere.rho_small 0.01 (by norm_num),
    aK_small] with N hc hN hρ haK
  intro τ' hτf hτ1 x' hx' _ hQ
  have hmin := hX N (by omega)
  obtain ⟨hadm, hV⟩ := adm_min_of_isMinimizer hmin
  have hcN := hc _ hadm hV
  have hK := two_le_Kpar (N := N) (by omega)
  have hK' : (2 : ℝ) ≤ Kpar N := by exact_mod_cast hK
  have hρ0 := RouteASphere.rhoN_pos (N := N) (by omega)
  have hτf' : 250 * (Kpar N : ℝ) * rhoN N ≤ τ' := hτf
  have hτ0 : 0 < τ' := lt_of_lt_of_le (by positivity) hτf'
  have haN : 0 < ChandlerSpec.aN N := by
    unfold ChandlerSpec.aN
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hρK : 8 * (Kpar N : ℝ) * ((1 + 0.01) * rhoN N) ≤ τ' / 25 := by nlinarith
  have hsK : 1000 * ChandlerSpec.aN N * (Kpar N : ℝ) ^ 2 ≤ τ' / 25 := by
    have h1 : 1000 * ChandlerSpec.aN N * (Kpar N : ℝ) ^ 2 =
        10 * Kpar N * (100 * ChandlerSpec.aN N * Kpar N) := by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left haK (by positivity : (0 : ℝ) ≤ 10 * Kpar N)
    nlinarith
  exact rf_core hE hN (Z := fun m => (X N m : R3)) hadm.1 hadm.2 hcN hρ rfl
    (fun i => qpt_apply _ _ hadm.2 i) hK haN hτ0 hτ1 hρK hsK hx' hQ

/-- **Route A main theorem, final form.** With `zᵢ = surfDeg` and bad triangles
`badTri ∪ weakBadTri`, from Chandler-checked statements only: gap (v) with A1 (`hG`), Euler
(`hE`) and Bétermin–Sandier (`hu`). Lemma R_F is no longer a hypothesis. -/
theorem routeA_main_final (hG : GapVStatement) (hE : EulerStatement)
    (hu : BeterminSandierUpper) :
    Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop ∧ ¬ RSZConjecture := by
  classical
  choose Xc hXc using hG.1
  obtain ⟨boxBad, -, hA, -, -⟩ := hG.2 Xc (fun N _ => hXc N)
  exact routeA_main_gapV hG hE hu fun X hX =>
    rfStatement_of_A1 hE (fun N => Nat.cast_nonneg _) hA X hX

end RouteAFinal
end RSZ
