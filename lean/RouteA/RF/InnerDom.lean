import Mathlib
import RouteA.RF.Contain

/-!
# Route A, item 8, milestone M8, brick (m2): the inner integrand `2π c − ω ≤ 5π/3 + d`

Inner sweep of Lemma R_F: sources `W = W′` with zero offsets, sweep time `T`. The charge of a
vertex is `q_j = 6 − z_j` (`z_j = surfDeg`), so `ω(u) = (π/3) Σ_{f(Z_j) < u} q_j`
(`omegaL_eq`).

* **Connectedness term.** `c(u) ≤ |W|` always (`cls_le_card`), and `c(u) ≤ 1` once `u ≥ v`,
  if `W` is connected by links `d_L(Z_a, Z_b) ≤ 2v` inside `W` (`cls_le_one`). So
  `2π (c − 1) ≤ 2π (|W| − 1) 1_{(0, v]}`.
* **Swallowing term.** The other charged vertices met by the sweep lie in groups `g ∈ G`,
  pairwise disjoint, disjoint from `W`, of charge `0` and `d_L`-diameter `≤ δ`. A group is
  partly swallowed at level `u` only for `u ∈ (m_g, m_g + δ]`, `m_g = min_g f`, and then its
  partial charge is `≥ −A_g`, `A_g = Σ_g |q_j|`. With `Q(W) ≥ 1` this gives
  `ω(u) ≥ π/3 − (π/3) Σ_g A_g 1_{(m_g, m_g+δ]}(u)` (`omega_lower`).
* `inner_dom` : the function
  `d = 2π(|W| − 1) 1_{(0, v]} + Σ_g (π/3) A_g 1_{(m_g, m_g+δ]}` is integrable, `≥ 0`, has
  `∫_0^T d ≤ 2π(|W| − 1) v + (π/3) δ Σ_g A_g`, and `2π c − ω ≤ 5π/3 + d` on `(0, T)`.
* `inner_sweep_dom` : (m1) + (m2) + (m3): the inner sweep contradiction with the group data,
  the vertex hypotheses of `rf_contain_v` and the area lower bound (m4) as hypotheses.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec InnerProductGeometry intervalIntegral
open scoped RealInnerProductSpace

/-! ### Indicator integrals -/

theorem ind_integrable (a b c T : ℝ) :
    IntervalIntegrable ((Ioc a b).indicator fun _ => c) volume 0 T := by
  have hi : Integrable ((Ioc a b).indicator fun _ : ℝ => c) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  exact hi.intervalIntegrable

theorem ind_integral_le {a b c T : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, (Ioc a b).indicator (fun _ => c) u ≤ c * (b - a) := by
  have hi : Integrable ((Ioc a b).indicator fun _ : ℝ => c) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  rw [intervalIntegral.integral_of_le hT]
  calc ∫ u in Ioc 0 T, (Ioc a b).indicator (fun _ => c) u
      ≤ ∫ u, (Ioc a b).indicator (fun _ => c) u :=
        setIntegral_le_integral hi (ae_of_all _ fun u => indicator_nonneg (fun _ _ => hc) u)
    _ = c * (b - a) := by
        rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab,
          smul_eq_mul, mul_comm]

/-! ### The class count -/

section Cls

variable {N : ℕ} (Z : Fin N → Space) (s : ℝ) (W : Finset (Fin N)) (oW : Fin N → NNReal)

theorem cls_le_card (u : ℝ) : cls Z s (Src.self Z) W oW u ≤ W.card := by
  classical
  unfold cls b0P
  calc Nat.card (Quot fun a b : {i // SrcRelLe Z s (Src.self Z) W oW u i i} => SrcRelLe Z s
      (Src.self Z) W oW u a b)
      ≤ Nat.card {i // SrcRelLe Z s (Src.self Z) W oW u i i} :=
        Nat.card_le_card_of_surjective _ Quot.mk_surjective
    _ ≤ Nat.card {a // a ∈ W} := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = W.card := by simp

/-- **`c(u) ≤ 1`** once `u ≥ v`, if `W` is connected by links `d_L ≤ 2v` inside `W`. -/
theorem cls_le_one (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {v u : ℝ} (hvu : v ≤ u) (hu : 0 ≤ u)
    (hconn : ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen
      (fun a b => a ∈ W ∧ b ∈ W ∧ dL Z (surfTri Z) s (Z a) (Z b) ≤ 2 * v) a b) :
    cls Z s (Src.self Z) W oW u ≤ 1 := by
  classical
  unfold cls b0P
  set r := fun a b : {i // SrcRelLe Z s (Src.self Z) W oW u i i} => SrcRelLe Z s (Src.self Z) W oW
      u a b
  haveI : Finite (Quot r) := Finite.of_surjective _ Quot.mk_surjective
  rw [Finite.card_le_one_iff_subsingleton]
  have hrefl : ∀ c (hc : c ∈ W), SrcRelLe Z s (Src.self Z) W oW u ⟨c, hc⟩ ⟨c, hc⟩ := by
    intro c hc
    show (oW c : ℝ) + oW c + dL Z (surfTri Z) s (Z c) (Z c) ≤ 2 * u
    rw [hact c hc, dL_self (c, c, c)]
    linarith
  constructor
  intro x y
  induction x using Quot.ind with | mk a => ?_
  induction y using Quot.ind with | mk b => ?_
  apply Quot.eqvGen_sound
  have key : ∀ c, Relation.ReflTransGen
      (fun a b => a ∈ W ∧ b ∈ W ∧ dL Z (surfTri Z) s (Z a) (Z b) ≤ 2 * v) a.1.1 c →
      ∀ hc : c ∈ W, Relation.EqvGen r a ⟨⟨c, hc⟩, hrefl c hc⟩ := by
    intro c hac
    induction hac with
    | refl => intro hc; exact Relation.EqvGen.refl _
    | tail _ hbc ih =>
      intro hc
      refine (ih hbc.1).trans _ _ _ (Relation.EqvGen.rel _ _ ?_)
      show (oW _ : ℝ) + oW _ + dL Z (surfTri Z) s (Z _) (Z _) ≤ 2 * u
      rw [hact _ hbc.1, hact _ hc]
      linarith [hbc.2.2]
  have := key b.1.1 (hconn _ a.1.2 _ b.1.2) b.1.2
  convert this

end Cls

/-! ### The curvature term -/

section Omega

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {W : Finset (Fin N)} {hW : W.Nonempty}
  {oW : Fin N → NNReal}

/-- The charge `q_j = 6 − z_j` of a vertex. -/
def qR (Z : Fin N → Space) (j : Fin N) : ℝ := 6 - (surfDeg Z j : ℝ)

theorem omegaL_eq (u : ℝ) : omegaL Z s (Src.self Z) W hW oW u =
    π / 3 * ∑ j ∈ Finset.univ.filter (fun j => fW Z s (Src.self Z) W hW oW (Z j) < u), qR Z j := by
  classical
  unfold omegaL qR
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem fW_src (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {j : Fin N} (hj : j ∈ W) :
    fW Z s (Src.self Z) W hW oW (Z j) ≤ 0 := by
  refine (Finset.inf'_le _ hj).trans ?_
  show (oW j : ℝ) + dL Z (surfTri Z) s (Z j) (Z j) ≤ 0
  rw [hact j hj, dL_self (j, j, j)]
  norm_num

open Classical in
/-- The lower end `m_g = min_g f` of the swallowing window of a group. -/
def mG (Z : Fin N → Space) (s : ℝ) (W : Finset (Fin N)) (hW : W.Nonempty)
    (oW : Fin N → NNReal) (g : Finset (Fin N)) : ℝ :=
  if h : g.Nonempty then g.inf' h (fun j => fW Z s (Src.self Z) W hW oW (Z j)) else 0

/-- `A_g = Σ_g |q_j|`. -/
def AG (Z : Fin N → Space) (g : Finset (Fin N)) : ℝ := ∑ j ∈ g, |qR Z j|

theorem AG_nonneg (Z : Fin N → Space) (g : Finset (Fin N)) : 0 ≤ AG Z g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **The partial charge of one group.** If `f` varies by at most `δ` on `g` and `g` has
charge `0`, then the part of `g` below level `u` has charge `≥ −A_g 1_{(m_g, m_g+δ]}(u)`. -/
theorem part_charge {g : Finset (Fin N)} {δ : ℝ}
    (hdiam : ∀ j ∈ g, ∀ k ∈ g, fW Z s (Src.self Z) W hW oW (Z k) ≤ fW Z s (Src.self Z) W hW oW (Z
        j) + δ)
    (hzero : ∑ j ∈ g, qR Z j = 0) (u : ℝ) :
    -(Ioc (mG Z s W hW oW g) (mG Z s W hW oW g + δ)).indicator (fun _ => AG Z g) u ≤
      ∑ j ∈ g.filter (fun j => fW Z s (Src.self Z) W hW oW (Z j) < u), qR Z j := by
  classical
  set f := fun j => fW Z s (Src.self Z) W hW oW (Z j) with hf
  by_cases hin : ∀ j ∈ g, f j < u
  · rw [Finset.filter_true_of_mem hin, hzero]
    simp only [neg_nonpos]
    exact indicator_nonneg (fun _ _ => AG_nonneg Z g) u
  by_cases hout : ∀ j ∈ g, ¬ f j < u
  · rw [Finset.filter_false_of_mem hout, Finset.sum_empty]
    simp only [neg_nonpos]
    exact indicator_nonneg (fun _ _ => AG_nonneg Z g) u
  push Not at hin hout
  obtain ⟨k, hk, hku⟩ := hin
  obtain ⟨j, hj, hju⟩ := hout
  have hne : g.Nonempty := ⟨j, hj⟩
  have hmem : u ∈ Ioc (mG Z s W hW oW g) (mG Z s W hW oW g + δ) := by
    obtain ⟨i, hi, hmi⟩ := Finset.exists_mem_eq_inf' hne f
    have hm : mG Z s W hW oW g = f i := by
      unfold mG; rw [dif_pos hne]; exact hmi
    rw [hm]
    exact ⟨(hmi ▸ Finset.inf'_le f hj).trans_lt hju, hku.trans (hdiam i hi k hk)⟩
  rw [indicator_of_mem hmem]
  calc -AG Z g ≤ -∑ j ∈ g.filter (fun j => f j < u), |qR Z j| := by
        unfold AG
        exact neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ j ∈ g.filter (fun j => f j < u), qR Z j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ => neg_abs_le _

/-- The swallowing error `(π/3) Σ_g A_g 1_{(m_g, m_g+δ]}`. -/
def swErr (Z : Fin N → Space) (s : ℝ) (W : Finset (Fin N)) (hW : W.Nonempty)
    (oW : Fin N → NNReal) (G : Finset (Finset (Fin N))) (δ : ℝ) (u : ℝ) : ℝ :=
  ∑ g ∈ G, (Ioc (mG Z s W hW oW g) (mG Z s W hW oW g + δ)).indicator
    (fun _ => π / 3 * AG Z g) u

/-- **`ω ≥ π/3 − swallowing`.** -/
theorem omega_lower (hact : ∀ a ∈ W, (oW a : ℝ) = 0) (G : Finset (Finset (Fin N))) (δ : ℝ)
    (hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hGW : ∀ g ∈ G, Disjoint g W)
    (hdiam : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, fW Z s (Src.self Z) W hW oW (Z k) ≤ fW Z s (Src.self Z) W
        hW oW (Z j) + δ)
    (hzero : ∀ g ∈ G, ∑ j ∈ g, qR Z j = 0) (hQ : 1 ≤ ∑ j ∈ W, qR Z j) {u : ℝ} (hu : 0 < u)
    (hcover : ∀ j, j ∉ W → fW Z s (Src.self Z) W hW oW (Z j) < u → qR Z j ≠ 0 → ∃ g ∈ G, j ∈ g) :
    π / 3 - swErr Z s W hW oW G δ u ≤ omegaL Z s (Src.self Z) W hW oW u := by
  classical
  rw [omegaL_eq]
  set S := Finset.univ.filter (fun j => fW Z s (Src.self Z) W hW oW (Z j) < u) with hS
  set B := G.biUnion id with hB
  have hWS : W ⊆ S := fun j hj => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (fW_src hact hj).trans_lt hu⟩
  have hBW : Disjoint B W := (Finset.disjoint_biUnion_left G id W).mpr fun g hg => hGW g hg
  -- split `S` into `W`, `S ∩ B`, and the rest
  have hsplit : ∑ j ∈ S, qR Z j = ∑ j ∈ W, qR Z j + ∑ j ∈ S ∩ B, qR Z j +
      ∑ j ∈ (S \ W) \ B, qR Z j := by
    rw [← Finset.sum_sdiff hWS, ← Finset.sum_inter_add_sum_sdiff (S \ W) B]
    have h2 : (S \ W) ∩ B = S ∩ B := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, Finset.disjoint_left.mp hBW h2⟩, h2⟩
    rw [h2]
    ring
  have hrest : ∑ j ∈ (S \ W) \ B, qR Z j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_sdiff, hS, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hq
    obtain ⟨g, hg, hjg⟩ := hcover j hj.1.2 hj.1.1 hq
    exact hj.2 (Finset.mem_biUnion.mpr ⟨g, hg, hjg⟩)
  have hB' : ∑ j ∈ S ∩ B, qR Z j = ∑ g ∈ G, ∑ j ∈ g.filter
      (fun j => fW Z s (Src.self Z) W hW oW (Z j) < u), qR Z j := by
    rw [Finset.inter_comm, hB, Finset.biUnion_inter, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      ext j
      simp [hS]
    · intro g hg g' hg' hne
      exact (hdisj hg hg' hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hpart : -∑ g ∈ G, (Ioc (mG Z s W hW oW g) (mG Z s W hW oW g + δ)).indicator
      (fun _ => AG Z g) u ≤ ∑ j ∈ S ∩ B, qR Z j := by
    rw [hB', ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun g hg => part_charge (hdiam g hg) (hzero g hg) u
  have hsw : swErr Z s W hW oW G δ u = π / 3 * ∑ g ∈ G,
      (Ioc (mG Z s W hW oW g) (mG Z s W hW oW g + δ)).indicator (fun _ => AG Z g) u := by
    unfold swErr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : u ∈ Ioc (mG Z s W hW oW g) (mG Z s W hW oW g + δ)
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [hsw, hsplit, hrest]
  have := pi_pos
  nlinarith

end Omega

/-! ### The dominating function -/

section Dom

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {W : Finset (Fin N)} {hW : W.Nonempty}
  {oW : Fin N → NNReal}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)

/-- The dominating function `d` of the inner sweep. -/
def dIn (Z : Fin N → Space) (s : ℝ) (W : Finset (Fin N)) (hW : W.Nonempty)
    (oW : Fin N → NNReal) (v : ℝ) (G : Finset (Finset (Fin N))) (δ : ℝ) (u : ℝ) : ℝ :=
  (Ioc 0 v).indicator (fun _ => 2 * π * ((W.card : ℝ) - 1)) u + swErr Z s W hW oW G δ u

include hZ hinj hpos hN hs

/-- **Brick (m2).** -/
theorem inner_dom (hact : ∀ a ∈ W, (oW a : ℝ) = 0) {T v δ : ℝ} (hT : 0 ≤ T) (hv : 0 ≤ v)
    (hδ : 0 ≤ δ)
    (hconn : ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen
      (fun a b => a ∈ W ∧ b ∈ W ∧ dL Z (surfTri Z) s (Z a) (Z b) ≤ 2 * v) a b)
    (G : Finset (Finset (Fin N)))
    (hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hGW : ∀ g ∈ G, Disjoint g W)
    (hdiam : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, dL Z (surfTri Z) s (Z j) (Z k) ≤ δ)
    (hzero : ∀ g ∈ G, ∑ j ∈ g, qR Z j = 0) (hQ : 1 ≤ ∑ j ∈ W, qR Z j)
    (hcover : ∀ u ∈ Ioo 0 T, ∀ j, j ∉ W → fW Z s (Src.self Z) W hW oW (Z j) < u → qR Z j ≠ 0 →
      ∃ g ∈ G, j ∈ g) :
    IntervalIntegrable (dIn Z s W hW oW v G δ) volume 0 T ∧
      (∀ u ∈ Icc 0 T, 0 ≤ dIn Z s W hW oW v G δ u) ∧
      ∫ u in (0:ℝ)..T, dIn Z s W hW oW v G δ u ≤
        2 * π * ((W.card : ℝ) - 1) * v + π / 3 * δ * ∑ g ∈ G, AG Z g ∧
      ∀ u ∈ Ioo 0 T, 2 * π * (cls Z s (Src.self Z) W oW u : ℝ) - omegaL Z s (Src.self Z) W hW oW u ≤
        5 * π / 3 + dIn Z s W hW oW v G δ u := by
  have hW1 : (1 : ℝ) ≤ W.card := by exact_mod_cast hW.card_pos
  have hc1 : 0 ≤ 2 * π * ((W.card : ℝ) - 1) := by have := pi_pos; nlinarith
  have hcA : ∀ g, 0 ≤ π / 3 * AG Z g := fun g => by
    have := pi_pos; have := AG_nonneg Z g; positivity
  have hint_sw : IntervalIntegrable (swErr Z s W hW oW G δ) volume 0 T := by
    have : swErr Z s W hW oW G δ = ∑ g ∈ G, (Ioc (mG Z s W hW oW g)
        (mG Z s W hW oW g + δ)).indicator (fun _ => π / 3 * AG Z g) := by
      funext u; unfold swErr; rw [Finset.sum_apply]
    rw [this]
    exact IntervalIntegrable.sum _ fun g _ => ind_integrable _ _ _ _
  have hint1 := ind_integrable 0 v (2 * π * ((W.card : ℝ) - 1)) T
  have hsw0 : ∀ u, 0 ≤ swErr Z s W hW oW G δ u := fun u =>
    Finset.sum_nonneg fun g _ => indicator_nonneg (fun _ _ => hcA g) u
  have hint : IntervalIntegrable (dIn Z s W hW oW v G δ) volume 0 T := by
    have := hint1.add hint_sw
    exact this
  refine ⟨hint, fun u _ => add_nonneg (indicator_nonneg (fun _ _ => hc1) u)
    (hsw0 u), ?_, ?_⟩
  · have e : (fun u => dIn Z s W hW oW v G δ u) = fun u =>
        (Ioc 0 v).indicator (fun _ => 2 * π * ((W.card : ℝ) - 1)) u +
          swErr Z s W hW oW G δ u := rfl
    rw [e, integral_add hint1 hint_sw]
    have h1 := ind_integral_le hv hc1 hT
    have h2 : ∫ u in (0:ℝ)..T, swErr Z s W hW oW G δ u ≤ π / 3 * δ * ∑ g ∈ G, AG Z g := by
      have : (fun u => swErr Z s W hW oW G δ u) = fun u => ∑ g ∈ G, (Ioc (mG Z s W hW oW g)
          (mG Z s W hW oW g + δ)).indicator (fun _ => π / 3 * AG Z g) u := rfl
      rw [this, intervalIntegral.integral_finsetSum fun g _ => ind_integrable _ _ _ _,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      refine (ind_integral_le (by linarith) (hcA g) hT).trans (le_of_eq ?_)
      ring
    linarith
  · intro u hu
    have hdiam' : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g,
        fW Z s (Src.self Z) W hW oW (Z k) ≤ fW Z s (Src.self Z) W hW oW (Z j) + δ := fun g hg j hj
            k hk =>
      (fW_le hZ hinj hpos hN hs (Src.self Z) W hW oW (hZ j) (hZ k)).trans
        (by linarith [hdiam g hg j hj k hk])
    have hom := omega_lower hact G δ hdisj hGW hdiam' hzero hQ hu.1 (hcover u hu)
    have hcl : 2 * π * (cls Z s (Src.self Z) W oW u : ℝ) - 2 * π ≤
        (Ioc 0 v).indicator (fun _ => 2 * π * ((W.card : ℝ) - 1)) u := by
      by_cases huv : u ≤ v
      · rw [indicator_of_mem (show u ∈ Ioc 0 v from ⟨hu.1, huv⟩)]
        have : (cls Z s (Src.self Z) W oW u : ℝ) ≤ W.card := by
            exact_mod_cast cls_le_card Z s W oW u
        nlinarith [pi_pos]
      · rw [indicator_of_notMem (fun h => huv h.2)]
        have : (cls Z s (Src.self Z) W oW u : ℝ) ≤ 1 := by
          exact_mod_cast cls_le_one Z s W oW hact (le_of_not_ge huv) hu.1.le hconn
        nlinarith [pi_pos]
    unfold dIn
    linarith

open Classical in
/-- **Inner sweep, (m1) + (m2) + (m3).** The inner sweep contradiction with the group data
(connectedness of `W′` at scale `2v`, the zero-charge groups `G` of `d_L`-diameter `≤ δ`), the
vertex hypotheses of `rf_contain_v`, and the area lower bound (m4) as hypotheses. -/
theorem inner_sweep_dom (hs1 : s ≤ 0.02) {η ℓ lam R : ℝ} (hη : 0 ≤ η ∧ η ≤ 0.011)
    (hℓ : 20 ≤ ℓ ∧ ℓ ≤ 21) (hlam : 0 < lam) (hR : 17 * lam + 2 ≤ R)
    (hact : ∀ a ∈ W, (oW a : ℝ) = 0)
    -- containment (m3)
    (badV : Fin N → Prop)
    (hgood : ∀ t ∈ surfTri Z, ¬ badV t.1 → triGood s (Z t.1) (Z t.2.1) (Z t.2.2))
    (r : ℝ) (hr : 0 ≤ r)
    (hrad : ∀ t ∈ surfTri Z, badV t.1 → ∀ p ∈ region Z t, angle (Z t.1) p ≤ r)
    {x₀ : Space} (hx₀ : ‖x₀‖ = 1) (hℓπ : ℓ * lam ≤ π / 2)
    (hWx : ∀ a ∈ W, angle x₀ (Z a) ≤ lam) (nU : ℕ)
    (hnU : (Finset.univ.filter (fun v => badV v ∧ ∃ t ∈ surfTri Z, t.1 = v ∧
      ∃ p ∈ region Z t, angle x₀ p < ℓ * lam)).card ≤ nU)
    (hbudget : 2 * r * nU ≤ 0.02 * ℓ * lam)
    -- groups (m2)
    {v δ : ℝ} (hv : 0 ≤ v) (hδ : 0 ≤ δ)
    (hconn : ∀ a ∈ W, ∀ b ∈ W, Relation.ReflTransGen
      (fun a b => a ∈ W ∧ b ∈ W ∧ dL Z (surfTri Z) s (Z a) (Z b) ≤ 2 * v) a b)
    (G : Finset (Finset (Fin N)))
    (hdisj : (G : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hGW : ∀ g ∈ G, Disjoint g W)
    (hdiam : ∀ g ∈ G, ∀ j ∈ g, ∀ k ∈ g, dL Z (surfTri Z) s (Z j) (Z k) ≤ δ)
    (hzero : ∀ g ∈ G, ∑ j ∈ g, qR Z j = 0) (hQ : 1 ≤ ∑ j ∈ W, qR Z j)
    (hcover : ∀ u ∈ Ioo 0 (17 * lam), ∀ j, j ∉ W → fW Z s (Src.self Z) W hW oW (Z j) < u → qR Z j ≠
        0 →
      ∃ g ∈ G, j ∈ g)
    (hnum : 2 * π * ((W.card : ℝ) - 1) * v + π / 3 * δ * ∑ g ∈ G, AG Z g ≤
      (π * exp η + 0.07 + 0.99) * lam)
    -- area (m4)
    (harea : ENNReal.ofReal (lam ^ 2 * (exp (-(2 * η)) *
        (π * (exp (-η) * (17 - 0.01 * ℓ)) ^ 2 - 0.86))) ≤
      ∑ T' ∈ surfTri Z, volume {z | z ∈ Topen s ∧ Ftri Z s (Src.self Z) W hW oW T' z < 17 * lam}) :
    False := by
  obtain ⟨hdi, hd0, hdint, hdom⟩ := inner_dom hZ hinj hpos hN hs hact (by linarith) hv hδ hconn
    G hdisj hGW hdiam hzero hQ hcover
  have hhemi := inner_hemi hZ hinj hpos hN hs (Sr := Src.self Z) (hW := hW) hs1 badV hgood r hr
      hrad hact hx₀ hlam
    hℓ.1 hℓπ hWx nU hnU hbudget
  exact inner_sweep hZ hinj hpos hN hs hη hℓ hlam hR hact hx₀ hhemi hdi hd0
    (hdint.trans hnum) hdom harea

end Dom

end RouteAGL
end RSZ
