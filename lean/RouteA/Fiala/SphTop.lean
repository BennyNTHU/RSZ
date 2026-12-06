import Mathlib
import RouteA.Fiala.Comp
import RouteA.Fiala.Hadwiger

/-!
# Route A, item 8, brick (j1): `χN ≤ b0` on the sphere minus a point

The outer sweep of Lemma RF needs `χ ≤ 1` for a sublevel set that is not contained in a
hemisphere. It does avoid one point `p` (an interior point of the polygon). This file proves the
topological fact behind that bound, for finite families of spherically convex compact sets.

A set on the sphere is given as the sphere trace `Sph C = {‖y‖ = 1} ∩ C` of a convex set `C`
closed under positive scaling (a convex cone). Each member is assumed to lie in some open
hemisphere, and no cone contains `p`.

Proof.
1. *Refinement* (`chiN_refine`, pure combinatorics). Cut every member by the four closed quadrant
   wedges `W_q` around the `p`-axis. The nerve Euler characteristic does not change. For a
   nonempty `S`, every intersection of pieces over `S` lies in `M_S = ⋂_S K`. Charted into the
   hemisphere of one member of `S` all those pieces are planar convex, and their union is `M_S`.
   So `chiN_plane_congr` gives `Φ(S) = (−1)^{|S|+1} [M_S ≠ ∅]`.
2. *A global chart* (`phiC`). With `L` the orthogonal part along `p` identified with `ℂ`,
   `φ y = L y / (|Re L y| + |Im L y| − β⟪p, y⟫)`. For small `β > 0` the denominator is positive
   on the union. `φ` is injective there, and on each wedge it is a projective map, so it sends
   the pieces to compact convex planar sets. Then `chiN_le_b0_plane` applies to the pieces.
3. *Components.* Each member is connected, so its pieces lie in one class, and refining does not
   increase `b0`.

Main result: `chiN_le_b0_punct`.
-/

namespace RSZ
namespace RouteAGL

open Set ChandlerSpec
open scoped RealInnerProductSpace

/-! ### Refinement of a family -/

section Refine

variable {α κ X : Type*} [Fintype α] [Fintype κ] [DecidableEq α] [DecidableEq κ]

omit [Fintype α] [Fintype κ] [DecidableEq κ] in
theorem sum_powerset_psi (c : ℤ) {T : Finset α} (hT : T.Nonempty) :
    ∑ S ∈ T.powerset, (if S.Nonempty then (-1) ^ (S.card + 1) * c else 0) = c := by
  have h : ∀ S : Finset α, (if S.Nonempty then (-1) ^ (S.card + 1) * c else 0) =
      -((-1) ^ S.card * c) + (if S = ∅ then c else 0) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    · simp [hS, hS.ne_empty, pow_succ]
  rw [Finset.sum_congr rfl fun S _ => h S, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card, if_neg hT.ne_empty]
  simp

/-- **Möbius step.** If the full-fiber sums over all nonempty `T ⊆ S` equal `c`, then
`Φ(T) = (−1)^{|T|+1} c` for nonempty `T ⊆ S`. -/
theorem Phi_of_const (G : α × κ → Set X) (S : Finset α) (c : ℤ)
    (h : ∀ T ⊆ S, T.Nonempty → chiF G (T ×ˢ Finset.univ) = c) :
    ∀ T ⊆ S, PhiN G T = if T.Nonempty then (-1) ^ (T.card + 1) * c else 0 := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hTS
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp [PhiN_empty]
    have h1 := chiF_eq_sum_Phi G T
    rw [h T hTS hT, ← Finset.sum_erase_add _ _ (Finset.mem_powerset_self T)] at h1
    have h2 := sum_powerset_psi c hT
    rw [← Finset.sum_erase_add _ _ (Finset.mem_powerset_self T)] at h2
    have h3 : ∑ S' ∈ T.powerset.erase T, PhiN G S' =
        ∑ S' ∈ T.powerset.erase T,
          (if S'.Nonempty then (-1) ^ (S'.card + 1) * c else 0) := by
      refine Finset.sum_congr rfl fun S' hS' => ?_
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hS'
      have hsub' := Finset.mem_powerset.mp hsub
      exact ih S' (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hne⟩) (hsub'.trans hTS)
    rw [h3] at h1
    linarith

open Classical in
/-- **Refinement keeps `χN`.** Let `K'` refine `K` (`K' (i, k) ⊆ K i`). Suppose that for every
nonempty `S`, the pieces cut down to `M_S = ⋂_S K` have full-fiber sums `[M_S ≠ ∅]` over every
nonempty `T ⊆ S`. Then `χN K' = χN K`. -/
theorem chiN_refine (K : α → Set X) (K' : α × κ → Set X) (hsub : ∀ i, K' i ⊆ K i.1)
    (hc : ∀ S : Finset α, S.Nonempty → ∀ T ⊆ S, T.Nonempty →
      chiF (fun i => K' i ∩ interJ K S) (T ×ˢ Finset.univ) =
        if (interJ K S).Nonempty then 1 else 0) :
    chiN K' = chiN K := by
  rw [chiN_eq_sum_Phi, Finset.powerset_univ,
    ← Finset.sum_filter_add_sum_filter_not _ Finset.Nonempty]
  have h0 : ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => ¬ S.Nonempty),
      PhiN K' S = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hS).2, PhiN_empty]
  rw [h0, add_zero]
  unfold chiN
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSn := (Finset.mem_filter.mp hS).2
  rw [Phi_restrictJ K' (D := interJ K S), Phi_of_const _ S _ (hc S hSn) S subset_rfl,
    if_pos hSn]
  intro J _ hJS x hx
  simp only [interJ, mem_iInter] at hx ⊢
  intro i hi
  rw [← hJS] at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact hsub j (hx j hj)

end Refine

open Classical in
theorem chiN_unit {X : Type*} (M : Set X) :
    chiN (fun _ : Unit => M) = if M.Nonempty then 1 else 0 := by
  unfold chiN
  rw [show (Finset.univ : Finset (Finset Unit)).filter Finset.Nonempty = {Finset.univ} by
    decide]
  have h : interJ (fun _ : Unit => M) Finset.univ = M := by
    ext x
    simp only [interJ, Finset.mem_univ, iInter_const]
  rw [Finset.sum_singleton, h, Finset.card_univ, Fintype.card_unit]
  norm_num

/-! ### Sphere traces of convex cones -/

/-- The sphere trace of a set. -/
def Sph (C : Set Space) : Set Space := {y | ‖y‖ = 1 ∧ y ∈ C}

/-- Closed under positive scaling. -/
def PosCone (C : Set Space) : Prop := ∀ x ∈ C, ∀ t : ℝ, 0 < t → t • x ∈ C

theorem combo_linear {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (B : E →ₗ[ℝ] F) : Combo B := fun p q a b _ => by
  simp [map_add, map_smul]

/-- **Projective images of sphere traces are convex.** -/
theorem convex_proj_sph {F : Type*} [AddCommGroup F] [Module ℝ F] (B : Space →ₗ[ℝ] F)
    (ℓ : Space →ₗ[ℝ] ℝ) {C : Set Space} (hC : Convex ℝ C) (hcone : PosCone C)
    (hpos : ∀ y ∈ Sph C, 0 < ℓ y) :
    Convex ℝ ((fun y => (ℓ y)⁻¹ • B y) '' Sph C) := by
  have heq : (fun y => (ℓ y)⁻¹ • B y) '' Sph C =
      (fun y => (ℓ y)⁻¹ • B y) '' (C ∩ {x | 0 < ℓ x}) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, ⟨hy.2, hpos y hy⟩, rfl⟩
    · rintro ⟨x, ⟨hxC, hx⟩, rfl⟩
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      refine ⟨‖x‖⁻¹ • x, ⟨norm_smul_inv_norm hx0, hcone x hxC _ (inv_pos.mpr hn)⟩, ?_⟩
      simp only [map_smul, smul_eq_mul, smul_smul, mul_inv, inv_inv]
      congr 1
      field_simp
  rw [heq]
  refine convex_proj_image (combo_linear B) (combo_linear ℓ)
    (hC.inter (convex_halfSpace_gt ℓ.isLinear 0)) fun z hz => hz.2

theorem sph_inter (A B : Set Space) : Sph (A ∩ B) = Sph A ∩ B := by
  ext y
  simp only [Sph, mem_setOf_eq, mem_inter_iff]
  tauto

theorem posCone_inter {A B : Set Space} (hA : PosCone A) (hB : PosCone B) : PosCone (A ∩ B) :=
  fun x hx t ht => ⟨hA x hx.1 t ht, hB x hx.2 t ht⟩

theorem isClosed_sph_inter {A B : Set Space} (hA : IsCompact (Sph A)) (hB : IsClosed B) :
    IsClosed (Sph (A ∩ B)) := by
  rw [sph_inter]
  exact hA.isClosed.inter hB

theorem continuousOn_gnom {v : Space} (hv : ‖v‖ = 1) : ContinuousOn (gnom v hv) (Hemi v) := by
  have h : ContinuousOn (fun y : Space => (⟪v, y⟫)⁻¹ • y) (Hemi v) :=
    ContinuousOn.smul (ContinuousOn.inv₀ (continuous_const.inner continuous_id).continuousOn
      fun y (hy : y ∈ Hemi v) => hy.2.ne') continuousOn_id
  exact (continuous_gL v hv).comp_continuousOn h

theorem gnom_eq_proj {v : Space} (hv : ‖v‖ = 1) :
    gnom v hv = fun y => (innerₛₗ ℝ v y)⁻¹ • gL v hv y := by
  funext y
  simp [gnom, map_smul]

/-- A spherically convex set in an open hemisphere is connected. -/
theorem isPreconnected_sph {C : Set Space} (hC : Convex ℝ C) (hcone : PosCone C) {v : Space}
    (hv : ∀ y ∈ Sph C, 0 < ⟪v, y⟫) : IsPreconnected (Sph C) := by
  have heq : Sph C = (fun x => ‖x‖⁻¹ • x) '' (C ∩ {x | 0 < ⟪v, x⟫}) := by
    ext y
    constructor
    · intro hy
      exact ⟨y, ⟨hy.2, hv y hy⟩, by simp only [hy.1, inv_one, one_smul]⟩
    · rintro ⟨x, ⟨hxC, hx⟩, rfl⟩
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      exact ⟨norm_smul_inv_norm hx0, hcone x hxC _ (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  rw [heq]
  refine (hC.inter (convex_halfSpace_gt (innerₛₗ ℝ v).isLinear 0)).isPreconnected.image _ ?_
  refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn fun x hx => ?_)
    continuousOn_id
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  exact norm_ne_zero_iff.mpr hx0

/-! ### Quadrant wedges around the `p`-axis -/

section Wedge

variable (p : Space) (hp : ‖p‖ = 1)

theorem gL_self : gL p hp p = 0 := by
  have h : perpL p hp p = 0 := by
    ext1
    simp [perpL, hp]
  simp only [gL, LinearMap.comp_apply, h, map_zero]

theorem eq_of_gL_zero {y : Space} (h : gL p hp y = 0) : y = ⟪p, y⟫ • p :=
  gL_inj p (by rw [inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring)
    (by rw [h, map_smul, gL_self, smul_zero])

/-- `±1`. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

theorem abs_eq_sgnB {b : Bool} {x : ℝ} (h : 0 ≤ sgnB b * x) : |x| = sgnB b * x := by
  cases b
  · simp only [sgnB, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_nonneg] at h ⊢
    exact abs_of_nonpos h
  · simp only [sgnB, ↓reduceIte, one_mul] at h ⊢
    exact abs_of_nonneg h

theorem sgnB_decide (x : ℝ) : 0 ≤ sgnB (decide (0 ≤ x)) * x := by
  by_cases h : 0 ≤ x
  · simp [sgnB, h]
  · simp only [sgnB, h, decide_false, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
      neg_nonneg]
    linarith

/-- The first wedge functional. -/
noncomputable def fq1 (q : Bool × Bool) : Space →ₗ[ℝ] ℝ := sgnB q.1 • (Complex.reLm ∘ₗ gL p hp)

/-- The second wedge functional. -/
noncomputable def fq2 (q : Bool × Bool) : Space →ₗ[ℝ] ℝ := sgnB q.2 • (Complex.imLm ∘ₗ gL p hp)

theorem fq1_apply (q : Bool × Bool) (y : Space) : fq1 p hp q y = sgnB q.1 * (gL p hp y).re := by
  simp [fq1]

theorem fq2_apply (q : Bool × Bool) (y : Space) : fq2 p hp q y = sgnB q.2 * (gL p hp y).im := by
  simp [fq2]

/-- The closed quadrant wedge `q` around the `p`-axis. -/
def Wq (q : Bool × Bool) : Set Space := {y | 0 ≤ fq1 p hp q y ∧ 0 ≤ fq2 p hp q y}

/-- The wedge containing `y`. -/
noncomputable def qOf (y : Space) : Bool × Bool :=
  (decide (0 ≤ (gL p hp y).re), decide (0 ≤ (gL p hp y).im))

theorem mem_Wq_qOf (y : Space) : y ∈ Wq p hp (qOf p hp y) := by
  simp only [Wq, mem_setOf_eq, fq1_apply, fq2_apply, qOf]
  exact ⟨sgnB_decide _, sgnB_decide _⟩

theorem convex_Wq (q : Bool × Bool) : Convex ℝ (Wq p hp q) :=
  (convex_halfSpace_ge (fq1 p hp q).isLinear 0).inter
    (convex_halfSpace_ge (fq2 p hp q).isLinear 0)

theorem posCone_Wq (q : Bool × Bool) : PosCone (Wq p hp q) := by
  intro x hx t ht
  simp only [Wq, mem_setOf_eq, map_smul, smul_eq_mul] at hx ⊢
  exact ⟨mul_nonneg ht.le hx.1, mul_nonneg ht.le hx.2⟩

theorem isClosed_Wq (q : Bool × Bool) : IsClosed (Wq p hp q) :=
  show IsClosed ({y | 0 ≤ fq1 p hp q y} ∩ {y | 0 ≤ fq2 p hp q y}) from
    (isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)).inter
      (isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _))

/-! ### The global chart -/

/-- The denominator `|Re L y| + |Im L y| − β⟪p, y⟫`. -/
noncomputable def ellC (β : ℝ) (y : Space) : ℝ :=
  |(gL p hp y).re| + |(gL p hp y).im| - β * ⟪p, y⟫

/-- **The global chart** `φ y = L y / ℓ y`. -/
noncomputable def phiC (β : ℝ) (y : Space) : ℂ := (ellC p hp β y)⁻¹ • gL p hp y

theorem continuous_ellC (β : ℝ) : Continuous (ellC p hp β) := by
  have hL := continuous_gL p hp
  exact ((Complex.continuous_re.comp hL).abs.add (Complex.continuous_im.comp hL).abs).sub
    (continuous_const.mul (continuous_const.inner continuous_id))

theorem continuousOn_phiC (β : ℝ) :
    ContinuousOn (phiC p hp β) {y | ‖y‖ = 1 ∧ 0 < ellC p hp β y} :=
  ContinuousOn.smul (ContinuousOn.inv₀ (continuous_ellC p hp β).continuousOn
    fun _ hy => hy.2.ne') (continuous_gL p hp).continuousOn

theorem phiC_key (β : ℝ) {y : Space} (ha : 0 < ellC p hp β y) :
    |(phiC p hp β y).re| + |(phiC p hp β y).im| = 1 + β * ⟪p, (ellC p hp β y)⁻¹ • y⟫ := by
  have ha' := ha
  simp only [phiC, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, abs_mul, abs_inv, abs_of_pos ha,
    inner_smul_right]
  unfold ellC at ha' ⊢
  field_simp
  ring

/-- **The chart is injective** where the denominator is positive. -/
theorem injOn_phiC {β : ℝ} (hβ : 0 < β) :
    InjOn (phiC p hp β) {y | ‖y‖ = 1 ∧ 0 < ellC p hp β y} := by
  rintro y ⟨hy1, ha⟩ y' ⟨hy1', ha'⟩ h
  set a := ellC p hp β y with had
  set a' := ellC p hp β y' with had'
  have hw : ⟪p, a⁻¹ • y⟫ = ⟪p, a'⁻¹ • y'⟫ := by
    have h1 := phiC_key p hp β ha
    have h2 := phiC_key p hp β ha'
    rw [h] at h1
    have := h1.symm.trans h2
    exact mul_left_cancel₀ hβ.ne' (by linarith)
  have hL : gL p hp (a⁻¹ • y) = gL p hp (a'⁻¹ • y') := by
    rw [map_smul, map_smul]
    exact h
  have hww := gL_inj p hw hL
  have hn : a⁻¹ = a'⁻¹ := by
    have := congrArg norm hww
    rwa [norm_smul, norm_smul, hy1, hy1', mul_one, mul_one, Real.norm_of_nonneg (inv_pos.2 ha).le,
      Real.norm_of_nonneg (inv_pos.2 ha').le] at this
  have haa : a = a' := inv_injective hn
  calc y = a • (a⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    _ = a' • (a'⁻¹ • y') := by rw [hww, haa]
    _ = y' := by rw [smul_smul, mul_inv_cancel₀ ha'.ne', one_smul]

/-- On the wedge `q` the denominator is a linear functional. -/
noncomputable def ellq (β : ℝ) (q : Bool × Bool) : Space →ₗ[ℝ] ℝ :=
  fq1 p hp q + fq2 p hp q - β • innerₛₗ ℝ p

theorem ellC_eq_ellq (β : ℝ) {q : Bool × Bool} {y : Space} (hy : y ∈ Wq p hp q) :
    ellC p hp β y = ellq p hp β q y := by
  simp only [Wq, mem_setOf_eq, fq1_apply, fq2_apply] at hy
  simp only [ellC, ellq, LinearMap.sub_apply, LinearMap.add_apply, fq1_apply, fq2_apply,
    LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul, abs_eq_sgnB hy.1, abs_eq_sgnB hy.2]

end Wedge

/-! ### The three steps -/

section Punct

variable {ι : Type*} [Fintype ι] (C : ι → Set Space) (hconv : ∀ i, Convex ℝ (C i))
  (hcone : ∀ i, PosCone (C i)) (hcpt : ∀ i, IsCompact (Sph (C i)))
  (hhemi : ∀ i, ∃ v : Space, ‖v‖ = 1 ∧ ∀ y ∈ Sph (C i), 0 < ⟪v, y⟫)
  {p : Space} (hp : ‖p‖ = 1)

include hconv hcone hcpt hhemi in
/-- **Step 1: cutting by the wedges keeps `χN`.** -/
theorem chiN_wedge_refine :
    chiN (fun i : ι × (Bool × Bool) => Sph (C i.1 ∩ Wq p hp i.2)) =
      chiN (fun i => Sph (C i)) := by
  classical
  refine chiN_refine _ _ (fun i y hy => ⟨hy.1, hy.2.1⟩) ?_
  intro S hS T hTS hT
  obtain ⟨j0, hj0⟩ := hS
  obtain ⟨v, hv, hvpos⟩ := hhemi j0
  set M := interJ (fun i => Sph (C i)) S with hMd
  set Cs := ⋂ k ∈ S, C k with hCs
  have hM : M = Sph Cs := by
    ext y
    simp only [hMd, hCs, interJ, Sph, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨(h j0 hj0).1, fun k hk => (h k hk).2⟩
    · intro h k hk
      exact ⟨h.1, h.2 k hk⟩
  have hCsv : Convex ℝ Cs := convex_iInter₂ fun k _ => hconv k
  have hCsc : PosCone Cs := by
    intro x hx t ht
    simp only [hCs, mem_iInter] at hx ⊢
    exact fun k hk => hcone k x (hx k hk) t ht
  have hMj0 : M ⊆ Sph (C j0) := by
    intro y hy
    simp only [hMd, interJ, mem_iInter] at hy
    exact hy j0 hj0
  have hMhemi : M ⊆ Hemi v := fun y hy => ⟨(hMj0 hy).1, hvpos y (hMj0 hy)⟩
  have hMcl : IsClosed M := isClosed_biInter fun k _ => (hcpt k).isClosed
  have hMc : IsCompact M := (hcpt j0).of_isClosed_subset hMcl hMj0
  rw [chiF_eq_chiN_subtype, ← chiN_unit M]
  set G : (T ×ˢ (Finset.univ : Finset (Bool × Bool))) → Set Space :=
    fun x => Sph (C x.1.1 ∩ Wq p hp x.1.2) ∩ M with hGd
  have hGsub : ∀ x, G x ⊆ Hemi v := fun x => inter_subset_right.trans hMhemi
  have hGeq : ∀ x, G x = Sph ((C x.1.1 ∩ Wq p hp x.1.2) ∩ Cs) := by
    intro x
    rw [hGd, hM]
    ext y
    simp only [Sph, mem_setOf_eq, mem_inter_iff]
    tauto
  change chiN G = _
  rw [← chiN_image G (gnom v hv) (injOn_gnom v hv) hGsub,
    ← chiN_image (fun _ : Unit => M) (gnom v hv) (injOn_gnom v hv) fun _ => hMhemi]
  refine chiN_plane_congr _ _ (fun x => ?_) (fun x => ?_) (fun _ => ?_) (fun _ => ?_) ?_
  · have hcl : IsClosed (G x) :=
      (isClosed_sph_inter (hcpt x.1.1) (isClosed_Wq p hp x.1.2)).inter hMcl
    exact (hMc.of_isClosed_subset hcl inter_subset_right).image_of_continuousOn
      ((continuousOn_gnom hv).mono (hGsub x))
  · rw [hGeq x, gnom_eq_proj hv]
    refine convex_proj_sph _ _ (((hconv _).inter (convex_Wq p hp _)).inter hCsv)
      (posCone_inter (posCone_inter (hcone _) (posCone_Wq p hp _)) hCsc) fun y hy => ?_
    rw [← hGeq x] at hy
    exact (hGsub x hy).2
  · exact hMc.image_of_continuousOn ((continuousOn_gnom hv).mono hMhemi)
  · rw [hM, gnom_eq_proj hv]
    exact convex_proj_sph _ _ hCsv hCsc fun y hy => (hMhemi (hM ▸ hy)).2
  · rw [← image_iUnion, ← image_iUnion]
    congr 1
    ext y
    simp only [mem_iUnion, exists_const]
    constructor
    · rintro ⟨x, hx⟩
      exact hx.2
    · intro hy
      obtain ⟨j, hj⟩ := hT
      have hyj : y ∈ Sph (C j) := by
        simp only [hMd, interJ, mem_iInter] at hy
        exact hy j (hTS hj)
      refine ⟨⟨(j, qOf p hp y), Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩⟩, ?_, hy⟩
      exact ⟨hyj.1, hyj.2, mem_Wq_qOf p hp y⟩

include hcpt in
/-- A positive `β` below the angular part on the union, when no cone contains `p`. -/
theorem exists_beta (hpC : ∀ i, p ∉ C i) : ∃ β > 0, ∀ i, ∀ y ∈ Sph (C i),
    β * ⟪p, y⟫ < |(gL p hp y).re| + |(gL p hp y).im| := by
  set U := ⋃ i, Sph (C i) with hUd
  have hU : IsCompact U := isCompact_iUnion hcpt
  set Gf : Space → ℝ := fun y => |(gL p hp y).re| + |(gL p hp y).im| + max 0 (-⟪p, y⟫)
  have hL := continuous_gL p hp
  have hGc : Continuous Gf :=
    ((Complex.continuous_re.comp hL).abs.add (Complex.continuous_im.comp hL).abs).add
      (continuous_const.max (continuous_const.inner continuous_id).neg)
  have hpos : ∀ y ∈ U, 0 < Gf y := by
    intro y hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 := abs_nonneg (gL p hp y).re
    have h2 := abs_nonneg (gL p hp y).im
    have h3 : 0 ≤ max 0 (-⟪p, y⟫) := le_max_left _ _
    have hre : (gL p hp y).re = 0 := abs_eq_zero.mp (by simp only [Gf] at hle; linarith)
    have him : (gL p hp y).im = 0 := abs_eq_zero.mp (by simp only [Gf] at hle; linarith)
    have hnn : 0 ≤ ⟪p, y⟫ := by
      have : max 0 (-⟪p, y⟫) = 0 := by simp only [Gf] at hle; linarith
      have := le_max_right 0 (-⟪p, y⟫)
      linarith
    have hy0 := eq_of_gL_zero p hp (Complex.ext hre him)
    have hn := congrArg norm hy0
    rw [norm_smul, hp, mul_one, hyi.1, Real.norm_of_nonneg hnn] at hn
    rw [← hn, one_smul] at hy0
    exact hpC i (hy0 ▸ hyi.2)
  by_cases hUe : U.Nonempty
  · obtain ⟨y0, hy0, hmin⟩ := hU.exists_isMinOn hUe hGc.continuousOn
    have hm := hpos y0 hy0
    refine ⟨Gf y0 / 2, by linarith, fun i y hy => ?_⟩
    have hyU : y ∈ U := mem_iUnion.mpr ⟨i, hy⟩
    have hmy : Gf y0 ≤ Gf y := hmin hyU
    rcases lt_or_ge ⟪p, y⟫ 0 with hneg | hnn
    · have : Gf y0 / 2 * ⟪p, y⟫ < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
      linarith [abs_nonneg (gL p hp y).re, abs_nonneg (gL p hp y).im]
    · have hle1 : ⟪p, y⟫ ≤ 1 := by
        have := real_inner_le_norm p y
        rwa [hp, hy.1, mul_one] at this
      have hGy : Gf y = |(gL p hp y).re| + |(gL p hp y).im| := by
        simp only [Gf, max_eq_left (neg_nonpos.mpr hnn), add_zero]
      have : Gf y0 / 2 * ⟪p, y⟫ ≤ Gf y0 / 2 := by
        have := mul_le_mul_of_nonneg_left hle1 (by linarith : (0 : ℝ) ≤ Gf y0 / 2)
        linarith
      linarith
  · exact ⟨1, one_pos, fun i y hy => absurd ⟨y, mem_iUnion.mpr ⟨i, hy⟩⟩ hUe⟩

include hconv hcone hcpt in
/-- **Step 2: the pieces satisfy `χN ≤ b0`**, through the global chart. -/
theorem chiN_le_b0_wedges (hpC : ∀ i, p ∉ C i) :
    chiN (fun i : ι × (Bool × Bool) => Sph (C i.1 ∩ Wq p hp i.2)) ≤
      b0 (fun i : ι × (Bool × Bool) => Sph (C i.1 ∩ Wq p hp i.2)) := by
  obtain ⟨β, hβ, hβU⟩ := exists_beta C hcpt hp hpC
  set K' := fun i : ι × (Bool × Bool) => Sph (C i.1 ∩ Wq p hp i.2) with hK'd
  set Sd := {y : Space | ‖y‖ = 1 ∧ 0 < ellC p hp β y}
  have hsub : ∀ i, K' i ⊆ Sd := by
    intro i y hy
    refine ⟨hy.1, ?_⟩
    have := hβU i.1 y ⟨hy.1, hy.2.1⟩
    simp only [ellC]
    linarith
  rw [← chiN_image K' (phiC p hp β) (injOn_phiC p hp hβ) hsub,
    ← b0_image K' (phiC p hp β) (injOn_phiC p hp hβ) hsub]
  refine chiN_le_b0_plane _ (fun i => ?_) (fun i => ?_)
  · exact ((hcpt i.1).of_isClosed_subset (isClosed_sph_inter (hcpt i.1) (isClosed_Wq p hp i.2))
      fun y hy => ⟨hy.1, hy.2.1⟩).image_of_continuousOn ((continuousOn_phiC p hp β).mono (hsub i))
  · have heq : phiC p hp β '' K' i =
        (fun y => (ellq p hp β i.2 y)⁻¹ • gL p hp y) '' K' i := by
      refine image_congr fun y hy => ?_
      simp only [phiC, ellC_eq_ellq p hp β hy.2.2]
    rw [heq]
    refine convex_proj_sph _ _ ((hconv _).inter (convex_Wq p hp _))
      (posCone_inter (hcone _) (posCone_Wq p hp _)) fun y hy => ?_
    rw [← ellC_eq_ellq p hp β hy.2.2]
    exact (hsub i hy).2

include hconv hcone hcpt hhemi in
/-- **Step 3: refining by the wedges does not increase `b0`.** Each member is connected, so all
its pieces lie in one class. -/
theorem b0_wedge_le :
    b0 (fun i : ι × (Bool × Bool) => Sph (C i.1 ∩ Wq p hp i.2)) ≤ b0 (fun i => Sph (C i)) := by
  classical
  set K := fun i => Sph (C i) with hKd
  set K' := fun i : ι × (Bool × Bool) => Sph (C i.1 ∩ Wq p hp i.2) with hK'd
  rw [b0_eq_card, b0_eq_card]
  have hsub : ∀ j, K' j ⊆ K j.1 := fun j y hy => ⟨hy.1, hy.2.1⟩
  have hmem : ∀ i y, y ∈ K i → y ∈ K' (i, qOf p hp y) :=
    fun i y hy => ⟨hy.1, hy.2, mem_Wq_qOf p hp y⟩
  have hclosed : ∀ j, IsClosed (K' j) :=
    fun j => isClosed_sph_inter (hcpt j.1) (isClosed_Wq p hp j.2)
  have hconn : ∀ i, IsPreconnected (K i) := by
    intro i
    obtain ⟨v, -, hv⟩ := hhemi i
    exact isPreconnected_sph (hconv i) (hcone i) hv
  have hcov : ∀ i, K i ⊆ ⋃ j, K' j := fun i y hy => mem_iUnion.mpr ⟨_, hmem i y hy⟩
  have hsame : ∀ a b : {j // (K' j ∩ K' j).Nonempty}, a.1.1 = b.1.1 →
      Quot.mk (MRel K') a = Quot.mk (MRel K') b := by
    intro a b hab
    obtain ⟨x, hx, -⟩ := a.2
    obtain ⟨y, hy, -⟩ := b.2
    exact cls_eq_of_connected K' hclosed (hconn a.1.1) (hcov a.1.1) a b ⟨x, hx, hsub _ hx⟩
      ⟨y, hy, hab ▸ hsub _ hy⟩
  have hrep : ∀ i : {i // (K i ∩ K i).Nonempty}, ∃ a : {j // (K' j ∩ K' j).Nonempty},
      a.1.1 = i.1 := by
    intro i
    obtain ⟨y, hy, -⟩ := i.2
    exact ⟨⟨(i.1, qOf p hp y), y, hmem _ _ hy, hmem _ _ hy⟩, rfl⟩
  choose rep hrep using hrep
  let f : Quot (MRel K) → Quot (MRel K') := Quot.lift (fun i => Quot.mk _ (rep i)) (by
    rintro i j ⟨y, hyi, hyj⟩
    have ha : (K' (i.1, qOf p hp y) ∩ K' (i.1, qOf p hp y)).Nonempty :=
      ⟨y, hmem _ _ hyi, hmem _ _ hyi⟩
    have hb : (K' (j.1, qOf p hp y) ∩ K' (j.1, qOf p hp y)).Nonempty :=
      ⟨y, hmem _ _ hyj, hmem _ _ hyj⟩
    calc Quot.mk (MRel K') (rep i) = Quot.mk (MRel K') ⟨_, ha⟩ := hsame _ _ (hrep i)
      _ = Quot.mk (MRel K') ⟨_, hb⟩ := Quot.sound ⟨y, hmem _ _ hyi, hmem _ _ hyj⟩
      _ = Quot.mk (MRel K') (rep j) := hsame _ _ (hrep j).symm)
  have hf : Function.Surjective f := by
    rintro ⟨a⟩
    obtain ⟨y, hy, -⟩ := a.2
    exact ⟨Quot.mk _ ⟨a.1.1, y, hsub _ hy, hsub _ hy⟩, hsame _ _ (hrep _)⟩
  exact Nat.card_le_card_of_surjective f hf

include hconv hcone hcpt hhemi hp in
/-- **`χN ≤ b0` on the sphere minus a point.** Let `C i` be convex cones whose sphere traces
are compact and each lie in an open hemisphere, and suppose no `C i` contains the unit vector
`p`. Then the sphere traces satisfy `χN ≤ b0`. -/
theorem chiN_le_b0_punct (hpC : ∀ i, p ∉ C i) :
    chiN (fun i => Sph (C i)) ≤ b0 (fun i => Sph (C i)) := by
  rw [← chiN_wedge_refine C hconv hcone hcpt hhemi hp]
  calc _ ≤ (b0 (fun i : ι × (Bool × Bool) => Sph (C i.1 ∩ Wq p hp i.2)) : ℤ) :=
        chiN_le_b0_wedges C hconv hcone hcpt hp hpC
    _ ≤ _ := by exact_mod_cast b0_wedge_le C hconv hcone hcpt hhemi hp

end Punct

/-! ### Radial images of convex compact sets -/

section Radial

/-- The open cone over `D`. -/
def posHull (D : Set Space) : Set Space := {x | ∃ t : ℝ, 0 < t ∧ ∃ d ∈ D, x = t • d}

theorem convex_posHull {D : Set Space} (hD : Convex ℝ D) : Convex ℝ (posHull D) := by
  rintro x ⟨t, ht, d, hd, rfl⟩ y ⟨s, hs, e, he, rfl⟩ a b ha hb hab
  have hc : 0 < a * t + b * s := by
    rcases ha.lt_or_eq with ha' | ha'
    · have := mul_pos ha' ht
      have := mul_nonneg hb hs.le
      linarith
    · subst ha'
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hs
  have e1 : (a * t + b * s) * (a * t / (a * t + b * s)) = a * t := by field_simp
  have e2 : (a * t + b * s) * (b * s / (a * t + b * s)) = b * s := by field_simp
  refine ⟨a * t + b * s, hc, (a * t / (a * t + b * s)) • d + (b * s / (a * t + b * s)) • e,
    hD hd he (div_nonneg (mul_nonneg ha ht.le) hc.le) (div_nonneg (mul_nonneg hb hs.le) hc.le)
      (by field_simp), ?_⟩
  simp only [smul_add, smul_smul, e1, e2]

theorem posCone_posHull {D : Set Space} : PosCone (posHull D) := by
  rintro x ⟨t, ht, d, hd, rfl⟩ r hr
  exact ⟨r * t, mul_pos hr ht, d, hd, by rw [smul_smul]⟩

theorem sph_posHull {D : Set Space} (h0 : (0 : Space) ∉ D) :
    Sph (posHull D) = (fun x => ‖x‖⁻¹ • x) '' D := by
  ext y
  constructor
  · rintro ⟨hy1, t, ht, d, hd, rfl⟩
    refine ⟨d, hd, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg ht.le] at hy1
    simp only [eq_inv_of_mul_eq_one_left hy1]
  · rintro ⟨d, hd, rfl⟩
    have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
    exact ⟨norm_smul_inv_norm hd0, ‖d‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hd0), d, hd, rfl⟩

/-- **Separation from the origin**: a compact convex set avoiding `0` lies in an open
half-space `⟪v, ·⟫ > 0` with `v` a unit vector. -/
theorem exists_hemi {D : Set Space} (hD : Convex ℝ D) (hc : IsCompact D) (h0 : (0 : Space) ∉ D) :
    ∃ v : Space, ‖v‖ = 1 ∧ ∀ x ∈ D, 0 < ⟪v, x⟫ := by
  obtain ⟨f, u, w, hf, huw, hf0⟩ := geometric_hahn_banach_compact_closed hD hc
    (convex_singleton 0) isClosed_singleton (disjoint_singleton_right.mpr h0)
  have hw : w < 0 := by simpa using hf0 0 rfl
  set g := (InnerProductSpace.toDual ℝ Space).symm (-f) with hgd
  have hg : ∀ x, ⟪g, x⟫ = -f x := fun x => by
    rw [hgd, InnerProductSpace.toDual_symm_apply]
    rfl
  by_cases hD : D.Nonempty
  · obtain ⟨d, hd⟩ := hD
    have hg0 : g ≠ 0 := by
      intro h
      have := hg d
      rw [h, inner_zero_left] at this
      linarith [hf d hd]
    refine ⟨‖g‖⁻¹ • g, norm_smul_inv_norm hg0, fun x hx => ?_⟩
    rw [real_inner_smul_left, hg]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hg0)) (by linarith [hf x hx])
  · refine ⟨EuclideanSpace.single 0 1, by simp, fun x hx => absurd ⟨x, hx⟩ hD⟩

variable {ι : Type*} [Fintype ι]

/-- **`χN ≤ b0` for radial images on the sphere minus a point.** The members are the radial
projections `x ↦ x / ‖x‖` of compact convex sets `D i` avoiding `0`, and none contains the unit
vector `p`. This is the form used for pieces `ptT '' C = (B / ‖B‖) '' C`. -/
theorem chiN_le_b0_punct_rad (D : ι → Set Space) (hconv : ∀ i, Convex ℝ (D i))
    (hcpt : ∀ i, IsCompact (D i)) (h0 : ∀ i, (0 : Space) ∉ D i) {p : Space} (hp : ‖p‖ = 1)
    (hpD : ∀ i, p ∉ (fun x => ‖x‖⁻¹ • x) '' D i) :
    chiN (fun i => (fun x : Space => ‖x‖⁻¹ • x) '' D i) ≤
      b0 (fun i => (fun x : Space => ‖x‖⁻¹ • x) '' D i) := by
  have hS : ∀ i, Sph (posHull (D i)) = (fun x => ‖x‖⁻¹ • x) '' D i :=
    fun i => sph_posHull (h0 i)
  have hcont : ∀ i, ContinuousOn (fun x : Space => ‖x‖⁻¹ • x) (D i) := fun i =>
    ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn
      fun x hx => norm_ne_zero_iff.mpr fun h => h0 i (h ▸ hx)) continuousOn_id
  have hKc : ∀ i, IsCompact (Sph (posHull (D i))) := by
    intro i
    rw [hS i]
    exact (hcpt i).image_of_continuousOn (hcont i)
  have := chiN_le_b0_punct (fun i => posHull (D i)) (fun i => convex_posHull (hconv i))
    (fun _ => posCone_posHull) hKc
    (fun i => by
      obtain ⟨v, hv, hvpos⟩ := exists_hemi (hconv i) (hcpt i) (h0 i)
      refine ⟨v, hv, ?_⟩
      rintro y ⟨-, t, ht, d, hd, rfl⟩
      rw [inner_smul_right]
      exact mul_pos ht (hvpos d hd))
    hp (fun i hpi => hpD i (by rw [← hS i]; exact ⟨hp, hpi⟩))
  simpa only [hS] using this

end Radial

end RouteAGL
end RSZ
