import Mathlib
import RouteA.Fiala.GlobChi

/-!
# Route A, item 8, brick (h2): the edge groups and `χ_glue ≤ χ_N(𝒦_u)`

For an edge `jk` of `𝒯` with triangles `T₁, T₂`, the group `S = {T₁, T₂}` of the nerve sum is
cut down to the arc `jk`. In the edge parameter `l ∈ [0, 1]` the three families (pieces of
`T₁`, of `T₂`, of both) are compact intervals with the same union
`U = {l : f(φ_jk(l)) ≤ u}`, so `Φ(S) = −χ_N(T₁ ∩ arc)`.

Every point of `U` is solid on at least one side: below the level by continuity, at a level
point by the local cone model and non-tangency (`edge_side`). Hence
`2χ_N ≤ #(level points) + [f(Z j) < u] + [f(Z k) < u]` (`edge_Phi`).

Adding over the edges, with the level points of distinct edges distinct (`arc_unique`),
gives `chiGlue ≤ χN(𝒦_u)` (`chiGlue_le_chiN`).
-/

namespace RSZ
namespace RouteAGL

open Set Filter Topology ChandlerSpec
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

/-! ### Elementary facts -/

theorem sep_symm {ι : Type*} {X : ι → Space} {i j : ι} (h : strictExposedPair X i j) :
    strictExposedPair X j i := by
  obtain ⟨h1, h2, v, hv, hk⟩ := h
  exact ⟨h1.symm, h2.symm, v, hv.symm, fun k hj hi => by rw [← hv]; exact hk k hi hj⟩

theorem crs_nv (a p q : ℂ) : crs a (nv p q) = -dotp a (q - p) := by
  simp only [crs, nv, dotp, Complex.sub_re, Complex.sub_im]; ring

theorem dotp_smul (a w : ℂ) (r : ℝ) : dotp a (r • w) = r * dotp a w := by
  simp only [dotp, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

theorem onL_zE {N : ℕ} (s : ℝ) (T : Fin N × Fin N × Fin N) (j k : Fin N) (l : ℝ) :
    OnL (cornerC s T j, cornerC s T k) (zE s T j k l) := by
  simp only [OnL, cross, zE, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- **One-sidedness from a cone model** `φ(t) = c + ‖a + (t − l) w‖` with `⟨a, w⟩ ≠ 0`. -/
theorem side_of_model {φ : ℝ → ℝ} {l c u : ℝ} {a w : ℂ} (hl : l ∈ Ioo (0 : ℝ) 1)
    (hmod : ∀ᶠ t in 𝓝 l, φ t = c + ‖a + (t - l) • w‖) (ha : ‖a‖ = u - c)
    (hD : dotp a w ≠ 0) :
    RS {t | t ∈ Icc (0 : ℝ) 1 ∧ φ t ≤ u} l ∨ LS {t | t ∈ Icc (0 : ℝ) 1 ∧ φ t ≤ u} l := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmod
  have key : ∀ r : ℝ, r * (2 * dotp a w + r * ‖w‖ ^ 2) ≤ 0 → ‖a + r • w‖ ≤ ‖a‖ := by
    intro r hr
    have h := norm_add_sq_dotp a (r • w)
    rw [dotp_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
    have : ‖a + r • w‖ ^ 2 ≤ ‖a‖ ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  set D := dotp a w with hDd
  set M := ‖w‖ ^ 2 + 1 with hM
  have hMp : 0 < M := by positivity
  have hW : ‖w‖ ^ 2 ≤ M := by linarith
  have inU : ∀ t, t ∈ Icc (0 : ℝ) 1 → dist t l < ε →
      (t - l) * (2 * D + (t - l) * ‖w‖ ^ 2) ≤ 0 → t ∈ {t | t ∈ Icc (0 : ℝ) 1 ∧ φ t ≤ u} := by
    intro t ht hd hr
    refine ⟨ht, ?_⟩
    rw [hball hd]
    linarith [key (t - l) hr]
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · left
    have hq : 0 < -D / M := div_pos (by linarith) hMp
    refine ⟨min (ε / 2) (min (1 - l) (-D / M)),
      lt_min (by linarith) (lt_min (by linarith [hl.2]) hq), fun t ht => ?_⟩
    have hδ1 := min_le_left (ε / 2) (min (1 - l) (-D / M))
    have hδ2 := (min_le_right (ε / 2) _).trans (min_le_left (1 - l) (-D / M))
    have hδ3 := (min_le_right (ε / 2) _).trans (min_le_right (1 - l) (-D / M))
    obtain ⟨h1, h2⟩ := ht
    have hr0 : 0 ≤ t - l := by linarith
    have hrD : (t - l) * ‖w‖ ^ 2 ≤ -D := by
      have : (t - l) * ‖w‖ ^ 2 ≤ (-D / M) * M :=
        mul_le_mul (by linarith) hW (by positivity) hq.le
      rwa [div_mul_cancel₀ _ hMp.ne'] at this
    refine inU t ⟨by linarith [hl.1], by linarith⟩ ?_ (by nlinarith)
    rw [Real.dist_eq, abs_of_nonneg hr0]; linarith
  · right
    have hq : 0 < D / M := div_pos hpos hMp
    refine ⟨min (ε / 2) (min l (D / M)),
      lt_min (by linarith) (lt_min hl.1 hq), fun t ht => ?_⟩
    have hδ1 := min_le_left (ε / 2) (min l (D / M))
    have hδ2 := (min_le_right (ε / 2) _).trans (min_le_left l (D / M))
    have hδ3 := (min_le_right (ε / 2) _).trans (min_le_right l (D / M))
    obtain ⟨h1, h2⟩ := ht
    have hr0 : 0 ≤ l - t := by linarith
    have hrD : (l - t) * ‖w‖ ^ 2 ≤ D := by
      have : (l - t) * ‖w‖ ^ 2 ≤ (D / M) * M :=
        mul_le_mul (by linarith) hW (by positivity) hq.le
      rwa [div_mul_cancel₀ _ hMp.ne'] at this
    refine inU t ⟨by linarith, by linarith [hl.2]⟩ ?_ (by nlinarith)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith

/-- **Below the level** a point is solid on each side that stays in `[0, 1]`. -/
theorem solid_of_lt {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) {u l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) (hlt : φ l < u) :
    (l < 1 → RS {t | t ∈ Icc (0 : ℝ) 1 ∧ φ t ≤ u} l) ∧
      (0 < l → LS {t | t ∈ Icc (0 : ℝ) 1 ∧ φ t ≤ u} l) := by
  have hev : φ ⁻¹' Iio u ∈ 𝓝[Icc 0 1] l := hφ l hl (Iio_mem_nhds hlt)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have inU : ∀ t, t ∈ Icc (0 : ℝ) 1 → |t - l| < ε → t ∈ {t | t ∈ Icc (0 : ℝ) 1 ∧ φ t ≤ u} :=
    fun t ht hd => ⟨ht, le_of_lt (hsub ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hd, ht⟩)⟩
  refine ⟨fun h1 => ⟨min (ε / 2) (1 - l), lt_min (by linarith) (by linarith), fun t ht => ?_⟩,
    fun h0 => ⟨min (ε / 2) l, lt_min (by linarith) h0, fun t ht => ?_⟩⟩
  · have := min_le_left (ε / 2) (1 - l)
    have := min_le_right (ε / 2) (1 - l)
    refine inU t ⟨by linarith [hl.1, ht.1], by linarith [ht.2]⟩ ?_
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  · have := min_le_left (ε / 2) l
    have := min_le_right (ε / 2) l
    refine inU t ⟨by linarith [ht.1], by linarith [hl.2, ht.2]⟩ ?_
    rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]

/-! ### Along one edge -/

section Edge

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty}
    {oW : Fin Sr.M → NNReal} {u : ℝ}

theorem fcl_zE (hs : 0 < s) {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {j k : Fin N}
    (hj : MemT j T) (hk : MemT k T) (l : ℝ) :
    Fcl Z s Sr W hW oW T (zE s T j k l) = fW Z s Sr W hW oW (phiE Z j k l) := by
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hT
  rw [Fcl, ptT_zE hs ⟨h1, h2⟩ hj hk l]

variable (Z s Sr W hW oW u) in
/-- The edge parameters of the pieces of `T` along `jk`. -/
def Ie (T : Fin N × Fin N × Fin N) (j k : Fin N) (i : PI Sr.M s Sr.k u) : Set ℝ :=
  {l | l ∈ Icc (0 : ℝ) 1 ∧ zE s T j k l ∈ piece Z s Sr W hW oW T u i.1}

theorem isCompact_Ie (hs : 0 < s) (T : Fin N × Fin N × Fin N) (j k : Fin N) (i : PI Sr.M s Sr.k u) :
    IsCompact (Ie Z s Sr W hW oW u T j k i) :=
  isCompact_Icc.inter_right ((isCompact_piece hs Sr W hW oW T u i.1).isClosed.preimage
    (continuous_zE s T j k))

theorem convex_Ie (T : Fin N × Fin N × Fin N) (j k : Fin N) (i : PI Sr.M s Sr.k u) :
    Convex ℝ (Ie Z s Sr W hW oW u T j k i) := by
  intro a ha b hb p q hp hq hpq
  refine ⟨convex_Icc 0 1 ha.1 hb.1 hp hq hpq, ?_⟩
  have e : zE s T j k (p • a + q • b) = p • zE s T j k a + q • zE s T j k b := by
    have hq' : q = 1 - p := by linarith
    subst hq'
    simp only [zE, smul_eq_mul]
    module
  rw [e]
  exact convex_piece Sr W hW oW T u i.1 ha.2 hb.2 hp hq hpq

variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

theorem iUnion_Ie {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {j k : Fin N}
    (hj : MemT j T) (hk : MemT k T) :
    ⋃ i, Ie Z s Sr W hW oW u T j k i = {l | l ∈ Icc (0 : ℝ) 1 ∧ fW Z s Sr W hW oW (phiE Z j k l) ≤
        u} :=
        by
  ext l
  simp only [Ie, mem_iUnion, mem_setOf_eq]
  constructor
  · rintro ⟨i, hl, hz⟩
    refine ⟨hl, ?_⟩
    have := (piece_sub hZ hinj hpos hN hs Sr W hW oW hT u i.1 hz).2
    rwa [fcl_zE hs hT hj hk] at this
  · rintro ⟨hl, hf⟩
    have hm : zE s T j k l ∈ ⋃ i : PI Sr.M s Sr.k u, piece Z s Sr W hW oW T u i.1 := by
      rw [iUnion_piece hZ hinj hpos hN hs Sr W hW oW hT u]
      exact ⟨zE_mem hs T j k hl, by rwa [fcl_zE hs hT hj hk]⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact ⟨i, hl, hi⟩

/-- A member of `𝒦_u` cut down to the arc `jk` is the arc image of its edge interval. -/
theorem fib_arc {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z) {j k : Fin N}
    (hj : MemT j T) (hk : MemT k T) (i : PI Sr.M s Sr.k u) :
    Kg Z s Sr W hW oW u (T, i) ∩ phiE Z j k '' Icc 0 1 = phiE Z j k '' Ie Z s Sr W hW oW u T j k
        i := by
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hT
  ext x
  constructor
  · rintro ⟨hx, l, hl, rfl⟩
    obtain ⟨-, z, hz, hzT, -, e⟩ := mem_Kg hZ hinj hpos hN hs hx
    rw [← ptT_zE hs ⟨h1, h2⟩ hj hk l] at e
    have e' := injOn_ptT hZ hinj hpos hN hs hT (zE_mem hs T j k hl) hzT e
    exact ⟨l, ⟨hl, by rw [e']; exact hz⟩, rfl⟩
  · rintro ⟨l, ⟨hl, hz⟩, rfl⟩
    refine ⟨⟨zE s T j k l, ?_, ptT_zE hs ⟨h1, h2⟩ hj hk l⟩, l, hl, rfl⟩
    show zE s T j k l ∈ Cg Z s Sr W hW oW u T i
    simp only [Cg, if_pos hT]
    exact hz

omit hs in
/-- Two different triangles at the edge `jk` meet only on the arc `jk`. -/
theorem inter_arc {j k : Fin N} (hjk : strictExposedPair (genericRescale Z) j k)
    (p q : (Fin N × Fin N × Fin N) × PI Sr.M s Sr.k u) (hp : p.1 ∈ Etri Z j k) (hq : q.1 ∈ Etri Z j
        k)
    (hpq : p.1 ≠ q.1) (hs : 0 < s) :
    Kg Z s Sr W hW oW u p ∩ Kg Z s Sr W hW oW u q ⊆ phiE Z j k '' Icc 0 1 := by
  rintro x ⟨hxp, hxq⟩
  obtain ⟨hT1, hj1, hk1⟩ := mem_Etri.mp hp
  obtain ⟨hT2, hj2, hk2⟩ := mem_Etri.mp hq
  obtain ⟨-, ⟨a1, b1, o1⟩, -⟩ := onTri_of_Kg hZ hinj hpos hN hs (T := p.1) (i := p.2) hxp
  obtain ⟨-, ⟨a2, b2, o2⟩, -⟩ := onTri_of_Kg hZ hinj hpos hN hs (T := q.1) (i := q.2) hxq
  have hne : j ≠ k := hjk.1
  rcases inter_cases hZ hinj hpos hN hT1 hT2 hpq o1 o2 with
    ⟨w, rfl, hw1, hw2⟩ | ⟨i, j', o, l, -, hij, mi1, mj1, mi2, mj2, hl0, hl1, hq3⟩
  · by_cases hwj : w = j
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [phiE_zero hZ, hwj]⟩
    by_cases hwk : w = k
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [phiE_one hZ, hwk]⟩
    exact absurd (eq_of_three hT1 hT2 hne (Ne.symm hwj) (Ne.symm hwk) hj1 hk1 hw1 hj2 hk2 hw2)
      hpq
  · have hx := eq_phiE_of_onTri hq3
    have hi : i = j ∨ i = k := by
      by_contra h
      push Not at h
      exact hpq (eq_of_three hT1 hT2 hne (Ne.symm h.1) (Ne.symm h.2) hj1 hk1 mi1 hj2 hk2 mi2)
    have hj' : j' = j ∨ j' = k := by
      by_contra h
      push Not at h
      exact hpq (eq_of_three hT1 hT2 hne (Ne.symm h.1) (Ne.symm h.2) hj1 hk1 mj1 hj2 hk2 mj2)
    rcases hi with e1 | e1 <;> rcases hj' with e2 | e2
    · exact absurd (e1.trans e2.symm) hij
    · rw [e1, e2] at hx
      exact ⟨l, ⟨hl0.le, hl1.le⟩, hx.symm⟩
    · rw [e1, e2, phiE_swap] at hx
      exact ⟨1 - l, ⟨by linarith, by linarith⟩, hx.symm⟩
    · exact absurd (e1.trans e2.symm) hij

/-- **Level points of an edge are solid on one side.** -/
theorem edge_side {R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s Sr.k R (Dv Z s Sr W hW oW))
    (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) {T : Fin N × Fin N × Fin N} (hT : T ∈ surfTri Z)
    {j k : Fin N} (hj : MemT j T) (hk : MemT k T) (hjk : j ≠ k) {l : ℝ}
    (hl : l ∈ Ioo (0 : ℝ) 1) (hlev : fW Z s Sr W hW oW (phiE Z j k l) = u) :
    RS {t | t ∈ Icc (0 : ℝ) 1 ∧ fW Z s Sr W hW oW (phiE Z j k t) ≤ u} l ∨
      LS {t | t ∈ Icc (0 : ℝ) 1 ∧ fW Z s Sr W hW oW (phiE Z j k t) ≤ u} l := by
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hT
  have hl' : l ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hl
  have hxT := zE_mem hs T j k hl'
  have hxo := zE_not_open hs h1 h2 hj hk hjk hl'
  have hxf : Fcl Z s Sr W hW oW T (zE s T j k l) = u := by rw [fcl_zE hs hT hj hk, hlev]
  obtain ⟨L, -, -, -, g, hg, -, hgn, hmod, -⟩ :=
    edge_data hZ hinj hpos hN hs hT hR hgen hu hxT hxo hxf
  have hU : {t | t ∈ Icc (0 : ℝ) 1 ∧ fW Z s Sr W hW oW (phiE Z j k t) ≤ u} =
      {t | t ∈ Icc (0 : ℝ) 1 ∧ Fcl Z s Sr W hW oW T (zE s T j k t) ≤ u} := by
    ext t; simp only [mem_setOf_eq, fcl_zE hs hT hj hk]
  rw [hU]
  refine side_of_model hl (c := g.2) (a := zE s T j k l - g.1)
    (w := cornerC s T k - cornerC s T j) ?_ hgn ?_
  · have hcont : Tendsto (zE s T j k) (𝓝 l) (𝓝 (zE s T j k l)) :=
      (continuous_zE s T j k).tendsto l
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 l := Icc_mem_nhds hl.1 hl.2
    filter_upwards [hcont.eventually hmod, hI] with t ht htI
    rw [ht (zE_mem hs T j k htI), zE_sub T j k l t, add_sub_right_comm]
  · intro h0
    have hL : (cornerC s T j, cornerC s T k) ∈ Lines s Sr.k R :=
      mem_Lines.mpr ⟨cornerC_LP Sr.k_pos R T j, cornerC_LP Sr.k_pos R T k, cornerC_ne hs h1 h2 hj
          hk hjk⟩
    apply gen_tan hgen hg hgn hL (onL_zE s T j k l)
    rw [nvL, crs_nv, h0, neg_zero]

/-- Interior level points of an edge are edge level points of the glued surface. -/
theorem phiE_mem_edgeX (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) {T : Fin N × Fin N × Fin N}
    (hT : T ∈ surfTri Z) {j k : Fin N} (hj : MemT j T) (hk : MemT k T) (hjk : j ≠ k) {l : ℝ}
    (hl : l ∈ Ioo (0 : ℝ) 1) (hlev : fW Z s Sr W hW oW (phiE Z j k l) = u) :
    phiE Z j k l ∈ edgeX Z s Sr W hW oW u := by
  classical
  obtain ⟨h1, h2, -⟩ := mem_surfTri.mp hT
  have hl' : l ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hl
  have hzT := zE_mem hs T j k hl'
  have hzo := zE_not_open hs h1 h2 hj hk hjk hl'
  have hzf : Fcl Z s Sr W hW oW T (zE s T j k l) = u := by rw [fcl_zE hs hT hj hk, hlev]
  obtain ⟨L, hL, hzL⟩ := exists_edge hs hzT hzo
  have hfix := edge_mem_fixC hZ hinj hpos hN hs hT hu hzT hzf hL hzL
  refine Finset.mem_image.mpr ⟨⟨T, zE s T j k l⟩, ?_, ?_⟩
  · simp only [edgeP, Finset.mem_sigma, EdgeLev, LevT, Finset.mem_filter]
    exact ⟨hT, ⟨hfix, hzT, hzf⟩, hzo⟩
  · simp only [edgePt]
    exact ptT_zE hs ⟨h1, h2⟩ hj hk l

/-- The two triangles at an edge. -/
theorem etri_two {j k : Fin N} (hjk : strictExposedPair (genericRescale Z) j k) :
    ∃ T₁ T₂, T₁ ≠ T₂ ∧ Etri Z j k = {T₁, T₂} ∧ T₁ ∈ surfTri Z ∧ MemT j T₁ ∧ MemT k T₁ ∧
      T₂ ∈ surfTri Z ∧ MemT j T₂ ∧ MemT k T₂ := by
  classical
  obtain ⟨T1, T2, h12, hE⟩ := Finset.card_eq_two.mp (card_Etri hZ hinj hpos hN hjk)
  have m1 : T1 ∈ Etri Z j k := by rw [hE]; simp
  have m2 : T2 ∈ Etri Z j k := by rw [hE]; simp
  obtain ⟨hT1, hj1, hk1⟩ := mem_Etri.mp m1
  obtain ⟨hT2, hj2, hk2⟩ := mem_Etri.mp m2
  exact ⟨T1, T2, h12, hE, hT1, hj1, hk1, hT2, hj2, hk2⟩

open Classical in
/-- **The edge group.** `2Φ(Etri j k) ≥ −(#level points + #ends below)`. -/
theorem edge_Phi {R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s Sr.k R (Dv Z s Sr W hW oW))
    (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) {j k : Fin N}
    (hjk : strictExposedPair (genericRescale Z) j k) :
    -((((edgeX Z s Sr W hW oW u).filter fun x => ∃ l ∈ Ioo (0 : ℝ) 1, x = phiE Z j k l).card : ℤ) +
      (if fW Z s Sr W hW oW (Z j) < u then 1 else 0) + (if fW Z s Sr W hW oW (Z k) < u then 1 else
          0)) ≤
      2 * PhiN (Kg Z s Sr W hW oW u) (Etri Z j k) := by
  obtain ⟨T1, T2, h12, hE, hT1, hj1, hk1, hT2, hj2, hk2⟩ := etri_two hZ hinj hpos hN hs hjk
  obtain ⟨g1, g2, -⟩ := mem_surfTri.mp hT1
  have hne : j ≠ k := hjk.1
  have hS2 : 2 ≤ (Etri Z j k).card := by rw [card_Etri hZ hinj hpos hN hjk]
  rw [Phi_restrict _ hS2 (D := phiE Z j k '' Icc 0 1)
    (fun p q hp hq hpq => inter_arc hZ hinj hpos hN hjk p q hp hq hpq hs), hE, Phi_pair _ h12]
  have hf1 : fibK (fun i => Kg Z s Sr W hW oW u i ∩ phiE Z j k '' Icc 0 1) T1 =
      fun i => phiE Z j k '' Ie Z s Sr W hW oW u T1 j k i :=
    funext fun i => fib_arc hZ hinj hpos hN hs hT1 hj1 hk1 i
  have hf2 : fibK (fun i => Kg Z s Sr W hW oW u i ∩ phiE Z j k '' Icc 0 1) T2 =
      fun i => phiE Z j k '' Ie Z s Sr W hW oW u T2 j k i :=
    funext fun i => fib_arc hZ hinj hpos hN hs hT2 hj2 hk2 i
  have hinjE := phiE_injOn hZ hinj hpos hN hs hT1 hj1 hk1 hne
  have hsub : ∀ T i, Ie Z s Sr W hW oW u T j k i ⊆ Icc 0 1 := fun _ _ _ hl => hl.1
  have hsum : Sum.elim (fun i => phiE Z j k '' Ie Z s Sr W hW oW u T1 j k i)
      (fun i => phiE Z j k '' Ie Z s Sr W hW oW u T2 j k i) =
      fun x => phiE Z j k '' Sum.elim (Ie Z s Sr W hW oW u T1 j k) (Ie Z s Sr W hW oW u T2 j k)
          x := by
    funext x; cases x <;> rfl
  rw [hf1, hf2, hsum, chiN_image _ _ hinjE (fun i => hsub T1 i),
    chiN_image _ _ hinjE (fun i => hsub T2 i),
    chiN_image _ _ hinjE (by rintro (i | i) <;> exact hsub _ i)]
  set U := {l | l ∈ Icc (0 : ℝ) 1 ∧ fW Z s Sr W hW oW (phiE Z j k l) ≤ u} with hUd
  have hU1 := iUnion_Ie hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) (u := u) hT1 hj1 hk1
  have hU2 := iUnion_Ie hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) (u := u) hT2 hj2 hk2
  have hc : ∀ T i, IsCompact (Ie Z s Sr W hW oW u T j k i) := fun T i => isCompact_Ie hs T j k i
  have hv : ∀ T i, Convex ℝ (Ie Z s Sr W hW oW u T j k i) := fun T i => convex_Ie T j k i
  have e2 : chiN (Ie Z s Sr W hW oW u T2 j k) = chiN (Ie Z s Sr W hW oW u T1 j k) :=
    chiN_real_congr _ _ (hc T2) (hv T2) (hc T1) (hv T1) (by rw [hU1, hU2])
  have e12 : chiN (Sum.elim (Ie Z s Sr W hW oW u T1 j k) (Ie Z s Sr W hW oW u T2 j k)) =
      chiN (Ie Z s Sr W hW oW u T1 j k) := by
    refine chiN_real_congr _ _ (by rintro (i | i) <;> exact hc _ i)
      (by rintro (i | i) <;> exact hv _ i) (hc T1) (hv T1) ?_
    rw [iUnion_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hU1, hU2, union_self]
  rw [e2, e12]
  -- the one-dimensional count
  have hφ : ContinuousOn (fun t => fW Z s Sr W hW oW (phiE Z j k t)) (Icc 0 1) := by
    have h := (fcl_lip hZ hinj hpos hN hs Sr W hW oW hT1).continuousOn.comp
      (continuous_zE s T1 j k).continuousOn (fun t ht => zE_mem hs T1 j k ht)
    exact h.congr fun t _ => (fcl_zE hs hT1 hj1 hk1 t).symm
  have hfin : {l | l ∈ Ioo (0 : ℝ) 1 ∧ fW Z s Sr W hW oW (phiE Z j k l) = u}.Finite := by
    refine Set.Finite.of_finite_image ((edgeX Z s Sr W hW oW u).finite_toSet.subset ?_)
      (hinjE.mono fun l hl => Ioo_subset_Icc_self hl.1)
    rintro _ ⟨l, ⟨hl, hlev⟩, rfl⟩
    exact phiE_mem_edgeX hZ hinj hpos hN hs hu hT1 hj1 hk1 hne hl hlev
  set P : Finset ℝ := hfin.toFinset ∪ {0, 1} with hPd
  have hcase : ∀ x ∈ U, x ∈ P ∨ (RS U x ∧ LS U x) := by
    intro x hx
    by_cases h0 : x = 0
    · left; simp [hPd, h0]
    by_cases h1 : x = 1
    · left; simp [hPd, h1]
    have hxo : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx.1.1 (Ne.symm h0), lt_of_le_of_ne hx.1.2 h1⟩
    by_cases hlev : fW Z s Sr W hW oW (phiE Z j k x) = u
    · left
      exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr ⟨hxo, hlev⟩)
    · right
      have hlt := lt_of_le_of_ne hx.2 hlev
      exact ⟨(solid_of_lt hφ hx.1 hlt).1 hxo.2, (solid_of_lt hφ hx.1 hlt).2 hxo.1⟩
  have hRL : ∀ x ∈ U, RS U x ∨ LS U x := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      have hlt : fW Z s Sr W hW oW (phiE Z j k 0) < u := by
        refine lt_of_le_of_ne hx.2 ?_
        rw [phiE_zero hZ]; exact (ne_fW_vertex hu j).symm
      exact Or.inl ((solid_of_lt hφ hx.1 hlt).1 zero_lt_one)
    by_cases h1 : x = 1
    · subst h1
      have hlt : fW Z s Sr W hW oW (phiE Z j k 1) < u := by
        refine lt_of_le_of_ne hx.2 ?_
        rw [phiE_one hZ]; exact (ne_fW_vertex hu k).symm
      exact Or.inr ((solid_of_lt hφ hx.1 hlt).2 zero_lt_one)
    have hxo : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx.1.1 (Ne.symm h0), lt_of_le_of_ne hx.1.2 h1⟩
    by_cases hlev : fW Z s Sr W hW oW (phiE Z j k x) = u
    · exact edge_side hZ hinj hpos hN hs hR hgen hu hT1 hj1 hk1 hne hxo hlev
    · exact Or.inl ((solid_of_lt hφ hx.1 (lt_of_le_of_ne hx.2 hlev)).1 hxo.2)
  have h2c := two_chiN_le (Ie Z s Sr W hW oW u T1 j k) (hc T1) (hv T1) P
    (by rw [hU1]; exact fun x hx hns => (hcase x hx).resolve_right fun h => hns h.1)
    (by rw [hU1]; exact fun x hx hns => (hcase x hx).resolve_right fun h => hns h.2)
    (by rw [hU1]; exact hRL)
  rw [hU1, ← hUd] at h2c
  -- count the points of `P` in `U`
  have hA : (hfin.toFinset.card : ℤ) ≤
      (((edgeX Z s Sr W hW oW u).filter fun x => ∃ l ∈ Ioo (0 : ℝ) 1, x = phiE Z j k l).card :
          ℤ) := by
    refine Nat.cast_le.mpr (Finset.card_le_card_of_injOn (phiE Z j k) ?_ ?_)
    · intro l hl
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hl
      exact Finset.mem_filter.mpr
        ⟨phiE_mem_edgeX hZ hinj hpos hN hs hu hT1 hj1 hk1 hne hl.1 hl.2, l, hl.1, rfl⟩
    · intro l hl l' hl' e
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hl hl'
      exact hinjE (Ioo_subset_Icc_self hl.1) (Ioo_subset_Icc_self hl'.1) e
  have hB : ((P.filter fun x => x ∈ U).card : ℤ) ≤ hfin.toFinset.card +
      ((({0, 1} : Finset ℝ).filter fun x => x ∈ U).card : ℤ) := by
    rw [hPd, Finset.filter_union]
    exact_mod_cast (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_filter_le _ _) _)
  have hC : ((({0, 1} : Finset ℝ).filter fun x => x ∈ U).card : ℤ) =
      (if fW Z s Sr W hW oW (Z j) < u then 1 else 0) + (if fW Z s Sr W hW oW (Z k) < u then 1 else
          0) :=
          by
    rw [Finset.card_filter, Finset.sum_pair zero_ne_one]
    have i0 : (0 : ℝ) ∈ U ↔ fW Z s Sr W hW oW (Z j) < u := by
      simp only [hUd, mem_setOf_eq, phiE_zero hZ]
      exact ⟨fun h => lt_of_le_of_ne h.2 (ne_fW_vertex hu j).symm,
        fun h => ⟨⟨le_rfl, zero_le_one⟩, h.le⟩⟩
    have i1 : (1 : ℝ) ∈ U ↔ fW Z s Sr W hW oW (Z k) < u := by
      simp only [hUd, mem_setOf_eq, phiE_one hZ]
      exact ⟨fun h => lt_of_le_of_ne h.2 (ne_fW_vertex hu k).symm,
        fun h => ⟨⟨zero_le_one, le_rfl⟩, h.le⟩⟩
    push_cast
    simp only [i0, i1]
  have h2c' : 2 * chiN (Ie Z s Sr W hW oW u T1 j k) ≤ ((P.filter fun x => x ∈ U).card : ℤ) := by
    convert h2c
  linarith

end Edge

/-! ### Adding over the edges -/

open Classical in
/-- The edges of `𝒯`, as increasing pairs. -/
noncomputable def E2 {N : ℕ} (Z : Fin N → Space) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ strictExposedPair (genericRescale Z) p.1 p.2

theorem Etri_comm {N : ℕ} (Z : Fin N → Space) (j k : Fin N) : Etri Z j k = Etri Z k j := by
  ext T; simp only [mem_Etri]; tauto

section Count

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ} {Sr : Src Z} {W : Finset (Fin Sr.M)} {hW : W.Nonempty}
    {oW : Fin Sr.M → NNReal} {u : ℝ}
variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs

/-- Two increasing edges with the same two triangles are equal. -/
theorem same_edge {j k j' k' : Fin N} (hjk : strictExposedPair (genericRescale Z) j k)
    (hlt : j < k) (hlt' : j' < k') (h : ∀ T ∈ Etri Z j k, MemT j' T ∧ MemT k' T) :
    j = j' ∧ k = k' := by
  classical
  obtain ⟨T1, T2, h12, hE, hT1, hj1, hk1, hT2, hj2, hk2⟩ := etri_two hZ hinj hpos hN hs hjk
  have m1 : T1 ∈ Etri Z j k := by rw [hE]; simp
  have m2 : T2 ∈ Etri Z j k := by rw [hE]; simp
  obtain ⟨a1, b1⟩ := h T1 m1
  obtain ⟨a2, b2⟩ := h T2 m2
  have hne : j ≠ k := hjk.1
  have hj' : j' = j ∨ j' = k := by
    by_contra hc
    push Not at hc
    exact h12 (eq_of_three hT1 hT2 hne (Ne.symm hc.1) (Ne.symm hc.2) hj1 hk1 a1 hj2 hk2 a2)
  have hk' : k' = j ∨ k' = k := by
    by_contra hc
    push Not at hc
    exact h12 (eq_of_three hT1 hT2 hne (Ne.symm hc.1) (Ne.symm hc.2) hj1 hk1 b1 hj2 hk2 b2)
  rcases hj' with e1 | e1 <;> rcases hk' with e2 | e2 <;> rw [e1, e2] at hlt'
  · exact absurd hlt' (lt_irrefl _)
  · exact ⟨e1.symm, e2.symm⟩
  · exact absurd (hlt.trans hlt') (lt_irrefl _)
  · exact absurd hlt' (lt_irrefl _)

/-- **An open-arc point determines its edge.** -/
theorem arc_unique {j k j' k' : Fin N} (hjk : strictExposedPair (genericRescale Z) j k)
    (hjk' : strictExposedPair (genericRescale Z) j' k') (hlt : j < k) (hlt' : j' < k')
    {l l' : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (hl' : l' ∈ Ioo (0 : ℝ) 1)
    (e : phiE Z j k l = phiE Z j' k' l') : j = j' ∧ k = k' := by
  obtain ⟨T1', -, -, -, hT1', hj1', hk1', -⟩ := etri_two hZ hinj hpos hN hs hjk'
  obtain ⟨w, hw, -⟩ := pair_of_memT hT1' hj1' hk1' hjk'.1
  refine same_edge hZ hinj hpos hN hs hjk hlt hlt' fun T hT => ?_
  obtain ⟨hTs, hj, hk⟩ := mem_Etri.mp hT
  have hon := onTri_zE hZ hinj hpos hN hs hTs hj hk (Ioo_subset_Icc_self hl)
  rw [e] at hon
  exact edge_pt_mem hZ hinj hpos hN hw hl'.1 hl'.2 (onTri_phiE (Ioo_subset_Icc_self hl')) hTs hon

open Classical in
/-- The adjacent groups are the edges. -/
theorem adj_sum :
    ∑ S ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).powerset.filter (IsAdj Z),
      PhiN (Kg Z s Sr W hW oW u) S = ∑ p ∈ E2 Z, PhiN (Kg Z s Sr W hW oW u) (Etri Z p.1 p.2) := by
  have himg : (Finset.univ : Finset (Fin N × Fin N × Fin N)).powerset.filter (IsAdj Z) =
      (E2 Z).image fun p => Etri Z p.1 p.2 := by
    ext S
    constructor
    · intro hS
      obtain ⟨-, j, k, hjk, rfl⟩ := Finset.mem_filter.mp hS
      rcases lt_or_gt_of_ne hjk.1 with h | h
      · exact Finset.mem_image.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hjk⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(k, j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, sep_symm hjk⟩, Etri_comm Z k j⟩
    · intro hS
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), p.1, p.2,
        (Finset.mem_filter.mp hp).2.2, rfl⟩
  rw [himg, Finset.sum_image]
  intro p hp q hq e
  have hp' : p ∈ E2 Z := hp
  have hq' : q ∈ E2 Z := hq
  have e' : Etri Z p.1 p.2 = Etri Z q.1 q.2 := e
  obtain ⟨-, hlt, hsep⟩ := Finset.mem_filter.mp hp'
  obtain ⟨-, hlt', -⟩ := Finset.mem_filter.mp hq'
  have := same_edge hZ hinj hpos hN hs hsep hlt hlt' fun T hT => by
    rw [e'] at hT
    exact ⟨(mem_Etri.mp hT).2.1, (mem_Etri.mp hT).2.2⟩
  exact Prod.ext this.1 this.2

open Classical in
/-- **The level points of distinct edges are distinct.** -/
theorem level_sum :
    ∑ p ∈ E2 Z, ((((edgeX Z s Sr W hW oW u).filter
      fun x => ∃ l ∈ Ioo (0 : ℝ) 1, x = phiE Z p.1 p.2 l).card : ℕ) : ℤ) ≤
      (edgeX Z s Sr W hW oW u).card := by
  have hdisj : ((E2 Z : Set (Fin N × Fin N))).PairwiseDisjoint fun p =>
      (edgeX Z s Sr W hW oW u).filter fun x => ∃ l ∈ Ioo (0 : ℝ) 1, x = phiE Z p.1 p.2 l := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨-, l, hl, rfl⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, l', hl', e⟩ := Finset.mem_filter.mp hx'
    obtain ⟨-, hlt, hsep⟩ := Finset.mem_filter.mp (show p ∈ E2 Z from hp)
    obtain ⟨-, hlt', hsep'⟩ := Finset.mem_filter.mp (show q ∈ E2 Z from hq)
    have := arc_unique hZ hinj hpos hN hs hsep hsep' hlt hlt' hl hl' e
    exact hpq (Prod.ext this.1 this.2)
  rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj]
  exact Nat.cast_le.mpr (Finset.card_le_card
    (Finset.biUnion_subset.mpr fun p _ => Finset.filter_subset _ _))

open Classical in
/-- **Each edge counts at both ends.** -/
theorem deg_sum (b : Fin N → ℤ) :
    ∑ p ∈ E2 Z, (b p.1 + b p.2) = ∑ j, b j * (surfDeg Z j : ℤ) := by
  have hdeg : ∀ j, (surfDeg Z j : ℤ) =
      ((Finset.univ.filter fun k => strictExposedPair (genericRescale Z) j k).card : ℤ) := by
    intro j
    simp only [surfDeg, if_pos hpos, delaunayDeg]
  have hF : (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => strictExposedPair (genericRescale Z) p.1 p.2) =
      E2 Z ∪ (E2 Z).image Prod.swap := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      E2]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h.1 with h' | h'
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr ⟨p.swap, ⟨h', sep_symm h⟩, Prod.swap_swap p⟩
    · rintro (⟨-, h⟩ | ⟨q, ⟨-, h⟩, rfl⟩)
      · exact h
      · exact sep_symm h
  have hD : Disjoint (E2 Z) ((E2 Z).image Prod.swap) := by
    refine Finset.disjoint_left.mpr fun p hp hp' => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
    have a := (Finset.mem_filter.mp hp).2.1
    have b := (Finset.mem_filter.mp hq).2.1
    exact lt_asymm a b
  have h1 : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter
      (fun p => strictExposedPair (genericRescale Z) p.1 p.2), b p.1 =
      ∑ j, b j * (surfDeg Z j : ℤ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdeg, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [← h1, hF, Finset.sum_union hD,
    Finset.sum_image (fun p _ q _ e => Prod.swap_injective e), Finset.sum_add_distrib]
  rfl

open Classical in
/-- **The decomposition of `χ_N(𝒦_u)`.** -/
theorem chiN_Kg_split (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) :
    chiN (Kg Z s Sr W hW oW u) =
      ∑ T ∈ surfTri Z, chiN (fun i : PI Sr.M s Sr.k u => piece Z s Sr W hW oW T u i.1) +
      ∑ p ∈ E2 Z, PhiN (Kg Z s Sr W hW oW u) (Etri Z p.1 p.2) +
      ∑ j, (if fW Z s Sr W hW oW (Z j) < u then (1 : ℤ) else 0) := by
  rw [chiN_eq_sum_Phi, ← Finset.sum_filter_add_sum_filter_not _ (fun S => 2 ≤ S.card)]
  -- groups with fewer than two triangles
  have hsmall : ∑ S ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).powerset.filter
      (fun S => ¬2 ≤ S.card), PhiN (Kg Z s Sr W hW oW u) S =
      ∑ T ∈ surfTri Z, chiN (fun i : PI Sr.M s Sr.k u => piece Z s Sr W hW oW T u i.1) := by
    rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin N × Fin N × Fin N)).powersetCard 1)]
    · rw [Finset.powersetCard_one, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_congr rfl fun T _ => (Phi_single _ T).trans
        (chiN_fib hZ hinj hpos hN hs T), Finset.sum_ite_mem, Finset.univ_inter]
    · intro S hS
      obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, by omega⟩
    · intro S hS hS'
      obtain ⟨-, h2⟩ := Finset.mem_filter.mp hS
      have h0 : S.card = 0 := by
        by_contra h
        exact hS' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩)
      rw [Finset.card_eq_zero.mp h0, PhiN_empty]
  -- groups with at least two triangles
  have hbig : ∑ S ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).powerset.filter
      (fun S => 2 ≤ S.card), PhiN (Kg Z s Sr W hW oW u) S =
      ∑ p ∈ E2 Z, PhiN (Kg Z s Sr W hW oW u) (Etri Z p.1 p.2) +
      ∑ j, (if fW Z s Sr W hW oW (Z j) < u then (1 : ℤ) else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (IsAdj Z), Finset.filter_filter,
      Finset.filter_filter, ← adj_sum hZ hinj hpos hN hs, ← rest_sum hZ hinj hpos hN hs hu]
    congr 1
    refine Finset.sum_congr (Finset.filter_congr fun S _ => ?_) fun _ _ => rfl
    constructor
    · exact fun h => h.2
    · rintro ⟨j, k, hjk, rfl⟩
      exact ⟨(card_Etri hZ hinj hpos hN hjk).ge, j, k, hjk, rfl⟩
  rw [hsmall, hbig]
  ring

/-- **(h2)** `χ_glue ≤ χ_N(𝒦_u)` at generic levels. -/
theorem chiGlue_le_chiN {R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s Sr.k R (Dv Z s Sr W hW oW))
    (hu : ∀ j, u ≠ fW Z s Sr W hW oW (Sr.Y j)) :
    chiGlue Z s Sr W hW oW u ≤ (chiN (Kg Z s Sr W hW oW u) : ℝ) := by
  classical
  set b : Fin N → ℤ := fun j => if fW Z s Sr W hW oW (Z j) < u then 1 else 0 with hb
  have hedge := Finset.sum_le_sum fun p (hp : p ∈ E2 Z) =>
    edge_Phi hZ hinj hpos hN hs hR hgen hu (Finset.mem_filter.mp hp).2.2
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_assoc] at hedge
  have hdeg := deg_sum hZ hinj hpos hN hs b
  have hlev := level_sum hZ hinj hpos hN hs (W := W) (hW := hW) (oW := oW) (u := u)
  have key : -(((edgeX Z s Sr W hW oW u).card : ℤ) + ∑ j, b j * (surfDeg Z j : ℤ)) ≤
      2 * ∑ p ∈ E2 Z, PhiN (Kg Z s Sr W hW oW u) (Etri Z p.1 p.2) := by
    have : ∑ p ∈ E2 Z, (b p.1 + b p.2) = ∑ x ∈ E2 Z, b x.1 + ∑ x ∈ E2 Z, b x.2 :=
      Finset.sum_add_distrib
    simp only [hb] at this hdeg
    linarith
  have hbd : ∀ j, ((b j * (surfDeg Z j : ℤ) : ℤ) : ℝ) =
      if fW Z s Sr W hW oW (Z j) < u then (surfDeg Z j : ℝ) else 0 := by
    intro j; simp only [hb]; split_ifs <;> simp
  have hb1 : ∀ j, ((b j : ℤ) : ℝ) = if fW Z s Sr W hW oW (Z j) < u then (1 : ℝ) else 0 := by
    intro j; simp only [hb]; split_ifs <;> simp
  have key' : -(((edgeX Z s Sr W hW oW u).card : ℝ) +
      ∑ j, if fW Z s Sr W hW oW (Z j) < u then (surfDeg Z j : ℝ) else 0) ≤
      2 * ((∑ p ∈ E2 Z, PhiN (Kg Z s Sr W hW oW u) (Etri Z p.1 p.2) : ℤ) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr key
    push_cast at this
    rw [← Finset.sum_congr rfl fun j _ => hbd j]
    push_cast
    linarith
  rw [(gauss_bonnet_sphere hZ hinj hpos hN hs hu).2, chiN_Kg_split hZ hinj hpos hN hs hu]
  push_cast
  rw [← Finset.sum_congr rfl fun j _ => hb1 j]
  push_cast at key' ⊢
  linarith

end Count

end RouteAGL
end RSZ
