import Mathlib
import RouteA.Fiala.Germ

/-!
# Route A, item 8, M6 brick (d0): the germ of `τ` is the germ of the tangent cone


A set `S` has a *corner* at `y` with curved normals `cv` and flat normals `fl`
(`CornerAt S y cv fl`) if `S − y` lies in the polyhedral cone
`pcone cv fl = {v | ⟨o, v⟩ ≤ 0 (o ∈ cv), ⟨n, v⟩ ≤ 0 (n ∈ fl)}`, and `y + t v ∈ S` for small
`t > 0` whenever `⟨o, v⟩ < 0` for the curved and `⟨n, v⟩ ≤ 0` for the flat normals. Discs
(curved), half-planes (flat) and neighbourhoods (no normals) are examples, and corners
intersect (`CornerAt.inter`).

* `tau_eq_tcone` : if every piece through `y` has a corner there and the normals of every
  subfamily admit a Slater direction, then `τ_K(y, θ) = τ_C(0, θ)` for the tangent cones
  `C_i = pcone_i ∩ B̄(0, 1)`. By (c4a) the germ then depends only on `⋃ pcone_i`.
* The three generic shapes of `⋃ pcone_i`:
  - `germ_half` : a half-plane (the boundary is smooth at `y`, e.g. a joint) gives `0`;
  - `germ_cross` : a union of two transversal half-planes (a front corner) gives `−γ`;
  - `germ_wedge` : an intersection of two transversal half-planes (an edge point) gives `γ`.
* `integral_tau_joint` : **(d0b)** at a joint (two internally tangent discs, cut by the two
  sides of a line through `y` that is not tangent to them), the germ is `0`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory Real

/-- The polyhedral cone of directions. -/
def pcone (cv fl : Finset ℂ) : Set ℂ :=
  {v | (∀ o ∈ cv, dotp o v ≤ 0) ∧ ∀ n ∈ fl, dotp n v ≤ 0}

/-- The tangent cone cut to the unit disc. -/
def tcone (cv fl : Finset ℂ) : Set ℂ := pcone cv fl ∩ Metric.closedBall 0 1

/-- `S` has a corner at `y` with curved normals `cv` and flat normals `fl`. -/
def CornerAt (S : Set ℂ) (y : ℂ) (cv fl : Finset ℂ) : Prop :=
  (∀ z ∈ S, z - y ∈ pcone cv fl) ∧
    ∀ v : ℂ, (∀ o ∈ cv, dotp o v < 0) → (∀ n ∈ fl, dotp n v ≤ 0) →
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → y + t * v ∈ S

/-- A Slater direction for the normals. -/
def Slater (cv fl : Finset ℂ) : Prop :=
  ∃ w : ℂ, (∀ o ∈ cv, dotp o w < 0) ∧ ∀ n ∈ fl, dotp n w ≤ 0

theorem Slater.mono {cv fl cv' fl' : Finset ℂ} (h : Slater cv fl) (hc : cv' ⊆ cv)
    (hf : fl' ⊆ fl) : Slater cv' fl' := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨w, fun o ho => h1 o (hc ho), fun n hn => h2 n (hf hn)⟩

theorem dotp_sub (o a b : ℂ) : dotp o (a - b) = dotp o a - dotp o b := by
  simp only [dotp, Complex.sub_re, Complex.sub_im]; ring

theorem dotp_real_mul (o v : ℂ) (t : ℝ) : dotp o (t * v) = t * dotp o v := by
  simp only [dotp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem dotp_zero (o : ℂ) : dotp o 0 = 0 := by simp [dotp]

theorem hgt_zero (θ : ℝ) : hgt θ 0 = 0 := by simp [hgt]

theorem convex_pcone (cv fl : Finset ℂ) : Convex ℝ (pcone cv fl) := by
  intro a ha b hb s t hs ht hst
  have e : ∀ o : ℂ, dotp o (s • a + t • b) = s * dotp o a + t * dotp o b := fun o => by
    simp only [dotp, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]; ring
  refine ⟨fun o ho => ?_, fun n hn => ?_⟩
  · rw [e]; nlinarith [ha.1 o ho, hb.1 o ho, mul_nonpos_of_nonneg_of_nonpos hs (ha.1 o ho),
      mul_nonpos_of_nonneg_of_nonpos ht (hb.1 o ho)]
  · rw [e]; nlinarith [ha.2 n hn, hb.2 n hn, mul_nonpos_of_nonneg_of_nonpos hs (ha.2 n hn),
      mul_nonpos_of_nonneg_of_nonpos ht (hb.2 n hn)]

theorem isClosed_pcone (cv fl : Finset ℂ) : IsClosed (pcone cv fl) := by
  have : pcone cv fl = (⋂ o ∈ cv, {v | dotp o v ≤ 0}) ∩ ⋂ n ∈ fl, {v | dotp n v ≤ 0} := by
    ext v; simp [pcone]
  rw [this]
  exact (isClosed_biInter fun o _ => isClosed_le (Cst.continuous_dotp o) continuous_const).inter
    (isClosed_biInter fun n _ => isClosed_le (Cst.continuous_dotp n) continuous_const)

theorem isCompact_tcone (cv fl : Finset ℂ) : IsCompact (tcone cv fl) :=
  (isCompact_closedBall 0 1).inter_left (isClosed_pcone cv fl)

theorem convex_tcone (cv fl : Finset ℂ) : Convex ℝ (tcone cv fl) :=
  (convex_pcone cv fl).inter (convex_closedBall 0 1)

theorem zero_mem_pcone (cv fl : Finset ℂ) : (0 : ℂ) ∈ pcone cv fl :=
  ⟨fun o _ => (dotp_zero o).le, fun n _ => (dotp_zero n).le⟩

/-! ### Examples and intersections -/

theorem cornerAt_disc {s y : ℂ} {r : ℝ} (hy : ‖y - s‖ = r) :
    CornerAt (Metric.closedBall s r) y {y - s} ∅ := by
  have h := smoothAt_disc hy
  refine ⟨fun z hz => ⟨fun o ho => ?_, fun n hn => absurd hn (Finset.notMem_empty n)⟩,
    fun v hv _ => h.2 v (hv _ (Finset.mem_singleton_self _))⟩
  rw [Finset.mem_singleton.mp ho]; exact h.1 z hz

theorem cornerAt_half {n y : ℂ} {c : ℝ} (hy : dotp n y = c) :
    CornerAt {z | dotp n z ≤ c} y ∅ {n} := by
  refine ⟨fun z hz => ⟨fun o ho => absurd ho (Finset.notMem_empty o), fun m hm => ?_⟩,
    fun v _ hv => ⟨1, one_pos, fun t ht _ => ?_⟩⟩
  · rw [Finset.mem_singleton.mp hm, dotp_sub]
    simp only [mem_setOf_eq] at hz
    linarith
  · show dotp n (y + t * v) ≤ c
    rw [dotp_add_mul]
    nlinarith [hv n (Finset.mem_singleton_self n)]

theorem cornerAt_nhds {S : Set ℂ} {y : ℂ} (h : S ∈ nhds y) : CornerAt S y ∅ ∅ := by
  refine ⟨fun z _ => ⟨fun o ho => absurd ho (Finset.notMem_empty o),
    fun n hn => absurd hn (Finset.notMem_empty n)⟩, fun v _ _ => ?_⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ / (2 * (‖v‖ + 1)), by positivity, fun t ht htt => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht]
  rw [le_div_iff₀ (by positivity)] at htt
  nlinarith [norm_nonneg v]

open Classical in
theorem CornerAt.inter {S S' : Set ℂ} {y : ℂ} {cv fl cv' fl' : Finset ℂ}
    (h : CornerAt S y cv fl) (h' : CornerAt S' y cv' fl') :
    CornerAt (S ∩ S') y (cv ∪ cv') (fl ∪ fl') := by
  refine ⟨fun z hz => ⟨fun o ho => ?_, fun n hn => ?_⟩, fun v hv hf => ?_⟩
  · rcases Finset.mem_union.mp ho with ho | ho
    · exact (h.1 z hz.1).1 o ho
    · exact (h'.1 z hz.2).1 o ho
  · rcases Finset.mem_union.mp hn with hn | hn
    · exact (h.1 z hz.1).2 n hn
    · exact (h'.1 z hz.2).2 n hn
  · obtain ⟨t₁, ht₁, k₁⟩ := h.2 v (fun o ho => hv o (Finset.mem_union_left _ ho))
      (fun n hn => hf n (Finset.mem_union_left _ hn))
    obtain ⟨t₂, ht₂, k₂⟩ := h'.2 v (fun o ho => hv o (Finset.mem_union_right _ ho))
      (fun n hn => hf n (Finset.mem_union_right _ hn))
    exact ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt =>
      ⟨k₁ t ht (htt.trans (min_le_left _ _)), k₂ t ht (htt.trans (min_le_right _ _))⟩⟩

/-! ### Tops at a corner and at the apex of the tangent cone -/

theorem top_iff_pcone {S : Set ℂ} {y : ℂ} {cv fl : Finset ℂ} (h : CornerAt S y cv fl)
    (hy : y ∈ S) (hs : Slater cv fl) (θ : ℝ) :
    IsTop S θ y ↔ ∀ v ∈ pcone cv fl, dotp (dir θ) v ≤ 0 := by
  constructor
  · intro ht v hv
    obtain ⟨w, hw1, hw2⟩ := hs
    by_contra hp
    push Not at hp
    obtain ⟨ε, hε, h1, -⟩ := small_pos (d := -dotp (dir θ) w) (d' := 0) hp one_pos
    have hv' : ∀ o ∈ cv, dotp o (v + ε * w) < 0 := fun o ho => by
      rw [dotp_add_mul]; nlinarith [hv.1 o ho, hw1 o ho]
    have hf' : ∀ n ∈ fl, dotp n (v + ε * w) ≤ 0 := fun n hn => by
      rw [dotp_add_mul]; nlinarith [hv.2 n hn, hw2 n hn]
    obtain ⟨t₀, ht₀, k⟩ := h.2 _ hv' hf'
    have hz := ht.2 _ (k t₀ ht₀ le_rfl)
    rw [hgt_add, hgt_real_mul, hgt_eq_dotp θ (v + ε * w), dotp_add_mul] at hz
    nlinarith [mul_pos ht₀ (show 0 < dotp (dir θ) v + ε * dotp (dir θ) w by linarith)]
  · intro H
    refine ⟨hy, fun z hz => ?_⟩
    have := H (z - y) (h.1 z hz)
    rw [dotp_sub] at this
    rw [hgt_eq_dotp, hgt_eq_dotp]
    linarith

theorem top_tcone_iff (cv fl : Finset ℂ) (θ : ℝ) :
    IsTop (tcone cv fl) θ 0 ↔ ∀ v ∈ pcone cv fl, dotp (dir θ) v ≤ 0 := by
  constructor
  · intro ht v hv
    set t : ℝ := 1 / (‖v‖ + 1)
    have htp : 0 < t := by positivity
    have hmem : (t : ℂ) * v ∈ tcone cv fl := by
      refine ⟨⟨fun o ho => ?_, fun n hn => ?_⟩, ?_⟩
      · rw [dotp_real_mul]; exact mul_nonpos_of_nonneg_of_nonpos htp.le (hv.1 o ho)
      · rw [dotp_real_mul]; exact mul_nonpos_of_nonneg_of_nonpos htp.le (hv.2 n hn)
      · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos htp]
        simp only [t]
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
    have := ht.2 _ hmem
    rw [hgt_real_mul, hgt_zero, hgt_eq_dotp] at this
    by_contra hp
    push Not at hp
    nlinarith [mul_pos htp hp]
  · intro H
    refine ⟨⟨zero_mem_pcone cv fl, Metric.mem_closedBall_self zero_le_one⟩, fun z hz => ?_⟩
    rw [hgt_zero, hgt_eq_dotp]
    exact H z hz.1

open Classical in
theorem cornerAt_interJ {ι : Type*} (K : ι → Set ℂ) {y : ℂ} (cv fl : ι → Finset ℂ)
    (hK : ∀ i, CornerAt (K i) y (cv i) (fl i)) {J : Finset ι} (hJ : J.Nonempty) :
    CornerAt (interJ K J) y (J.biUnion cv) (J.biUnion fl) := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a =>
    have e : interJ K {a} = K a := by ext z; simp [interJ]
    rw [e, Finset.singleton_biUnion, Finset.singleton_biUnion]
    exact hK a
  | cons a s ha hs ih =>
    have e : interJ K (Finset.cons a s ha) = K a ∩ interJ K s := by
      ext z; simp [interJ]
    rw [e, Finset.cons_eq_insert, Finset.biUnion_insert, Finset.biUnion_insert]
    exact (hK a).inter ih

open Classical in
theorem interJ_tcone {ι : Type*} (cv fl : ι → Finset ℂ) {J : Finset ι} (hJ : J.Nonempty) :
    interJ (fun i => tcone (cv i) (fl i)) J = tcone (J.biUnion cv) (J.biUnion fl) := by
  obtain ⟨j, hj⟩ := hJ
  ext v
  simp only [interJ, tcone, pcone, mem_iInter, mem_inter_iff, mem_setOf_eq,
    Finset.mem_biUnion]
  constructor
  · intro h
    exact ⟨⟨fun o ⟨i, hi, ho⟩ => (h i hi).1.1 o ho, fun n ⟨i, hi, hn⟩ => (h i hi).1.2 n hn⟩,
      (h j hj).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ i hi
    exact ⟨⟨fun o ho => h1 o ⟨i, hi, ho⟩, fun n hn => h2 n ⟨i, hi, hn⟩⟩, h3⟩

open Classical in
/-- **Reduction to the tangent cone.** -/
theorem tau_eq_tcone {ι : Type*} [Fintype ι] (K : ι → Set ℂ) {y : ℂ} (cv fl : ι → Finset ℂ)
    (hK : ∀ i, CornerAt (K i) y (cv i) (fl i)) (hy : ∀ i, y ∈ K i)
    (hs : ∀ J : Finset ι, J.Nonempty → Slater (J.biUnion cv) (J.biUnion fl)) (θ : ℝ) :
    tau K θ y = tau (fun i => tcone (cv i) (fl i)) θ 0 := by
  unfold tau
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJn := (Finset.mem_filter.mp hJ).2
  have hyJ : y ∈ interJ K J := mem_iInter₂.mpr fun i _ => hy i
  congr 1
  rw [interJ_tcone cv fl hJn]
  have := (top_iff_pcone (cornerAt_interJ K cv fl hK hJn) hyJ (hs J hJn) θ).trans
    (top_tcone_iff _ _ θ).symm
  simp only [this]

theorem iUnion_tcone {ι : Type*} (cv fl : ι → Finset ℂ) :
    (⋃ i, tcone (cv i) (fl i)) = (⋃ i, pcone (cv i) (fl i)) ∩ Metric.closedBall 0 1 := by
  ext v
  simp only [tcone, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨⟨i, h1⟩, h2⟩
  · rintro ⟨⟨i, h1⟩, h2⟩; exact ⟨i, h1, h2⟩

/-! ### The three generic shapes -/

theorem SmoothAt.inter_nhds {S B : Set ℂ} {y o : ℂ} (h : SmoothAt S y o) (hB : B ∈ nhds y) :
    SmoothAt (S ∩ B) y o := by
  refine ⟨fun z hz => h.1 z hz.1, fun w hw => ?_⟩
  obtain ⟨t₁, ht₁, k₁⟩ := h.2 w hw
  obtain ⟨t₂, ht₂, k₂⟩ := (cornerAt_nhds hB).2 w (fun o ho => absurd ho (Finset.notMem_empty o))
    (fun n hn => absurd hn (Finset.notMem_empty n))
  exact ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htt =>
    ⟨k₁ t ht (htt.trans (min_le_left _ _)), k₂ t ht (htt.trans (min_le_right _ _))⟩⟩

/-- The half-plane `⟨o, v⟩ ≤ 0`, cut to the unit disc, is smooth at `0`. -/
theorem smoothAt_hdisc (o : ℂ) :
    SmoothAt ({v | dotp o v ≤ 0} ∩ Metric.closedBall 0 1) 0 o :=
  (smoothAt_half (dotp_zero o)).inter_nhds (Metric.closedBall_mem_nhds 0 one_pos)

theorem isCompact_hdisc (o : ℂ) : IsCompact ({v | dotp o v ≤ 0} ∩ Metric.closedBall 0 1) :=
  (isCompact_closedBall 0 1).inter_left (isClosed_le (Cst.continuous_dotp o) continuous_const)

theorem convex_hdisc (o : ℂ) : Convex ℝ ({v | dotp o v ≤ 0} ∩ Metric.closedBall 0 1) :=
  (Cst.convex_set (Cst.half o 0)).inter (convex_closedBall 0 1)

theorem zero_mem_hdisc (o : ℂ) : (0 : ℂ) ∈ {v | dotp o v ≤ 0} ∩ Metric.closedBall 0 1 :=
  ⟨(dotp_zero o).le, Metric.mem_closedBall_self zero_le_one⟩

/-- A family that reduces to its tangent cones. -/
structure ConeData {ι : Type*} (K : ι → Set ℂ) (y : ℂ) (cv fl : ι → Finset ℂ) : Prop where
  corner : ∀ i, CornerAt (K i) y (cv i) (fl i)
  mem : ∀ i, y ∈ K i
  slater : ∀ J : Finset ι, J.Nonempty → Slater (J.biUnion cv) (J.biUnion fl)

theorem ConeData.integral_eq {ι : Type*} [Fintype ι] {K : ι → Set ℂ} {y : ℂ}
    {cv fl : ι → Finset ℂ} (h : ConeData K y cv fl) :
    ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) =
      ∫ θ in Ioc 0 (2 * π), (tau (fun i => tcone (cv i) (fl i)) θ 0 : ℝ) := by
  congr 1
  funext θ
  rw [tau_eq_tcone K cv fl h.corner h.mem h.slater θ]

/-- **Smooth boundary.** If the tangent cones fill a half-plane, the germ is `0`. -/
theorem germ_half {ι : Type*} [Fintype ι] {K : ι → Set ℂ} {y : ℂ} {cv fl : ι → Finset ℂ}
    (h : ConeData K y cv fl) {e : ℂ} (he : e ≠ 0)
    (hU : (⋃ i, pcone (cv i) (fl i)) = {v | dotp e v ≤ 0}) :
    ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) = 0 := by
  classical
  rw [h.integral_eq]
  have e1 : (fun θ => (tau (fun i => tcone (cv i) (fl i)) θ 0 : ℝ)) =
      fun θ => ((if IsTop ({v | dotp e v ≤ 0} ∩ Metric.closedBall 0 1) θ 0 then 1 else 0 :
        ℤ) : ℝ) := by
    funext θ
    rw [tau_single _ (fun i => isCompact_tcone _ _) (fun i => convex_tcone _ _)
      (isCompact_hdisc e) (convex_hdisc e) one_pos (by rw [iUnion_tcone, hU, inter_assoc,
        inter_self]) θ]
  rw [e1]
  exact integral_top_one (smoothAt_hdisc e) he

/-- **Front corner.** If the tangent cones fill the union of two transversal half-planes, the
germ is `−γ`. -/
theorem germ_cross {ι : Type*} [Fintype ι] {K : ι → Set ℂ} {y : ℂ} {cv fl : ι → Finset ℂ}
    (h : ConeData K y cv fl) {o₁ o₂ : ℂ} (hκ : crs o₁ o₂ ≠ 0)
    (hU : (⋃ i, pcone (cv i) (fl i)) = {v | dotp o₁ v ≤ 0} ∪ {v | dotp o₂ v ≤ 0}) :
    ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) = -arccos (dotp o₁ o₂ / (‖o₁‖ * ‖o₂‖)) := by
  rw [h.integral_eq]
  refine integral_tau_cross_local _ (fun i => isCompact_tcone _ _) (fun i => convex_tcone _ _)
    (isCompact_hdisc o₁) (convex_hdisc o₁) (isCompact_hdisc o₂) (convex_hdisc o₂)
    (smoothAt_hdisc o₁) (smoothAt_hdisc o₂) ⟨zero_mem_hdisc o₁, zero_mem_hdisc o₂⟩ hκ one_pos ?_
  rw [iUnion_tcone, hU]
  ext v
  simp only [mem_inter_iff, mem_union, mem_setOf_eq]
  tauto

/-- **Edge point.** If the tangent cones fill the intersection of two transversal half-planes,
the germ is `γ`. -/
theorem germ_wedge {ι : Type*} [Fintype ι] {K : ι → Set ℂ} {y : ℂ} {cv fl : ι → Finset ℂ}
    (h : ConeData K y cv fl) {o₁ o₂ : ℂ} (hκ : crs o₁ o₂ ≠ 0)
    (hU : (⋃ i, pcone (cv i) (fl i)) = {v | dotp o₁ v ≤ 0} ∩ {v | dotp o₂ v ≤ 0}) :
    ∫ θ in Ioc 0 (2 * π), (tau K θ y : ℝ) = arccos (dotp o₁ o₂ / (‖o₁‖ * ‖o₂‖)) := by
  rw [h.integral_eq]
  refine integral_tau_edge_local _ (fun i => isCompact_tcone _ _) (fun i => convex_tcone _ _)
    ((isCompact_hdisc o₁).inter_right (isCompact_hdisc o₂).isClosed)
    ((convex_hdisc o₁).inter (convex_hdisc o₂))
    (smoothAt_hdisc o₁) (smoothAt_hdisc o₂) ⟨zero_mem_hdisc o₁, zero_mem_hdisc o₂⟩ hκ one_pos ?_
  rw [iUnion_tcone, hU]
  ext v
  simp only [mem_inter_iff, mem_setOf_eq]
  tauto

/-! ### (d0b) Joints -/

/-- Two positively parallel normals give the same half-planes. -/
theorem dotp_par {a b : ℂ} (h : crs a b = 0) (v : ℂ) :
    (a.re ^ 2 + a.im ^ 2) * dotp b v = dotp a b * dotp a v := by
  simp only [crs, dotp] at h ⊢
  linear_combination (a.re * v.im - a.im * v.re) * h

theorem nonpos_of_par {a b v : ℂ} (h : crs a b = 0) (hab : 0 < dotp a b) (ha : a ≠ 0) :
    dotp b v ≤ 0 ↔ dotp a v ≤ 0 := by
  have hq : 0 < a.re ^ 2 + a.im ^ 2 := by
    rcases (Complex.ext_iff.not.mp ha) with h1
    by_contra hn
    have h0 : a.re ^ 2 + a.im ^ 2 = 0 := le_antisymm (not_lt.mp hn) (by positivity)
    have hr : a.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg a.im])
    have hi : a.im = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg a.re])
    exact h1 ⟨hr, hi⟩
  have e := dotp_par h v
  constructor
  · intro hb
    by_contra hp; push Not at hp
    nlinarith [mul_pos hab hp, mul_nonpos_of_nonneg_of_nonpos hq.le hb]
  · intro ha'
    by_contra hp; push Not at hp
    nlinarith [mul_pos hq hp, mul_nonpos_of_nonneg_of_nonpos hab.le ha']

open Classical in
/-- **(d0b) Joint.** Two sets with corners at `y` whose curved normals `e_a, e_b` point the same
way (internally tangent discs) and whose flat normals are `n` and `−n` (the two sides of a line
through `y`, not tangent to the discs). The germ of the pair is `0`. -/
theorem integral_tau_joint {Sa Sb : Set ℂ} {y ea eb n : ℂ}
    (ha : CornerAt Sa y {ea} {n}) (hb : CornerAt Sb y {eb} {-n}) (hya : y ∈ Sa) (hyb : y ∈ Sb)
    (hpar : crs ea eb = 0) (hpos : 0 < dotp ea eb) (htr : crs ea n ≠ 0) :
    ∫ θ in Ioc 0 (2 * π), (tau ![Sa, Sb] θ y : ℝ) = 0 := by
  have hea : ea ≠ 0 := by rintro rfl; simp [crs] at htr
  set w : ℂ := (crs ea n : ℂ) * (Complex.I * n)
  have hw1 : dotp ea w < 0 := by
    have : dotp ea w = -(crs ea n) ^ 2 := by
      simp only [w, dotp, crs, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [this]; exact neg_neg_iff_pos.mpr (by positivity)
  have hw2 : dotp n w = 0 := by
    simp only [w, dotp, crs, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hw3 : dotp eb w < 0 := by
    have := (nonpos_of_par hpar hpos hea (v := w)).mpr hw1.le
    rcases this.lt_or_eq with h | h
    · exact h
    · exfalso
      have e := dotp_par hpar w
      rw [h, mul_zero] at e
      have hq : dotp ea w = 0 := by
        rcases mul_eq_zero.mp e.symm with h' | h'
        · linarith
        · exact h'
      linarith
  have hwn : dotp (-n) w = 0 := by
    have : dotp (-n) w = -dotp n w := by simp only [dotp, Complex.neg_re, Complex.neg_im]; ring
    rw [this, hw2, neg_zero]
  have hS : Slater ({ea} ∪ {eb}) ({n} ∪ {-n}) := ⟨w, fun o ho => by
    rcases Finset.mem_union.mp ho with ho | ho <;> rw [Finset.mem_singleton.mp ho]
    · exact hw1
    · exact hw3, fun m hm => by
    rcases Finset.mem_union.mp hm with hm | hm <;> rw [Finset.mem_singleton.mp hm]
    · exact hw2.le
    · exact hwn.le⟩
  have hD : ConeData ![Sa, Sb] y ![{ea}, {eb}] ![{n}, {-n}] := by
    refine ⟨fun i => ?_, fun i => ?_, fun J _ => hS.mono ?_ ?_⟩
    · fin_cases i
      · exact ha
      · exact hb
    · fin_cases i
      · exact hya
      · exact hyb
    · intro o ho
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp ho
      fin_cases i
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ hi
    · intro m hm
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hm
      fin_cases i
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ hi
  refine germ_half hD hea ?_
  ext v
  simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    pcone, Finset.mem_singleton, forall_eq, mem_setOf_eq]
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact h1
    · exact (nonpos_of_par hpar hpos hea).mp h1
  · intro h1
    by_cases hn : dotp n v ≤ 0
    · exact Or.inl ⟨h1, hn⟩
    · right
      refine ⟨(nonpos_of_par hpar hpos hea).mpr h1, ?_⟩
      have : dotp (-n) v = -dotp n v := by
        simp only [dotp, Complex.neg_re, Complex.neg_im]; ring
      rw [this]; linarith

/-! ### Corners of intersections of constraints -/

open Classical in
/-- The curved normals at `y`: `y − ŝ` for each disc of `F` whose circle passes through `y`. -/
def cvAt (F : Finset Cst) (y : ℂ) : Finset ℂ :=
  F.biUnion fun c => match c with
    | Cst.disc s r => if ‖y - s‖ = r then {y - s} else ∅
    | Cst.half _ _ => ∅

open Classical in
/-- The flat normals at `y`: `n` for each half-plane of `F` whose line passes through `y`. -/
def flAt (F : Finset Cst) (y : ℂ) : Finset ℂ :=
  F.biUnion fun c => match c with
    | Cst.half n c => if dotp n y = c then {n} else ∅
    | Cst.disc _ _ => ∅

theorem cornerAt_cst (c : Cst) {y : ℂ} (hy : y ∈ c.set) :
    CornerAt c.set y (cvAt {c} y) (flAt {c} y) := by
  classical
  rcases c with ⟨n, c⟩ | ⟨s, r⟩
  · simp only [cvAt, flAt, Finset.singleton_biUnion]
    by_cases h : dotp n y = c
    · rw [if_pos h]; exact cornerAt_half h
    · rw [if_neg h]
      exact cornerAt_nhds ((Cst.isOpen_int (Cst.half n c)).mem_nhds
        (Cst.mem_int (Cst.half n c) hy h) |> Filter.mem_of_superset <|
          Cst.int_sub_set (Cst.half n c))
  · simp only [cvAt, flAt, Finset.singleton_biUnion]
    by_cases h : ‖y - s‖ = r
    · rw [if_pos h]; exact cornerAt_disc h
    · rw [if_neg h]
      have hb : y ∈ (Cst.disc s r).int := Cst.mem_int (Cst.disc s r) hy fun h' => h (by
        rw [Cst.bd, Metric.mem_sphere, dist_eq_norm] at h'; exact h')
      exact cornerAt_nhds (Filter.mem_of_superset ((Cst.isOpen_int _).mem_nhds hb)
        (Cst.int_sub_set _))

open Classical in
/-- **Corners of pieces.** An intersection of constraints has a corner at each of its points,
with the normals of the constraints through that point. -/
theorem cornerAt_interC (F : Finset Cst) {y : ℂ} (hy : y ∈ interC F) :
    CornerAt (interC F) y (cvAt F y) (flAt F y) := by
  induction F using Finset.induction_on with
  | empty =>
    have e : interC (∅ : Finset Cst) = univ := by ext z; simp [interC]
    rw [e]
    simpa [cvAt, flAt] using cornerAt_nhds (Filter.univ_mem (f := nhds y))
  | insert c F hc ih =>
    rw [interC_insert] at hy ⊢
    have e1 : cvAt (insert c F) y = cvAt {c} y ∪ cvAt F y := by
      simp only [cvAt, Finset.insert_eq]; exact Finset.union_biUnion
    have e2 : flAt (insert c F) y = flAt {c} y ∪ flAt F y := by
      simp only [flAt, Finset.insert_eq]; exact Finset.union_biUnion
    rw [e1, e2]
    exact (cornerAt_cst c hy.1).inter (ih hy.2)

end RouteAGL
end RSZ
