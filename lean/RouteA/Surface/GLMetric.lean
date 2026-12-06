import Mathlib
import RouteA.Surface.GL

/-!
# Route A, item 7: the lattice metric `d_L` and the distance comparison

Let `V : ι → Space` be unit vectors and `Tri` a finite family of triangles `t = (i, j, k)`.
The closed spherical triangle `region V t` is the radial projection of the planar triangle
`conv(V i, V j, V k)`; a point of it is described by barycentric coordinates `(a, b)`
(`OnTri`).  Each triangle carries the flat metric of the equilateral triangle `Δ_s`.

`d_L` is defined as the infimum, over *chains* `x = y₀, y₁, …, y_m = y` in which consecutive
points lie in a common triangle of `Tri`, of the sum of the flat distances `|p_k − q_k|` in
`Δ_s` (`Chain`, `Chain.cost`, `dL`).  This is the length metric of the polyhedral surface obtained
by gluing the flat triangles (a polygonal path in a flat triangle is shortest when straight),
and it needs no theory of rectifiable curves.

Main results (round distance = `InnerProductGeometry.angle`):

* `chain_lower` / `dL_lower` (lower bound of `lem:dist`): for every chain,
  `∠(x, y) ≤ e^{0.011}·cost + D·#(bad triangles used)`, where `D` bounds the round diameter of
  bad triangles; hence `∠(x, y) ≤ e^{0.011} d_L(x, y) + D n_T`.
* `dL_upper` (upper bound of `lem:dist`): if `Tri` covers the sphere, then for unit `z, w`,
  not antipodal, `d_L(z, w) ≤ e^{0.011} ∠(z, w) + a_N · #(bad triangles meeting the arc)`.
* `bad_diam` : a triangle with chord edges `≤ E ≤ 0.1` has round diameter `≤ 1.01 E`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

/-! ## Round distance -/

theorem angle_unit {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y = arccos ⟪x, y⟫ := by
  unfold InnerProductGeometry.angle; rw [hx, hy]; simp

theorem sphDist_eq_angle {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    sphDist x y = angle x y := by
  rw [angle_unit hx hy, sphDist]
  set u := ‖x - y‖ / 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have : ‖x - y‖ ≤ 2 := by
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ = 2 := by rw [hx, hy]; norm_num
    rw [hu]; linarith
  have hin : ⟪x, y⟫ = 1 - 2 * u ^ 2 := by
    have := sq_dist_unit hx hy
    rw [norm_sub_rev] at this
    rw [hu, div_pow]; linarith
  have ha0 : 0 ≤ arcsin u := arcsin_nonneg.mpr hu0
  have ha1 : arcsin u ≤ π / 2 := arcsin_le_pi_div_two u
  have hc : cos (2 * arcsin u) = 1 - 2 * u ^ 2 := by
    rw [cos_two_mul, cos_sq', sin_arcsin (by linarith) hu1]; ring
  rw [hin, ← hc, arccos_cos (by linarith) (by linarith)]

/-! ## Triangles, chains and `d_L` -/

section Chains

variable {ι : Type*} (V : ι → Space) (Tri : Finset (ι × ι × ι)) (s : ℝ)

/-- The point of the planar triangle `t` with barycentric coordinates `(1 - a - b, a, b)`. -/
def Bary (t : ι × ι × ι) (a b : ℝ) : Space := bary (V t.1) (V t.2.1) (V t.2.2) a b

/-- `p` is the radial projection of the point `(a, b)` of the planar triangle `t`. -/
def OnTri (t : ι × ι × ι) (p : Space) (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ p = ‖Bary V t a b‖⁻¹ • Bary V t a b

/-- The closed spherical triangle. -/
def region (t : ι × ι × ι) : Set Space := {p | ∃ a b, OnTri V t p a b}

/-- One step of a chain: `p, q ∈ region t`, at flat distance `ℓ` in `Δ_s`. -/
def Step (t : ι × ι × ι) (p q : Space) (ℓ : ℝ) : Prop :=
  ∃ a b a' b', OnTri V t p a b ∧ OnTri V t q a' b' ∧ ℓ = √(refSq s (a - a') (b - b'))

/-- A chain from `x` to `y` through triangles of `Tri`. -/
structure Chain (x y : Space) where
  m : ℕ
  pt : ℕ → Space
  tri : ℕ → ι × ι × ι
  len : ℕ → ℝ
  start : pt 0 = x
  stop : pt m = y
  mem : ∀ k < m, tri k ∈ Tri
  step : ∀ k < m, Step V s (tri k) (pt k) (pt (k + 1)) (len k)

variable {V Tri s}

/-- The `g_L`-length of a chain. -/
def Chain.cost {x y : Space} (c : Chain V Tri s x y) : ℝ := ∑ k ∈ Finset.range c.m, c.len k

variable (V Tri s) in
/-- The lattice metric. -/
def dL (x y : Space) : ℝ := sInf (Set.range (fun c : Chain V Tri s x y => c.cost))

theorem Step.len_nonneg {t : ι × ι × ι} {p q : Space} {ℓ : ℝ} (h : Step V s t p q ℓ) : 0 ≤ ℓ := by
  obtain ⟨a, b, a', b', -, -, rfl⟩ := h; exact Real.sqrt_nonneg _

theorem Chain.cost_nonneg {x y : Space} (c : Chain V Tri s x y) : 0 ≤ c.cost :=
  Finset.sum_nonneg fun k hk => (c.step k (Finset.mem_range.mp hk)).len_nonneg

theorem dL_le {x y : Space} (c : Chain V Tri s x y) : dL V Tri s x y ≤ c.cost :=
  csInf_le ⟨0, by rintro _ ⟨c', rfl⟩; exact c'.cost_nonneg⟩ ⟨c, rfl⟩

/-- The empty chain. -/
def Chain.nil (t₀ : ι × ι × ι) (x : Space) : Chain V Tri s x x where
  m := 0
  pt := fun _ => x
  tri := fun _ => t₀
  len := fun _ => 0
  start := rfl
  stop := rfl
  mem := fun k hk => absurd hk (Nat.not_lt_zero k)
  step := fun k hk => absurd hk (Nat.not_lt_zero k)

theorem Chain.nil_cost (t₀ : ι × ι × ι) (x : Space) :
    (Chain.nil (V := V) (Tri := Tri) (s := s) t₀ x).cost = 0 := by
  simp [Chain.cost, Chain.nil]

/-- Prepend one step to a chain. -/
def Chain.cons {t : ι × ι × ι} (ht : t ∈ Tri) {p q y : Space} {ℓ : ℝ} (h : Step V s t p q ℓ)
    (c : Chain V Tri s q y) : Chain V Tri s p y where
  m := c.m + 1
  pt := fun k => if k = 0 then p else c.pt (k - 1)
  tri := fun k => if k = 0 then t else c.tri (k - 1)
  len := fun k => if k = 0 then ℓ else c.len (k - 1)
  start := by simp
  stop := by simp [c.stop]
  mem := by
    intro k hk
    rcases k with _ | k
    · simpa using ht
    · simpa using c.mem k (by omega)
  step := by
    intro k hk
    rcases k with _ | k
    · simpa [c.start] using h
    · simpa using c.step k (by omega)

theorem Chain.cons_cost {t : ι × ι × ι} (ht : t ∈ Tri) {p q y : Space} {ℓ : ℝ}
    (h : Step V s t p q ℓ) (c : Chain V Tri s q y) : (Chain.cons ht h c).cost = ℓ + c.cost := by
  simp only [Chain.cost, Chain.cons]
  rw [Finset.sum_range_succ']
  simp [add_comm]

/-! ## Points of triangles -/

theorem OnTri.norm_eq_one {t : ι × ι × ι} {p : Space} {a b : ℝ} (h : OnTri V t p a b)
    (hnz : Bary V t a b ≠ 0) : ‖p‖ = 1 := by
  rw [h.2.2.2, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnz)]

variable (V) in
/-- Triangles whose planar points are never `0` (true for small triangles near the sphere). -/
def NonDeg (t : ι × ι × ι) : Prop := ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ 1 → Bary V t a b ≠ 0

theorem region_unit {t : ι × ι × ι} (hnd : NonDeg V t) {p : Space} (hp : p ∈ region V t) :
    ‖p‖ = 1 := by
  obtain ⟨a, b, h⟩ := hp
  exact h.norm_eq_one (hnd a b h.1 h.2.1 h.2.2.1)

theorem Chain.pt_unit {x y : Space} (c : Chain V Tri s x y) (hx : ‖x‖ = 1)
    (hnd : ∀ t ∈ Tri, NonDeg V t) : ∀ k ≤ c.m, ‖c.pt k‖ = 1 := by
  intro k hk
  rcases Nat.lt_or_ge k c.m with hlt | hge
  · obtain ⟨a, b, a', b', hp, -, -⟩ := c.step k hlt
    exact hp.norm_eq_one (hnd _ (c.mem k hlt) a b hp.1 hp.2.1 hp.2.2.1)
  · have hkm : k = c.m := le_antisymm hk hge
    rcases Nat.eq_zero_or_pos c.m with h0 | hpos
    · rw [hkm, h0, c.start]; exact hx
    · obtain ⟨a, b, a', b', -, hq, -⟩ := c.step (c.m - 1) (by omega)
      have := hq.norm_eq_one (hnd _ (c.mem _ (by omega)) a' b' hq.1 hq.2.1 hq.2.2.1)
      rwa [show c.m - 1 + 1 = c.m by omega, ← hkm] at this

/-! ## Good steps: flat length versus round distance -/

variable (hV : ∀ i, ‖V i‖ = 1)
include hV

theorem step_good {t : ι × ι × ι} (hs : 0 < s) (hs1 : s ≤ 0.02)
    (hg : triGood s (V t.1) (V t.2.1) (V t.2.2)) {p q : Space} {ℓ : ℝ} (h : Step V s t p q ℓ) :
    exp (-0.011) * ℓ ≤ angle p q ∧ angle p q ≤ exp 0.011 * ℓ := by
  obtain ⟨a, b, a', b', hp, hq, rfl⟩ := h
  obtain ⟨hlo, hup⟩ := good_step (hV _) (hV _) (hV _) hs hs1 hg hp.1 hp.2.1 hp.2.2.1 hq.1 hq.2.1
    hq.2.2.1
  obtain ⟨hP0, hQ0, -, -⟩ := good_chord (hV _) (hV _) (hV _) hs (by linarith) hg hp.1 hp.2.1
    hp.2.2.1 hq.1 hq.2.1 hq.2.2.1
  have hpu : ‖p‖ = 1 := hp.norm_eq_one hP0
  have hqu : ‖q‖ = 1 := hq.norm_eq_one hQ0
  have e : sphDist (‖bary (V t.1) (V t.2.1) (V t.2.2) a b‖⁻¹ • bary (V t.1) (V t.2.1) (V t.2.2) a b)
      (‖bary (V t.1) (V t.2.1) (V t.2.2) a' b'‖⁻¹ • bary (V t.1) (V t.2.1) (V t.2.2) a' b') =
      angle p q := by
    rw [← sphDist_eq_angle hpu hqu, hp.2.2.2, hq.2.2.2]; rfl
  rw [e] at hlo hup
  exact ⟨hlo, hup⟩

/-! ## Lower bound of `lem:dist` -/

/-- **Lower bound** for one chain: `∠(x, y) ≤ e^{0.011} · cost + D · #(bad triangles used)`. -/
theorem chain_lower (hs : 0 < s) (hs1 : s ≤ 0.02) (bad : ι × ι × ι → Prop) [DecidablePred bad]
    [DecidableEq ι] (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ bad t → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (D : ℝ) (hD : 0 ≤ D)
    (hdiam : ∀ t ∈ Tri, bad t → ∀ p ∈ region V t, ∀ q ∈ region V t, angle p q ≤ D)
    {x y : Space} (hx : ‖x‖ = 1) (c : Chain V Tri s x y) :
    angle x y ≤ exp 0.011 * c.cost + D * (badSet c.tri bad 0 c.m).card := by
  have hu := c.pt_unit hx hnd
  set P : ℕ → Space := fun i => c.pt (min i c.m) with hP
  have hPk : ∀ k ≤ c.m, P k = c.pt k := fun k hk => by simp [hP, min_eq_left hk]
  have h := chain_surgery (α := ℕ) id c.tri bad (fun i j => angle (P i) (P j))
    (fun i j => if j = i + 1 then c.len i else 0) c.m (exp 0.011) D (exp_pos _).le hD
    (fun i => by
      have : P i ≠ 0 := by
        rw [hP]; exact norm_ne_zero_iff.mp (by rw [hu _ (min_le_right _ _)]; norm_num)
      simp [angle_self this])
    (fun i j k => angle_le_angle_add_angle _ _ _)
    (fun k hk => by simpa using (c.step k hk).len_nonneg)
    (fun k hk hb => by
      simp only [id]
      rw [if_pos trivial, hPk k hk.le, hPk (k + 1) hk]
      exact (step_good hV hs hs1 (hgood _ (c.mem k hk) hb) (c.step k hk)).2)
    (fun k l hkl hlm hT hb => by
      simp only [id]
      rw [hPk k (by omega), hPk (l + 1) hlm]
      have ht := c.mem k (by omega)
      obtain ⟨a, b, a', b', hp, -, -⟩ := c.step k (by omega)
      obtain ⟨a₂, b₂, a₂', b₂', -, hq, -⟩ := c.step l hlm
      rw [hT] at hq
      exact hdiam _ ht hb _ ⟨a, b, hp⟩ _ ⟨a₂', b₂', hq⟩)
    0 (Nat.zero_le _)
  simp only [id] at h
  rw [hPk 0 (Nat.zero_le _), hPk c.m le_rfl, c.start, c.stop] at h
  have e : ∑ k ∈ Finset.Ico 0 c.m, (if True then c.len k else 0) = c.cost := by
    rw [← Finset.range_eq_Ico]; unfold Chain.cost
    exact Finset.sum_congr rfl fun k _ => if_pos trivial
  rw [e] at h
  exact h

/-- **Lower bound of `lem:dist`** for `d_L`: if every chain from `x` to `y` uses at most `nT`
bad triangles (e.g. `nT` = number of bad triangles of `Tri`), then
`∠(x, y) ≤ e^{0.011} d_L(x, y) + D · nT`. -/
theorem dL_lower (hs : 0 < s) (hs1 : s ≤ 0.02) (bad : ι × ι × ι → Prop) [DecidablePred bad]
    [DecidableEq ι] (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ bad t → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (D : ℝ) (hD : 0 ≤ D)
    (hdiam : ∀ t ∈ Tri, bad t → ∀ p ∈ region V t, ∀ q ∈ region V t, angle p q ≤ D)
    {x y : Space} (hx : ‖x‖ = 1) (hne : Nonempty (Chain V Tri s x y)) (nT : ℕ)
    (hnT : ∀ c : Chain V Tri s x y, (badSet c.tri bad 0 c.m).card ≤ nT) :
    angle x y ≤ exp 0.011 * dL V Tri s x y + D * nT := by
  have hpos := exp_pos (0.011 : ℝ)
  have key : (angle x y - D * nT) / exp 0.011 ≤ dL V Tri s x y := by
    apply le_csInf (Set.range_nonempty_iff_nonempty.mpr hne)
    rintro _ ⟨c, rfl⟩
    have h1 := chain_lower hV hs hs1 bad hnd hgood D hD hdiam hx c
    have h2 : D * ((badSet c.tri bad 0 c.m).card : ℝ) ≤ D * nT :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hnT c) hD
    rw [div_le_iff₀ hpos]; linarith
  rw [div_le_iff₀ hpos] at key; linarith

end Chains

/-! ## Greedy subdivision of an interval by finitely many closed sets -/

/-- Greedy subdivision: if finitely many closed sets `I t` (`t ∈ S`) cover `[0, θ]`, then
`[x, θ]` is split as `x = φ₀ < φ₁ < ⋯ < φ_m = θ` with `φ_k, φ_{k+1} ∈ I (T k)` and
`φ_{k+1} = max (I (T k) ∩ [φ_k, θ])`. -/
theorem greedy_chain {β : Type*} (S : Finset β) (I : β → Set ℝ) (hI : ∀ t ∈ S, IsClosed (I t))
    (θ : ℝ) (hcov : ∀ φ ∈ Set.Icc 0 θ, ∃ t ∈ S, φ ∈ I t) :
    ∀ x ∈ Set.Icc 0 θ, ∃ (m : ℕ) (φ : ℕ → ℝ) (T : ℕ → β), φ 0 = x ∧ φ m = θ ∧
      ∀ k < m, φ k < φ (k + 1) ∧ T k ∈ S ∧ φ k ∈ I (T k) ∧ φ (k + 1) ∈ I (T k) ∧
        ∀ y ∈ I (T k), φ k ≤ y → y ≤ θ → y ≤ φ (k + 1) := by
  classical
  let alive : ℝ → Finset β := fun x => S.filter (fun t => ∃ y ∈ I t, x < y ∧ y ≤ θ)
  suffices H : ∀ n, ∀ x ∈ Set.Icc 0 θ, (alive x).card ≤ n → ∃ (m : ℕ) (φ : ℕ → ℝ) (T : ℕ → β),
      φ 0 = x ∧ φ m = θ ∧
      ∀ k < m, φ k < φ (k + 1) ∧ T k ∈ S ∧ φ k ∈ I (T k) ∧ φ (k + 1) ∈ I (T k) ∧
        ∀ y ∈ I (T k), φ k ≤ y → y ≤ θ → y ≤ φ (k + 1) from
    fun x hx => H _ x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hcard
  obtain ⟨t0, ht0S, ht0x⟩ := hcov x hx
  rcases eq_or_lt_of_le hx.2 with hxθ | hxθ
  · exact ⟨0, fun _ => x, fun _ => t0, rfl, hxθ, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  set A := S.filter (fun t => x ∈ I t) with hA
  have hJ : ∀ t ∈ A, IsCompact (I t ∩ Set.Icc x θ) := fun t ht =>
    isCompact_Icc.inter_left (hI t (Finset.mem_filter.mp ht).1)
  let ψ : β → ℝ := fun t => sSup (I t ∩ Set.Icc x θ)
  have hψmem : ∀ t ∈ A, ψ t ∈ I t ∩ Set.Icc x θ := fun t ht =>
    (hJ t ht).sSup_mem ⟨x, (Finset.mem_filter.mp ht).2, le_rfl, hxθ.le⟩
  have hψge : ∀ t ∈ A, ∀ y ∈ I t ∩ Set.Icc x θ, y ≤ ψ t := fun t ht y hy =>
    le_csSup (hJ t ht).bddAbove hy
  have hAne : A.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨ht0S, ht0x⟩⟩
  obtain ⟨ts, htsA, htsmax⟩ := A.exists_max_image ψ hAne
  obtain ⟨hψI, hψx, hψθ⟩ := hψmem ts htsA
  have hlt : x < ψ ts := by
    by_contra hle
    push Not at hle
    let U := ⋃ t ∈ S.filter (fun t => x ∉ I t), I t
    have hUc : IsClosed U :=
      isClosed_biUnion_finset (fun t ht => hI t (Finset.mem_filter.mp ht).1)
    have hxU : x ∉ U := by
      simp only [U, Set.mem_iUnion, Finset.mem_filter, exists_prop, not_exists, not_and]
      intro t ht hxt; exact ht.2 hxt
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUc.isOpen_compl x hxU
    have hy1 : x < min (x + δ / 2) θ := lt_min (by linarith) hxθ
    have hy2 : min (x + δ / 2) θ ≤ θ := min_le_right _ _
    have hy3 : min (x + δ / 2) θ ≤ x + δ / 2 := min_le_left _ _
    obtain ⟨t, htS, hyt⟩ := hcov (min (x + δ / 2) θ) ⟨by linarith [hx.1], hy2⟩
    by_cases hxt : x ∈ I t
    · have htA : t ∈ A := Finset.mem_filter.mpr ⟨htS, hxt⟩
      have h1 := hψge t htA _ ⟨hyt, hy1.le, hy2⟩
      have h2 := htsmax t htA
      linarith
    · have hyU : min (x + δ / 2) θ ∈ U := by
        simp only [U, Set.mem_iUnion, Finset.mem_filter, exists_prop]
        exact ⟨t, ⟨htS, hxt⟩, hyt⟩
      have hyb : min (x + δ / 2) θ ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith
      exact hball hyb hyU
  have hsub : alive (ψ ts) ⊂ alive x := by
    have hss : alive (ψ ts) ⊆ alive x := by
      intro t ht
      simp only [alive, Finset.mem_filter] at ht ⊢
      obtain ⟨htS, y, hy, hy1, hy2⟩ := ht
      exact ⟨htS, y, hy, by linarith, hy2⟩
    rw [Finset.ssubset_iff_of_subset hss]
    refine ⟨ts, ?_, ?_⟩
    · simp only [alive, Finset.mem_filter]
      exact ⟨(Finset.mem_filter.mp htsA).1, ψ ts, hψI, hlt, hψθ⟩
    · simp only [alive, Finset.mem_filter, not_and, not_exists]
      intro _ y hy hy1 hy2
      have := hψge ts htsA y ⟨hy, by linarith, hy2⟩
      linarith
  have hc := Finset.card_lt_card hsub
  obtain ⟨m, φ, T, h0, hm, hk⟩ :=
    ih (alive (ψ ts)).card (by omega) (ψ ts) ⟨by linarith [hx.1], hψθ⟩ le_rfl
  refine ⟨m + 1, fun k => if k = 0 then x else φ (k - 1),
    fun k => if k = 0 then ts else T (k - 1), by simp, by simp [hm], ?_⟩
  intro k hk'
  rcases k with _ | k
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h0]
    exact ⟨hlt, (Finset.mem_filter.mp htsA).1, (Finset.mem_filter.mp htsA).2, hψI,
      fun y hy hy1 hy2 => hψge ts htsA y ⟨hy, hy1, hy2⟩⟩
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact hk k (by omega)

theorem mono_of_steps {φ : ℕ → ℝ} {m : ℕ} (h : ∀ k < m, φ k ≤ φ (k + 1)) :
    ∀ j ≤ m, ∀ i ≤ j, φ i ≤ φ j := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [Nat.le_zero.mp hi]
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge i (j + 1) with h1 | h1
    · exact (ih (by omega) i (by omega)).trans (h j (by omega))
    · rw [le_antisymm hi h1]

/-- In the greedy subdivision every set is used at most once. -/
theorem greedy_inj {β : Type*} {I : β → Set ℝ} {θ : ℝ} {m : ℕ} {φ : ℕ → ℝ} {T : ℕ → β}
    (hm : φ m = θ)
    (hk : ∀ k < m, φ k < φ (k + 1) ∧ φ (k + 1) ∈ I (T k) ∧
      ∀ y ∈ I (T k), φ k ≤ y → y ≤ θ → y ≤ φ (k + 1)) :
    ∀ k < m, ∀ l < m, T k = T l → k = l := by
  have hmono := mono_of_steps (fun k hk' => (hk k hk').1.le)
  have key : ∀ k < m, ∀ l < m, k < l → T k ≠ T l := by
    intro k hkm l hlm hkl hT
    obtain ⟨-, -, hmax⟩ := hk k hkm
    obtain ⟨hl, hmem, -⟩ := hk l hlm
    rw [← hT] at hmem
    have h1 := hmono (l + 1) hlm k (by omega)
    have h2 := hmono m le_rfl (l + 1) hlm
    have h3 := hmono l hlm.le (k + 1) hkl
    have := hmax _ hmem h1 (hm ▸ h2)
    linarith
  intro k hkm l hlm hT
  rcases lt_trichotomy k l with h | h | h
  · exact absurd hT (key k hkm l hlm h)
  · exact h
  · exact absurd hT.symm (key l hlm k hkm h)

/-! ## Great-circle arcs -/

theorem exists_perp {z : Space} (hz : ‖z‖ = 1) : ∃ e : Space, ‖e‖ = 1 ∧ ⟪z, e⟫ = 0 := by
  haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hfr := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hz0
  have hne : (ℝ ∙ z)ᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hfr; norm_num at hfr
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  · rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu, mul_zero]

/-- Every unit `w` lies on a great circle through the unit `z`:
`w = cos ∠(z,w) · z + sin ∠(z,w) · e` with `e ⊥ z` a unit vector. -/
theorem great_circle {z w : Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∃ e : Space, ‖e‖ = 1 ∧ ⟪z, e⟫ = 0 ∧ w = cos (angle z w) • z + sin (angle z w) • e := by
  set c := ⟪z, w⟫ with hc
  have hwz : ⟪w, z⟫ = c := real_inner_comm z w
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hcb : |c| ≤ 1 := by
    have := abs_real_inner_le_norm z w; rw [hz, hw] at this; linarith
  obtain ⟨hc1, hc2⟩ := abs_le.mp hcb
  set v := w - c • z with hv
  have hzv : ⟪z, v⟫ = 0 := by
    rw [hv, inner_sub_right, real_inner_smul_right, hzz, ← hc]; ring
  have hv2 : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    rw [hv, norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
      hz, hw, hwz]; ring
  have hsin : sin (angle z w) = ‖v‖ := by
    rw [angle_unit hz hw, ← hc, sin_arccos, ← hv2, Real.sqrt_sq (norm_nonneg _)]
  have hcos : cos (angle z w) = c := by
    rw [angle_unit hz hw, ← hc, cos_arccos (by linarith) (by linarith)]
  obtain ⟨e, he, hze, hve⟩ : ∃ e : Space, ‖e‖ = 1 ∧ ⟪z, e⟫ = 0 ∧ v = ‖v‖ • e := by
    by_cases hv0 : v = 0
    · obtain ⟨e, he, hze⟩ := exists_perp hz
      exact ⟨e, he, hze, by rw [hv0, norm_zero, zero_smul]⟩
    · refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      · rw [real_inner_smul_right, hzv, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
  refine ⟨e, he, hze, ?_⟩
  rw [hcos, hsin, ← hve, hv]; abel

/-- The unit-speed great circle `φ ↦ cos φ · z + sin φ · e`. -/
def arc (z e : Space) (φ : ℝ) : Space := cos φ • z + sin φ • e

theorem arc_continuous (z e : Space) : Continuous (arc z e) := by
  unfold arc; fun_prop

section ArcProps

variable {z e : Space} (hz : ‖z‖ = 1) (he : ‖e‖ = 1) (hze : ⟪z, e⟫ = 0)
include hz he hze

theorem arc_inner (φ₁ φ₂ : ℝ) : ⟪arc z e φ₁, arc z e φ₂⟫ = cos (φ₂ - φ₁) := by
  have hez : ⟪e, z⟫ = 0 := by rw [real_inner_comm]; exact hze
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  simp only [arc, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hzz, hee, hze, hez]
  rw [cos_sub]; ring

theorem arc_norm (φ : ℝ) : ‖arc z e φ‖ = 1 := by
  have h := arc_inner hz he hze φ φ
  rw [sub_self, cos_zero, real_inner_self_eq_norm_sq] at h
  have h0 := norm_nonneg (arc z e φ)
  nlinarith

theorem arc_angle {φ₁ φ₂ : ℝ} (h12 : φ₁ ≤ φ₂) (hπ : φ₂ - φ₁ ≤ π) :
    angle (arc z e φ₁) (arc z e φ₂) = φ₂ - φ₁ := by
  rw [angle_unit (arc_norm hz he hze _) (arc_norm hz he hze _), arc_inner hz he hze,
    arccos_cos (by linarith) hπ]

end ArcProps

/-! ## Closedness of the spherical triangles -/

section Upper

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}

variable (V) in
theorem region_closed (t : ι × ι × ι) (hnd : NonDeg V t) : IsClosed (region V t) := by
  let K : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have hKc : IsCompact K := by
    apply (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := ((1 : ℝ), (1 : ℝ)))).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      exact ⟨⟨ha, hb⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩
  have hB : Continuous (fun q : ℝ × ℝ => Bary V t q.1 q.2) := by
    unfold Bary bary; fun_prop
  have hf : ContinuousOn (fun q : ℝ × ℝ => ‖Bary V t q.1 q.2‖⁻¹ • Bary V t q.1 q.2) K := by
    exact (hB.norm.continuousOn.inv₀
      (fun q hq => norm_ne_zero_iff.mpr (hnd q.1 q.2 hq.1 hq.2.1 hq.2.2))).smul hB.continuousOn
  have hR : region V t = (fun q : ℝ × ℝ => ‖Bary V t q.1 q.2‖⁻¹ • Bary V t q.1 q.2) '' K := by
    ext p; constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩; exact ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩; exact ⟨a, b, ha, hb, hab, rfl⟩
  rw [hR]; exact (hKc.image_of_continuousOn hf).isClosed

/-! ## Upper bound of `lem:dist` -/

variable (hV : ∀ i, ‖V i‖ = 1)
include hV

open Classical in
/-- **Upper bound of `lem:dist`.**  If the spherical triangles of `Tri` cover the sphere, then
for unit `z, w` there is a chain (along a minor great-circle arc) with
`cost ≤ e^{0.011} ∠(z, w) + s · #(bad triangles meeting that arc)`.  A bad triangle is counted
only if it contains a point `p` with `∠(z,p) + ∠(p,w) = ∠(z,w)`. -/
theorem chain_upper (hs : 0 < s) (hs1 : s ≤ 0.02) (bad : ι × ι × ι → Prop)
    (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ bad t → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (hcover : ∀ p : Space, ‖p‖ = 1 → ∃ t ∈ Tri, p ∈ region V t)
    {z w : Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ∃ c : Chain V Tri s z w, c.cost ≤ exp 0.011 * angle z w + s *
      (Tri.filter (fun t => bad t ∧ ∃ p ∈ region V t, angle z p + angle p w = angle z w)).card := by
  obtain ⟨e, he, hze, hwe⟩ := great_circle hz hw
  set θ := angle z w with hθ
  have hθ0 : 0 ≤ θ := angle_nonneg _ _
  have hθπ : θ ≤ π := angle_le_pi _ _
  have hσ0 : arc z e 0 = z := by simp [arc]
  have hσθ : arc z e θ = w := hwe.symm
  let I : ι × ι × ι → Set ℝ := fun t => arc z e ⁻¹' region V t
  have hI : ∀ t ∈ Tri, IsClosed (I t) := fun t ht =>
    (region_closed V t (hnd t ht)).preimage (arc_continuous z e)
  obtain ⟨m, φ, T, h0, hm, hk⟩ := greedy_chain Tri I hI θ
    (fun φ _ => hcover _ (arc_norm hz he hze φ)) 0 ⟨le_rfl, hθ0⟩
  have hmono := mono_of_steps (fun k hk' => (hk k hk').1.le)
  have hφ : ∀ k ≤ m, 0 ≤ φ k ∧ φ k ≤ θ := fun k hkm =>
    ⟨h0 ▸ hmono k hkm 0 (Nat.zero_le _), hm ▸ hmono m le_rfl k hkm⟩
  have hinj := greedy_inj hm (fun k hk' => ⟨(hk k hk').1, (hk k hk').2.2.2.1, (hk k hk').2.2.2.2⟩)
  have hex : ∀ k, k < m → ∃ ℓ, Step V s (T k) (arc z e (φ k)) (arc z e (φ (k + 1))) ℓ ∧
      ℓ ≤ exp 0.011 * (φ (k + 1) - φ k) + (if bad (T k) then s else 0) := by
    intro k hkm
    obtain ⟨hlt, hT, ⟨a, b, hp⟩, ⟨a', b', hq⟩, -⟩ := hk k hkm
    refine ⟨_, ⟨a, b, a', b', hp, hq, rfl⟩, ?_⟩
    by_cases hb : bad (T k)
    · rw [if_pos hb]
      have h1 : √(refSq s (a - a') (b - b')) ≤ s := by
        calc √(refSq s (a - a') (b - b'))
            ≤ √(s ^ 2) := Real.sqrt_le_sqrt (ref_diam hp.1 hp.2.1 hp.2.2.1 hq.1 hq.2.1 hq.2.2.1)
          _ = s := Real.sqrt_sq hs.le
      have h2 : 0 ≤ exp 0.011 * (φ (k + 1) - φ k) := mul_nonneg (exp_pos _).le (by linarith)
      linarith
    · rw [if_neg hb, add_zero]
      have hst := (step_good hV hs hs1 (hgood _ hT hb) ⟨a, b, a', b', hp, hq, rfl⟩).1
      have hk1 := hφ (k + 1) hkm
      have hk0 := hφ k hkm.le
      rw [arc_angle hz he hze hlt.le (by linarith)] at hst
      calc √(refSq s (a - a') (b - b'))
          = exp 0.011 * (exp (-0.011) * √(refSq s (a - a') (b - b'))) := by
            rw [← mul_assoc, ← exp_add]; norm_num
        _ ≤ exp 0.011 * (φ (k + 1) - φ k) := mul_le_mul_of_nonneg_left hst (exp_pos _).le
  choose! len hlen using hex
  let c : Chain V Tri s z w :=
    { m := m, pt := fun k => arc z e (φ k), tri := T, len := len,
      start := by simp only [h0, hσ0], stop := by simp only [hm, hσθ],
      mem := fun k hk' => (hk k hk').2.1, step := fun k hk' => (hlen k hk').1 }
  refine ⟨c, ?_⟩
  have e1 : ∑ k ∈ Finset.range m, exp 0.011 * (φ (k + 1) - φ k) = exp 0.011 * θ := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => φ k), hm, h0, sub_zero]
  have e2 : ∑ k ∈ Finset.range m, (if bad (T k) then s else 0) =
      s * ((Finset.range m).filter (fun k => bad (T k))).card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ((Finset.range m).filter (fun k => bad (T k))).card ≤
      (Tri.filter (fun t => bad t ∧ ∃ p ∈ region V t, angle z p + angle p w = θ)).card := by
    apply Finset.card_le_card_of_injOn T
    · intro k hk'
      have hk'' := Finset.mem_filter.mp hk'
      have hkm := Finset.mem_range.mp hk''.1
      obtain ⟨-, hT, hmem, -, -⟩ := hk k hkm
      refine Finset.mem_filter.mpr ⟨hT, hk''.2, arc z e (φ k), hmem, ?_⟩
      have hb := hφ k hkm.le
      have ha1 := arc_angle hz he hze hb.1 (by linarith)
      have ha2 := arc_angle hz he hze hb.2 (by linarith)
      rw [hσ0] at ha1; rw [hσθ] at ha2
      rw [ha1, ha2]; ring
    · intro k hk' l hl' hkl
      exact hinj k (Finset.mem_range.mp (Finset.mem_filter.mp hk').1)
        l (Finset.mem_range.mp (Finset.mem_filter.mp hl').1) hkl
  show ∑ k ∈ Finset.range m, len k ≤ _
  calc ∑ k ∈ Finset.range m, len k
      ≤ ∑ k ∈ Finset.range m, (exp 0.011 * (φ (k + 1) - φ k) + (if bad (T k) then s else 0)) :=
        Finset.sum_le_sum fun k hk' => (hlen k (Finset.mem_range.mp hk')).2
    _ = exp 0.011 * θ + s * ((Finset.range m).filter (fun k => bad (T k))).card := by
        rw [Finset.sum_add_distrib, e1, e2]
    _ ≤ _ := by
        have : (((Finset.range m).filter (fun k => bad (T k))).card : ℝ) ≤
            (Tri.filter (fun t => bad t ∧ ∃ p ∈ region V t, angle z p + angle p w = θ)).card := by
          exact_mod_cast hcard
        have := mul_le_mul_of_nonneg_left this hs.le
        linarith

open Classical in
/-- **Upper bound of `lem:dist`** for `d_L`. -/
theorem dL_upper (hs : 0 < s) (hs1 : s ≤ 0.02) (bad : ι × ι × ι → Prop)
    (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hgood : ∀ t ∈ Tri, ¬ bad t → triGood s (V t.1) (V t.2.1) (V t.2.2))
    (hcover : ∀ p : Space, ‖p‖ = 1 → ∃ t ∈ Tri, p ∈ region V t)
    {z w : Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    dL V Tri s z w ≤ exp 0.011 * angle z w + s *
      (Tri.filter (fun t => bad t ∧ ∃ p ∈ region V t, angle z p + angle p w = angle z w)).card := by
  obtain ⟨c, hc⟩ := chain_upper hV hs hs1 bad hnd hgood hcover hz hw
  exact (dL_le c).trans hc

theorem chain_nonempty (hs : 0 < s) (hs1 : s ≤ 0.02) (hnd : ∀ t ∈ Tri, NonDeg V t)
    (hcover : ∀ p : Space, ‖p‖ = 1 → ∃ t ∈ Tri, p ∈ region V t)
    {z w : Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) : Nonempty (Chain V Tri s z w) := by
  obtain ⟨c, -⟩ := chain_upper hV hs hs1 (fun _ => True) hnd (fun t _ h => absurd trivial h)
    hcover hz hw
  exact ⟨c⟩

end Upper

end RouteAGL
end RSZ
