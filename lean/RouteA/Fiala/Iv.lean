import Mathlib
import RouteA.Fiala.Lens

/-!
# Route A, item 8, M5 brick (g): from the right Dini bound to the integrated inequality (iv)


* (g1) `lam_usc`, `lam_lsc`: at **every** level, `limsup_{v↓u} Λ(v) ≤ Λ(u) ≤ liminf_{v↑u} Λ(v)`.
  By ray monotonicity (f1), rays alive at a nearby level and not alive at `u` start (or end)
  within distance `|v − u|` of `∂T`; these directions shrink to a finite set.
* (g2) `mono_fin`: a function with right Dini derivative `≤ 0` off a finite set and these
  one-sided controls is nonincreasing.
* (g3) `fiala_iv`: `Λ(t) ≤ Λ(x) + ∫_x^t h` for every `h ≥ Θ` (at generic levels) that is
  right-continuous at generic levels.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory Filter Topology ChandlerSpec
open scoped RealInnerProductSpace

/-! ### (g2) A monotonicity lemma -/

section Mono

/-- Sums of eventual upper bounds. -/
theorem ev_sum_le {ι : Type*} {l : Filter ℝ} (S : Finset ι) (φ : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, ∀ δ > 0, ∀ᶠ v in l, φ i v ≤ a i + δ) :
    ∀ δ > 0, ∀ᶠ v in l, ∑ i ∈ S, φ i v ≤ ∑ i ∈ S, a i + δ := by
  intro δ hδ
  have hδ' : 0 < δ / (S.card + 1) := by positivity
  filter_upwards [(Filter.eventually_all_finset S).2 fun i hi => h i hi _ hδ'] with v hv
  calc ∑ i ∈ S, φ i v ≤ ∑ i ∈ S, (a i + δ / (S.card + 1)) := Finset.sum_le_sum hv
    _ = ∑ i ∈ S, a i + S.card * (δ / (S.card + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, a i + δ := by
        have : (S.card : ℝ) * (δ / (S.card + 1)) ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        linarith

/-- **Monotonicity on an interval without exceptions.** -/
theorem mono_open {F : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hD : ∀ u ∈ Ioo c d, ∀ ε > 0, ∀ᶠ v in 𝓝[>] u, F v ≤ F u + (v - u) * ε)
    (hL : ∀ u ∈ Ioc c d, ∀ δ > 0, ∀ᶠ v in 𝓝[<] u, F u ≤ F v + δ)
    (hR : ∀ δ > 0, ∀ᶠ v in 𝓝[>] c, F v ≤ F c + δ) : F d ≤ F c := by
  have step : ∀ x ∈ Ioo c d, F d ≤ F x := by
    intro x hx
    have key : ∀ ε > 0, F d ≤ F x + ε * (d - x) := by
      intro ε hε
      set A := {z | z ∈ Icc x d ∧ F z ≤ F x + ε * (z - x)} with hA
      have hxA : x ∈ A := ⟨⟨le_rfl, hx.2.le⟩, by simp⟩
      have hbdd : BddAbove A := ⟨d, fun z hz => hz.1.2⟩
      set σ := sSup A with hσ
      have hxσ : x ≤ σ := le_csSup hbdd hxA
      have hσd : σ ≤ d := csSup_le ⟨x, hxA⟩ fun z hz => hz.1.2
      have hσA : σ ∈ A := by
        refine ⟨⟨hxσ, hσd⟩, ?_⟩
        rcases hxσ.eq_or_lt with h | h
        · rw [← h]; simp
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        obtain ⟨l, hl, hlsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).mp
          (hL σ ⟨hx.1.trans_le hxσ, hσd⟩ δ hδ)
        obtain ⟨a, haA, hla⟩ := exists_lt_of_lt_csSup ⟨x, hxA⟩ hl
        have haσ : a ≤ σ := le_csSup hbdd haA
        rcases haσ.eq_or_lt with e | e
        · rw [← e]; linarith [haA.2]
        · have := hlsub ⟨hla, e⟩
          simp only [mem_setOf_eq] at this
          nlinarith [haA.2]
      have hσd' : σ = d := by
        by_contra hne
        have hlt : σ < d := lt_of_le_of_ne hσd hne
        obtain ⟨v, hv1, hv2⟩ := ((hD σ ⟨hx.1.trans_le hxσ, hlt⟩ ε hε).and
          (Ioo_mem_nhdsGT hlt)).exists
        have hvA : v ∈ A := ⟨⟨hxσ.trans hv2.1.le, hv2.2.le⟩, by nlinarith [hσA.2]⟩
        exact absurd (le_csSup hbdd hvA) (not_le.mpr hv2.1)
      have := hσA.2
      rw [hσd'] at this
      exact this
    refine le_of_forall_pos_le_add fun e he => ?_
    have hdx : 0 < d - x := by linarith [hx.2]
    have := key (e / (d - x)) (by positivity)
    rwa [div_mul_cancel₀ _ hdx.ne'] at this
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨v, hv1, hv2⟩ := ((hR δ hδ).and (Ioo_mem_nhdsGT hcd)).exists
  linarith [step v hv2]

/-- **Monotonicity with finitely many exceptions**: right Dini derivative `≤ 0` off a finite
set `S`, left lower and right upper semicontinuity everywhere. -/
theorem mono_fin {F : ℝ → ℝ} {a t : ℝ} (S : Finset ℝ)
    (hD : ∀ u ∈ Ioo a t, u ∉ S → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u, F v ≤ F u + (v - u) * ε)
    (hL : ∀ u ∈ Ioc a t, ∀ δ > 0, ∀ᶠ v in 𝓝[<] u, F u ≤ F v + δ)
    (hR : ∀ u ∈ Ico a t, ∀ δ > 0, ∀ᶠ v in 𝓝[>] u, F v ≤ F u + δ) :
    ∀ x ∈ Ico a t, F t ≤ F x := by
  classical
  suffices H : ∀ n : ℕ, ∀ x ∈ Ico a t, (S.filter (· ∈ Ioo x t)).card ≤ n → F t ≤ F x from
    fun x hx => H _ x hx le_rfl
  have base : ∀ x ∈ Ico a t, S.filter (· ∈ Ioo x t) = ∅ → F t ≤ F x := by
    intro x hx h0
    refine mono_open hx.2 (fun u hu => hD u ⟨hx.1.trans_lt hu.1, hu.2⟩ fun huS => ?_)
      (fun u hu => hL u ⟨hx.1.trans_lt hu.1, hu.2⟩) (hR x hx)
    have : u ∈ S.filter (· ∈ Ioo x t) := Finset.mem_filter.mpr ⟨huS, hu⟩
    rw [h0] at this; exact absurd this (Finset.notMem_empty _)
  intro n
  induction n with
  | zero => exact fun x hx h => base x hx (Finset.card_eq_zero.mp (Nat.le_zero.mp h))
  | succ n ih =>
    intro x hx hcard
    by_cases h0 : S.filter (· ∈ Ioo x t) = ∅
    · exact base x hx h0
    have hne : (S.filter (· ∈ Ioo x t)).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
    set m := (S.filter (· ∈ Ioo x t)).min' hne with hm
    have hmS := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    rw [← hm] at hmS
    have h1 : F m ≤ F x := by
      refine mono_open hmS.1 (fun u hu => hD u ⟨hx.1.trans_lt hu.1, hu.2.trans hmS.2⟩
        fun huS => ?_) (fun u hu => hL u ⟨hx.1.trans_lt hu.1, hu.2.trans hmS.2.le⟩) (hR x hx)
      have : m ≤ u := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨huS, hu.1, hu.2.trans hmS.2⟩)
      linarith [hu.2]
    have h2 : F t ≤ F m := by
      refine ih m ⟨hx.1.trans hmS.1.le, hmS.2⟩ ?_
      have hsub : S.filter (· ∈ Ioo m t) ⊆ (S.filter (· ∈ Ioo x t)).erase m := by
        intro u hu
        obtain ⟨huS, hu1, hu2⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_erase.mpr ⟨hu1.ne', Finset.mem_filter.mpr ⟨huS, hmS.1.trans hu1, hu2⟩⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ hne)] at this
      omega
    linarith

end Mono

/-! ### (g1) One-sided semicontinuity of `Λ` at every level -/

section Semi

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

/-- Subsets of `(0, 2π]` have finite measure. -/
theorem fin_Ioc {S : Set ℝ} (h : S ⊆ Ioc 0 (2 * π)) : volume S ≠ ⊤ :=
  ((measure_mono h).trans_lt measure_Ioc_lt_top).ne

theorem vol_le_two_pi (S : Set ℝ) : volume.real (S ∩ Ioc 0 (2 * π)) ≤ 2 * π := by
  have := measureReal_mono (μ := volume) (inter_subset_right (s := S) (t := Ioc 0 (2 * π)))
    (fin_Ioc subset_rfl)
  rwa [Real.volume_real_Ioc_of_le (by positivity), sub_zero] at this

/-- Shrinking sets with null intersection eventually have small measure. -/
theorem shrink_small {N : ℕ → Set ℝ} (hm : ∀ n, MeasurableSet (N n)) (ha : Antitone N)
    (hsub : ∀ n, N n ⊆ Ioc 0 (2 * π)) (h0 : volume (⋂ n, N n) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, volume.real (N n) < ε := by
  have ht := tendsto_measure_iInter_atTop (μ := volume) (fun n => (hm n).nullMeasurableSet) ha
    ⟨0, fin_Ioc (hsub 0)⟩
  rw [h0] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 (ENNReal.ofReal ε)
    (by simpa using hε)).exists
  exact ⟨n, by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal (fin_Ioc (hsub n)) ENNReal.ofReal_ne_top).2 hn |>.trans_eq
      (ENNReal.toReal_ofReal hε.le)⟩

theorem isClosed_Tcl (s : ℝ) : IsClosed (Tcl s) :=
  (isClosed_le continuous_const (continuous_coA s)).inter ((isClosed_le continuous_const
    (continuous_coB s)).inter (isClosed_le ((continuous_coA s).add (continuous_coB s))
      continuous_const))

theorem continuous_circPt (c : ℂ) (r : ℝ) : Continuous fun θ : ℝ => c + (r : ℂ) * dir θ :=
  continuous_const.add (continuous_const.mul continuous_dir)

variable (s) in
/-- Directions whose circle point is outside `T°` but within `η` of `T°`. -/
def Nout (c : ℂ) (r η : ℝ) : Set ℝ :=
  Ioc 0 (2 * π) ∩ ((fun θ : ℝ => c + (r : ℂ) * dir θ) ⁻¹'
    ((Topen s)ᶜ ∩ ⋃ z ∈ Topen s, Metric.ball z η))

variable (s) in
/-- Directions whose circle point is in `T°` but within `η` of its complement. -/
def Nin (c : ℂ) (r η : ℝ) : Set ℝ :=
  Ioc 0 (2 * π) ∩ ((fun θ : ℝ => c + (r : ℂ) * dir θ) ⁻¹'
    (Topen s ∩ ⋃ z ∈ (Topen s)ᶜ, Metric.ball z η))

theorem measurableSet_Nout (c : ℂ) (r η : ℝ) : MeasurableSet (Nout s c r η) :=
  measurableSet_Ioc.inter ((continuous_circPt c r).measurable
    ((isOpen_Topen s).isClosed_compl.measurableSet.inter
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet))

theorem measurableSet_Nin (c : ℂ) (r η : ℝ) : MeasurableSet (Nin s c r η) :=
  measurableSet_Ioc.inter ((continuous_circPt c r).measurable
    ((isOpen_Topen s).measurableSet.inter
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet))

theorem ball_anti {S : Set ℂ} {η η' : ℝ} (h : η' ≤ η) :
    (⋃ z ∈ S, Metric.ball z η') ⊆ ⋃ z ∈ S, Metric.ball z η := by
  intro x hx
  simp only [mem_iUnion] at hx ⊢
  obtain ⟨z, hz, hx⟩ := hx
  exact ⟨z, hz, Metric.ball_subset_ball h hx⟩

theorem one_div_anti : Antitone fun n : ℕ => (1 : ℝ) / (n + 1) := by
  intro m n hmn
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ hmn

include hs in
theorem nout_small (c : ℂ) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, volume.real (Nout s c r (1 / (n + 1))) < ε := by
  classical
  refine shrink_small (fun n => measurableSet_Nout c r _)
    (fun m n hmn => inter_subset_inter_right _ (preimage_mono
      (inter_subset_inter_right _ (ball_anti (one_div_anti hmn)))))
    (fun n => inter_subset_left) ?_ hε
  have hfin := bd_finite hs c r
  refine measure_mono_null (t := ⋃ x ∈ {x | ‖x - c‖ = r ∧ x ∈ Tcl s ∧ x ∉ Topen s},
    {θ | θ ∈ Ioc 0 (2 * π) ∧ dir θ = (x - c) / r}) ?_
    ((hfin.biUnion fun x _ => finite_dir_eq _).measure_zero _)
  intro θ hθ
  simp only [mem_iInter] at hθ
  have h0 := hθ 0
  simp only [Nout, mem_inter_iff, mem_preimage, mem_compl_iff] at h0
  have hcl : c + (r : ℂ) * dir θ ∈ closure (Topen s) := by
    rw [Metric.mem_closure_iff]
    intro e he
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
    have := (hθ n).2.2
    simp only [mem_iUnion, Metric.mem_ball] at this
    obtain ⟨z, hz, hd⟩ := this
    exact ⟨z, hz, hd.trans hn⟩
  have hT : c + (r : ℂ) * dir θ ∈ Tcl s :=
    closure_minimal (Topen_sub_Tcl s) (isClosed_Tcl s) hcl
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [mem_iUnion, mem_setOf_eq]
  refine ⟨_, ⟨?_, hT, h0.2.1⟩, h0.1, ?_⟩
  · rw [add_sub_cancel_left, norm_mul, norm_dir, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  · field_simp; ring

theorem nin_small (c : ℂ) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, volume.real (Nin s c r (1 / (n + 1))) < ε := by
  refine shrink_small (fun n => measurableSet_Nin c r _)
    (fun m n hmn => inter_subset_inter_right _ (preimage_mono
      (inter_subset_inter_right _ (ball_anti (one_div_anti hmn)))))
    (fun n => inter_subset_left) ?_ hε
  convert measure_empty (μ := volume)
  refine eq_empty_iff_forall_notMem.mpr fun θ hθ => ?_
  simp only [mem_iInter] at hθ
  have h0 := (hθ 0).2.1
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp (isOpen_Topen s) _ h0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  have := (hθ n).2.2
  simp only [mem_iUnion, Metric.mem_ball] at this
  obtain ⟨z, hz, hd⟩ := this
  exact hz (hball (by rw [Metric.mem_ball, dist_comm]; exact hd.trans hn))

variable (Z s) in
/-- One term of `Λ_T`. -/
def termT (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N)
    (g : ℂ × ℝ)
    (w : ℝ) : ℝ :=
  max (w - g.2) 0 * volume.real (frontP Z s S W hW oW T w (g.1, w - g.2) ∩ Ioc 0 (2 * π))

theorem termT_nonneg {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    (T : Fin N × Fin
    N × Fin N)
    (g : ℂ × ℝ) (w : ℝ) : 0 ≤ termT Z s S W hW oW T g w :=
  mul_nonneg (le_max_right _ _) measureReal_nonneg

theorem dist_ray (c : ℂ) (d u v θ : ℝ) :
    dist (c + ((u - d : ℝ) : ℂ) * dir θ) (c + ((v - d : ℝ) : ℂ) * dir θ) = |u - v| := by
  rw [dist_eq_norm, show c + ((u - d : ℝ) : ℂ) * dir θ - (c + ((v - d : ℝ) : ℂ) * dir θ) =
    ((u - v : ℝ) : ℂ) * dir θ by push_cast; ring, norm_mul, norm_dir, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

include hZ hinj hpos hN hs in
/-- **(g1) Right upper semicontinuity of one term**: `limsup_{v↓u} φ(v) ≤ φ(u)`. -/
theorem term_usc (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) (g : ℂ × ℝ) (u : ℝ) :
    ∀ δ > 0, ∀ᶠ v in 𝓝[>] u, termT Z s S W hW oW T g v ≤ termT Z s S W hW oW T g u + δ := by
  classical
  intro δ hδ
  obtain ⟨c, d⟩ := g
  have h2π : 0 < 2 * π := by positivity
  rcases le_or_gt u d with hdu | hdu
  · -- nothing is alive at `u`
    have h0 : termT Z s S W hW oW T (c, d) u = 0 := by
      simp [termT, max_eq_right (sub_nonpos.mpr hdu)]
    filter_upwards [Ioo_mem_nhdsGT (show u < u + δ / (2 * π + 1) by
      have : 0 < δ / (2 * π + 1) := by positivity
      linarith)] with v hv
    rw [h0, zero_add]
    have hm : max (v - d) 0 ≤ v - u := max_le (by linarith) (by linarith [hv.1])
    have hvol := vol_le_two_pi (frontP Z s S W hW oW T v (c, v - d))
    have hvn : 0 ≤ volume.real (frontP Z s S W hW oW T v (c, v - d) ∩ Ioc 0 (2 * π)) :=
      measureReal_nonneg
    have h1 : termT Z s S W hW oW T (c, d) v ≤ (v - u) * (2 * π) := by
      unfold termT
      exact mul_le_mul hm hvol hvn (by linarith [hv.1])
    have h3 : (v - u) * (2 * π) < δ := by
      have := hv.2
      have h4 : (v - u) * (2 * π + 1) < δ := by
        rw [← lt_div_iff₀ (by positivity)]; linarith
      nlinarith [hv.1]
    linarith
  · set r := u - d with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    obtain ⟨ε', hε'⟩ : ∃ e : ℝ, e = δ / (2 * (r + 1)) := ⟨_, rfl⟩
    have hε'0 : 0 < ε' := by rw [hε']; positivity
    obtain ⟨n, hn⟩ := nout_small hs c hr0 hε'0
    set η := min (min (1 / ((n : ℝ) + 1)) 1) (δ / (4 * π + 1)) with hη
    have hη0 : 0 < η := lt_min (lt_min (by positivity) one_pos) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (show u < u + η by linarith)] with v hv
    have hv1 : v - u < 1 / ((n : ℝ) + 1) :=
      (by linarith [hv.2] : v - u < η).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hv2 : v - u < 1 := (by linarith [hv.2] : v - u < η).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
    have hv3 : v - u < δ / (4 * π + 1) := (by linarith [hv.2] : v - u < η).trans_le
      (min_le_right _ _)
    set Fv := {θ | θ ∈ Ioc 0 (2 * π) ∧ c + ((v - d : ℝ) : ℂ) * dir θ ∈ Topen s ∧
      Fcl Z s S W hW oW T (c + ((v - d : ℝ) : ℂ) * dir θ) = v ∧
      c + ((u - d : ℝ) : ℂ) * dir θ ∈ Topen s ∧
      Fcl Z s S W hW oW T (c + ((u - d : ℝ) : ℂ) * dir θ) ≠ u} with hFv
    have hfin : Fv.Finite := ray_mono hZ hinj hpos hN hs S W hW oW hT c hdu hv.1
    set Au := frontP Z s S W hW oW T u (c, u - d) ∩ Ioc 0 (2 * π)
    set Av := frontP Z s S W hW oW T v (c, v - d) ∩ Ioc 0 (2 * π)
    set No := Nout s c r (1 / ((n : ℝ) + 1))
    have hsub : Av ⊆ Au ∪ Fv ∪ No := by
      rintro θ ⟨⟨hvT, hvf⟩, hθ⟩
      simp only at hvT hvf
      by_cases hP : c + ((u - d : ℝ) : ℂ) * dir θ ∈ Topen s
      · by_cases hf : Fcl Z s S W hW oW T (c + ((u - d : ℝ) : ℂ) * dir θ) = u
        · exact Or.inl (Or.inl ⟨⟨hP, hf⟩, hθ⟩)
        · exact Or.inl (Or.inr ⟨hθ, hvT, hvf, hP, hf⟩)
      · refine Or.inr ⟨hθ, hP, ?_⟩
        simp only [mem_iUnion, Metric.mem_ball]
        refine ⟨_, hvT, ?_⟩
        rw [dist_ray, abs_sub_comm, abs_of_pos (by linarith [hv.1])]
        exact hv1
    have hU : Au ∪ Fv ∪ No ⊆ Ioc 0 (2 * π) :=
      union_subset (union_subset inter_subset_right fun θ h => h.1) inter_subset_left
    have hvol : volume.real Av ≤ volume.real Au + ε' := by
      have h1 := measureReal_mono (μ := volume) hsub (fin_Ioc hU)
      have h2 := measureReal_union_le (μ := volume) (Au ∪ Fv) No
      have h3 := measureReal_union_le (μ := volume) Au Fv
      have h4 : volume.real Fv = 0 := by simp [measureReal_def, hfin.measure_zero]
      linarith
    have hAu := vol_le_two_pi (frontP Z s S W hW oW T u (c, u - d))
    have hAu0 : 0 ≤ volume.real Au := measureReal_nonneg
    have hu' : termT Z s S W hW oW T (c, d) u = r * volume.real Au := by
      simp only [termT]; rw [max_eq_left (by linarith)]
    have hv' : termT Z s S W hW oW T (c, d) v = (v - d) * volume.real Av := by
      simp only [termT]; rw [max_eq_left (by linarith [hv.1])]
    rw [hu', hv']
    have e1 : (v - d) * volume.real Av ≤ (v - d) * (volume.real Au + ε') :=
      mul_le_mul_of_nonneg_left hvol (by linarith [hv.1])
    have e2 : (v - u) * volume.real Au ≤ (v - u) * (2 * π) :=
      mul_le_mul_of_nonneg_left hAu (by linarith [hv.1])
    have e3 : (v - u) * (2 * π) ≤ δ / 2 := by
      have : (v - u) * (4 * π + 1) ≤ δ := by
        rw [← le_div_iff₀ (by positivity)]; linarith
      nlinarith [hv.1]
    have e4 : (v - d) * ε' ≤ δ / 2 := by
      have : (r + 1) * ε' = δ / 2 := by rw [hε']; field_simp
      have : (v - d) * ε' ≤ (r + 1) * ε' :=
        mul_le_mul_of_nonneg_right (by rw [hr]; linarith) hε'0.le
      linarith
    have : (v - d) * (volume.real Au + ε') =
        r * volume.real Au + (v - u) * volume.real Au + (v - d) * ε' := by rw [hr]; ring
    linarith

include hZ hinj hpos hN hs in
/-- **(g1) Left lower semicontinuity of one term**: `φ(u) ≤ liminf_{v↑u} φ(v)`. -/
theorem term_lsc (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) (g : ℂ × ℝ) (u : ℝ) :
    ∀ δ > 0, ∀ᶠ v in 𝓝[<] u, termT Z s S W hW oW T g u ≤ termT Z s S W hW oW T g v + δ := by
  classical
  intro δ hδ
  obtain ⟨c, d⟩ := g
  rcases le_or_gt u d with hdu | hdu
  · have h0 : termT Z s S W hW oW T (c, d) u = 0 := by
      simp [termT, max_eq_right (sub_nonpos.mpr hdu)]
    exact Eventually.of_forall fun v => by
      rw [h0]; linarith [termT_nonneg (Z := Z) (s := s) (hW := hW) (oW := oW) T (c, d) v]
  · set r := u - d with hr
    have hr0 : 0 < r := by rw [hr]; linarith
    obtain ⟨ε', hε'⟩ : ∃ e : ℝ, e = δ / (2 * (r + 1)) := ⟨_, rfl⟩
    have hε'0 : 0 < ε' := by rw [hε']; positivity
    obtain ⟨n, hn⟩ := nin_small (s := s) c r hε'0
    set η := min (min (1 / ((n : ℝ) + 1)) r) (δ / (4 * π + 1)) with hη
    have hη0 : 0 < η := lt_min (lt_min (by positivity) hr0) (by positivity)
    filter_upwards [Ioo_mem_nhdsLT (show u - η < u by linarith)] with v hv
    have hv1 : u - v < 1 / ((n : ℝ) + 1) :=
      (by linarith [hv.1] : u - v < η).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hv2 : u - v < r := (by linarith [hv.1] : u - v < η).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
    have hv3 : u - v < δ / (4 * π + 1) := (by linarith [hv.1] : u - v < η).trans_le
      (min_le_right _ _)
    have hdv : d < v := by rw [hr] at hv2; linarith
    set Fv := {θ | θ ∈ Ioc 0 (2 * π) ∧ c + ((u - d : ℝ) : ℂ) * dir θ ∈ Topen s ∧
      Fcl Z s S W hW oW T (c + ((u - d : ℝ) : ℂ) * dir θ) = u ∧
      c + ((v - d : ℝ) : ℂ) * dir θ ∈ Topen s ∧
      Fcl Z s S W hW oW T (c + ((v - d : ℝ) : ℂ) * dir θ) ≠ v} with hFv
    have hfin : Fv.Finite := ray_mono hZ hinj hpos hN hs S W hW oW hT c hdv hv.2
    set Au := frontP Z s S W hW oW T u (c, u - d) ∩ Ioc 0 (2 * π)
    set Av := frontP Z s S W hW oW T v (c, v - d) ∩ Ioc 0 (2 * π)
    set Ni := Nin s c r (1 / ((n : ℝ) + 1))
    have hsub : Au ⊆ Av ∪ Fv ∪ Ni := by
      rintro θ ⟨⟨huT, huf⟩, hθ⟩
      simp only at huT huf
      by_cases hP : c + ((v - d : ℝ) : ℂ) * dir θ ∈ Topen s
      · by_cases hf : Fcl Z s S W hW oW T (c + ((v - d : ℝ) : ℂ) * dir θ) = v
        · exact Or.inl (Or.inl ⟨⟨hP, hf⟩, hθ⟩)
        · exact Or.inl (Or.inr ⟨hθ, huT, huf, hP, hf⟩)
      · refine Or.inr ⟨hθ, huT, ?_⟩
        simp only [mem_iUnion, Metric.mem_ball]
        refine ⟨_, hP, ?_⟩
        rw [dist_ray, abs_of_pos (by linarith [hv.2])]
        exact hv1
    have hU : Av ∪ Fv ∪ Ni ⊆ Ioc 0 (2 * π) :=
      union_subset (union_subset inter_subset_right fun θ h => h.1) inter_subset_left
    have hvol : volume.real Au ≤ volume.real Av + ε' := by
      have h1 := measureReal_mono (μ := volume) hsub (fin_Ioc hU)
      have h2 := measureReal_union_le (μ := volume) (Av ∪ Fv) Ni
      have h3 := measureReal_union_le (μ := volume) Av Fv
      have h4 : volume.real Fv = 0 := by simp [measureReal_def, hfin.measure_zero]
      linarith
    have hAv := vol_le_two_pi (frontP Z s S W hW oW T v (c, v - d))
    have hAv0 : 0 ≤ volume.real Av := measureReal_nonneg
    have hu' : termT Z s S W hW oW T (c, d) u = r * volume.real Au := by
      simp only [termT]; rw [max_eq_left (by linarith)]
    have hv' : termT Z s S W hW oW T (c, d) v = (v - d) * volume.real Av := by
      simp only [termT]; rw [max_eq_left (by linarith)]
    rw [hu', hv']
    have e1 : r * volume.real Au ≤ r * (volume.real Av + ε') :=
      mul_le_mul_of_nonneg_left hvol hr0.le
    have e2 : (u - v) * volume.real Av ≤ (u - v) * (2 * π) :=
      mul_le_mul_of_nonneg_left hAv (by linarith [hv.2])
    have e3 : (u - v) * (2 * π) ≤ δ / 2 := by
      have : (u - v) * (4 * π + 1) ≤ δ := by
        rw [← le_div_iff₀ (by positivity)]; linarith
      nlinarith [hv.2]
    have e4 : r * ε' ≤ δ / 2 := by
      have : (r + 1) * ε' = δ / 2 := by rw [hε']; field_simp
      nlinarith
    have : r * (volume.real Av + ε') =
        (v - d) * volume.real Av + (u - v) * volume.real Av + r * ε' := by rw [hr]; ring
    linarith

include hZ hinj hpos hN hs in
/-- **(g1)** `limsup_{v↓u} Λ(v) ≤ Λ(u)` at every level. -/
theorem lam_usc (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (R u :
    ℝ) :
    ∀ δ > 0, ∀ᶠ v in 𝓝[>] u, Lam Z s S W hW oW R v ≤ Lam Z s S W hW oW R u + δ :=
  ev_sum_le _ (fun T v => LamT Z s S W hW oW R T v) (fun T => LamT Z s S W hW oW R T u)
    fun T hT => ev_sum_le _ (fun g v => termT Z s S W hW oW T g v) (fun g => termT Z s S W hW oW T
        g u)
      fun g _ => term_usc hZ hinj hpos hN hs S W hW oW hT g u

include hZ hinj hpos hN hs in
/-- **(g1)** `Λ(u) ≤ liminf_{v↑u} Λ(v)` at every level. -/
theorem lam_lsc (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (R u :
    ℝ) :
    ∀ δ > 0, ∀ᶠ v in 𝓝[<] u, Lam Z s S W hW oW R u ≤ Lam Z s S W hW oW R v + δ := by
  have key := ev_sum_le (surfTri Z) (fun T v => -LamT Z s S W hW oW R T v)
    (fun T => -LamT Z s S W hW oW R T u) fun T hT => by
      have h := ev_sum_le (LP s S.k R ×ˢ Dv Z s S W hW oW) (fun g v => -termT Z s S W hW oW T g v)
        (fun g => -termT Z s S W hW oW T g u) fun g _ δ hδ =>
          (term_lsc hZ hinj hpos hN hs S W hW oW hT g u δ hδ).mono fun v hv => by linarith
      intro δ hδ
      filter_upwards [h δ hδ] with v hv
      simp only [Finset.sum_neg_distrib] at hv
      exact hv
  intro δ hδ
  filter_upwards [key δ hδ] with v hv
  simp only [Finset.sum_neg_distrib] at hv
  unfold Lam
  linarith

end Semi

/-! ### (g3) The integrated inequality (iv) -/

section Fiala

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

/-- **(g) Fiala's inequality (iv), integrated form.** Let `h` bound the turning `Θ` at the
generic levels of `(x, t)` and be right-continuous there. Then
`Λ(t) ≤ Λ(x) + ∫_x^t h`. (With `h(u) = 2π χ(u) − ω(u)` and `x ↓ 0` this is the paper's (iv).) -/
theorem fiala_iv {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {R x
    t : ℝ} (hxt : x
    < t)
    (hR : t + 2 ≤ R) {h : ℝ → ℝ} (hint : IntervalIntegrable h volume x t)
    (hcont : ∀ u ∈ Ioo x t, u ∉ Exc s S.k R (Dv Z s S W hW oW) → (∀ j, u ≠ fW Z s S W hW oW (S.Y
        j)) →
      ContinuousWithinAt h (Ici u) u)
    (hΘ : ∀ u ∈ Ioo x t, u ∉ Exc s S.k R (Dv Z s S W hW oW) → (∀ j, u ≠ fW Z s S W hW oW (S.Y j)) →
      Theta Z s S W hW oW u ≤ h u) :
    Lam Z s S W hW oW R t ≤ Lam Z s S W hW oW R x + ∫ u in x..t, h u := by
  classical
  set G : ℝ → ℝ := fun v => ∫ w in x..v, h w with hG
  set F : ℝ → ℝ := fun v => Lam Z s S W hW oW R v - G v with hF
  have hI : ∀ {a b : ℝ}, a ∈ Icc x t → b ∈ Icc x t → IntervalIntegrable h volume a b := by
    intro a b ha hb
    refine hint.mono_set (Set.uIcc_subset_uIcc ?_ ?_) <;> rw [uIcc_of_le hxt.le] <;> assumption
  have hGc : ContinuousOn G (Icc x t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := h) (a := x)
      (b := t) (by rw [uIcc_of_le hxt.le]
                   exact (intervalIntegrable_iff_integrableOn_Icc_of_le hxt.le).mp hint)
    rwa [uIcc_of_le hxt.le] at this
  set Sx : Finset ℝ := (finite_Exc s S.k R (Dv Z s S W hW oW)).toFinset ∪
    Finset.univ.image fun j => fW Z s S W hW oW (S.Y j) with hS
  have hD : ∀ u ∈ Ioo x t, u ∉ Sx → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u, F v ≤ F u + (v - u) * ε := by
    intro u hu huS ε hε
    have hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW) := fun h' =>
      huS (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h'))
    have hu' : ∀ j, u ≠ fW Z s S W hW oW (S.Y j) := fun j e =>
      huS (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e.symm⟩))
    have hd := dini_right hZ hinj hpos hN hs (by linarith [hu.2] : u + 2 ≤ R) hgen hu'
      (half_pos hε)
    have hθ := hΘ u hu hgen hu'
    obtain ⟨l, hl, hlsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      ((hcont u hu hgen hu').eventually (lt_mem_nhds (by linarith : h u - ε / 2 < h u)))
    filter_upwards [hd, Ioo_mem_nhdsGT (lt_min (show u < l from hl) hu.2)] with v hdv hv
    have hvl : v < l := hv.2.trans_le (min_le_left _ _)
    have hvt : v < t := hv.2.trans_le (min_le_right _ _)
    have huI : u ∈ Icc x t := ⟨hu.1.le, hu.2.le⟩
    have hvI : v ∈ Icc x t := ⟨hu.1.le.trans hv.1.le, hvt.le⟩
    have hxI : x ∈ Icc x t := ⟨le_rfl, hxt.le⟩
    have hGuv : G v - G u = ∫ w in u..v, h w :=
      intervalIntegral.integral_interval_sub_left (hI hxI hvI) (hI hxI huI)
    have hlow : (v - u) * (h u - ε / 2) ≤ ∫ w in u..v, h w := by
      have := intervalIntegral.integral_mono_on (μ := volume) hv.1.le
        (intervalIntegrable_const (c := h u - ε / 2)) (hI huI hvI)
        (fun w hw => (hlsub ⟨hw.1, hw.2.trans_lt hvl⟩ : h u - ε / 2 < h w).le)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    have hvu : 0 ≤ v - u := by linarith [hv.1]
    have e1 : (v - u) * (Theta Z s S W hW oW u - h u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hvu (by linarith)
    simp only [hF]
    nlinarith
  have hLs : ∀ u ∈ Ioc x t, ∀ δ > 0, ∀ᶠ v in 𝓝[<] u, F u ≤ F v + δ := by
    intro u hu δ hδ
    have hc : ContinuousWithinAt G (Iio u) u :=
      (hGc u ⟨hu.1.le, hu.2⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hu.1)
        fun v hv => ⟨hv.1.le, hv.2.le.trans hu.2⟩)
    filter_upwards [lam_lsc hZ hinj hpos hN hs S W hW oW R u _ (half_pos hδ),
      hc.eventually (Metric.ball_mem_nhds _ (half_pos hδ))] with v h1 h2
    rw [Real.dist_eq] at h2
    simp only [hF]
    linarith [abs_lt.mp h2]
  have hRs : ∀ u ∈ Ico x t, ∀ δ > 0, ∀ᶠ v in 𝓝[>] u, F v ≤ F u + δ := by
    intro u hu δ hδ
    have hc : ContinuousWithinAt G (Ioi u) u :=
      (hGc u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hu.2)
        fun v hv => ⟨hu.1.trans hv.1.le, hv.2.le⟩)
    filter_upwards [lam_usc hZ hinj hpos hN hs S W hW oW R u _ (half_pos hδ),
      hc.eventually (Metric.ball_mem_nhds _ (half_pos hδ))] with v h1 h2
    rw [Real.dist_eq] at h2
    simp only [hF]
    linarith [abs_lt.mp h2]
  have key := mono_fin Sx hD hLs hRs x ⟨le_rfl, hxt⟩
  simp only [hF, hG, intervalIntegral.integral_same, sub_zero] at key
  linarith

end Fiala

end RouteAGL
end RSZ
