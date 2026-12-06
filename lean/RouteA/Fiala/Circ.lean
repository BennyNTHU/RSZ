import Mathlib
import RouteA.Fiala.Win
import RouteA.Fiala.Corner

/-!
# Route A, item 8, M6 brick (f), (f3): the Dini bound on one circle


For a candidate `(c, d)` with `d < u`, the alive set at level `w` is
`frontP T w (c, w − d)`. Around finitely many special points `x` of the circle at level `u`
(all the points on `∂T`, and the corners), a local bound `κ(x)` on the change in a small window
is assumed; away from the windows, ray monotonicity (f1) shows that the alive set does not grow
(up to a null set). Compactness of the rest of the circle makes this uniform.

* `dir_add_int`, `dir_eq_dir`: periodicity of `dir`.
* `perSet_frontP`: the alive set is `2π`-periodic.
* `circle_bound`: **the Dini bound on one circle**.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory Filter Topology ChandlerSpec
open scoped RealInnerProductSpace

section Dir

theorem dir_add_int (θ : ℝ) (k : ℤ) : dir (θ + k * (2 * π)) = dir θ := by
  apply Complex.ext <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem dir_eq_dir {θ θ' : ℝ} (h : dir θ = dir θ') : ∃ k : ℤ, θ = θ' + k * (2 * π) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [Complex.mul_im, mul_comm] using this

theorem circ_arg {c x : ℂ} {r : ℝ} (hx : ‖x - c‖ = r) :
    c + (r : ℂ) * dir (Complex.arg (x - c)) = x := by
  rw [dir, ← hx, Complex.norm_mul_exp_arg_mul_I]; ring

theorem vol_per_Ioc {S : Set ℝ} (hS : MeasurableSet S) (hP : PerSet S) :
    volume.real (S ∩ Ioo (-π) π) = volume.real (S ∩ Ioc 0 (2 * π)) := by
  rw [vol_Ioo_eq_Ioc]
  have := vol_shift hS hP (-π) 0
  rwa [show -π + 2 * π = π by ring, zero_add] at this

end Dir

section Circle

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

theorem perSet_frontP (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    (T : Fin N × Fin
    N × Fin N)
    (w : ℝ) (p : ℂ × ℝ) : PerSet (frontP Z s S W hW oW T w p) := by
  intro θ k h
  simpa only [frontP, mem_setOf_eq, dir_add_int] using h

include hZ hinj hpos hN hs

/-- **The Dini bound on one circle.** Let `d < u`, `K` a finite set of points of the circle of
`(c, d)` at level `u` containing all its points on `∂T`, with a local window bound `κ(x)` at each
`x ∈ K`. Then the alive measure grows at most at rate `Σ κ` from the right. -/
theorem circle_bound (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    {T : Fin N × Fin
    N × Fin N}
    (hT : T ∈ surfTri Z) (c : ℂ) {d u : ℝ} (hdu : d < u) (K : Finset ℂ) (κ : ℂ → ℝ)
    (hK : ∀ x ∈ K, ‖x - c‖ = u - d)
    (hcov : ∀ θ, c + ((u - d : ℝ) : ℂ) * dir θ ∈ Tcl s →
      c + ((u - d : ℝ) : ℂ) * dir θ ∉ Topen s → c + ((u - d : ℝ) : ℂ) * dir θ ∈ K)
    (hloc : ∀ x ∈ K, ∀ θ₀, c + ((u - d : ℝ) : ℂ) * dir θ₀ = x → ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ →
      ∀ ε > 0, ∀ᶠ v in 𝓝[>] u,
        volume.real (frontP Z s S W hW oW T v (c, v - d) ∩ Ioo (θ₀ - η) (θ₀ + η)) -
          volume.real (frontP Z s S W hW oW T u (c, u - d) ∩ Ioo (θ₀ - η) (θ₀ + η)) ≤
            (v - u) * (κ x + ε))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[>] u,
      volume.real (frontP Z s S W hW oW T v (c, v - d) ∩ Ioc 0 (2 * π)) -
        volume.real (frontP Z s S W hW oW T u (c, u - d) ∩ Ioc 0 (2 * π)) ≤
          (v - u) * (∑ x ∈ K, κ x + ε) := by
  classical
  have hp : (0 : ℝ) < 2 * π := by positivity
  -- a base point `a` of the period avoiding all special angles
  let φ : ℂ → ℝ := fun x => Complex.arg (x - c)
  obtain ⟨a, ha, haK⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finset
    (K.image fun x => toIocMod hp 0 (φ x))
  let t : ℂ → ℝ := fun x => toIocMod hp a (φ x)
  have hdirt : ∀ x ∈ K, c + ((u - d : ℝ) : ℂ) * dir (t x) = x := by
    intro x hx
    have e : t x = φ x + ((-toIocDiv hp a (φ x) : ℤ) : ℝ) * (2 * π) := by
      show toIocMod hp a (φ x) = _
      rw [← self_sub_toIocDiv_zsmul hp a (φ x), zsmul_eq_mul]; push_cast; ring
    rw [e, dir_add_int]
    exact circ_arg (hK x hx)
  have ht : ∀ x ∈ K, t x ∈ Ioo a (a + 2 * π) := by
    intro x hx
    obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc hp a (φ x)
    refine ⟨h1, lt_of_le_of_ne h2 fun he => haK (Finset.mem_image.mpr ⟨x, hx, ?_⟩)⟩
    have e1 : toIocMod hp 0 (φ x) = toIocMod hp 0 (t x) := (toIocMod_toIocMod hp 0 a _).symm
    rw [e1, show t x = a + 2 * π from he, toIocMod_add_right,
      (toIocMod_eq_self hp).mpr ⟨ha.1, by linarith [ha.2, pi_gt_three]⟩]
  -- the window size `η`
  choose! η₀ hη₀ hloc' using fun x hx => hloc x hx (t x) (hdirt x hx)
  have ev1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ ∀ x ∈ K, η < η₀ x ∧ a ≤ t x - η ∧
      t x + η ≤ a + 2 * π := by
    refine (eventually_mem_nhdsWithin).and ((Filter.eventually_all_finset K).2 fun x hx => ?_)
    have h1 := ht x hx
    have e1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < η₀ x :=
      nhdsWithin_le_nhds (Iio_mem_nhds (hη₀ x hx))
    have e2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < t x - a :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [h1.1]))
    have e3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < a + 2 * π - t x :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [h1.2]))
    filter_upwards [e1, e2, e3] with η h1 h2 h3
    exact ⟨h1, by linarith, by linarith⟩
  have ev2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ K ×ˢ K, p.1 ≠ p.2 → 2 * η ≤ |t p.1 - t p.2| := by
    refine (Filter.eventually_all_finset _).2 fun p hp' => ?_
    by_cases hne : p.1 = p.2
    · exact Eventually.of_forall fun _ h => absurd hne h
    have hpos' : 0 < |t p.1 - t p.2| := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun he => hne ?_)
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp'
      rw [← hdirt _ h1, ← hdirt _ h2, he]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hpos'))] with η hη _
    linarith [show η < |t p.1 - t p.2| / 2 from hη]
  obtain ⟨η, ⟨hη, hηK⟩, hηd⟩ := (ev1.and ev2).exists
  -- the windows and their complement
  set Win : ℂ → Set ℝ := fun x => Ioo (t x - η) (t x + η) with hWin
  set C := Icc a (a + 2 * π) ∩ ⋂ x ∈ K, (Win x)ᶜ with hCdef
  have hCc : IsCompact C :=
    isCompact_Icc.inter_right (isClosed_biInter fun x _ => isOpen_Ioo.isClosed_compl)
  let P : ℝ → ℝ → Prop := fun v θ =>
    c + ((v - d : ℝ) : ℂ) * dir θ ∈ Topen s → c + ((u - d : ℝ) : ℂ) * dir θ ∈ Topen s
  have hC : ∀ θ ∈ C, ∀ᶠ z : ℝ × ℝ in 𝓝 (u, θ), P z.1 z.2 := by
    intro θ hθ
    by_cases h : c + ((u - d : ℝ) : ℂ) * dir θ ∈ Topen s
    · have hc1 : Continuous fun z : ℝ × ℝ => c + ((u - d : ℝ) : ℂ) * dir z.2 :=
        continuous_const.add (continuous_const.mul (continuous_dir.comp continuous_snd))
      filter_upwards [((isOpen_Topen s).preimage hc1).mem_nhds h] with z hz _
      exact hz
    have hcl : c + ((u - d : ℝ) : ℂ) * dir θ ∉ Tcl s := by
      intro hcl
      have hxK := hcov θ hcl h
      set x := c + ((u - d : ℝ) : ℂ) * dir θ with hx
      have hdd : dir θ = dir (t x) := by
        have h1 := hdirt x hxK
        rw [hx] at h1
        have hr : ((u - d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hdu).ne'
        exact (mul_left_cancel₀ hr (add_left_cancel h1)).symm
      obtain ⟨k, hk⟩ := dir_eq_dir hdd
      have htx := ht x hxK
      have hk0 : k = 0 := by
        have h1 : (-1 : ℝ) < k := by
          by_contra hc; push Not at hc
          nlinarith [hθ.1.1, hθ.1.2, htx.1, htx.2, pi_pos]
        have h2 : (k : ℝ) < 1 := by
          by_contra hc; push Not at hc
          nlinarith [hθ.1.1, hθ.1.2, htx.1, htx.2, pi_pos]
        have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2' : k < 1 := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
      exact mem_iInter₂.mp hθ.2 x hxK (by rw [hk]; exact ⟨by linarith, by linarith⟩)
    have hcont : Continuous fun z : ℝ × ℝ => c + ((z.1 - d : ℝ) : ℂ) * dir z.2 :=
      continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_fst.sub continuous_const)).mul (continuous_dir.comp continuous_snd))
    have hopen : IsOpen ((fun z : ℝ × ℝ => c + ((z.1 - d : ℝ) : ℂ) * dir z.2) ⁻¹' (Tcl s)ᶜ) :=
      (isCompact_Tcl hs).isClosed.isOpen_compl.preimage hcont
    filter_upwards [hopen.mem_nhds hcl] with z hz hzT
    exact absurd (Topen_sub_Tcl s hzT) hz
  have hcomp := hCc.eventually_forall_of_forall_eventually hC
  -- the windows
  set ε' := ε / (K.card + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hwin : ∀ᶠ v in 𝓝[>] u, ∀ x ∈ K,
      volume.real (frontP Z s S W hW oW T v (c, v - d) ∩ Win x) -
        volume.real (frontP Z s S W hW oW T u (c, u - d) ∩ Win x) ≤ (v - u) * (κ x + ε') :=
    (Filter.eventually_all_finset K).2 fun x hx =>
      hloc' x hx η hη (hηK x hx).1 ε' hε'0
  filter_upwards [nhdsWithin_le_nhds hcomp, self_mem_nhdsWithin, hwin] with v hv huv hwv
  have huv' : u < v := huv
  set Sv := frontP Z s S W hW oW T v (c, v - d)
  set Su := frontP Z s S W hW oW T u (c, u - d)
  have hmv : MeasurableSet Sv := measurableSet_frontP hZ hinj hpos hN hs S W hW oW hT v _
  have hmu : MeasurableSet Su := measurableSet_frontP hZ hinj hpos hN hs S W hW oW hT u _
  set Nv : Set ℝ := {θ | c + ((v - d : ℝ) : ℂ) * dir θ ∈ Topen s ∧
      Fcl Z s S W hW oW T (c + ((v - d : ℝ) : ℂ) * dir θ) = v ∧
      c + ((u - d : ℝ) : ℂ) * dir θ ∈ Topen s ∧
      Fcl Z s S W hW oW T (c + ((u - d : ℝ) : ℂ) * dir θ) ≠ u} with hNv
  have hNper : PerSet Nv := by
    intro θ k h
    simpa only [hNv, mem_setOf_eq, dir_add_int] using h
  have hN0 : volume Nv = 0 :=
    null_of_per hNper (ray_mono hZ hinj hpos hN hs S W hW oW hT c hdu huv')
  have key := window_sum hmu hmv (perSet_frontP S W hW oW T u _) (perSet_frontP S W hW oW T v _) hN0
    (a := a) (η := η) K t
    (fun x hx θ hθ => ⟨by linarith [hθ.1, (hηK x hx).2.1],
      by linarith [hθ.2, (hηK x hx).2.2]⟩)
    (fun x hx y hy hxy => by
      refine disjoint_left.mpr fun θ h1 h2 => ?_
      have h3 := hηd (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩) hxy
      have h4 : |t x - t y| < 2 * η := by
        rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      exact absurd h3 (not_le.mpr h4))
    (fun θ hθ hoff hθv => by
      have hθC : θ ∈ C := ⟨⟨hθ.1.le, hθ.2⟩, mem_iInter₂.mpr fun x hx => hoff x hx⟩
      have hin := hv θ hθC hθv.1
      by_cases hf : Fcl Z s S W hW oW T (c + ((u - d : ℝ) : ℂ) * dir θ) = u
      · exact Or.inl ⟨hin, hf⟩
      · exact Or.inr ⟨hθv.1, hθv.2, hin, hf⟩)
  rw [vol_per_Ioc hmv (perSet_frontP S W hW oW T v _), vol_per_Ioc hmu (perSet_frontP S W hW oW T u
      _)]
    at key
  have hcard : (K.card : ℝ) * ε' ≤ ε := by
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc _ ≤ _ := key
    _ ≤ ∑ x ∈ K, (v - u) * (κ x + ε') := Finset.sum_le_sum hwv
    _ = (v - u) * (∑ x ∈ K, κ x + K.card * ε') := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (v - u) * (∑ x ∈ K, κ x + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end Circle

section Windows

/-- **Moving window.** If near `θ₀ = α + σβ` the alive set at level `w ≥ u` is cut out by
`cos(θ − α) ≤ cos ψ(w)` (up to the boundary), the change of its measure in a small window is
`ψ(u) − ψ(v) ≤ (v − u)(−ψ'(u) + ε)`. -/
theorem arc_window {S : ℝ → Set ℝ} {ψ : ℝ → ℝ} {ψ' u α σ β θ₀ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hθ₀ : θ₀ = α + σ * β) (hβ0 : 0 < β) (hβπ : β < π) (hψu : ψ u = β)
    (hψ : HasDerivAt ψ ψ' u)
    (hchar : ∃ U ∈ 𝓝 u, ∃ η₁ > 0, ∀ w ∈ U, u ≤ w → ∀ θ ∈ Ioo (θ₀ - η₁) (θ₀ + η₁),
      (cos (θ - α) < cos (ψ w) → θ ∈ S w) ∧ (θ ∈ S w → cos (θ - α) ≤ cos (ψ w))) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u,
      volume.real (S v ∩ Ioo (θ₀ - η) (θ₀ + η)) -
        volume.real (S u ∩ Ioo (θ₀ - η) (θ₀ + η)) ≤ (v - u) * (-ψ' + ε) := by
  obtain ⟨U, hU, η₁, hη₁, hc⟩ := hchar
  refine ⟨min η₁ (min β (π - β)), lt_min hη₁ (lt_min hβ0 (by linarith)),
    fun η hη hη₀ ε hε => ?_⟩
  have hη1 : η < η₁ := lt_of_lt_of_le hη₀ (min_le_left _ _)
  have hη2 : η < β := lt_of_lt_of_le hη₀ ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : η < π - β := lt_of_lt_of_le hη₀ ((min_le_right _ _).trans (min_le_right _ _))
  have hvol : ∀ w ∈ U, u ≤ w → |ψ w - β| ≤ η →
      volume.real (S w ∩ Ioo (θ₀ - η) (θ₀ + η)) = β + η - ψ w := by
    intro w hw huw hψw
    rw [abs_le] at hψw
    subst hθ₀
    refine vol_window hσ (by linarith) (by linarith) (by linarith) (by linarith)
      inter_subset_right
      (fun θ hθ hcos => ⟨(hc w hw huw θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).1 hcos, hθ⟩)
      (fun θ hθ => (hc w hw huw θ ⟨by linarith [hθ.2.1], by linarith [hθ.2.2]⟩).2 hθ.1)
  obtain ⟨δ, hδ, hsl⟩ := slope_bound hψ hε
  have hcont : ∀ᶠ v in 𝓝 u, |ψ v - β| ≤ η := by
    filter_upwards [hψ.continuousAt (Metric.closedBall_mem_nhds (ψ u) hη)] with v hv
    rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq, hψu] at hv
    exact hv
  filter_upwards [nhdsWithin_le_nhds hU, nhdsWithin_le_nhds hcont,
    Ioo_mem_nhdsGT (show u < u + δ by linarith)] with v hv hvc hvδ
  rw [hvol v hv hvδ.1.le hvc, hvol u (mem_of_mem_nhds hU) le_rfl
    (by rw [hψu, sub_self, abs_zero]; exact hη.le), hψu]
  have h1 := hsl v hvδ
  rw [hψu] at h1
  have e : (v - u) * (-ψ' + ε) = -((v - u) * (ψ' - ε)) := by ring
  linarith

/-- **Empty window.** If near `(u, θ₀)` the alive set lies in a null set, the window does not
grow. -/
theorem zero_window {S B : ℝ → Set ℝ} {u θ₀ : ℝ} (hB : ∀ w, u < w → volume (B w) = 0)
    (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (u, θ₀), z.2 ∈ S z.1 → z.2 ∈ B z.1) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u,
      volume.real (S v ∩ Ioo (θ₀ - η) (θ₀ + η)) -
        volume.real (S u ∩ Ioo (θ₀ - η) (θ₀ + η)) ≤ (v - u) * (0 + ε) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨η₀, hη₀, fun η hη hηη ε hε => ?_⟩
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with v hv huv
  have huv' : u < v := huv
  have h0 : volume.real (S v ∩ Ioo (θ₀ - η) (θ₀ + η)) = 0 := by
    rw [measureReal_def, measure_mono_null (fun θ hθ => ?_) (hB v huv'), ENNReal.toReal_zero]
    refine hUV (show (v, θ) ∈ U ×ˢ V from ⟨hv, hball ?_⟩) hθ.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.2.1, hθ.2.2]
  rw [h0]
  have h1 : (0 : ℝ) ≤ volume.real (S u ∩ Ioo (θ₀ - η) (θ₀ + η)) := measureReal_nonneg
  have h2 : 0 ≤ (v - u) * (0 + ε) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem dotp_dir_dir (a b θ α : ℝ) :
    dotp ((a : ℂ) * dir θ) ((b : ℂ) * dir α) = a * b * cos (θ - α) := by
  simp only [dotp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    dir_re, dir_im, Real.cos_sub]
  ring

theorem norm_dir_sub_sq (r L θ α : ℝ) :
    ‖(r : ℂ) * dir θ - (L : ℂ) * dir α‖ ^ 2 = r ^ 2 + L ^ 2 - 2 * r * L * cos (θ - α) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, dir_re, dir_im, Real.cos_sub]
  linear_combination r ^ 2 * sin_sq_add_cos_sq θ + L ^ 2 * sin_sq_add_cos_sq α

theorem eq_norm_mul_dir (m : ℂ) : m = (‖m‖ : ℂ) * dir (Complex.arg m) := by
  rw [dir, Complex.norm_mul_exp_arg_mul_I]

/-- **Frame**: a direction `θ₀` at angle `β` from the direction of `m` is `α ± β`, with `m`
pointing along `α`. -/
theorem dir_frame (m : ℂ) {θ₀ β : ℝ} (hcos : cos (θ₀ - Complex.arg m) = cos β) :
    ∃ α σ : ℝ, (σ = 1 ∨ σ = -1) ∧ θ₀ = α + σ * β ∧ m = (‖m‖ : ℂ) * dir α := by
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
  · refine ⟨Complex.arg m + ((-k : ℤ) : ℝ) * (2 * π), 1, Or.inl rfl, ?_, ?_⟩
    · push_cast; linarith
    · rw [dir_add_int]; exact eq_norm_mul_dir m
  · refine ⟨Complex.arg m + (k : ℝ) * (2 * π), -1, Or.inr rfl, ?_, ?_⟩
    · linarith
    · rw [dir_add_int]; exact eq_norm_mul_dir m

/-- Strict triangle inequality for two transversal vectors. -/
theorem strict_tri {a b : ℂ} (h : crs a b ≠ 0) :
    |‖a‖ - ‖b‖| < ‖a - b‖ ∧ ‖a - b‖ < ‖a‖ + ‖b‖ := by
  have hL := dotp_sq_add_crs_sq a b
  have ha : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hb : b.re ^ 2 + b.im ^ 2 = ‖b‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [ha, hb] at hL
  have hc : 0 < crs a b ^ 2 := by positivity
  have hd : |dotp a b| < ‖a‖ * ‖b‖ := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ ‖a‖ * ‖b‖)]
    exact sq_lt_sq.mp (by nlinarith)
  have hn := norm_sub_sq_dotp a b
  rw [abs_lt] at hd
  have h0 := norm_nonneg (a - b)
  constructor
  · rw [abs_lt]
    constructor <;> nlinarith [norm_nonneg a, norm_nonneg b]
  · nlinarith [norm_nonneg a, norm_nonneg b]

end Windows

section CornerEdge

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ}

/-- The circle map `(w, θ) ↦ c + (w − d) e^{iθ}`. -/
theorem continuous_ray (c : ℂ) (d : ℝ) :
    Continuous fun z : ℝ × ℝ => c + ((z.1 - d : ℝ) : ℂ) * dir z.2 :=
  continuous_const.add ((Complex.continuous_ofReal.comp
    (continuous_fst.sub continuous_const)).mul (continuous_dir.comp continuous_snd))

/-- A neighbourhood of `x` pulled back to a box around `(u, θ₀)`. -/
theorem box_of_nhds {c x : ℂ} {d u θ₀ : ℝ} (hθ₀ : c + ((u - d : ℝ) : ℂ) * dir θ₀ = x)
    {G : Set ℂ} (hG : G ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 u, ∃ η₁ > 0, ∀ w ∈ U, ∀ θ ∈ Ioo (θ₀ - η₁) (θ₀ + η₁),
      c + ((w - d : ℝ) : ℂ) * dir θ ∈ G := by
  have h : (fun z : ℝ × ℝ => c + ((z.1 - d : ℝ) : ℂ) * dir z.2) ⁻¹' G ∈ 𝓝 (u, θ₀) :=
    (continuous_ray c d).continuousAt.preimage_mem_nhds (by
      show G ∈ 𝓝 (c + ((u - d : ℝ) : ℂ) * dir θ₀); rw [hθ₀]; exact hG)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨η₁, hη₁, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨U, hU, η₁, hη₁, fun w hw θ hθ => hUV (show (w, θ) ∈ U ×ˢ V from ⟨hw, hball ?_⟩)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hθ.1, hθ.2]

/-- **Corner window.** At a transversal corner `x ∈ T°` of the circles `A = (c_A, d_A)` and
`B = (c_B, d_B)` with `f = min(g_A, g_B)` near `x`, the alive arc of `A` loses length at rate
`ρ / r_A`, `ρ = cornerRate`. -/
theorem corner_window (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    (T : Fin N × Fin
    N × Fin N)
    {u : ℝ} {x cA cB : ℂ} {dA dB : ℝ} (hrA : 0 < u - dA) (hrB : 0 < u - dB)
    (hxA : ‖x - cA‖ = u - dA) (hxB : ‖x - cB‖ = u - dB) (hcrs : crs (x - cA) (x - cB) ≠ 0)
    (hxo : x ∈ Topen s)
    (hmod : ∀ᶠ z in 𝓝 x, Fcl Z s S W hW oW T z = min (dA + ‖z - cA‖) (dB + ‖z - cB‖))
    {θ₀ : ℝ} (hθ₀ : cA + ((u - dA : ℝ) : ℂ) * dir θ₀ = x) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u,
      volume.real (frontP Z s S W hW oW T v (cA, v - dA) ∩ Ioo (θ₀ - η) (θ₀ + η)) -
        volume.real (frontP Z s S W hW oW T u (cA, u - dA) ∩ Ioo (θ₀ - η) (θ₀ + η)) ≤
          (v - u) * (-(cornerRate ‖cB - cA‖ dA dB u / (u - dA)) + ε) := by
  set L := ‖cB - cA‖ with hLdef
  have htri := strict_tri hcrs
  rw [hxA, hxB, show x - cA - (x - cB) = cB - cA by ring, ← hLdef,
    show u - dA - (u - dB) = dB - dA by ring] at htri
  obtain ⟨h1, h2⟩ := htri
  have hL0 : 0 < L := lt_of_le_of_lt (abs_nonneg _) h1
  -- the frame
  have hxc : x - cB = ((u - dA : ℝ) : ℂ) * dir θ₀ - (L : ℂ) * dir (Complex.arg (cB - cA)) := by
    rw [← eq_norm_mul_dir, ← hθ₀]; ring
  have hcos0 : cos (θ₀ - Complex.arg (cB - cA)) = cornerCos L dA dB u := by
    have e := norm_dir_sub_sq (u - dA) L θ₀ (Complex.arg (cB - cA))
    rw [← hxc, hxB] at e
    unfold cornerCos
    field_simp
    linarith
  obtain ⟨hK1, hK2⟩ := cornerCos_mem hrA hrB hL0 h1 h2
  set β := cornerAng L dA dB u with hβdef
  have hcosβ : cos β = cornerCos L dA dB u := cos_arccos hK1.le hK2.le
  have hβ0 : 0 < β := arccos_pos.mpr hK2
  have hβπ : β < π := arccos_lt_pi.mpr hK1
  obtain ⟨α, σ, hσ, hθα, hm⟩ := dir_frame (cB - cA) (θ₀ := θ₀) (β := β) (by rw [hcos0, hcosβ])
  rw [← hLdef] at hm
  refine arc_window (S := fun w => frontP Z s S W hW oW T w (cA, w - dA)) hσ hθα hβ0 hβπ rfl
    (hasDerivAt_cornerAng hrA hrB hL0 h1 h2) ?_
  -- the local characterization
  have hG : {z | z ∈ Topen s ∧ Fcl Z s S W hW oW T z = min (dA + ‖z - cA‖) (dB + ‖z - cB‖)} ∈
      𝓝 x := by
    filter_upwards [(isOpen_Topen s).mem_nhds hxo, hmod] with z h1 h2 using ⟨h1, h2⟩
  obtain ⟨U, hU, η₁, hη₁, hbox⟩ := box_of_nhds hθ₀ hG
  refine ⟨U, hU, η₁, hη₁, fun w hw huw θ hθ => ?_⟩
  obtain ⟨hpo, hpf⟩ := hbox w hw θ hθ
  have hwA : 0 < w - dA := by linarith
  have hwB : 0 < w - dB := by linarith
  obtain ⟨hJ1, hJ2⟩ := cornerCos_mem hwA hwB hL0 h1 (by linarith)
  have hcw : cos (cornerAng L dA dB w) = cornerCos L dA dB w := cos_arccos hJ1.le hJ2.le
  set p := cA + ((w - dA : ℝ) : ℂ) * dir θ with hp
  have hpA : ‖p - cA‖ = w - dA := by rw [hp, add_sub_cancel_left, norm_mul, norm_dir,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwA]
  have hpB : ‖p - cB‖ ^ 2 = (w - dA) ^ 2 + L ^ 2 - 2 * (w - dA) * L * cos (θ - α) := by
    rw [← norm_dir_sub_sq, hp, show cB = cA + (cB - cA) by ring, hm]; ring_nf
  have key : θ ∈ frontP Z s S W hW oW T w (cA, w - dA) ↔ cos (θ - α) ≤ cos (cornerAng L dA dB w) :=
      by
    have e1 : θ ∈ frontP Z s S W hW oW T w (cA, w - dA) ↔ w ≤ dB + ‖p - cB‖ := by
      show (p ∈ Topen s ∧ Fcl Z s S W hW oW T p = w) ↔ _
      rw [hpf, hpA, show dA + (w - dA) = w by ring, min_eq_left_iff]
      exact ⟨fun h => h.2, fun h => ⟨hpo, h⟩⟩
    rw [e1, hcw, show (w ≤ dB + ‖p - cB‖) ↔ (w - dB) ^ 2 ≤ ‖p - cB‖ ^ 2 by
      rw [pow_le_pow_iff_left₀ hwB.le (norm_nonneg _) two_ne_zero]; constructor <;>
        intro h <;> linarith, hpB]
    unfold cornerCos
    rw [le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  exact ⟨fun h => key.mpr h.le, fun h => key.mp h⟩

theorem mem_Topen_iff_cross (hs : 0 < s) {z : ℂ} :
    z ∈ Topen s ↔ ∀ L ∈ edgesT s, cross L.1 L.2 z < 0 := by
  refine ⟨fun h L hL => cross_neg_of_Topen hs h hL, fun h => ?_⟩
  have h1 := h _ (mem_edgesT.mpr (Or.inl rfl))
  have h2 := h _ (mem_edgesT.mpr (Or.inr (Or.inl rfl)))
  have h3 := h _ (mem_edgesT.mpr (Or.inr (Or.inr rfl)))
  dsimp only at h1 h2 h3
  rw [cross_V01 hs] at h1
  rw [cross_V12 hs] at h2
  rw [cross_V20 hs] at h3
  have hk : 0 < s ^ 2 * √3 / 2 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- Near a point of exactly one side `L`, the open triangle is the open side of `L`. -/
theorem Topen_near_edge (hs : 0 < s) {x : ℂ} (hxT : x ∈ Tcl s) {L : ℂ × ℂ} (hL : L ∈ edgesT s)
    (hoff : ∀ L' ∈ edgesT s, OnL L' x → L' = L) :
    ∀ᶠ z in 𝓝 x, (z ∈ Topen s ↔ cross L.1 L.2 z < 0) := by
  classical
  have hcont : ∀ L' : ℂ × ℂ, Continuous fun z => cross L'.1 L'.2 z := by
    intro L'; unfold cross; fun_prop
  have hev : ∀ L' ∈ (edgesT s).erase L, ∀ᶠ z in 𝓝 x, cross L'.1 L'.2 z < 0 := by
    intro L' hL'
    obtain ⟨hne, hL'T⟩ := Finset.mem_erase.mp hL'
    have h0 : cross L'.1 L'.2 x < 0 :=
      lt_of_le_of_ne (cross_nonpos_of_Tcl hs hxT hL'T) fun h => hne (hoff L' hL'T h)
    exact (hcont L').continuousAt.eventually (Iio_mem_nhds h0)
  filter_upwards [(Filter.eventually_all_finset _).2 hev] with z hz
  rw [mem_Topen_iff_cross hs]
  refine ⟨fun h => h L hL, fun h L' hL' => ?_⟩
  by_cases hLL : L' = L
  · rw [hLL]; exact h
  · exact hz L' (Finset.mem_erase.mpr ⟨hLL, hL'⟩)

/-- **Edge window.** At a point `x` of exactly one side `L` of `T` where `f = g_c` on `T̄`, the
alive arc of the front circle `c` in `T°` grows at rate at most `−cot β / r`, with `β` the angle
between the radius `x − c` and the outward normal of `L`. -/
theorem edge_window (hs : 0 < s) (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M
    → NNReal)
    (T : Fin N × Fin N × Fin N) {u : ℝ} {x c : ℂ} {d : ℝ} (hr : 0 < u - d)
    (hxc : ‖x - c‖ = u - d) {L : ℂ × ℂ} (hL : L ∈ edgesT s) (hxL : OnL L x)
    (hoff : ∀ L' ∈ edgesT s, OnL L' x → L' = L) (hxT : x ∈ Tcl s)
    (hmod : ∀ᶠ z in 𝓝 x, z ∈ Tcl s → Fcl Z s S W hW oW T z = d + ‖z - c‖) {β : ℝ}
    (hβ : β = arccos (dotp (x - c) (nvL L) / (‖x - c‖ * ‖nvL L‖))) (hβ0 : 0 < β) (hβπ : β < π)
    {θ₀ : ℝ} (hθ₀ : c + ((u - d : ℝ) : ℂ) * dir θ₀ = x) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u,
      volume.real (frontP Z s S W hW oW T v (c, v - d) ∩ Ioo (θ₀ - η) (θ₀ + η)) -
        volume.real (frontP Z s S W hW oW T u (c, u - d) ∩ Ioo (θ₀ - η) (θ₀ + η)) ≤
          (v - u) * (-(cos β / ((u - d) * sin β)) + ε) := by
  set n := nvL L with hn
  have hn0 : n ≠ 0 := nvL_ne (edgesT_lines (R := 0) hs S.k_pos hL)
  have hnn : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hxc' : x - c = ((u - d : ℝ) : ℂ) * dir θ₀ := by rw [← hθ₀]; ring
  have hdx : dotp (x - c) n = (u - d) * ‖n‖ * cos (θ₀ - Complex.arg n) := by
    have := dotp_dir_dir (u - d) ‖n‖ θ₀ (Complex.arg n)
    rw [← eq_norm_mul_dir] at this
    rw [hxc', this]
  have hcos : cos (θ₀ - Complex.arg n) = cos β := by
    rw [hβ, hdx, hxc, show (u - d) * ‖n‖ * cos (θ₀ - Complex.arg n) / ((u - d) * ‖n‖) =
      cos (θ₀ - Complex.arg n) by field_simp, cos_arccos (neg_one_le_cos _) (cos_le_one _)]
  obtain ⟨α, σ, hσ, hθα, hm⟩ := dir_frame n hcos
  have hdn : ∀ (r θ : ℝ), dotp n ((r : ℂ) * dir θ) = r * ‖n‖ * cos (θ - α) := by
    intro r θ
    rw [dotp_comm]
    conv_lhs => rw [hm]
    exact dotp_dir_dir r ‖n‖ θ α
  have hc0 : cos (θ₀ - α) = cos β := by
    rw [hθα, show α + σ * β - α = σ * β by ring]
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, cos_neg]
  refine arc_window (S := fun w => frontP Z s S W hW oW T w (c, w - d))
    (ψ := edgeAng ((u - d) * cos β) d) hσ hθα hβ0 hβπ (edgeAng_self hr hβ0.le hβπ.le)
    (hasDerivAt_edgeAng hr hβ0 hβπ) ?_
  have hG : {z | (z ∈ Topen s ↔ cross L.1 L.2 z < 0) ∧
      (z ∈ Tcl s → Fcl Z s S W hW oW T z = d + ‖z - c‖)} ∈ 𝓝 x := by
    filter_upwards [Topen_near_edge hs hxT hL hoff, hmod] with z h1 h2 using ⟨h1, h2⟩
  obtain ⟨U, hU, η₁, hη₁, hbox⟩ := box_of_nhds hθ₀ hG
  refine ⟨U, hU, η₁, hη₁, fun w hw huw θ hθ => ?_⟩
  obtain ⟨hpo, hpf⟩ := hbox w hw θ hθ
  have hwd : 0 < w - d := by linarith
  set p := c + ((w - d : ℝ) : ℂ) * dir θ with hp
  have hpc : ‖p - c‖ = w - d := by rw [hp, add_sub_cancel_left, norm_mul, norm_dir,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwd]
  have hcr : cross L.1 L.2 p = ‖n‖ * ((w - d) * cos (θ - α) - (u - d) * cos β) := by
    have e1 : cross L.1 L.2 p = dotp n p - dotp n x := by
      have h1 := cross_eq_dotp L.1 L.2 p
      have h2 := cross_eq_dotp L.1 L.2 x
      rw [show cross L.1 L.2 x = 0 from hxL] at h2
      rw [h1]; simp only [hn, nvL] at h2 ⊢; linarith
    rw [e1, ← dotp_sub, show p - x = ((w - d : ℝ) : ℂ) * dir θ - ((u - d : ℝ) : ℂ) * dir θ₀ by
      rw [hp, ← hθ₀]; ring, dotp_sub, hdn, hdn, hc0]
    ring
  have hy : -1 ≤ (u - d) * cos β / (w - d) ∧ (u - d) * cos β / (w - d) ≤ 1 := by
    rw [le_div_iff₀ hwd, div_le_iff₀ hwd]
    constructor <;> nlinarith [neg_one_le_cos β, cos_le_one β]
  have hcw : cos (edgeAng ((u - d) * cos β) d w) = (u - d) * cos β / (w - d) := by
    rw [edgeAng, cos_arccos hy.1 hy.2]
  have key : θ ∈ frontP Z s S W hW oW T w (c, w - d) ↔
      cos (θ - α) < cos (edgeAng ((u - d) * cos β) d w) := by
    have e1 : θ ∈ frontP Z s S W hW oW T w (c, w - d) ↔ p ∈ Topen s := by
      show (p ∈ Topen s ∧ Fcl Z s S W hW oW T p = w) ↔ _
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      rw [hpf (Topen_sub_Tcl s h), hpc]; ring
    rw [e1, hpo, hcr, hcw, lt_div_iff₀ hwd]
    constructor
    · intro h
      have := (mul_neg_iff.mp h).resolve_right (fun h' => absurd h'.1 (not_lt.mpr hnn.le))
      nlinarith [this.2]
    · intro h
      exact mul_neg_of_pos_of_neg hnn (by nlinarith)
  exact ⟨fun h => key.mpr h, fun h => (key.mp h).le⟩

end CornerEdge

end RouteAGL
end RSZ
