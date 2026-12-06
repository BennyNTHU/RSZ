import Mathlib
import RouteA.Fiala.Circ

/-!
# Route A, item 8, M6 brick (f), (f5): the right Dini bound on a triangle


`Λ_T(w) = Σ_{(c,d) ∈ LP ×ˢ Dv} (w − d)_+ |frontP_T(c, w − d) ∩ (0, 2π]|` and `Λ = Σ_T Λ_T`.

* `arcs_le_arcT`: the arcs of the candidates at level `u` add up to at most `arcT`.
* `cornerRate_symm`: the corner rate is the same seen from both circles.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory Filter Topology ChandlerSpec
open scoped RealInnerProductSpace

section Lam

variable {N : ℕ} (Z : Fin N → Space) (s : ℝ) (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty)
    (oW : Fin S.M → NNReal)

/-- **Λ on a triangle**: the weighted alive arc length of all candidates `(c, d)`. -/
def LamT (R : ℝ) (T : Fin N × Fin N × Fin N) (w : ℝ) : ℝ :=
  ∑ g ∈ LP s S.k R ×ˢ Dv Z s S W hW oW, max (w - g.2) 0 *
    volume.real (frontP Z s S W hW oW T w (g.1, w - g.2) ∩ Ioc 0 (2 * π))

/-- **Λ**: the sum over the triangles of `𝒯`. -/
def Lam (R w : ℝ) : ℝ := ∑ T ∈ surfTri Z, LamT Z s S W hW oW R T w

end Lam

theorem cornerRate_symm (L da db u : ℝ) : cornerRate L da db u = cornerRate L db da u := by
  unfold cornerRate
  rw [show heron (u - da) (u - db) L = heron (u - db) (u - da) L by unfold heron; ring,
    show (db - da) ^ 2 = (da - db) ^ 2 by ring]

section Arcs

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)
include hZ hinj hpos hN hs

/-- A circle at level `u` which is not a piece circle meets the front in a null set. -/
theorem front_null {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {c : ℂ} {r : ℝ} (hr : 0 <
        r)
    (hc : (c, r) ∉ circC Z s S W hW oW T u) :
    volume.real (frontP Z s S W hW oW T u (c, r) ∩ Ioc 0 (2 * π)) = 0 := by
  classical
  have hfin : (⋃ p ∈ (circC Z s S W hW oW T u : Set (ℂ × ℝ)),
      {θ | θ ∈ Ioc 0 (2 * π) ∧ ‖c + r * dir θ - p.1‖ = p.2}).Finite :=
    Set.Finite.biUnion (circC Z s S W hW oW T u).finite_toSet fun p hp =>
      finite_circle_circle c hr p.1 p.2 fun h => hc (by rw [h]; exact hp)
  rw [measureReal_def, measure_mono_null (fun θ hθ => ?_) (hfin.measure_zero volume),
    ENNReal.toReal_zero]
  obtain ⟨⟨hzo, hzf⟩, hθ⟩ := hθ
  set z := c + (r : ℂ) * dir θ with hz
  have hz' : z ∈ ⋃ j : PI S.M s S.k u, piece Z s S W hW oW T u j.1 := by
    rw [iUnion_piece hZ hinj hpos hN hs S W hW oW hT u]
    exact ⟨Topen_sub_Tcl s hzo, hzf.le⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz'
  obtain ⟨h1, h2, h3, h4⟩ := front_on_circle hZ hinj hpos hN hs hT hu hj hzf
  refine mem_iUnion₂.mpr ⟨(lp s S.k j.1.2.1, u - fW Z s S W hW oW (S.Y j.1.1)), ?_, hθ, h4⟩
  exact Finset.mem_coe.mpr (mem_circC.mpr (Finset.mem_biUnion.mpr
    ⟨j.1, j.2, (disc_pieceC ⟨h1, h2, h3⟩).mpr rfl⟩))

/-- **The arcs of the candidates** at level `u` add up to at most `arcT`. -/
theorem arcs_le_arcT {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin
    N × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) (C : Finset (ℂ × ℝ)) :
    ∑ g ∈ C, (if g.2 < u then
      volume.real (frontP Z s S W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π)) else 0) ≤
      arcT Z s S W hW oW u T := by
  classical
  set φ : ℂ × ℝ → ℂ × ℝ := fun g => (g.1, u - g.2) with hφ
  set f : ℂ × ℝ → ℝ := fun p => volume.real (frontP Z s S W hW oW T u p ∩ Ioc 0 (2 * π)) with hf
  have hinjφ : InjOn φ (C : Set (ℂ × ℝ)) := by
    intro g _ g' _ h
    simp only [hφ, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by linarith [h.2])
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter_add_sum_filter_not (C.filter fun g => g.2 < u)
    (fun g => φ g ∈ circC Z s S W hW oW T u)]
  have h0 : ∑ g ∈ (C.filter fun g => g.2 < u).filter (fun g => φ g ∉ circC Z s S W hW oW T u),
      volume.real (frontP Z s S W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π)) = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    simp only [Finset.mem_filter] at hg
    exact front_null hZ hinj hpos hN hs hT hu (sub_pos.mpr hg.1.2) hg.2
  rw [h0, add_zero]
  have e : ∑ g ∈ (C.filter fun g => g.2 < u).filter (fun g => φ g ∈ circC Z s S W hW oW T u),
      volume.real (frontP Z s S W hW oW T u (g.1, u - g.2) ∩ Ioc 0 (2 * π)) =
      ∑ p ∈ ((C.filter fun g => g.2 < u).filter (fun g => φ g ∈ circC Z s S W hW oW T u)).image φ,
        f p := by
    rw [Finset.sum_image fun g hg g' hg' h => hinjφ
      (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hg))
      (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_filter _ hg')) h]
  rw [e, arcT]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => measureReal_nonneg
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hp
  exact (Finset.mem_filter.mp hg).2

/-- What an active piece at a level point gives as a candidate. -/
theorem ai_cand {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {x : ℂ}
    (hxf : Fcl Z s S W hW oW T x = u) (A : AI Z s S W hW oW T u x) :
    (lp s S.k A.1.2.1, fW Z s S W hW oW (S.Y A.1.1)) ∈ LP s S.k R ×ˢ Dv Z s S W hW oW ∧
      0 < u - fW Z s S W hW oW (S.Y A.1.1) ∧ ‖x - lp s S.k A.1.2.1‖ = u - fW Z s S W hW oW (S.Y
          A.1.1) := by
  obtain ⟨⟨-, -, h3⟩, h4⟩ := act_front hZ hinj hpos hN hs hT hu hxf A
  exact ⟨cand_mem (pidx_mono hs hR (mem_actF.mp A.2).1), h3, h4⟩

/-- **Corner data** as candidates. -/
theorem corner_data {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {x : ℂ} (hx : x ∈ Topen s) (hxf : Fcl Z s S W hW oW T
        x = u)
    (hg : germT Z s S W hW oW u T x ≠ 0) :
    ∃ gA gB : ℂ × ℝ, gA ∈ LP s S.k R ×ˢ Dv Z s S W hW oW ∧ gB ∈ LP s S.k R ×ˢ Dv Z s S W hW oW ∧
      0 < u - gA.2 ∧ 0 < u - gB.2 ∧ ‖x - gA.1‖ = u - gA.2 ∧ ‖x - gB.1‖ = u - gB.2 ∧
      crs (x - gA.1) (x - gB.1) ≠ 0 ∧
      germT Z s S W hW oW u T x =
        -arccos (dotp (x - gA.1) (x - gB.1) / (‖x - gA.1‖ * ‖x - gB.1‖)) ∧
      ∀ᶠ z in 𝓝 x, Fcl Z s S W hW oW T z = min (gA.2 + ‖z - gA.1‖) (gB.2 + ‖z - gB.1‖) := by
  rcases corner_model hZ hinj hpos hN hs hT hR hgen hu hx hxf with h0 | ⟨A, B, hcrs, hgm, hmod⟩
  · exact absurd h0 hg
  obtain ⟨hA1, hA2, hA3⟩ := ai_cand hZ hinj hpos hN hs hT hR hu hxf A
  obtain ⟨hB1, hB2, hB3⟩ := ai_cand hZ hinj hpos hN hs hT hR hu hxf B
  exact ⟨_, _, hA1, hB1, hA2, hB2, hA3, hB3, hcrs, hgm, hmod⟩

/-- **Edge data** as a candidate, with `0 < β < π`. -/
theorem edge_data {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {x : ℂ} (hxT : x ∈ Tcl s) (hxo : x ∉ Topen s)
    (hxf : Fcl Z s S W hW oW T x = u) :
    ∃ L ∈ edgesT s, OnL L x ∧ (∀ L' ∈ edgesT s, OnL L' x → L' = L) ∧
      ∃ g ∈ LP s S.k R ×ˢ Dv Z s S W hW oW, 0 < u - g.2 ∧ ‖x - g.1‖ = u - g.2 ∧
        (∀ᶠ z in 𝓝 x, z ∈ Tcl s → Fcl Z s S W hW oW T z = g.2 + ‖z - g.1‖) ∧
        germT Z s S W hW oW u T x = arccos (dotp (x - g.1) (nvL L) / (‖x - g.1‖ * ‖nvL L‖)) ∧
        0 < germT Z s S W hW oW u T x ∧ germT Z s S W hW oW u T x < π := by
  obtain ⟨L, hL, hxL, hoff, c, hmod, hgm⟩ :=
    edge_model hZ hinj hpos hN hs hT hR hgen hu hxT hxo hxf
  obtain ⟨hc1, hc2, hc3⟩ := ai_cand hZ hinj hpos hN hs hT hR hu hxf c
  refine ⟨L, hL, hxL, hoff, _, hc1, hc2, hc3, hmod, hgm, ?_⟩
  have htan := gen_tan hgen hc1 (show OnC _ x u from hc3) (edgesT_lines hs S.k_pos hL) hxL
  set a := x - lp s S.k c.1.2.1
  set n := nvL L
  have hLag := dotp_sq_add_crs_sq a n
  have ha : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn : n.re ^ 2 + n.im ^ 2 = ‖n‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [ha, hn] at hLag
  have hc : 0 < crs a n ^ 2 := by positivity
  have hpos' : 0 < ‖a‖ * ‖n‖ := by
    rcases (mul_nonneg (norm_nonneg a) (norm_nonneg n)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ‖a‖ ^ 2 * ‖n‖ ^ 2 = 0 := by rw [← mul_pow, ← h]; ring
      nlinarith [sq_nonneg (dotp a n)]
  have hd : |dotp a n| < ‖a‖ * ‖n‖ := by
    rw [← abs_of_pos hpos']
    exact sq_lt_sq.mp (by nlinarith)
  rw [abs_lt] at hd
  have h1 : -1 < dotp a n / (‖a‖ * ‖n‖) := by rw [lt_div_iff₀ hpos']; linarith
  have h2 : dotp a n / (‖a‖ * ‖n‖) < 1 := by rw [div_lt_iff₀ hpos']; linarith
  rw [hgm]
  exact ⟨arccos_pos.mpr h2, arccos_lt_pi.mpr h1⟩

end Arcs

section Helpers

variable {N : ℕ} {Z : Fin N → Space} {s : ℝ}

/-- **Corner turning**: `−2ρ ≤ −γ`. -/
theorem corner_germ_le {x cA cB : ℂ} {dA dB u : ℝ} (hrA : 0 < u - dA) (hrB : 0 < u - dB)
    (hxA : ‖x - cA‖ = u - dA) (hxB : ‖x - cB‖ = u - dB) (hcrs : crs (x - cA) (x - cB) ≠ 0) :
    -(2 * cornerRate ‖cB - cA‖ dA dB u) ≤
      -arccos (dotp (x - cA) (x - cB) / (‖x - cA‖ * ‖x - cB‖)) := by
  have htri := strict_tri hcrs
  rw [hxA, hxB, show x - cA - (x - cB) = cB - cA by ring,
    show u - dA - (u - dB) = dB - dA by ring] at htri
  have hn := norm_sub_sq_dotp (x - cA) (x - cB)
  rw [show x - cA - (x - cB) = cB - cA by ring, hxA, hxB] at hn
  have hg := cornerGam_le hrA hrB htri.1 htri.2
  have e : dotp (x - cA) (x - cB) / (‖x - cA‖ * ‖x - cB‖) =
      ((u - dA) ^ 2 + (u - dB) ^ 2 - ‖cB - cA‖ ^ 2) / (2 * (u - dA) * (u - dB)) := by
    rw [hxA, hxB]; field_simp; linarith
  rw [e]
  unfold cornerGam at hg
  linarith

/-- A circle meets another, distinct, circle in a null set of directions. -/
theorem circ_null {c c' : ℂ} {d d' w : ℝ} (hr : 0 < w - d) (hne : (c, d) ≠ (c', d')) :
    volume {θ | ‖c + ((w - d : ℝ) : ℂ) * dir θ - c'‖ = w - d'} = 0 := by
  refine null_of_per (fun θ k h => ?_) ?_
  · simpa only [mem_setOf_eq, dir_add_int] using h
  · refine (finite_circle_circle c hr c' (w - d') fun h => hne ?_).subset fun θ h => h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by linarith [h.2]⟩

/-- **Window of a circle that is not the model.** If near `x` the front value is given by
candidates of a finite set `P ∌ g`, the alive arc of `g` near `x` is null. -/
theorem other_window (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    (T : Fin N × Fin
    N × Fin N)
    {u : ℝ} {g : ℂ × ℝ} {x : ℂ} {θ₀ : ℝ} (hθ₀ : g.1 + ((u - g.2 : ℝ) : ℂ) * dir θ₀ = x)
    (hg : g.2 < u) (P : Finset (ℂ × ℝ)) (hP : g ∉ P)
    (hmod : ∀ᶠ z in 𝓝 x, z ∈ Topen s → ∃ q ∈ P, Fcl Z s S W hW oW T z = q.2 + ‖z - q.1‖) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u,
      volume.real (frontP Z s S W hW oW T v (g.1, v - g.2) ∩ Ioo (θ₀ - η) (θ₀ + η)) -
        volume.real (frontP Z s S W hW oW T u (g.1, u - g.2) ∩ Ioo (θ₀ - η) (θ₀ + η)) ≤
          (v - u) * (0 + ε) := by
  classical
  refine zero_window (B := fun w => ⋃ q ∈ (P : Set (ℂ × ℝ)),
    {θ | ‖g.1 + ((w - g.2 : ℝ) : ℂ) * dir θ - q.1‖ = w - q.2}) (fun w hw => ?_) ?_
  · refine (measure_biUnion_null_iff P.countable_toSet).mpr fun q hq => circ_null
      (by linarith) fun h => hP ?_
    rw [show g = (g.1, g.2) from rfl, h]; exact hq
  · have h : (fun z : ℝ × ℝ => g.1 + ((z.1 - g.2 : ℝ) : ℂ) * dir z.2) ⁻¹'
        {z | z ∈ Topen s → ∃ q ∈ P, Fcl Z s S W hW oW T z = q.2 + ‖z - q.1‖} ∈ 𝓝 (u, θ₀) :=
      (continuous_ray g.1 g.2).continuousAt.preimage_mem_nhds (by
        show _ ∈ 𝓝 (g.1 + ((u - g.2 : ℝ) : ℂ) * dir θ₀); rw [hθ₀]; exact hmod)
    filter_upwards [h] with z hz hzS
    obtain ⟨q, hq, hqe⟩ := hz hzS.1
    refine mem_iUnion₂.mpr ⟨q, Finset.mem_coe.mpr hq, ?_⟩
    show ‖g.1 + ((z.1 - g.2 : ℝ) : ℂ) * dir z.2 - q.1‖ = z.1 - q.2
    have := hzS.2
    simp only at this
    linarith

variable (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) (hs : 0 < s)
include hZ hinj hpos hN hs in
/-- **Window off the level set.** At a point `x ∈ T̄` with `f(x) ≠ u`, nothing is alive near
`x`. -/
theorem off_window (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal)
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} {g : ℂ × ℝ} {x : ℂ} {θ₀ : ℝ}
    (hθ₀ : g.1 + ((u - g.2 : ℝ) : ℂ) * dir θ₀ = x) (hxT : x ∈ Tcl s)
    (hxf : Fcl Z s S W hW oW T x ≠ u) :
    ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∀ ε > 0, ∀ᶠ v in 𝓝[>] u,
      volume.real (frontP Z s S W hW oW T v (g.1, v - g.2) ∩ Ioo (θ₀ - η) (θ₀ + η)) -
        volume.real (frontP Z s S W hW oW T u (g.1, u - g.2) ∩ Ioo (θ₀ - η) (θ₀ + η)) ≤
          (v - u) * (0 + ε) := by
  refine zero_window (B := fun _ => ∅) (fun _ _ => measure_empty) ?_
  set δ := |Fcl Z s S W hW oW T x - u| with hδ
  have hδ0 : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hxf)
  have h1 : (fun z : ℝ × ℝ => g.1 + ((z.1 - g.2 : ℝ) : ℂ) * dir z.2) ⁻¹'
      Metric.ball x (δ / 2) ∈ 𝓝 (u, θ₀) :=
    (continuous_ray g.1 g.2).continuousAt.preimage_mem_nhds (by
      show _ ∈ 𝓝 (g.1 + ((u - g.2 : ℝ) : ℂ) * dir θ₀); rw [hθ₀]
      exact Metric.ball_mem_nhds x (half_pos hδ0))
  have h2 : (fun z : ℝ × ℝ => z.1) ⁻¹' Metric.ball u (δ / 2) ∈ 𝓝 (u, θ₀) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds u (half_pos hδ0))
  filter_upwards [h1, h2] with z hz1 hz2 hzS
  exfalso
  obtain ⟨hpo, hpf⟩ := hzS
  rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hz1
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hz2
  have hlip := (fcl_lip hZ hinj hpos hN hs S W hW oW hT).dist_le_mul _ (Topen_sub_Tcl s hpo) _ hxT
  simp only at hpf
  rw [hpf, NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hlip
  have := abs_sub_le (Fcl Z s S W hW oW T x) z.1 u
  rw [abs_sub_comm (Fcl Z s S W hW oW T x) z.1] at this
  linarith

end Helpers

/-- **The edge inequality** `−cot a − cot b ≤ a + b − π` for `a, b ∈ (0, π)`, `a + b ≤ π`. -/
theorem cot_pair_le {a b : ℝ} (ha0 : 0 < a) (haπ : a < π) (hb0 : 0 < b) (hbπ : b < π)
    (hab : a + b ≤ π) : -(cos a / sin a) + -(cos b / sin b) ≤ a + b - π := by
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha0 haπ
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb0 hbπ
  set t := (a + b) / 2 with ht
  have ht0 : 0 < t := by linarith
  have htπ : t ≤ π / 2 := by linarith
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0.le (by linarith)
  -- `(π/2 − t) sin t ≤ cos t`
  have h3 : (π / 2 - t) * sin t ≤ cos t := by
    have hw0 : 0 ≤ π / 2 - t := by linarith
    have hw1 : π / 2 - t < π / 2 := by linarith
    have hcw : 0 < cos (π / 2 - t) := cos_pos_of_mem_Ioo ⟨by linarith, hw1⟩
    have := le_tan hw0 hw1
    rw [tan_eq_sin_div_cos, le_div_iff₀ hcw, sin_pi_div_two_sub, cos_pi_div_two_sub] at this
    linarith
  have h1 : sin a * sin b ≤ sin t ^ 2 := by
    have e1 := cos_sub a b
    have e2 := cos_add a b
    have e3 : cos (a + b) = 1 - 2 * sin t ^ 2 := by
      rw [show a + b = 2 * t by rw [ht]; ring, cos_two_mul, cos_sq']; ring
    nlinarith [cos_le_one (a - b)]
  have h2 : sin (a + b) = 2 * sin t * cos t := by
    rw [show a + b = 2 * t by rw [ht]; ring, sin_two_mul]
  have e : -(cos a / sin a) + -(cos b / sin b) = -sin (a + b) / (sin a * sin b) := by
    rw [sin_add]; field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have hs : a + b - π ≤ 0 := by linarith
  nlinarith [mul_le_mul_of_nonpos_left h1 hs, mul_le_mul_of_nonneg_left h3 hst]

section DiniTri

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

include hs in
/-- A circle meets the boundary of the triangle in finitely many points. -/
theorem bd_finite (c : ℂ) (r : ℝ) : {x | ‖x - c‖ = r ∧ x ∈ Tcl s ∧ x ∉ Topen s}.Finite := by
  classical
  refine (Set.Finite.biUnion (edgesT s).finite_toSet fun L hL =>
    finite_line_sphere (nvL_ne (edgesT_lines (R := 0) hs one_pos (Finset.mem_coe.mp hL)))
      (dotp (nvL L) L.1) c r).subset ?_
  rintro x ⟨hxr, hxT, hxo⟩
  rw [mem_Topen_iff_cross hs] at hxo
  push Not at hxo
  obtain ⟨L, hL, hLx⟩ := hxo
  have h0 : cross L.1 L.2 x = 0 := le_antisymm (cross_nonpos_of_Tcl hs hxT hL) hLx
  refine mem_iUnion₂.mpr ⟨L, Finset.mem_coe.mpr hL, ?_, ?_⟩
  · show dotp (nvL L) x = dotp (nvL L) L.1
    have := cross_eq_dotp L.1 L.2 x
    rw [h0] at this
    simp only [nvL]; linarith
  · rw [mem_sphere_iff_norm]; exact hxr

include hZ hinj hpos hN hs

set_option maxHeartbeats 1600000 in
open Classical in
/-- **(f5) The right Dini bound on one triangle.** At a generic level `u`,
`Λ_T(v) − Λ_T(u) ≤ (v − u)(arcs + Σ_{corners} germ + Σ_{edge points} (−cot β) + ε)` for `v`
slightly above `u`. -/
theorem dini_tri {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[>] u, LamT Z s S W hW oW R T v - LamT Z s S W hW oW R T u ≤
      (v - u) * (arcT Z s S W hW oW u T +
        ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s), germT Z s S W hW oW u T y +
        ∑ y ∈ EdgeLev Z s S W hW oW u T,
          -(cos (germT Z s S W hW oW u T y) / sin (germT Z s S W hW oW u T y)) + ε) := by
  classical
  set C := LP s S.k R ×ˢ Dv Z s S W hW oW with hC
  set Lev := LevT Z s S W hW oW u T with hLevd
  set germ := germT Z s S W hW oW u T with hgermd
  set Corn := (Lev.filter fun y => y ∈ Topen s).filter fun y => germ y ≠ 0 with hCorn
  set Edg := EdgeLev Z s S W hW oW u T with hEdg
  have hCornP : ∀ x ∈ Corn, x ∈ Topen s ∧ Fcl Z s S W hW oW T x = u ∧ germ x ≠ 0 := by
    intro x hx
    simp only [hCorn, hLevd, LevT, Finset.mem_filter] at hx
    exact ⟨hx.1.2, hx.1.1.2.2, hx.2⟩
  have hEdgP : ∀ x ∈ Edg, x ∈ Tcl s ∧ x ∉ Topen s ∧ Fcl Z s S W hW oW T x = u := by
    intro x hx
    simp only [hEdg, EdgeLev, LevT, Finset.mem_filter] at hx
    exact ⟨hx.1.2.1, hx.2, hx.1.2.2⟩
  have hEdgI : ∀ x, x ∈ Tcl s → x ∉ Topen s → Fcl Z s S W hW oW T x = u → x ∈ Edg := by
    intro x hxT hxo hf
    obtain ⟨L, hL, hxL, -⟩ := edge_model hZ hinj hpos hN hs hT hR hgen hu hxT hxo hf
    have hfix := edge_mem_fixC hZ hinj hpos hN hs hT hu hxT hf hL hxL
    simp only [hEdg, EdgeLev, LevT, Finset.mem_filter]
    exact ⟨⟨hfix, hxT, hf⟩, hxo⟩
  -- the local data
  choose! gA gB hgA hgB hrA hrB hxA hxB hcrs hgm hmod using fun x (hx : x ∈ Corn) =>
    corner_data hZ hinj hpos hN hs hT hR hgen hu (hCornP x hx).1 (hCornP x hx).2.1
      (hCornP x hx).2.2
  choose! Lx hLx hxL hoff gc hgc hrc hxc hmodc hgmc hβ0 hβπ using fun x (hx : x ∈ Edg) =>
    edge_data hZ hinj hpos hN hs hT hR hgen hu (hEdgP x hx).1 (hEdgP x hx).2.1
      (hEdgP x hx).2.2
  -- the special points of each circle
  set Kset : ℂ × ℝ → Set ℂ := fun g =>
    {x | ‖x - g.1‖ = u - g.2 ∧ ((x ∈ Tcl s ∧ x ∉ Topen s) ∨ x ∈ Corn)} with hKset
  have Kfin : ∀ g, (Kset g).Finite := fun g =>
    ((bd_finite hs g.1 (u - g.2)).union Corn.finite_toSet).subset fun x hx => by
      rcases hx.2 with h | h
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr h
  set K : ℂ × ℝ → Finset ℂ := fun g => (Kfin g).toFinset with hKd
  have hKm : ∀ g x, x ∈ K g ↔ x ∈ Kset g := fun g x => (Kfin g).mem_toFinset
  set ρ : ℂ → ℝ := fun x => cornerRate ‖(gB x).1 - (gA x).1‖ (gA x).2 (gB x).2 u with hρ
  set κ : ℂ × ℝ → ℂ → ℝ := fun g x => if x ∈ Topen s then
      (if g = gA x ∨ g = gB x then -(ρ x / (u - g.2)) else 0)
    else (if Fcl Z s S W hW oW T x = u ∧ g = gc x then
      -(cos (germ x) / ((u - g.2) * sin (germ x))) else 0) with hκ
  set A : ℂ × ℝ → ℝ → ℝ := fun g w =>
    volume.real (frontP Z s S W hW oW T w (g.1, w - g.2) ∩ Ioc 0 (2 * π)) with hA
  -- the Dini bound on each circle
  have hcirc : ∀ g : ℂ × ℝ, g.2 < u → ∀ ε₁ > 0, ∀ᶠ v in 𝓝[>] u,
      A g v - A g u ≤ (v - u) * (∑ x ∈ K g, κ g x + ε₁) := by
    intro g hg ε₁ hε₁
    have hr : 0 < u - g.2 := sub_pos.mpr hg
    refine circle_bound hZ hinj hpos hN hs S W hW oW hT g.1 hg (K g) (κ g)
      (fun x hx => ((hKm g x).mp hx).1) (fun θ h1 h2 => (hKm g _).mpr ⟨?_, Or.inl ⟨h1, h2⟩⟩)
      ?_ hε₁
    · rw [add_sub_cancel_left, norm_mul, norm_dir, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr]
    intro x hx θ₀ hθ₀
    obtain ⟨hxg, hxK⟩ := (hKm g x).mp hx
    by_cases hxo : x ∈ Topen s
    · have hxC : x ∈ Corn := hxK.resolve_left fun h => h.2 hxo
      by_cases hgA' : g = gA x
      · subst hgA'
        have hk : κ (gA x) x = -(cornerRate ‖(gB x).1 - (gA x).1‖ (gA x).2 (gB x).2 u /
            (u - (gA x).2)) := by
          rw [hκ]; dsimp only; rw [if_pos hxo, if_pos (Or.inl rfl)]
        rw [hk]
        exact corner_window S W hW oW T (hrA x hxC) (hrB x hxC) (hxA x hxC) (hxB x hxC)
          (hcrs x hxC) hxo (hmod x hxC) hθ₀
      by_cases hgB' : g = gB x
      · subst hgB'
        have hk : κ (gB x) x = -(cornerRate ‖(gA x).1 - (gB x).1‖ (gB x).2 (gA x).2 u /
            (u - (gB x).2)) := by
          rw [hκ]; dsimp only; rw [if_pos hxo, if_pos (Or.inr rfl), norm_sub_rev,
            cornerRate_symm]
        rw [hk]
        exact corner_window S W hW oW T (hrB x hxC) (hrA x hxC) (hxB x hxC) (hxA x hxC)
          (by rw [crs_swap]; exact neg_ne_zero.mpr (hcrs x hxC)) hxo
          ((hmod x hxC).mono fun z hz => by rw [hz, min_comm]) hθ₀
      · have hk : κ g x = 0 := by
          rw [hκ]; dsimp only; rw [if_pos hxo, if_neg (not_or.mpr ⟨hgA', hgB'⟩)]
        rw [hk]
        refine other_window S W hW oW T hθ₀ hg {gA x, gB x} (by simp [hgA', hgB']) ?_
        filter_upwards [hmod x hxC] with z hz _
        rcases min_choice ((gA x).2 + ‖z - (gA x).1‖) ((gB x).2 + ‖z - (gB x).1‖) with h | h
        · exact ⟨gA x, by simp, by rw [hz, h]⟩
        · exact ⟨gB x, by simp, by rw [hz, h]⟩
    · have hxT : x ∈ Tcl s := (hxK.resolve_right fun h => hxo (hCornP x h).1).1
      by_cases hf : Fcl Z s S W hW oW T x = u
      · have hxE := hEdgI x hxT hxo hf
        by_cases hgc' : g = gc x
        · subst hgc'
          have hk : κ (gc x) x = -(cos (germ x) / ((u - (gc x).2) * sin (germ x))) := by
            rw [hκ]; dsimp only; rw [if_neg hxo, if_pos ⟨hf, rfl⟩]
          rw [hk]
          exact edge_window hs S W hW oW T (hrc x hxE) (hxc x hxE) (hLx x hxE) (hxL x hxE)
            (hoff x hxE) hxT (hmodc x hxE) (hgmc x hxE) (hβ0 x hxE) (hβπ x hxE) hθ₀
        · have hk : κ g x = 0 := by
            rw [hκ]; dsimp only; rw [if_neg hxo, if_neg fun h => hgc' h.2]
          rw [hk]
          refine other_window S W hW oW T hθ₀ hg {gc x} (by simp [hgc']) ?_
          filter_upwards [hmodc x hxE] with z hz hzo
          exact ⟨gc x, by simp, hz (Topen_sub_Tcl s hzo)⟩
      · have hk : κ g x = 0 := by
          rw [hκ]; dsimp only; rw [if_neg hxo, if_neg fun h => hf h.1]
        rw [hk]
        exact off_window hZ hinj hpos hN hs S W hW oW hT hθ₀ hxT hf
  -- the change of each term
  have hK0 : ∀ g : ℂ × ℝ, u < g.2 → K g = ∅ := by
    intro g hg
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    have := ((hKm g x).mp hx).1
    linarith [norm_nonneg (x - g.1)]
  have hterm : ∀ g ∈ C, ∀ ε' > 0, ∀ᶠ v in 𝓝[>] u,
      max (v - g.2) 0 * A g v - max (u - g.2) 0 * A g u ≤
        (v - u) * ((if g.2 < u then A g u else 0) + (u - g.2) * ∑ x ∈ K g, κ g x + ε') := by
    intro g hgC ε' hε'
    by_cases hg : g.2 < u
    · set r := u - g.2 with hrd
      have hr : 0 < r := sub_pos.mpr hg
      set Sk := ∑ x ∈ K g, κ g x with hSk
      have h1 := hcirc g hg (ε' / (2 * r)) (by positivity)
      have hc : ContinuousAt (fun v : ℝ => |v - u| * (|Sk| + ε' / (2 * r))) u :=
        ((continuous_abs.comp (continuous_id.sub continuous_const)).mul
          continuous_const).continuousAt
      have h2 : ∀ᶠ v in 𝓝 u, |v - u| * (|Sk| + ε' / (2 * r)) < ε' / 2 :=
        hc (Iio_mem_nhds (by simp only [sub_self, abs_zero, zero_mul]; positivity))
      filter_upwards [h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with v hv hv2 huv
      have huv' : u < v := huv
      rw [max_eq_left (by linarith), max_eq_left (by linarith), if_pos hg]
      have hle : (v - u) * (Sk + ε' / (2 * r)) ≤ |v - u| * (|Sk| + ε' / (2 * r)) := by
        rw [abs_of_pos (sub_pos.mpr huv')]
        exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self Sk]) (by linarith)
      have hAv : A g v ≤ A g u + ε' / 2 := by linarith
      have e1 : (v - g.2) * A g v - r * A g u = (v - u) * A g v + r * (A g v - A g u) := by
        rw [hrd]; ring
      have e2 : r * ((v - u) * (Sk + ε' / (2 * r))) = (v - u) * (r * Sk + ε' / 2) := by
        field_simp
      have h3 : (v - u) * A g v ≤ (v - u) * (A g u + ε' / 2) :=
        mul_le_mul_of_nonneg_left hAv (by linarith)
      have h4 : r * (A g v - A g u) ≤ r * ((v - u) * (Sk + ε' / (2 * r))) :=
        mul_le_mul_of_nonneg_left hv hr.le
      rw [e1]
      nlinarith
    · have hg' : u < g.2 := by
        refine lt_of_le_of_ne (not_lt.mp hg) fun h => ?_
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.mem_product.mp hgC).2
        exact hu j (h.trans hj.symm)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hg'), self_mem_nhdsWithin] with v hv huv
      have hv' : v < g.2 := hv
      have huv' : u < v := huv
      rw [max_eq_right (by linarith), max_eq_right (by linarith), if_neg hg, hK0 g hg',
        Finset.sum_empty]
      have : 0 ≤ (v - u) * (0 + (u - g.2) * 0 + ε') := mul_nonneg (by linarith) (by linarith)
      linarith
  -- the special points of all circles
  set Spec := C.biUnion K with hSpec
  have hper : ∀ x ∈ Spec, ∑ g ∈ C, (if x ∈ K g then (u - g.2) * κ g x else 0) ≤
      (if x ∈ Corn then germ x else 0) +
        (if x ∈ Edg then -(cos (germ x) / sin (germ x)) else 0) := by
    intro x hxS
    obtain ⟨g₀, -, hxg₀⟩ := Finset.mem_biUnion.mp hxS
    obtain ⟨-, hxg₀K⟩ := (hKm g₀ x).mp hxg₀
    by_cases hxo : x ∈ Topen s
    · have hxC : x ∈ Corn := hxg₀K.resolve_left fun h => h.2 hxo
      have hxE : x ∉ Edg := fun h => (hEdgP x h).2.1 hxo
      have hAB : gA x ≠ gB x := fun h => hcrs x hxC (by rw [h]; simp only [crs]; ring)
      have hxKA : x ∈ K (gA x) := (hKm _ _).mpr ⟨hxA x hxC, Or.inr hxC⟩
      have hxKB : x ∈ K (gB x) := (hKm _ _).mpr ⟨hxB x hxC, Or.inr hxC⟩
      have hfg : ∀ g, (if x ∈ K g then (u - g.2) * κ g x else 0) =
          (if g = gA x then -ρ x else 0) + (if g = gB x then -ρ x else 0) := by
        intro g
        rcases eq_or_ne g (gA x) with rfl | h1
        · have hr := (hrA x hxC).ne'
          rw [if_pos hxKA, if_pos rfl, if_neg hAB, hκ]; dsimp only
          rw [if_pos hxo, if_pos (Or.inl rfl)]; field_simp; ring
        rcases eq_or_ne g (gB x) with rfl | h2
        · have hr := (hrB x hxC).ne'
          rw [if_pos hxKB, if_neg h1, if_pos rfl, hκ]; dsimp only
          rw [if_pos hxo, if_pos (Or.inr rfl)]; field_simp; ring
        · rw [if_neg h1, if_neg h2, hκ]; dsimp only
          rw [if_pos hxo, if_neg (not_or.mpr ⟨h1, h2⟩)]; simp
      rw [Finset.sum_congr rfl fun g _ => hfg g, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', if_pos (hgA x hxC), if_pos (hgB x hxC), if_pos hxC, if_neg hxE]
      have h := corner_germ_le (hrA x hxC) (hrB x hxC) (hxA x hxC) (hxB x hxC) (hcrs x hxC)
      rw [← hgm x hxC] at h
      have h' : -(2 * ρ x) ≤ germ x := h
      linarith
    · have hxT : x ∈ Tcl s := (hxg₀K.resolve_right fun h => hxo (hCornP x h).1).1
      have hxC : x ∉ Corn := fun h => hxo (hCornP x h).1
      by_cases hf : Fcl Z s S W hW oW T x = u
      · have hxE := hEdgI x hxT hxo hf
        have hxKc : x ∈ K (gc x) := (hKm _ _).mpr ⟨hxc x hxE, Or.inl ⟨hxT, hxo⟩⟩
        have hfg : ∀ g, (if x ∈ K g then (u - g.2) * κ g x else 0) =
            if g = gc x then -(cos (germ x) / sin (germ x)) else 0 := by
          intro g
          rcases eq_or_ne g (gc x) with rfl | h1
          · have hr := (hrc x hxE).ne'
            have hsin : sin (germ x) ≠ 0 := (sin_pos_of_pos_of_lt_pi (hβ0 x hxE)
              (hβπ x hxE)).ne'
            rw [if_pos hxKc, if_pos rfl, hκ]; dsimp only
            rw [if_neg hxo, if_pos ⟨hf, rfl⟩]; field_simp
          · rw [if_neg h1, hκ]; dsimp only
            rw [if_neg hxo, if_neg (show ¬(Fcl Z s S W hW oW T x = u ∧ g = gc x) from
              fun h => h1 h.2)]; simp
        rw [Finset.sum_congr rfl fun g _ => hfg g, Finset.sum_ite_eq', if_pos (hgc x hxE),
          if_neg hxC, if_pos hxE, zero_add]
      · have hxE : x ∉ Edg := fun h => hf (hEdgP x h).2.2
        rw [if_neg hxC, if_neg hxE, add_zero]
        refine (Finset.sum_eq_zero fun g _ => ?_).le
        rw [hκ]; dsimp only
        rw [if_neg hxo, if_neg (show ¬(Fcl Z s S W hW oW T x = u ∧ g = gc x) from
          fun h => hf h.1)]; simp
  -- the sum of the rates
  have hCornS : Corn ⊆ Spec := fun x hx => Finset.mem_biUnion.mpr
    ⟨gA x, hgA x hx, (hKm _ _).mpr ⟨hxA x hx, Or.inr hx⟩⟩
  have hEdgS : Edg ⊆ Spec := fun x hx => Finset.mem_biUnion.mpr
    ⟨gc x, hgc x hx, (hKm _ _).mpr ⟨hxc x hx, Or.inl ⟨(hEdgP x hx).1, (hEdgP x hx).2.1⟩⟩⟩
  have hrates : ∑ g ∈ C, (u - g.2) * ∑ x ∈ K g, κ g x ≤
      ∑ y ∈ Lev.filter (fun y => y ∈ Topen s), germ y +
        ∑ y ∈ Edg, -(cos (germ y) / sin (germ y)) := by
    have e1 : ∀ g ∈ C, (u - g.2) * ∑ x ∈ K g, κ g x =
        ∑ x ∈ Spec, (if x ∈ K g then (u - g.2) * κ g x else 0) := by
      intro g hg
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem K hg),
        Finset.mul_sum]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hCornS, Finset.inter_eq_right.mpr hEdgS, hCorn,
      Finset.sum_filter_of_ne fun x _ h => h]
  have harc : ∑ g ∈ C, (if g.2 < u then A g u else 0) ≤ arcT Z s S W hW oW u T :=
    arcs_le_arcT hZ hinj hpos hN hs hT hu C
  obtain ⟨ε'', hε''⟩ : ∃ e : ℝ, e = ε / (C.card + 1) := ⟨_, rfl⟩
  have hε''0 : 0 < ε'' := by rw [hε'']; positivity
  have hcard : (C.card : ℝ) * ε'' ≤ ε := by
    rw [hε'', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hall := (Filter.eventually_all_finset C).2 fun g hg => hterm g hg ε'' hε''0
  filter_upwards [hall, self_mem_nhdsWithin] with v hv huv
  have huv' : u < v := huv
  simp only [LamT]
  rw [← Finset.sum_sub_distrib]
  calc ∑ g ∈ C, (max (v - g.2) 0 * A g v - max (u - g.2) 0 * A g u)
      ≤ ∑ g ∈ C, (v - u) * ((if g.2 < u then A g u else 0) +
          (u - g.2) * ∑ x ∈ K g, κ g x + ε'') := Finset.sum_le_sum hv
    _ = (v - u) * (∑ g ∈ C, (if g.2 < u then A g u else 0) +
          ∑ g ∈ C, (u - g.2) * ∑ x ∈ K g, κ g x + C.card * ε'') := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

open Classical in
/-- **No lens at the edges**: at every edge level point of the sphere, the two edge angles add up
to at most `π`. -/
def NoLens (Z : Fin N → Space) (s : ℝ) (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW :
    Fin S.M → NNReal)
    (u : ℝ) : Prop :=
  ∀ x ∈ edgeX Z s S W hW oW u, ∑ p ∈ (edgeP Z s S W hW oW u).filter (fun p => edgePt Z s p = x),
    germT Z s S W hW oW u p.1 p.2 ≤ π

set_option maxHeartbeats 800000 in
open Classical in
/-- **(f) The right Dini bound**, assuming no lens at the edges: at a generic level `u`,
`Λ(v) ≤ Λ(u) + (v − u)(Θ(u) + ε)` for `v` slightly above `u`. -/
theorem dini_right_of_noLens {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M →
    NNReal} {u R : ℝ}
    (hR : u + 2 ≤ R)
    (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW)) (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j))
    (hlens : NoLens Z s S W hW oW u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[>] u, Lam Z s S W hW oW R v ≤ Lam Z s S W hW oW R u + (v - u) * (Theta Z s S W hW oW
        u + ε)
        := by
  classical
  obtain ⟨ε', hε'⟩ : ∃ e : ℝ, e = ε / ((surfTri Z).card + 1) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  have hcard : ((surfTri Z).card : ℝ) * ε' ≤ ε := by
    rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hall := (Filter.eventually_all_finset (surfTri Z)).2 fun T hT =>
    dini_tri hZ hinj hpos hN hs hT hR hgen hu hε'0
  -- the edge terms
  set germ := fun p : Σ _ : Fin N × Fin N × Fin N, ℂ => germT Z s S W hW oW u p.1 p.2 with hgerm
  have hβ : ∀ p ∈ edgeP Z s S W hW oW u, 0 < germ p ∧ germ p < π := by
    intro p hp
    obtain ⟨hT, hy⟩ := Finset.mem_sigma.mp hp
    simp only [EdgeLev, LevT, Finset.mem_filter] at hy
    obtain ⟨L, -, -, -, g, -, -, -, -, -, h1, h2⟩ :=
      edge_data hZ hinj hpos hN hs hT hR hgen hu hy.1.2.1 hy.2 hy.1.2.2
    exact ⟨h1, h2⟩
  have hedge : ∑ T ∈ surfTri Z, ∑ y ∈ EdgeLev Z s S W hW oW u T,
      -(cos (germT Z s S W hW oW u T y) / sin (germT Z s S W hW oW u T y)) ≤
      ∑ x ∈ edgeX Z s S W hW oW u, ((∑ p ∈ (edgeP Z s S W hW oW u).filter (fun p => edgePt Z s p =
          x),
        germT Z s S W hW oW u p.1 p.2) - π) := by
    have hsig := Finset.sum_sigma (surfTri Z) (EdgeLev Z s S W hW oW u)
      (fun p => -(cos (germ p) / sin (germ p)))
    simp only [hgerm] at hsig
    rw [← hsig, show (surfTri Z).sigma (EdgeLev Z s S W hW oW u) = edgeP Z s S W hW oW u from rfl]
    rw [← Finset.sum_fiberwise_of_maps_to (s := edgeP Z s S W hW oW u) (t := edgeX Z s S W hW oW u)
      (g := edgePt Z s) (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have h2 := fiber_two hZ hinj hpos hN hs hu hp
    obtain ⟨p₁, p₂, hne, he⟩ := Finset.card_eq_two.mp h2
    have hm1 : p₁ ∈ edgeP Z s S W hW oW u := by
      have : p₁ ∈ (edgeP Z s S W hW oW u).filter (fun p' => edgePt Z s p' = edgePt Z s p) := by
        rw [he]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_filter.mp this).1
    have hm2 : p₂ ∈ edgeP Z s S W hW oW u := by
      have : p₂ ∈ (edgeP Z s S W hW oW u).filter (fun p' => edgePt Z s p' = edgePt Z s p) := by
        rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.mem_filter.mp this).1
    have hl := hlens _ hx
    rw [he, Finset.sum_pair hne] at hl ⊢
    rw [Finset.sum_pair hne]
    have := cot_pair_le (hβ p₁ hm1).1 (hβ p₁ hm1).2 (hβ p₂ hm2).1 (hβ p₂ hm2).2 hl
    simp only [hgerm] at this
    linarith
  have hGB := (gauss_bonnet_sphere hZ hinj hpos hN hs hu).1
  rw [← gauss_bonnet hZ hinj hpos hN hs hu] at hGB
  filter_upwards [hall, self_mem_nhdsWithin] with v hv huv
  have huv' : u < v := huv
  have hsum : Lam Z s S W hW oW R v - Lam Z s S W hW oW R u ≤ ∑ T ∈ surfTri Z, (v - u) *
      (arcT Z s S W hW oW u T +
        ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s), germT Z s S W hW oW u T y +
        ∑ y ∈ EdgeLev Z s S W hW oW u T,
          -(cos (germT Z s S W hW oW u T y) / sin (germT Z s S W hW oW u T y)) + ε') := by
    unfold Lam
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hv
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have hsum2 : ∑ T ∈ surfTri Z, (arcT Z s S W hW oW u T +
      ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s), germT Z s S W hW oW u T y) =
      ∑ T ∈ surfTri Z, arcT Z s S W hW oW u T + ∑ T ∈ surfTri Z,
        ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s), germT Z s S W hW oW u T y :=
    Finset.sum_add_distrib
  have key : ∑ T ∈ surfTri Z, (arcT Z s S W hW oW u T +
        ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s), germT Z s S W hW oW u T y) +
      ∑ T ∈ surfTri Z, ∑ y ∈ EdgeLev Z s S W hW oW u T,
        -(cos (germT Z s S W hW oW u T y) / sin (germT Z s S W hW oW u T y)) +
      (surfTri Z).card * ε' ≤ Theta Z s S W hW oW u + ε := by
    have h1 : ∑ T ∈ surfTri Z, (arcT Z s S W hW oW u T +
        ∑ y ∈ (LevT Z s S W hW oW u T).filter (fun y => y ∈ Topen s), germT Z s S W hW oW u T y) +
      ∑ x ∈ edgeX Z s S W hW oW u, ((∑ p ∈ (edgeP Z s S W hW oW u).filter (fun p => edgePt Z s p =
          x),
        germT Z s S W hW oW u p.1 p.2) - π) = Theta Z s S W hW oW u := hGB
    linarith
  have := mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ v - u)
  have h3 := hsum.trans this
  linarith

end DiniTri

end RouteAGL
end RSZ
