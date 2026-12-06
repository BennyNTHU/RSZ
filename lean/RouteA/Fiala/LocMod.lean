import Mathlib
import RouteA.Fiala.Mono

/-!
# Route A, item 8, M6 brick (f), (f2): local models of `f` at a level point


Near a point `y` of the closed chart triangle with `f(y) = u`, the function `f` is the minimum
of the active candidates `g_i(x) = f(Z j_i) + |x − ŝ_i|`, each counted where `x − y` lies in its
flat cone:

* `mem_Kp_of`: membership in a piece set from its half-planes.
* `near_Kp`: near `y`, the flat cone of an active piece describes its piece set.
* `local_model`: **the local formula** (upper bound from every valid active piece, lower bound
  from one of them).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec
open scoped RealInnerProductSpace

section Gen

/-- Lagrange identity: positive parallelism is transitive through a nonzero vector. -/
theorem crs_trans {a b c : ℂ} (ha : a ≠ 0) (hab : crs a b = 0) (hac : crs a c = 0) :
    crs b c = 0 := by
  have hid : (a.re ^ 2 + a.im ^ 2) * crs b c = dotp a b * crs a c - dotp a c * crs a b := by
    simp only [crs, dotp]; ring
  rw [hab, hac, mul_zero, mul_zero, sub_zero] at hid
  rcases mul_eq_zero.mp hid with h | h
  · exact absurd h (nsq_pos_of_ne ha).ne'
  · exact h

theorem norm_sub_sq_dotp (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * dotp a b + ‖b‖ ^ 2 := by
  rw [nsq, nsq, nsq]; simp only [dotp, Complex.sub_re, Complex.sub_im]; ring

theorem norm_add_sq_dotp (a v : ℂ) : ‖a + v‖ ^ 2 = ‖a‖ ^ 2 + 2 * dotp a v + ‖v‖ ^ 2 := by
  rw [nsq, nsq, nsq]; simp only [dotp, Complex.add_re, Complex.add_im]; ring

/-- Positively parallel vectors: the inner product is the product of the norms. -/
theorem dotp_eq_norm_mul {a b : ℂ} (hc : crs a b = 0) (hd : 0 < dotp a b) :
    dotp a b = ‖a‖ * ‖b‖ := by
  have h := dotp_sq_add_crs_sq a b
  rw [hc, ← nsq, ← nsq] at h
  have h2 : dotp a b ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by rw [mul_pow]; nlinarith
  exact (pow_left_inj₀ hd.le (by positivity) two_ne_zero).mp h2

/-- **Joint comparison.** Two cones through `y` with positively parallel radii: the one with the
smaller offset is everywhere below. -/
theorem g_le_of_par {y c c' : ℂ} {u d d' : ℝ} (h : ‖y - c‖ = u - d) (h' : ‖y - c'‖ = u - d')
    (hc : crs (y - c) (y - c') = 0) (hd : 0 < dotp (y - c) (y - c')) (hdd : d ≤ d') (z : ℂ) :
    d + ‖z - c‖ ≤ d' + ‖z - c'‖ := by
  have h1 := dotp_eq_norm_mul hc hd
  have h2 : ‖c' - c‖ = d' - d := by
    have e : ‖c' - c‖ ^ 2 = (d' - d) ^ 2 := by
      rw [show c' - c = (y - c) - (y - c') by ring, norm_sub_sq_dotp, h1, h, h']; ring
    have hn : 0 ≤ ‖y - c'‖ := norm_nonneg _
    exact (pow_left_inj₀ (norm_nonneg _) (by linarith) two_ne_zero).mp e
  have := norm_sub_le_norm_sub_add_norm_sub z c' c
  linarith

/-- **Mirror comparison.** Two cones through `y` with equal offsets and radii. -/
theorem g_le_of_mir {y c c' v : ℂ} {u d : ℝ} (h : ‖y - c‖ = u - d) (h' : ‖y - c'‖ = u - d)
    (hv : dotp (y - c) v ≤ dotp (y - c') v) : d + ‖y + v - c‖ ≤ d + ‖y + v - c'‖ := by
  have e1 := norm_add_sq_dotp (y - c) v
  have e2 := norm_add_sq_dotp (y - c') v
  rw [show y - c + v = y + v - c by ring] at e1
  rw [show y - c' + v = y + v - c' by ring] at e2
  rw [h] at e1
  rw [h'] at e2
  have : ‖y + v - c‖ ^ 2 ≤ ‖y + v - c'‖ ^ 2 := by rw [e1, e2]; linarith
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  linarith

theorem g_lt_of_mir {y c c' v : ℂ} {u d : ℝ} (h : ‖y - c‖ = u - d) (h' : ‖y - c'‖ = u - d)
    (hv : dotp (y - c) v < dotp (y - c') v) : d + ‖y + v - c‖ < d + ‖y + v - c'‖ := by
  have e1 := norm_add_sq_dotp (y - c) v
  have e2 := norm_add_sq_dotp (y - c') v
  rw [show y - c + v = y + v - c by ring] at e1
  rw [show y - c' + v = y + v - c' by ring] at e2
  rw [h] at e1
  rw [h'] at e2
  have : ‖y + v - c‖ ^ 2 < ‖y + v - c'‖ ^ 2 := by rw [e1, e2]; linarith
  have := (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  linarith

/-- Equal radii give equal offsets. -/
theorem off_eq {y c c' : ℂ} {u d d' : ℝ} (h : ‖y - c‖ = u - d) (h' : ‖y - c'‖ = u - d')
    (hq : (y - c).re ^ 2 + (y - c).im ^ 2 = (y - c').re ^ 2 + (y - c').im ^ 2) : d = d' := by
  have : ‖y - c‖ ^ 2 = ‖y - c'‖ ^ 2 := by rw [nsq, nsq, hq]
  have := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  linarith

/-- A minimum for a total transitive relation on a finite set. -/
theorem exists_min_rel {α : Type*} (R : α → α → Prop) (hrefl : ∀ i, R i i)
    (htr : ∀ i j k, R i j → R j k → R i k) (S : Finset α) (hS : S.Nonempty)
    (htot : ∀ i ∈ S, ∀ j ∈ S, R i j ∨ R j i) : ∃ c ∈ S, ∀ j ∈ S, R c j := by
  classical
  revert hS htot
  induction S using Finset.induction_on with
  | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
  | insert a S _ ih =>
    intro _ htot
    by_cases hS' : S.Nonempty
    · obtain ⟨c, hc, hcm⟩ := ih hS' fun i hi j hj =>
        htot i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      rcases htot a (Finset.mem_insert_self _ _) c (Finset.mem_insert_of_mem hc) with h | h
      · refine ⟨a, Finset.mem_insert_self _ _, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hrefl _
        · exact htr _ _ _ h (hcm j hj)
      · refine ⟨c, Finset.mem_insert_of_mem hc, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact hcm j hj
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      subst hS'
      refine ⟨a, Finset.mem_insert_self _ _, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hrefl _
      · exact absurd hj (Finset.notMem_empty _)

/-- A point of the closed triangle is a limit of points of the open triangle near it. -/
theorem mem_closure_Topen {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ Tcl s) {U : Set ℂ}
    (hU : U ∈ nhds z) : z ∈ closure (Topen s ∩ U) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.mp hU
  set c := flatPos s (1 / 3) (1 / 3)
  set d := ‖c - z‖
  set m := min ε δ'
  have hm : 0 < m := lt_min hε hδ'
  set δ := min 1 (m / (2 * (d + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδd : δ * d < m := by
    have h1 : δ ≤ m / (2 * (d + 1)) := min_le_right _ _
    have h2 : δ * d ≤ m / (2 * (d + 1)) * d := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : m / (2 * (d + 1)) * d < m := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (c - z)]
    linarith
  set zδ := z + (δ : ℂ) * (c - z)
  have hcA : coA s c = 1 / 3 := coA_flatPos hs.ne' _ _
  have hcB : coB s c = 1 / 3 := coB_flatPos hs.ne' _ _
  have hzδ : zδ ∈ Topen s := by
    obtain ⟨z1, z2, z3⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · rw [coA_line, hcA]; nlinarith
    · rw [coB_line, hcB]; nlinarith
    · rw [coA_line, coB_line, hcA, hcB]; nlinarith
  have hdist : ‖zδ - z‖ = δ * d := by
    rw [show zδ - z = (δ : ℂ) * (c - z) by simp only [zδ]; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ]
  refine ⟨zδ, ⟨hzδ, hball ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, hdist]; linarith [min_le_right ε δ']
  · rw [dist_eq_norm, norm_sub_rev, hdist]; linarith [min_le_left ε δ']

/-- Points of the open triangle are strictly inside each side. -/
theorem cross_neg_of_Topen {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ Topen s) {L : ℂ × ℂ}
    (hL : L ∈ edgesT s) : cross L.1 L.2 z < 0 := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hk : 0 < s ^ 2 * √3 / 2 := by positivity
  rcases mem_edgesT.mp hL with rfl | rfl | rfl <;> dsimp only
  · rw [cross_V01 hs]; nlinarith
  · rw [cross_V12 hs]; nlinarith
  · rw [cross_V20 hs]; nlinarith

theorem cross_nonpos_of_Tcl {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ Tcl s) {L : ℂ × ℂ}
    (hL : L ∈ edgesT s) : cross L.1 L.2 z ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hk : 0 < s ^ 2 * √3 / 2 := by positivity
  rcases mem_edgesT.mp hL with rfl | rfl | rfl <;> dsimp only
  · rw [cross_V01 hs]; nlinarith
  · rw [cross_V12 hs]; nlinarith
  · rw [cross_V20 hs]; nlinarith

end Gen

section Surf

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

open Classical in
include hs in
/-- Membership in a piece set from its half-planes. -/
theorem mem_Kp_of {S : Src Z} {i : PIdx S.M} (hnd : NDp s S.k i) {x : ℂ}
    (hx : ∀ c ∈ tclC s ∪ i.2.2.biUnion fun e => shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2),
      x ∈ c.set) : x ∈ Kp s S.k i := by
  refine ⟨?_, mem_iInter₂.mpr fun e he => ?_⟩
  · rw [← interC_tclC hs]
    exact mem_iInter₂.mpr fun c hc => hx c (Finset.mem_union_left _ hc)
  · rw [← interC_shC (hnd e he)]
    exact mem_iInter₂.mpr fun c hc =>
      hx c (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, he, hc⟩))

open Classical in
include hs in
/-- **Near `y`, the flat cone describes the piece set.** -/
theorem near_Kp {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N} {u : ℝ}
    {i : PIdx S.M} (hg : GoodP Z s S T i ∧ NDp s S.k i ∧ 0 < u - fW Z s S W hW oW (S.Y i.1)) {y : ℂ}
    (hy : y ∈ Kp s S.k i) :
    ∀ᶠ x in nhds y, x - y ∈ flc (flAt (pieceC Z s S W hW oW T u i) y) → x ∈ Kp s S.k i := by
  set F := tclC s ∪ i.2.2.biUnion fun e => shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2) with
      hFdef
  have hhalf : ∀ c ∈ F, ∃ n r, c = Cst.half n r := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact tclC_half hc
    · obtain ⟨e, -, hc⟩ := Finset.mem_biUnion.mp hc
      simp only [shC, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  have hc : ∀ c ∈ F, ∀ᶠ x in nhds y,
      x - y ∈ flc (flAt (pieceC Z s S W hW oW T u i) y) → x ∈ c.set := by
    intro c hcF
    obtain ⟨n, r, rfl⟩ := hhalf c hcF
    have hyc : dotp n y ≤ r := Kp_sub_half hs hg.2.1 hcF hy
    rcases hyc.lt_or_eq with hlt | heq
    · have hopen : IsOpen {x | dotp n x < r} :=
        isOpen_lt (Cst.continuous_dotp n) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with x hx _
      exact le_of_lt hx
    · filter_upwards with x hfl
      have hn : n ∈ flAt (pieceC Z s S W hW oW T u i) y := (flAt_pieceC hg).mpr ⟨r, hcF, heq⟩
      have := hfl n hn
      show dotp n x ≤ r
      rw [dotp_sub] at this
      linarith
  have hall := (Filter.eventually_all_finset F).mpr hc
  filter_upwards [hall] with x hx hfl
  exact mem_Kp_of hs hg.2.1 fun c hcF => hx c hcF hfl

open Classical in
include hZ hinj hpos hN hs in
/-- **The local formula** at a level point `y`: near `y`, every active candidate whose flat cone
contains `x − y` bounds `f` from above, and one of them attains it. -/
theorem local_model {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ}
    (hyf : Fcl Z s S W hW oW T y = u) (hyT : y ∈ Tcl s) :
    ∀ᶠ x in nhds y, x ∈ Tcl s →
      (∀ i : AI Z s S W hW oW T u y, x - y ∈ flc (flAt (pieceC Z s S W hW oW T u i.1) y) →
        Fcl Z s S W hW oW T x ≤ fW Z s S W hW oW (S.Y i.1.1) + ‖x - lp s S.k i.1.2.1‖) ∧
      (∃ i : AI Z s S W hW oW T u y, x - y ∈ flc (flAt (pieceC Z s S W hW oW T u i.1) y) ∧
        fW Z s S W hW oW (S.Y i.1.1) + ‖x - lp s S.k i.1.2.1‖ ≤ Fcl Z s S W hW oW T x) := by
  have hF := act_front hZ hinj hpos hN hs hT hu hyf
  have hlip := fcl_lip hZ hinj hpos hN hs S W hW oW hT
  have hup : ∀ᶠ x in nhds y, ∀ i : AI Z s S W hW oW T u y,
      x - y ∈ flc (flAt (pieceC Z s S W hW oW T u i.1) y) → x ∈ Kp s S.k i.1 :=
    Filter.eventually_all.mpr fun i =>
      near_Kp hs (hF i).1 (mem_piece (mem_actF.mp i.2).2).2.2.1
  let A : PIdx S.M → Set ℂ := fun j => Kp s S.k j ∩ (Tcl s ∩
    (fun x => Fcl Z s S W hW oW T x - fW Z s S W hW oW (S.Y j.1) - ‖x - lp s S.k j.2.1‖) ⁻¹' Ici 0)
  have hA : ∀ j, IsClosed (A j) := fun j => (isCompact_Kp hs S.k j).isClosed.inter
    (ContinuousOn.preimage_isClosed_of_isClosed
      ((hlip.continuousOn.sub continuousOn_const).sub
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
      (isCompact_Tcl hs).isClosed isClosed_Ici)
  have hlow : ∀ᶠ x in nhds y, ∀ j ∈ (pidx S.M s S.k (u + 2)).filter (fun j => y ∉ A j), x ∉ A j :=
    (Filter.eventually_all_finset _).mpr fun j hj =>
      (hA j).isOpen_compl.mem_nhds (Finset.mem_filter.mp hj).2
  filter_upwards [hup, hlow, Metric.ball_mem_nhds y one_pos] with x hxK hxA hx1 hxT
  refine ⟨fun i hi => ?_, ?_⟩
  · have hK := hxK i hi
    have h1 := (hF i).1.1 x hK
    have h2 := fW_le hZ hinj hpos hN hs S W hW oW (S.unit hZ i.1.1) (ptT_unit hZ hinj hpos hN hT
        hxT)
    unfold Fcl
    linarith
  · set w := Fcl Z s S W hW oW T x with hw
    have hwu : w ≤ u + 1 := by
      have := hlip.dist_le_mul x hxT y hyT
      rw [Metric.mem_ball] at hx1
      rw [Real.dist_eq, NNReal.coe_one, one_mul, hyf] at this
      linarith [le_abs_self (w - u)]
    have hx : x ∈ {z | z ∈ Tcl s ∧ Fcl Z s S W hW oW T z ≤ w} := ⟨hxT, le_rfl⟩
    rw [sublevel_eq_pieces hZ hinj hpos hN hs S W hW oW hT w, mem_iUnion₂] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    obtain ⟨hg, hnd, hxK', hxr⟩ := mem_piece hxj
    have hjR : j ∈ pidx S.M s S.k (u + 2) := pidx_mono hs (by linarith) hj
    have hxAj : x ∈ A j := ⟨hxK', hxT, by simp only [mem_preimage, mem_Ici]; linarith⟩
    have hyA : y ∈ A j := by
      by_contra hyA
      exact hxA j (Finset.mem_filter.mpr ⟨hjR, hyA⟩) hxAj
    obtain ⟨hyK, -, hyv⟩ := hyA
    simp only [mem_preimage, mem_Ici] at hyv
    have hyp : y ∈ piece Z s S W hW oW T u j := by
      unfold piece
      split_ifs with hc
      · refine ⟨hyK, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith
      · exact absurd ⟨hg, hnd⟩ hc
    let i : AI Z s S W hW oW T u y := ⟨j, mem_actF.mpr ⟨hjR, hyp⟩⟩
    refine ⟨i, fun n hn => ?_, ?_⟩
    · obtain ⟨r, hc, hyr⟩ := (flAt_pieceC (hF i).1).mp hn
      have hxc : dotp n x ≤ r := Kp_sub_half hs hnd hc hxK'
      rw [dotp_sub]
      linarith
    · show fW Z s S W hW oW (S.Y j.1) + ‖x - lp s S.k j.2.1‖ ≤ w
      linarith

open Classical in
include hZ hinj hpos hN hs in
/-- **(f2) Edge model.** At an edge level point `y` of a generic level, `y` lies on exactly one
side `L`; near `y` on the closed triangle `f` agrees with one active candidate `c`, and the germ is
`β = γ(e_c, n_L)`. -/
theorem edge_model {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ Tcl s) (hyo : y ∉ Topen s)
    (hyf : Fcl Z s S W hW oW T y = u) :
    ∃ L ∈ edgesT s, OnL L y ∧ (∀ L' ∈ edgesT s, OnL L' y → L' = L) ∧
      ∃ c : AI Z s S W hW oW T u y,
        (∀ᶠ z in nhds y, z ∈ Tcl s →
          Fcl Z s S W hW oW T z = fW Z s S W hW oW (S.Y c.1.1) + ‖z - lp s S.k c.1.2.1‖) ∧
        germT Z s S W hW oW u T y =
          arccos (dotp (y - lp s S.k c.1.2.1) (nvL L) / (‖y - lp s S.k c.1.2.1‖ * ‖nvL L‖)) := by
  obtain ⟨L, hL, hyL, hoff, i0, -⟩ :=
    germ_edge_level hZ hinj hpos hN hs hT hR hgen hu hy hyo hyf
  refine ⟨L, hL, hyL, hoff, ?_⟩
  have hLL : L ∈ Lines s S.k R := edgesT_lines hs S.k_pos hL
  set n0 : ℂ := ((1 : ℝ) : ℂ) * nvL L with hn0def
  have hn0 : n0 ≠ 0 := mul_ne_zero (by simp) (nvL_ne hLL)
  have hG := gen2_active hZ hinj hpos hN hs hT hR hgen hu hyf hn0
    (fun _ => ⟨L, hLL, hyL, 1, one_ne_zero, rfl⟩)
  have hK := coneData_active hZ hinj hpos hN hs hT hu hyf hG
  have hF := act_front hZ hinj hpos hN hs hT hu hyf
  have hnorm : ∀ i : AI Z s S W hW oW T u y,
      ‖y - lp s S.k i.1.2.1‖ = u - fW Z s S W hW oW (S.Y i.1.1) := fun i => (hF i).2
  have hn : ∀ i : AI Z s S W hW oW T u y, n0 ∈ flAt (pieceC Z s S W hW oW T u i.1) y := by
    intro i
    refine (flAt_pieceC (hF i).1).mpr ⟨1 * dotp (nv L.1 L.2) L.1,
      Finset.mem_union_left _ (halfX_edge_mem hL), ?_⟩
    have := dotp_halfX_sub L.1 L.2 y 1
    rw [show cross L.1 L.2 y = 0 from hyL, mul_zero, sub_eq_zero] at this
    exact this
  have hkey : ∀ z, dotp n0 (z - y) = cross L.1 L.2 z := by
    intro z
    have h1 := dotp_halfX_sub L.1 L.2 z 1
    have h2 := dotp_halfX_sub L.1 L.2 y 1
    rw [show cross L.1 L.2 y = 0 from hyL, mul_zero] at h2
    rw [dotp_sub]
    simp only [hn0def, nvL] at h1 h2 ⊢
    linarith
  have hcov : ∀ v, dotp n0 v ≤ 0 →
      ∃ i : AI Z s S W hW oW T u y, v ∈ flc (flAt (pieceC Z s S W hW oW T u i.1) y) := by
    intro v hv
    obtain ⟨t₀, ht₀, hray⟩ := small_step (tclC s) (fun c hc => tclC_half hc)
      (by rw [interC_tclC hs]; exact hy) fun n r hc hyr => by
        obtain ⟨L', hL', hyL', rfl⟩ := tclC_tight hc hyr
        rw [hoff L' hL' hyL']
        exact hv
    exact cover_active hZ hinj hpos hN hs hT hu hy hyf ht₀ fun t ht => by
      rw [← interC_tclC hs]; exact hray t ht
  have hFl : ∃ i : AI Z s S W hW oW T u y, (flAt (pieceC Z s S W hW oW T u i.1) y).Nonempty :=
    ⟨i0, n0, hn i0⟩
  have hnn : 0 < dotp n0 n0 := by
    have := nsq_pos_of_ne hn0; simp only [dotp]; nlinarith
  -- the comparison relation on the inner half-plane
  let Rel : AI Z s S W hW oW T u y → AI Z s S W hW oW T u y → Prop := fun i j => ∀ v, dotp n0 v ≤ 0
      →
    fW Z s S W hW oW (S.Y i.1.1) + ‖y + v - lp s S.k i.1.2.1‖ ≤ fW Z s S W hW oW (S.Y j.1.1) + ‖y +
        v - lp s S.k
        j.1.2.1‖
  have htot : ∀ i j, Rel i j ∨ Rel j i := by
    intro i j
    by_cases hij : crs (y - lp s S.k i.1.2.1) (y - lp s S.k j.1.2.1) = 0
    · have hd := hG.same i j hij
      rcases le_total (fW Z s S W hW oW (S.Y i.1.1)) (fW Z s S W hW oW (S.Y j.1.1)) with h | h
      · exact Or.inl fun v _ => g_le_of_par (hnorm i) (hnorm j) hij hd h _
      · refine Or.inr fun v _ => g_le_of_par (hnorm j) (hnorm i) ?_ ?_ h _
        · rw [crs_swap, hij, neg_zero]
        · rwa [dotp_comm]
    · obtain ⟨hsum, -, hne⟩ := hG.mirror hFl hij
      have hq := off_eq (hnorm i) (hnorm j) (hG.mir hFl i j hij).2
      rcases lt_or_gt_of_ne hne with hl | hl
      · have hji : crs (y - lp s S.k j.1.2.1) (y - lp s S.k i.1.2.1) ≠ 0 := by
          rw [crs_swap]; exact neg_ne_zero.mpr hij
        refine Or.inr fun v hv => ?_
        have := (hG.sides hFl hji (by linarith)).2.1 v hv
        rw [hq]
        exact g_le_of_mir (hnorm j) (by rw [hnorm i, hq]) this
      · refine Or.inl fun v hv => ?_
        have := (hG.sides hFl hij hl).2.1 v hv
        rw [hq]
        exact g_le_of_mir (by rw [hnorm i, hq]) (hnorm j) this
  set J0 := Finset.univ.filter fun i : AI Z s S W hW oW T u y =>
    -n0 ∈ flc (flAt (pieceC Z s S W hW oW T u i.1) y) with hJ0
  have hJne : J0.Nonempty := by
    obtain ⟨i, hi⟩ := hcov (-n0) (by rw [dotp_neg_right]; linarith)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨c, hcJ, hcm⟩ := exists_min_rel Rel (fun i v _ => le_rfl)
    (fun i j k h1 h2 v hv => (h1 v hv).trans (h2 v hv)) J0 hJne
    (fun i _ j _ => htot i j)
  have hc0 : -n0 ∈ flc (flAt (pieceC Z s S W hW oW T u c.1) y) := (Finset.mem_filter.mp hcJ).2
  refine ⟨c, ?_, ?_⟩
  · -- the local formula on the open triangle, then by continuity on the closed one
    have hloc := local_model hZ hinj hpos hN hs hT hu hyf hy
    rw [Filter.eventually_iff_exists_mem] at hloc
    obtain ⟨U, hU, hUP⟩ := hloc
    obtain ⟨V, hVU, hVo, hyV⟩ := mem_nhds_iff.mp hU
    have hopen : EqOn (Fcl Z s S W hW oW T)
        (fun z => fW Z s S W hW oW (S.Y c.1.1) + ‖z - lp s S.k c.1.2.1‖) (Topen s ∩ V) := by
      rintro z ⟨hzo, hzV⟩
      obtain ⟨hup, i, hi, hlow⟩ := hUP z (hVU hzV) (Topen_sub_Tcl s hzo)
      have hneg : dotp n0 (z - y) < 0 := by rw [hkey]; exact cross_neg_of_Topen hs hzo hL
      refine le_antisymm (hup c (flc_of_neg hn0 (hG.par c) hc0 hneg.le)) ?_
      have hiJ : i ∈ J0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hni
        have := pos_of_not_neg hn0 (hG.par i) hni hi
        linarith
      have := hcm i hiJ (z - y) hneg.le
      rw [add_sub_cancel] at this
      show fW Z s S W hW oW (S.Y c.1.1) + ‖z - lp s S.k c.1.2.1‖ ≤ Fcl Z s S W hW oW T z
      linarith
    have hlip := fcl_lip hZ hinj hpos hN hs S W hW oW hT
    have hall : EqOn (Fcl Z s S W hW oW T)
        (fun z => fW Z s S W hW oW (S.Y c.1.1) + ‖z - lp s S.k c.1.2.1‖) (Tcl s ∩ V) :=
      hopen.of_subset_closure (hlip.continuousOn.mono inter_subset_left)
        ((continuous_const.add (continuous_norm.comp
          (continuous_id.sub continuous_const))).continuousOn)
        (fun z hz => ⟨Topen_sub_Tcl s hz.1, hz.2⟩)
        (fun z hz => mem_closure_Topen hs hz.1 (hVo.mem_nhds hz.2))
    filter_upwards [hVo.mem_nhds hyV] with z hzV hzT
    exact hall ⟨hzT, hzV⟩
  · obtain ⟨c₀, hc₀⟩ := cls_edge hG hn hcov i0
    have hpar : crs (y - lp s S.k c.1.2.1) (y - lp s S.k c₀.1.2.1) = 0 := by
      by_contra hcc
      obtain ⟨hsum, -, hne⟩ := hG.mirror hFl hcc
      rcases lt_or_gt_of_ne hne with hl | hl
      · have hmem : -n0 ∈ TCu (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
            (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) := by
          rw [hc₀]
          refine ⟨?_, ?_⟩
          · show dotp (y - lp s S.k c₀.1.2.1) (-n0) ≤ 0
            rw [dotp_neg_right, dotp_comm]; linarith
          · show dotp n0 (-n0) ≤ 0
            rw [dotp_neg_right]; linarith
        obtain ⟨i, hi1, hi2⟩ := mem_TCu.mp hmem
        have hiJ : i ∈ J0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩
        have hci : crs (y - lp s S.k c.1.2.1) (y - lp s S.k i.1.2.1) ≠ 0 := by
          intro h0
          have := (hG.hiff h0 (-n0)).mp hi1
          rw [dotp_neg_right, dotp_comm] at this
          linarith
        obtain ⟨hsum', -, -⟩ := hG.mirror hFl hci
        have hq := off_eq (hnorm c) (hnorm i) (hG.mir hFl c i hci).2
        have hlt := g_lt_of_mir (v := -n0) (hnorm i) (by rw [hnorm c, hq]) (by
          rw [dotp_neg_right, dotp_neg_right, dotp_comm (y - lp s S.k i.1.2.1),
            dotp_comm (y - lp s S.k c.1.2.1)]; linarith)
        have := hcm i hiJ (-n0) (by rw [dotp_neg_right]; linarith)
        rw [hq] at this
        linarith
      · have hmem : -n0 ∈ TCu (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
            (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) :=
          mem_TCu.mpr ⟨c, by rw [dotp_neg_right, dotp_comm]; linarith, hc0⟩
        rw [hc₀] at hmem
        have h1 : dotp (y - lp s S.k c₀.1.2.1) (-n0) ≤ 0 := hmem.1
        rw [dotp_neg_right, dotp_comm] at h1
        linarith
    have hTC : TCu (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
        (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) =
        {v | dotp (y - lp s S.k c.1.2.1) v ≤ 0} ∩ {v | dotp n0 v ≤ 0} := by
      rw [hc₀]
      ext v
      simp only [mem_inter_iff, mem_setOf_eq]
      rw [hG.hiff hpar v]
    have hκ : crs (y - lp s S.k c.1.2.1) n0 ≠ 0 := by
      rw [crs_swap]; exact neg_ne_zero.mpr (hG.tan hFl c)
    have hgerm := germ_wedge hK hκ hTC
    have e : (fun θ => (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)) =
        fun θ => (tau (fun i : AI Z s S W hW oW T u y => piece Z s S W hW oW T u i.1) θ y : ℝ) :=
      funext fun θ => by rw [tau_act hZ hinj hpos hN hs hT hu y θ]
    rw [germT, e, hgerm, hn0def, Complex.ofReal_one, one_mul]

open Classical in
include hZ hinj hpos hN hs in
/-- **(f2) Corner model.** At an interior level point of a generic level the germ is `0`, or it is
`−γ(e_A, e_B)` for two transversal active candidates `A`, `B` with `f = min(g_A, g_B)` near `y`. -/
theorem corner_model {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin
    N × Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ Topen s) (hyf : Fcl Z s S W hW oW T
        y = u)
        :
    germT Z s S W hW oW u T y = 0 ∨
      ∃ A B : AI Z s S W hW oW T u y, crs (y - lp s S.k A.1.2.1) (y - lp s S.k B.1.2.1) ≠ 0 ∧
        germT Z s S W hW oW u T y = -arccos (dotp (y - lp s S.k A.1.2.1) (y - lp s S.k B.1.2.1) /
          (‖y - lp s S.k A.1.2.1‖ * ‖y - lp s S.k B.1.2.1‖)) ∧
        ∀ᶠ z in nhds y, Fcl Z s S W hW oW T z =
          min (fW Z s S W hW oW (S.Y A.1.1) + ‖z - lp s S.k A.1.2.1‖)
            (fW Z s S W hW oW (S.Y B.1.1) + ‖z - lp s S.k B.1.2.1‖) := by
  have e : (fun θ => (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)) =
      fun θ => (tau (fun i : AI Z s S W hW oW T u y => piece Z s S W hW oW T u i.1) θ y : ℝ) :=
    funext fun θ => by rw [tau_act hZ hinj hpos hN hs hT hu y θ]
  rw [germT, e]
  obtain ⟨n0, hn0, hn0L⟩ : ∃ n0 : ℂ, n0 ≠ 0 ∧
      ((∃ i : AI Z s S W hW oW T u y, (flAt (pieceC Z s S W hW oW T u i.1) y).Nonempty) →
        ∃ L ∈ Lines s S.k R, OnL L y ∧ ∃ σ : ℝ, σ ≠ 0 ∧ n0 = (σ : ℂ) * nvL L) := by
    by_cases hfl : ∃ i : AI Z s S W hW oW T u y, (flAt (pieceC Z s S W hW oW T u i.1) y).Nonempty
    · obtain ⟨i, n, hn⟩ := hfl
      obtain ⟨L, hL, hyL, σ, hσ, rfl⟩ := flat_struct hs (pidx_mono hs hR (mem_actF.mp i.2).1)
        (act_front hZ hinj hpos hN hs hT hu hyf i).1 hn
      exact ⟨_, mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ) (nvL_ne hL),
        fun _ => ⟨L, hL, hyL, σ, hσ, rfl⟩⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hfl⟩
  have hG := gen2_active hZ hinj hpos hN hs hT hR hgen hu hyf hn0 hn0L
  have hK := coneData_active hZ hinj hpos hN hs hT hu hyf hG
  have hcov : ∀ v, ∃ i : AI Z s S W hW oW T u y, v ∈ flc (flAt (pieceC Z s S W hW oW T u i.1) y) :=
      by
    intro v
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_Topen s) y hy
    refine cover_active hZ hinj hpos hN hs hT hu (Topen_sub_Tcl s hy) hyf
      (t₀ := ε / (2 * (‖v‖ + 1))) (by positivity) fun t ht => Topen_sub_Tcl s (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht.1]
    calc t * ‖v‖ ≤ ε / (2 * (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  obtain ⟨w, hw, hibp⟩ := half_active hZ hinj hpos hN hs hT hu hy hyf
  have hF := act_front hZ hinj hpos hN hs hT hu hyf
  have hnorm : ∀ i : AI Z s S W hW oW T u y,
      ‖y - lp s S.k i.1.2.1‖ = u - fW Z s S W hW oW (S.Y i.1.1) := fun i => (hF i).2
  rcases cls_interior hG hcov hw hibp with ⟨a, ha⟩ | ⟨a, b, hab, hab'⟩
  · exact Or.inl (germ_half hK (hG.ne a) ha)
  right
  obtain ⟨A, hAS, hAm⟩ := (Finset.univ.filter fun i : AI Z s S W hW oW T u y =>
      crs (y - lp s S.k a.1.2.1) (y - lp s S.k i.1.2.1) = 0).exists_min_image
    (fun i => fW Z s S W hW oW (S.Y i.1.1)) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, crs_self
        _⟩⟩
  obtain ⟨B, hBS, hBm⟩ := (Finset.univ.filter fun i : AI Z s S W hW oW T u y =>
      crs (y - lp s S.k b.1.2.1) (y - lp s S.k i.1.2.1) = 0).exists_min_image
    (fun i => fW Z s S W hW oW (S.Y i.1.1)) ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, crs_self
        _⟩⟩
  have hA : crs (y - lp s S.k a.1.2.1) (y - lp s S.k A.1.2.1) = 0 := (Finset.mem_filter.mp hAS).2
  have hB : crs (y - lp s S.k b.1.2.1) (y - lp s S.k B.1.2.1) = 0 := (Finset.mem_filter.mp hBS).2
  have hcls : ∀ i : AI Z s S W hW oW T u y,
      (∀ z, fW Z s S W hW oW (S.Y A.1.1) + ‖z - lp s S.k A.1.2.1‖ ≤
        fW Z s S W hW oW (S.Y i.1.1) + ‖z - lp s S.k i.1.2.1‖) ∨
      (∀ z, fW Z s S W hW oW (S.Y B.1.1) + ‖z - lp s S.k B.1.2.1‖ ≤
        fW Z s S W hW oW (S.Y i.1.1) + ‖z - lp s S.k i.1.2.1‖) := by
    intro i
    rcases hG.cls hab i with hi | hi
    · have hAi := crs_trans (hG.ne a) hA hi
      exact Or.inl fun z => g_le_of_par (hnorm A) (hnorm i) hAi (hG.same A i hAi)
        (hAm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)) z
    · have hBi := crs_trans (hG.ne b) hB hi
      exact Or.inr fun z => g_le_of_par (hnorm B) (hnorm i) hBi (hG.same B i hBi)
        (hBm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)) z
  have hAB : crs (y - lp s S.k A.1.2.1) (y - lp s S.k B.1.2.1) ≠ 0 := by
    intro h0
    have h1 : crs (y - lp s S.k A.1.2.1) (y - lp s S.k a.1.2.1) = 0 := by
        rw [crs_swap, hA, neg_zero]
    have h2 := crs_trans (hG.ne A) h1 h0
    have h3 : crs (y - lp s S.k B.1.2.1) (y - lp s S.k a.1.2.1) = 0 := by
        rw [crs_swap, h2, neg_zero]
    have h4 : crs (y - lp s S.k B.1.2.1) (y - lp s S.k b.1.2.1) = 0 := by
        rw [crs_swap, hB, neg_zero]
    exact hab (crs_trans (hG.ne B) h3 h4)
  have hTC : TCu (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
      (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) =
      {v | dotp (y - lp s S.k A.1.2.1) v ≤ 0} ∪ {v | dotp (y - lp s S.k B.1.2.1) v ≤ 0} := by
    rw [hab']
    ext v
    simp only [mem_union, mem_setOf_eq]
    rw [hG.hiff hA v, hG.hiff hB v]
  refine ⟨A, B, hAB, germ_cross hK hAB hTC, ?_⟩
  have hloc := local_model hZ hinj hpos hN hs hT hu hyf (Topen_sub_Tcl s hy)
  filter_upwards [hloc, (isOpen_Topen s).mem_nhds hy] with z hz hzo
  obtain ⟨hupz, i, -, hlow⟩ := hz (Topen_sub_Tcl s hzo)
  refine le_antisymm ?_ ?_
  · by_cases hFl : ∃ i : AI Z s S W hW oW T u y, (flAt (pieceC Z s S W hW oW T u i.1) y).Nonempty
    · obtain ⟨m, hm0, hGm, hmA⟩ : ∃ m : ℂ, m ≠ 0 ∧
          Gen2 (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
            (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) m ∧
          0 < dotp m (y - lp s S.k A.1.2.1) := by
        obtain ⟨-, -, hne⟩ := hG.mirror hFl hAB
        rcases lt_or_gt_of_ne hne with hl | hl
        · exact ⟨-n0, neg_ne_zero.mpr hn0, hG.neg, by rw [dotp_neg_left]; linarith⟩
        · exact ⟨n0, hn0, hG, hl⟩
      obtain ⟨hsum, -, -⟩ := hGm.mirror hFl hAB
      have hqAB := off_eq (hnorm A) (hnorm B) (hGm.mir hFl A B hAB).2
      have hval : ∀ (P Q : AI Z s S W hW oW T u y) (m' : ℂ),
          Gen2 (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
            (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) m' →
          crs (y - lp s S.k P.1.2.1) (y - lp s S.k Q.1.2.1) ≠ 0 → 0 < dotp m' (y - lp s S.k
              P.1.2.1) →
          (∀ v, dotp (y - lp s S.k P.1.2.1) v ≤ 0 →
            v ∈ TCu (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
              (fun i => flAt (pieceC Z s S W hW oW T u i.1) y)) →
          ∃ iP : AI Z s S W hW oW T u y, crs (y - lp s S.k P.1.2.1) (y - lp s S.k iP.1.2.1) = 0 ∧
            -m' ∈ flc (flAt (pieceC Z s S W hW oW T u iP.1) y) := by
        intro P Q m' hGm' hPQ hmP hsub
        obtain ⟨hsumPQ, -, -⟩ := hGm'.mirror hFl hPQ
        obtain ⟨i, hi1, hi2⟩ :=
          mem_TCu.mp (hsub (-m') (by rw [dotp_neg_right, dotp_comm]; linarith))
        refine ⟨i, ?_, hi2⟩
        rcases hGm'.cls hPQ i with h | h
        · exact h
        · exfalso
          have := (hGm'.hiff h (-m')).mp hi1
          rw [dotp_neg_right, dotp_comm] at this
          linarith
      obtain ⟨iA, hiA, hvA⟩ := hval A B m hGm hAB hmA fun v hv => by rw [hTC]; exact Or.inl hv
      obtain ⟨iB, hiB, hvB⟩ := hval B A (-m) hGm.neg
        (by rw [crs_swap]; exact neg_ne_zero.mpr hAB) (by rw [dotp_neg_left]; linarith)
        fun v hv => by rw [hTC]; exact Or.inr hv
      rw [neg_neg] at hvB
      have hgA : fW Z s S W hW oW (S.Y iA.1.1) + ‖z - lp s S.k iA.1.2.1‖ ≤
          fW Z s S W hW oW (S.Y A.1.1) + ‖z - lp s S.k A.1.2.1‖ := by
        have hiA' : crs (y - lp s S.k iA.1.2.1) (y - lp s S.k A.1.2.1) = 0 := by
          rw [crs_swap, hiA, neg_zero]
        have hiAB : crs (y - lp s S.k iA.1.2.1) (y - lp s S.k B.1.2.1) ≠ 0 := fun h0 =>
          hAB (crs_trans (hG.ne iA) hiA' h0)
        have hq := off_eq (hnorm iA) (hnorm B) (hGm.mir hFl iA B hiAB).2
        exact g_le_of_par (hnorm iA) (hnorm A) hiA' (by rw [dotp_comm]; exact hG.same A iA hiA)
          (hq.trans hqAB.symm).le z
      have hgB : fW Z s S W hW oW (S.Y iB.1.1) + ‖z - lp s S.k iB.1.2.1‖ ≤
          fW Z s S W hW oW (S.Y B.1.1) + ‖z - lp s S.k B.1.2.1‖ := by
        have hiB' : crs (y - lp s S.k iB.1.2.1) (y - lp s S.k B.1.2.1) = 0 := by
          rw [crs_swap, hiB, neg_zero]
        have hiBA : crs (y - lp s S.k iB.1.2.1) (y - lp s S.k A.1.2.1) ≠ 0 := fun h0 =>
          hAB (by rw [crs_swap]; exact neg_eq_zero.mpr (crs_trans (hG.ne iB) hiB' h0))
        have hq := off_eq (hnorm iB) (hnorm A) (hGm.mir hFl iB A hiBA).2
        exact g_le_of_par (hnorm iB) (hnorm B) hiB' (by rw [dotp_comm]; exact hG.same B iB hiB)
          (hq.trans hqAB).le z
      rcases le_total (dotp m (z - y)) 0 with hv | hv
      · have h1 := hupz iA (flc_of_neg hm0 (hGm.par iA) hvA hv)
        have h2 : fW Z s S W hW oW (S.Y A.1.1) + ‖z - lp s S.k A.1.2.1‖ ≤
            fW Z s S W hW oW (S.Y B.1.1) + ‖z - lp s S.k B.1.2.1‖ := by
          have hh := g_le_of_mir (v := z - y) (hnorm A) (by rw [hnorm B, hqAB])
            ((hGm.sides hFl hAB hmA).2.1 (z - y) hv)
          rw [add_sub_cancel] at hh
          rw [← hqAB]
          exact hh
        exact le_min (h1.trans hgA) ((h1.trans hgA).trans h2)
      · have h1 := hupz iB (flc_of_pos hm0 (hGm.par iB) hvB hv)
        have h2 : fW Z s S W hW oW (S.Y B.1.1) + ‖z - lp s S.k B.1.2.1‖ ≤
            fW Z s S W hW oW (S.Y A.1.1) + ‖z - lp s S.k A.1.2.1‖ := by
          have hh := g_le_of_mir (v := z - y) (hnorm B) (by rw [hnorm A, hqAB])
            ((hGm.sides hFl hAB hmA).1 (z - y) hv)
          rw [add_sub_cancel] at hh
          rw [hqAB]
          exact hh
        exact le_min ((h1.trans hgB).trans h2) (h1.trans hgB)
    · have hFl' : ∀ i : AI Z s S W hW oW T u y, ¬(flAt (pieceC Z s S W hW oW T u i.1) y).Nonempty :=
        fun i h => hFl ⟨i, h⟩
      exact le_min (hupz A fun n hn => absurd ⟨n, hn⟩ (hFl' A))
        (hupz B fun n hn => absurd ⟨n, hn⟩ (hFl' B))
  · rcases hcls i with h | h
    · exact (min_le_left _ _).trans ((h z).trans hlow)
    · exact (min_le_right _ _).trans ((h z).trans hlow)

end Surf

end RouteAGL
end RSZ
