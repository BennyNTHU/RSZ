import Mathlib
import RouteA.Fiala.Ibp
import RouteA.Fiala.GenLev

/-!
# Route A, item 8, M6 brick (d): germs at level points of a generic level


Fix `T ∈ 𝒯`, a level `u` with `u ≠ f(Z j)` for all `j`, and a point `y` of the closed chart
triangle with `f(y) = u`. The *active* pieces are the pieces of `pidx S.M s S.k (u + 2)` at level
    `u`
that contain `y`; each has one curved normal `e_i = y − ŝ_i` and flat normals on the lattice
lines through `y`.

* `ray_cover`: a ray covered by finitely many closed sets enters one of them that contains its
  origin.
* `flat_struct`: flat normals of pieces lie on lattice lines through `y`.
* `gen2_active`: at a generic level the active normals satisfy `Gen2` ((D1)).
* `cover_active`: every direction into the triangle lies in the flat cone of an active piece
  ((D2)).
* `half_active`: at an interior point the active cones contain an open half-plane ((D3)).
* `germ_int_level`, `germ_edge_level`: the germs `0`, `−γ` (interior) and `γ(e_c, n_E)` (edge).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set Real MeasureTheory ChandlerSpec
open scoped RealInnerProductSpace

/-! ### Rays -/

theorem ray_closure {y v : ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀) :
    y ∈ closure ((fun t : ℝ => y + (t : ℂ) * v) '' Ioc 0 t₀) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t := min t₀ (ε / (2 * (‖v‖ + 1)))
  have ht : 0 < t := lt_min ht₀ (by positivity)
  refine ⟨y + (t : ℂ) * v, ⟨t, ⟨ht, min_le_left _ _⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, show y - (y + (t : ℂ) * v) = -((t : ℂ) * v) by ring, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have h1 : t ≤ ε / (2 * (‖v‖ + 1)) := min_le_right _ _
  have h2 : t * ‖v‖ ≤ ε / (2 * (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have h3 : ε / (2 * (‖v‖ + 1)) * ‖v‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  linarith

/-- **Closed covers of a ray.** -/
theorem ray_cover {κ : Type*} (S : Finset κ) (A : κ → Set ℂ) (hA : ∀ i ∈ S, IsClosed (A i))
    {y v : ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀) (h : ∀ t ∈ Ioc 0 t₀, y + (t : ℂ) * v ∈ ⋃ i ∈ S, A i) :
    ∃ i ∈ S, y ∈ A i ∧ ∃ t : ℝ, 0 < t ∧ y + (t : ℂ) * v ∈ A i := by
  set ray := (fun t : ℝ => y + (t : ℂ) * v) '' Ioc 0 t₀ with hray
  have hsub : ray ⊆ ⋃ i ∈ S, (A i ∩ ray) := by
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.mp (h t ht)
    exact mem_iUnion₂.mpr ⟨i, hi, hz, t, ht, rfl⟩
  have hcl := closure_mono hsub (ray_closure ht₀)
  rw [Finset.closure_biUnion] at hcl
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hcl
  refine ⟨i, hi, closure_minimal inter_subset_left (hA i hi) hyi, ?_⟩
  obtain ⟨z, hzA, t, ht, rfl⟩ := closure_nonempty_iff.mp ⟨y, hyi⟩
  exact ⟨t, ht.1, hzA⟩

/-- Small steps stay in a finite intersection of half-planes when they do not leave the tight
ones. -/
theorem small_step (F : Finset Cst) (hF : ∀ c ∈ F, ∃ n r, c = Cst.half n r) {y v : ℂ}
    (hy : y ∈ interC F) (hv : ∀ n r, Cst.half n r ∈ F → dotp n y = r → dotp n v ≤ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioc 0 t₀, y + (t : ℂ) * v ∈ interC F := by
  have hev : ∀ c ∈ F, ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)), y + (t : ℂ) * v ∈ c.set := by
    intro c hc
    obtain ⟨n, r, rfl⟩ := hF c hc
    have hyc : dotp n y ≤ r := mem_iInter₂.mp hy _ hc
    have e : ∀ t : ℝ, dotp n (y + (t : ℂ) * v) = dotp n y + t * dotp n v := fun t => by
      simp only [dotp, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rcases hyc.lt_or_eq with hlt | heq
    · have hc : Continuous fun t : ℝ => dotp n (y + (t : ℂ) * v) := by
        simp only [dotp]; fun_prop
      have hopen : IsOpen {t : ℝ | dotp n (y + (t : ℂ) * v) < r} :=
        isOpen_lt hc continuous_const
      have h0 : (0 : ℝ) ∈ {t : ℝ | dotp n (y + (t : ℂ) * v) < r} := by
        simp only [mem_setOf_eq, Complex.ofReal_zero, zero_mul, add_zero]; exact hlt
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Filter.eventually_of_mem (hopen.mem_nhds h0) fun t ht =>
          show dotp n (y + (t : ℂ) * v) ≤ r from le_of_lt ht)
    · have hv' := hv n r hc heq
      filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))]
        with t ht
      show dotp n (y + (t : ℂ) * v) ≤ r
      rw [e, heq]
      nlinarith [mem_Ioi.mp ht]
  have hall := (Filter.eventually_all_finset F).mpr hev
  obtain ⟨t₁, ht₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  refine ⟨t₁ / 2, by linarith [mem_Ioi.mp ht₁], fun t ht => ?_⟩
  have hmem := hsub ⟨ht.1, by linarith [ht.2, mem_Ioi.mp ht₁]⟩
  exact mem_iInter₂.mpr fun c hc => hmem c hc

/-! ### Index sets -/

theorem bx_mono {s R R' : ℝ} (hs : 0 < s) {k : ℕ} (h : R ≤ R') : bx s k R ⊆ bx s k R' :=
  fbx_mono hs k (by linarith)

theorem pts_mono {s R R' : ℝ} (hs : 0 < s) {k : ℕ} (h : R ≤ R') : pts s k R ⊆ pts s k R' :=
  Finset.product_subset_product (bx_mono hs h) (bx_mono hs h)

theorem pidx_mono {M : ℕ} {s R R' : ℝ} (hs : 0 < s) {k : ℕ} (h : R ≤ R') :
    pidx M s k R ⊆ pidx M s k R' :=
  Finset.product_subset_product le_rfl (Finset.product_subset_product (pts_mono hs h)
    (Finset.powerset_mono.mpr (Finset.product_subset_product (pts_mono hs h) (pts_mono hs h))))

theorem corner_mem_LP (s : ℝ) {k : ℕ} (hk : 0 < k) (R : ℝ) {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 1)
    (hb : -1 ≤ b ∧ b ≤ 1) : flatPos s a b ∈ LP s k R := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  refine Finset.mem_image.mpr ⟨(a * k, b * k), Finset.mem_product.mpr
    ⟨mem_fbx_small _ _ ⟨by nlinarith, by
        nlinarith⟩, mem_fbx_small _ _ ⟨by nlinarith, by nlinarith⟩⟩,
    ?_⟩
  rw [lp]
  push_cast
  field_simp

theorem V00_mem (s : ℝ) {k : ℕ} (hk : 0 < k) (R : ℝ) : flatPos s 0 0 ∈ LP s k R := by
  simpa using corner_mem_LP s hk R (a := 0) (b := 0) (by norm_num) (by norm_num)

theorem V10_mem (s : ℝ) {k : ℕ} (hk : 0 < k) (R : ℝ) : flatPos s 1 0 ∈ LP s k R := by
  simpa using corner_mem_LP s hk R (a := 1) (b := 0) (by norm_num) (by norm_num)

theorem V01_mem (s : ℝ) {k : ℕ} (hk : 0 < k) (R : ℝ) : flatPos s 0 1 ∈ LP s k R := by
  simpa using corner_mem_LP s hk R (a := 0) (b := 1) (by norm_num) (by norm_num)

/-! ### Constraints of the pieces -/

theorem crs_real_mul_left (σ : ℝ) (a b : ℂ) : crs ((σ : ℂ) * a) b = σ * crs a b := by
  simp only [crs, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem crs_real_mul_right (σ : ℝ) (a b : ℂ) : crs a ((σ : ℂ) * b) = σ * crs a b := by
  simp only [crs, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem dotp_halfX_sub (u v y : ℂ) (σ : ℝ) :
    dotp ((σ : ℂ) * nv u v) y - σ * dotp (nv u v) u = σ * cross u v y := by
  rw [cross_eq_dotp]
  simp only [dotp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A tight half-plane `halfX u v σ` at `y`: `y` is on the line `uv`. -/
theorem halfX_tight {u v y n : ℂ} {σ r : ℝ} (hσ : σ ≠ 0) (h : halfX u v σ = Cst.half n r)
    (hy : dotp n y = r) : OnL (u, v) y ∧ n = (σ : ℂ) * nvL (u, v) := by
  simp only [halfX, Cst.half.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have e := dotp_halfX_sub u v y σ
  rw [hy, sub_self] at e
  exact ⟨(mul_eq_zero.mp e.symm).resolve_left hσ, rfl⟩

/-! ### The edges of the closed triangle -/

open Classical in
/-- The three oriented sides of the chart triangle. -/
def edgesT (s : ℝ) : Finset (ℂ × ℂ) :=
  {(flatPos s 0 0, flatPos s 1 0), (flatPos s 1 0, flatPos s 0 1), (flatPos s 0 1, flatPos s 0 0)}

theorem mem_edgesT {s : ℝ} {L : ℂ × ℂ} : L ∈ edgesT s ↔ L = (flatPos s 0 0, flatPos s 1 0) ∨
    L = (flatPos s 1 0, flatPos s 0 1) ∨ L = (flatPos s 0 1, flatPos s 0 0) := by
  classical
  simp only [edgesT, Finset.mem_insert, Finset.mem_singleton]

theorem halfX_edge_mem {s : ℝ} {L : ℂ × ℂ} (hL : L ∈ edgesT s) : halfX L.1 L.2 1 ∈ tclC s := by
  classical
  rcases mem_edgesT.mp hL with rfl | rfl | rfl <;> simp [tclC]

theorem tclC_half {s : ℝ} {c : Cst} (hc : c ∈ tclC s) : ∃ n r, c = Cst.half n r := by
  classical
  simp only [tclC, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

/-- A tight constraint of the closed triangle is the half-plane of a side through `y`. -/
theorem tclC_tight {s : ℝ} {n y : ℂ} {r : ℝ} (hc : Cst.half n r ∈ tclC s) (hy : dotp n y = r) :
    ∃ L ∈ edgesT s, OnL L y ∧ n = ((1 : ℝ) : ℂ) * nvL L := by
  classical
  simp only [tclC, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h | h | h
  · exact ⟨_, mem_edgesT.mpr (Or.inl rfl), halfX_tight one_ne_zero h.symm hy⟩
  · exact ⟨_, mem_edgesT.mpr (Or.inr (Or.inl rfl)), halfX_tight one_ne_zero h.symm hy⟩
  · exact ⟨_, mem_edgesT.mpr (Or.inr (Or.inr rfl)), halfX_tight one_ne_zero h.symm hy⟩

theorem edgesT_lines {s R : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) {L : ℂ × ℂ}
    (hL : L ∈ edgesT s) : L ∈ Lines s k R := by
  rcases mem_edgesT.mp hL with rfl | rfl | rfl <;> refine mem_Lines.mpr ⟨?_, ?_, ?_⟩ <;>
    first
    | exact V00_mem s hk R
    | exact V10_mem s hk R
    | exact V01_mem s hk R
    | exact flatPos_ne hs (by simp)

/-- The side lines in chart coordinates. -/
theorem onL_edges {s : ℝ} (hs : 0 < s) (y : ℂ) :
    (OnL (flatPos s 0 0, flatPos s 1 0) y ↔ coB s y = 0) ∧
      (OnL (flatPos s 1 0, flatPos s 0 1) y ↔ coA s y + coB s y = 1) ∧
      (OnL (flatPos s 0 1, flatPos s 0 0) y ↔ coA s y = 0) := by
  have hk : -(s ^ 2 * √3 / 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · show cross _ _ y = 0 ↔ _
    rw [cross_V01 hs, mul_eq_zero, or_iff_right hk]
  · show cross _ _ y = 0 ↔ _
    rw [cross_V12 hs, mul_eq_zero, or_iff_right hk]
    constructor <;> intro h <;> linarith
  · show cross _ _ y = 0 ↔ _
    rw [cross_V20 hs, mul_eq_zero, or_iff_right hk]

section Surf

variable {N : ℕ} {Z : Fin N → Space} (hZ : ∀ i, ‖Z i‖ = 1) (hinj : Function.Injective Z)
  (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s)

open Classical in
theorem pieceC_of {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N} {u : ℝ}
    {i : PIdx S.M} (hg : GoodP Z s S T i ∧ NDp s S.k i ∧ 0 < u - fW Z s S W hW oW (S.Y i.1)) :
    pieceC Z s S W hW oW T u i = insert (Cst.disc (lp s S.k i.2.1) (u - fW Z s S W hW oW (S.Y i.1)))
      (tclC s ∪ i.2.2.biUnion fun e => shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2)) := by
  classical
  unfold pieceC
  rw [if_pos hg]

open Classical in
include hs in
/-- The half-planes of a piece contain its convex set. -/
theorem Kp_sub_half {S : Src Z} {i : PIdx S.M} (hnd : NDp s S.k i) {c : Cst}
    (hc : c ∈ tclC s ∪ i.2.2.biUnion fun e => shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2)) :
    Kp s S.k i ⊆ c.set := by
  classical
  intro z hz
  rcases Finset.mem_union.mp hc with hc | hc
  · have : z ∈ interC (tclC s) := by rw [interC_tclC hs]; exact hz.1
    exact mem_iInter₂.mp this c hc
  · obtain ⟨e, he, hc⟩ := Finset.mem_biUnion.mp hc
    have : z ∈ interC (shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2)) := by
      rw [interC_shC (hnd e he)]; exact mem_iInter₂.mp hz.2 e he
    exact mem_iInter₂.mp this c hc

open Classical in
include hs in
/-- **Structure of the half-planes**: each is `halfX u v σ` for two distinct lattice points of
the box and `σ ≠ 0`. -/
theorem half_struct {S : Src Z} {R : ℝ} {i : PIdx S.M} (hi : i ∈ pidx S.M s S.k R) (hnd : NDp s S.k
    i) {c : Cst}
    (hc : c ∈ tclC s ∪ i.2.2.biUnion fun e => shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2)) :
    ∃ L ∈ Lines s S.k R, ∃ σ : ℝ, σ ≠ 0 ∧ c = halfX L.1 L.2 σ := by
  classical
  have hi' := Finset.mem_product.mp (Finset.mem_product.mp hi).2
  have hA := hi'.1
  have hE := hi'.2
  have hLP : ∀ m ∈ pts s S.k R, lp s S.k m ∈ LP s S.k R := fun m hm => Finset.mem_image_of_mem _ hm
  have mk : ∀ {a b : ℂ}, a ∈ LP s S.k R → b ∈ LP s S.k R → a ≠ b → (a, b) ∈ Lines s S.k R :=
    fun ha hb hab => mem_Lines.mpr ⟨ha, hb, hab⟩
  rcases Finset.mem_union.mp hc with hc | hc
  · have h01 : flatPos s 0 0 ≠ flatPos s 1 0 := flatPos_ne hs (by simp)
    have h12 : flatPos s 1 0 ≠ flatPos s 0 1 := flatPos_ne hs (by simp)
    have h20 : flatPos s 0 1 ≠ flatPos s 0 0 := flatPos_ne hs (by simp)
    simp only [tclC, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨_, mk (V00_mem s S.k_pos R) (V10_mem s S.k_pos R) h01, 1, one_ne_zero, rfl⟩
    · exact ⟨_, mk (V10_mem s S.k_pos R) (V01_mem s S.k_pos R) h12, 1, one_ne_zero, rfl⟩
    · exact ⟨_, mk (V01_mem s S.k_pos R) (V00_mem s S.k_pos R) h20, 1, one_ne_zero, rfl⟩
  · obtain ⟨e, he, hc⟩ := Finset.mem_biUnion.mp hc
    have hep := Finset.mem_product.mp (Finset.mem_powerset.mp hE he)
    have hk := hnd e he
    obtain ⟨d1, d2, d3⟩ := ne_of_cross_ne hk
    have hp := hLP _ hep.1
    have hq := hLP _ hep.2
    have hA' := hLP _ hA
    simp only [shC, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨_, mk hp hq d1, _, hk, rfl⟩
    · exact ⟨_, mk hA' hp (Ne.symm d2), _, neg_ne_zero.mpr hk, rfl⟩
    · exact ⟨_, mk hA' hq (Ne.symm d3), _, hk, rfl⟩

/-! ### The active pieces -/

open Classical in
variable (Z s) in
/-- The active pieces at `y`: pieces of `pidx S.M s S.k (u + 2)` at level `u` containing `y`. -/
def actF (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ) (y : ℂ) :
    Finset (PIdx S.M) :=
  (pidx S.M s S.k (u + 2)).filter fun i => y ∈ piece Z s S W hW oW T u i

variable (Z s) in
/-- The active pieces as a type. -/
abbrev AI (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ) (y : ℂ) :
    Type := {i // i ∈ actF Z s S W hW oW T u y}

instance (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) (T : Fin N ×
    Fin N × Fin N)
    (u : ℝ) (y : ℂ) :
    Fintype (AI Z s S W hW oW T u y) := Finset.Subtype.fintype _

variable (Z s) in
/-- The offsets of the candidates. -/
def Dv (S : Src Z) (W : Finset (Fin S.M)) (hW : W.Nonempty) (oW : Fin S.M → NNReal) : Finset ℝ :=
  Finset.univ.image fun j => fW Z s S W hW oW (S.Y j)

theorem mem_actF {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N} {u : ℝ}
    {y : ℂ} {i : PIdx S.M} :
    i ∈ actF Z s S W hW oW T u y ↔ i ∈ pidx S.M s S.k (u + 2) ∧ y ∈ piece Z s S W hW oW T u i := by
  classical
  unfold actF
  rw [Finset.mem_filter]

theorem cand_mem {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {R :
    ℝ} {i : PIdx S.M}
    (hi : i ∈ pidx S.M s S.k R) : (lp s S.k i.2.1, fW Z s S W hW oW (S.Y i.1)) ∈ LP s S.k R ×ˢ Dv Z
        s S W hW oW := by
  classical
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · exact Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_product.mp hi).2).1
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

open Classical in
/-- The curved normals of an active piece: its own circle only. -/
theorem cvAt_pieceC {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N} {u : ℝ}
    {i : PIdx S.M} (hg : GoodP Z s S T i ∧ NDp s S.k i ∧ 0 < u - fW Z s S W hW oW (S.Y i.1)) {y : ℂ}
    (hy : ‖y - lp s S.k i.2.1‖ = u - fW Z s S W hW oW (S.Y i.1)) :
    cvAt (pieceC Z s S W hW oW T u i) y = {y - lp s S.k i.2.1} := by
  ext o
  simp only [cvAt, Finset.mem_biUnion, Finset.mem_singleton]
  constructor
  · rintro ⟨c, hc, ho⟩
    rcases c with ⟨n, r⟩ | ⟨c, r⟩
    · simp at ho
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((disc_pieceC hg).mp hc)
      simpa [hy] using ho
  · rintro rfl
    exact ⟨_, (disc_pieceC hg).mpr rfl, by simp [hy]⟩

open Classical in
/-- A flat normal at `y` comes from a tight half-plane of the triangle or of a shadow. -/
theorem flAt_pieceC {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N} {u : ℝ}
    {i : PIdx S.M} (hg : GoodP Z s S T i ∧ NDp s S.k i ∧ 0 < u - fW Z s S W hW oW (S.Y i.1)) {y n :
        ℂ} :
    n ∈ flAt (pieceC Z s S W hW oW T u i) y ↔ ∃ r, Cst.half n r ∈
      (tclC s ∪ i.2.2.biUnion fun e => shC (lp s S.k i.2.1) (lp s S.k e.1) (lp s S.k e.2)) ∧
        dotp n y = r := by
  simp only [flAt, Finset.mem_biUnion]
  constructor
  · rintro ⟨c, hc, hnc⟩
    rcases c with ⟨n', r⟩ | ⟨c', r⟩
    · simp only at hnc
      split_ifs at hnc with hyr
      · rw [Finset.mem_singleton] at hnc
        subst hnc
        rw [pieceC_of hg] at hc
        rcases Finset.mem_insert.mp hc with h | h
        · exact absurd h (by simp)
        · exact ⟨r, h, hyr⟩
      · simp at hnc
    · simp at hnc
  · rintro ⟨r, hc, hyr⟩
    refine ⟨Cst.half n r, ?_, by simp [hyr]⟩
    rw [pieceC_of hg]
    exact Finset.mem_insert_of_mem hc

include hs in
/-- **Flat normals lie on lattice lines through `y`.** -/
theorem flat_struct {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N} {u R : ℝ}
    {i : PIdx S.M} (hi : i ∈ pidx S.M s S.k R)
    (hg : GoodP Z s S T i ∧ NDp s S.k i ∧ 0 < u - fW Z s S W hW oW (S.Y i.1)) {y n : ℂ}
    (hn : n ∈ flAt (pieceC Z s S W hW oW T u i) y) :
    ∃ L ∈ Lines s S.k R, OnL L y ∧ ∃ σ : ℝ, σ ≠ 0 ∧ n = (σ : ℂ) * nvL L := by
  obtain ⟨r, hc, hyr⟩ := (flAt_pieceC hg).mp hn
  obtain ⟨L, hL, σ, hσ, e⟩ := half_struct hs hi hg.2.1 hc
  obtain ⟨h1, h2⟩ := halfX_tight hσ e.symm hyr
  exact ⟨L, hL, h1, σ, hσ, h2⟩

include hZ hinj hpos hN hs

/-- What an active piece knows. -/
theorem act_front {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ}
    (hyf : Fcl Z s S W hW oW T y = u) (i : AI Z s S W hW oW T u y) :
    (GoodP Z s S T i.1 ∧ NDp s S.k i.1 ∧ 0 < u - fW Z s S W hW oW (S.Y i.1.1)) ∧
      ‖y - lp s S.k i.1.2.1‖ = u - fW Z s S W hW oW (S.Y i.1.1) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    front_on_circle hZ hinj hpos hN hs hT hu (mem_actF.mp i.2).2 hyf
  exact ⟨⟨h1, h2, h3⟩, h4⟩

/-- **(D1) The active normals satisfy `Gen2`** at a generic level, for any reference normal
`n0` on a lattice line through `y` (or any `n0 ≠ 0` if there are no flat normals). -/
theorem gen2_active {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hyf : Fcl Z s S W hW oW T y = u) {n0 : ℂ}
    (hn0 : n0 ≠ 0)
    (hn0L : (∃ i : AI Z s S W hW oW T u y, (flAt (pieceC Z s S W hW oW T u i.1) y).Nonempty) →
      ∃ L ∈ Lines s S.k R, OnL L y ∧ ∃ σ : ℝ, σ ≠ 0 ∧ n0 = (σ : ℂ) * nvL L) :
    Gen2 (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
      (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) n0 := by
  have hidx : ∀ i : AI Z s S W hW oW T u y, i.1 ∈ pidx S.M s S.k R := fun i =>
    pidx_mono hs hR (mem_actF.mp i.2).1
  have hF := act_front hZ hinj hpos hN hs hT hu hyf
  have hP : ∀ i : AI Z s S W hW oW T u y,
      (lp s S.k i.1.2.1, fW Z s S W hW oW (S.Y i.1.1)) ∈ LP s S.k R ×ˢ Dv Z s S W hW oW := fun i =>
          cand_mem
          (hidx i)
  have hC : ∀ i : AI Z s S W hW oW T u y, OnC (lp s S.k i.1.2.1, fW Z s S W hW oW (S.Y i.1.1)) y
      u :=
    fun i => (hF i).2
  have hsq : ∀ i : AI Z s S W hW oW T u y, (y - lp s S.k i.1.2.1).re ^ 2 + (y - lp s S.k
      i.1.2.1).im ^ 2 =
      (u - fW Z s S W hW oW (S.Y i.1.1)) ^ 2 := fun i => by rw [← nsq, (hF i).2]
  refine ⟨fun i h => ?_, hn0, fun i n hn => ?_, fun i j h => gen_opp hgen (hP i) (hP j)
    (hC i) (hC j) h, fun i j k h1 h2 h3 => gen_tri hgen (hP i) (hP j) (hP k) (hC i) (hC j)
    (hC k) h1 h2 h3, fun hfl i => ?_, fun hfl i j h => ?_⟩
  · have := (hF i).2
    rw [h, norm_zero] at this
    linarith [(hF i).1.2.2]
  · obtain ⟨L0, hL0, hyL0, σ0, hσ0, rfl⟩ := hn0L ⟨i, n, hn⟩
    obtain ⟨L, hL, hyL, σ, hσ, rfl⟩ := flat_struct hs (hidx i) (hF i).1 hn
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ) (nvL_ne hL), ?_⟩
    rw [crs_real_mul_left, crs_real_mul_right, gen_pt hgen (hP i) (hC i) hL0 hL hyL0 hyL]
    ring
  · obtain ⟨L0, hL0, hyL0, σ0, hσ0, rfl⟩ := hn0L hfl
    rw [crs_real_mul_left, crs_swap]
    have := gen_tan hgen (hP i) (hC i) hL0 hyL0
    exact mul_ne_zero hσ0 (neg_ne_zero.mpr this)
  · obtain ⟨L0, hL0, hyL0, σ0, hσ0, rfl⟩ := hn0L hfl
    obtain ⟨hc, hd⟩ := gen_mir hgen (hP i) (hP j) (hC i) (hC j) h hL0 hyL0
    refine ⟨?_, by rw [hsq i, hsq j]; simp only at hd; rw [hd]⟩
    rw [crs_real_mul_left, show y - lp s S.k i.1.2.1 - (y - lp s S.k j.1.2.1) =
      lp s S.k j.1.2.1 - lp s S.k i.1.2.1 by ring, crs_swap]
    simp only at hc
    rw [hc]; ring

/-- **Tangent cones of the active pieces.** -/
theorem coneData_active {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M →
    NNReal} {T : Fin N ×
    Fin N × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ}
    (hyf : Fcl Z s S W hW oW T y = u) {n0 : ℂ}
    (hG : Gen2 (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
      (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) n0) :
    ConeData (fun i : AI Z s S W hW oW T u y => piece Z s S W hW oW T u i.1) y
      (fun i => ({y - lp s S.k i.1.2.1} : Finset ℂ)) (fun i => flAt (pieceC Z s S W hW oW T u i.1)
          y) :=
          by
  classical
  refine ⟨fun i => ?_, fun i => (mem_actF.mp i.2).2, slater_gen2 hG⟩
  have hF := act_front hZ hinj hpos hN hs hT hu hyf i
  have hy := (mem_actF.mp i.2).2
  rw [piece_eq_interC hs S W hW oW T hu] at hy ⊢
  have := cornerAt_interC _ hy
  rwa [cvAt_pieceC hF.1 hF.2] at this

omit hZ hinj hpos hN hs in
theorem dotp_ray (n y v : ℂ) (t : ℝ) : dotp n (y + (t : ℂ) * v) = dotp n y + t * dotp n v := by
  simp only [dotp, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

/-- **(D2) Cover.** Every direction into the closed triangle lies in the flat cone of an active
piece. -/
theorem cover_active {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin
    N × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ Tcl s)
    (hyf : Fcl Z s S W hW oW T y = u) {v : ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hv : ∀ t ∈ Ioc 0 t₀, y + (t : ℂ) * v ∈ Tcl s) :
    ∃ i : AI Z s S W hW oW T u y, v ∈ flc (flAt (pieceC Z s S W hW oW T u i.1) y) := by
  classical
  have hlip := fcl_lip hZ hinj hpos hN hs S W hW oW hT
  set t₁ := min t₀ (1 / (‖v‖ + 1)) with ht₁
  have ht₁0 : 0 < t₁ := lt_min ht₀ (by positivity)
  let G := (pidx S.M s S.k (u + 2)).filter fun i => GoodP Z s S T i ∧ NDp s S.k i
  let A : PIdx S.M → Set ℂ := fun i => Kp s S.k i ∩ (Tcl s ∩
      (fun x => Fcl Z s S W hW oW T x - fW Z s S W hW oW (S.Y i.1) - ‖x - lp s S.k i.2.1‖) ⁻¹' Ici
          0)
  have hA : ∀ i ∈ G, IsClosed (A i) := fun i _ => (isCompact_Kp hs S.k i).isClosed.inter
    (ContinuousOn.preimage_isClosed_of_isClosed
      ((hlip.continuousOn.sub continuousOn_const).sub
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
      (isCompact_Tcl hs).isClosed isClosed_Ici)
  have hray : ∀ t ∈ Ioc 0 t₁, y + (t : ℂ) * v ∈ ⋃ i ∈ G, A i := by
    intro t ht
    have hzT := hv t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have hzy : ‖y + (t : ℂ) * v - y‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
    have hFz : Fcl Z s S W hW oW T (y + (t : ℂ) * v) ≤ u + 1 := by
      have := hlip.dist_le_mul _ hzT y hy
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, hzy] at this
      have h1 : t * ‖v‖ ≤ 1 := by
        have h2 : t ≤ 1 / (‖v‖ + 1) := ht.2.trans (min_le_right _ _)
        calc t * ‖v‖ ≤ 1 / (‖v‖ + 1) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
      linarith [(abs_le.mp this).2]
    have hmem : y + (t : ℂ) * v ∈ ⋃ i ∈ pidx S.M s S.k (Fcl Z s S W hW oW T (y + (t : ℂ) * v) + 1),
        piece Z s S W hW oW T (Fcl Z s S W hW oW T (y + (t : ℂ) * v)) i := by
      rw [← sublevel_eq_pieces hZ hinj hpos hN hs S W hW oW hT]
      exact ⟨hzT, le_rfl⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hmem
    obtain ⟨hg, hnd, hK, hb⟩ := mem_piece hzi
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨pidx_mono hs (by linarith) hi, hg, hnd⟩,
      hK, hzT, ?_⟩
    simp only [mem_preimage, mem_Ici]
    linarith
  obtain ⟨i, hiG, hyA, t, ht, htA⟩ := ray_cover G A hA ht₁0 hray
  obtain ⟨hiR, hg, hnd⟩ := Finset.mem_filter.mp hiG
  have hyi : y ∈ piece Z s S W hW oW T u i := by
    unfold piece
    rw [if_pos ⟨hg, hnd⟩]
    refine ⟨hyA.1, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := hyA.2.2
    simp only [mem_preimage, mem_Ici] at this
    linarith
  let i' : AI Z s S W hW oW T u y := ⟨i, mem_actF.mpr ⟨hiR, hyi⟩⟩
  have hF := act_front hZ hinj hpos hN hs hT hu hyf i'
  refine ⟨i', fun n hn => ?_⟩
  obtain ⟨r, hc, hyr⟩ := (flAt_pieceC hF.1).mp hn
  have h1 : dotp n (y + (t : ℂ) * v) ≤ r := Kp_sub_half hs hnd hc htA.1
  rw [dotp_ray, hyr] at h1
  exact le_of_mul_le_mul_left (by linarith : t * dotp n v ≤ t * 0) ht

/-- **(D3) Inner half-plane.** At an interior level point the active tangent cones contain an
open half-plane. -/
theorem half_active {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ Topen s)
    (hyf : Fcl Z s S W hW oW T y = u) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ v, dotp w v < 0 →
      v ∈ TCu (fun i : AI Z s S W hW oW T u y => y - lp s S.k i.1.2.1)
        (fun i => flAt (pieceC Z s S W hW oW T u i.1) y) := by
  classical
  have hlip := fcl_lip hZ hinj hpos hN hs S W hW oW hT
  -- the distance from `y` to the sources in `T`
  have hne : (Finset.univ : Finset (Fin S.M)).Nonempty := ⟨(S.hasZ T.1).choose, Finset.mem_univ _⟩
  set g : Fin S.M → ℝ := fun a =>
    if S.Y a ∈ region Z T then ‖triPos Z s T (S.Y a) - y‖ else 1 with hg
  have hgpos : ∀ a, 0 < g a := by
    intro a
    simp only [hg]
    split_ifs with h
    · obtain ⟨a', b', h'⟩ := h
      rw [triPos_eq hZ hinj hpos hN hT h']
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hu a ?_)
      rw [← hyf]
      unfold Fcl
      rw [← e, coA_flatPos hs.ne', coB_flatPos hs.ne', h'.2.2.2]
      rfl
    · exact one_pos
  set δ := Finset.univ.inf' hne g with hδ
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun a _ => hgpos a
  set Di := inrad s (coA s y) (coB s y) with hDidef
  have hDi : 0 < Di := by
    obtain ⟨h1, h2, h3⟩ := hy
    have : 0 < min (coA s y) (min (coB s y) (1 - coA s y - coB s y)) :=
      lt_min h1 (lt_min h2 (by linarith))
    rw [hDidef, inrad]; positivity
  set D := min Di δ with hDdef
  have hD : 0 < D := lt_min hDi hδ0
  have hDle : D ≤ Di := min_le_left _ _
  have hS : ∀ a a' b', OnTri Z T (S.Y a) a' b' → D / 3 ≤ ‖flatPos s a' b' - y‖ := by
    intro a a' b' h'
    have h1 : δ ≤ g a := Finset.inf'_le _ (Finset.mem_univ a)
    have h2 : g a = ‖flatPos s a' b' - y‖ := by
      simp only [hg, triPos_eq hZ hinj hpos hN hT h']
      exact if_pos ⟨a', b', h'⟩
    have : D ≤ δ := min_le_right _ _
    linarith
  obtain ⟨w0, hw0, -, hFw0⟩ := inner_ball hZ hinj hpos hN hs S W hW oW hT hy (ρ := D / 3)
    (by positivity) (by linarith) hS
  rw [hyf] at hFw0
  refine ⟨y - w0, fun h => ?_, fun v hv => ?_⟩
  · rw [sub_eq_zero] at h
    rw [h, sub_self, norm_zero] at hw0
    linarith
  have hball : ∀ z, ‖z - w0‖ ≤ D / 3 → z ∈ Tcl s ∧ Fcl Z s S W hW oW T z ≤ u := by
    intro z hz
    have hzy : ‖z - y‖ < D := by
      have := norm_sub_le_norm_sub_add_norm_sub z w0 y
      linarith
    have hzT := Topen_sub_Tcl s (mem_Topen_of_near hs (hzy.trans_le hDle))
    have hw0T : w0 ∈ Tcl s := Topen_sub_Tcl s (mem_Topen_of_near hs (by rw [hw0]; linarith))
    have := hlip.dist_le_mul z hzT w0 hw0T
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this
    exact ⟨hzT, by linarith [(abs_le.mp this).2]⟩
  have hv0 : v ≠ 0 := by rintro rfl; simp [dotp] at hv
  have hq : 0 < v.re ^ 2 + v.im ^ 2 := nsq_pos_of_ne hv0
  set t₀ := -dotp (y - w0) v / (v.re ^ 2 + v.im ^ 2) with ht₀def
  have ht₀ : 0 < t₀ := div_pos (by linarith) hq
  have hw0' : ‖y - w0‖ = D / 3 := by rw [norm_sub_rev]; exact hw0
  have hray : ∀ t ∈ Ioc 0 t₀, y + (t : ℂ) * v ∈ ⋃ i ∈ pidx S.M s S.k (u + 2), piece Z s S W hW oW T
      u i :=
      by
    intro t ht
    have hsq : ‖y + (t : ℂ) * v - w0‖ ^ 2 =
        ‖y - w0‖ ^ 2 + 2 * t * dotp (y - w0) v + t ^ 2 * (v.re ^ 2 + v.im ^ 2) := by
      rw [nsq, nsq]
      simp only [dotp, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have htq : t * (v.re ^ 2 + v.im ^ 2) ≤ -dotp (y - w0) v := by
      have := ht.2
      rw [ht₀def, le_div_iff₀ hq] at this
      linarith
    have hle : ‖y + (t : ℂ) * v - w0‖ ≤ D / 3 := by
      by_contra hc
      push Not at hc
      have h3 : 0 ≤ D / 3 := by positivity
      have : (D / 3) ^ 2 < ‖y + (t : ℂ) * v - w0‖ ^ 2 := by nlinarith
      rw [hsq, hw0'] at this
      nlinarith [ht.1]
    obtain ⟨hzT, hzf⟩ := hball _ hle
    have hmem : y + (t : ℂ) * v ∈ ⋃ i ∈ pidx S.M s S.k (u + 1), piece Z s S W hW oW T u i := by
      rw [← sublevel_eq_pieces hZ hinj hpos hN hs S W hW oW hT]
      exact ⟨hzT, hzf⟩
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hmem
    exact mem_iUnion₂.mpr ⟨i, pidx_mono hs (by linarith) hi, h⟩
  obtain ⟨i, hi, hyi, t, ht, hti⟩ := ray_cover _ (fun i => piece Z s S W hW oW T u i)
    (fun i _ => (isCompact_piece hs S W hW oW T u i).isClosed) ht₀ hray
  let i' : AI Z s S W hW oW T u y := ⟨i, mem_actF.mpr ⟨hi, hyi⟩⟩
  have hF := act_front hZ hinj hpos hN hs hT hu hyf i'
  have hyi' := hyi
  rw [piece_eq_interC hs S W hW oW T hu] at hyi' hti
  have hcorner := (cornerAt_interC _ hyi').1 _ hti
  rw [cvAt_pieceC hF.1 hF.2, add_sub_cancel_left] at hcorner
  rw [mem_TCu]
  refine ⟨i', ?_, fun n hn => ?_⟩
  · have := hcorner.1 _ (Finset.mem_singleton_self _)
    rw [dotp_real_mul] at this
    exact le_of_mul_le_mul_left (by linarith : t * dotp (y - lp s S.k i.2.1) v ≤ t * 0) ht
  · have := hcorner.2 n hn
    rw [dotp_real_mul] at this
    exact le_of_mul_le_mul_left (by linarith : t * dotp n v ≤ t * 0) ht

/-- The germ of the pieces at `y` is that of the active pieces. -/
theorem tau_act {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal} {T :
    Fin N × Fin N ×
    Fin N}
    (hT : T ∈ surfTri Z) {u : ℝ} (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) (y : ℂ) (θ : ℝ) :
    tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y =
      tau (fun i : AI Z s S W hW oW T u y => piece Z s S W hW oW T u i.1) θ y := by
  classical
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball y ε ⊆
      (⋃ i ∈ (pidx S.M s S.k (u + 2)).filter (fun i => y ∉ piece Z s S W hW oW T u i),
        piece Z s S W hW oW T u i)ᶜ := by
    refine Metric.isOpen_iff.mp (isClosed_biUnion_finset fun i _ =>
      (isCompact_piece hs S W hW oW T u i).isClosed).isOpen_compl y ?_
    intro h
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp hi).2 h
  have hU : (⋃ i : PI S.M s S.k u, piece Z s S W hW oW T u i.1) ∩ Metric.closedBall y (ε / 2) =
      (⋃ i : AI Z s S W hW oW T u y, piece Z s S W hW oW T u i.1) ∩ Metric.closedBall y (ε / 2) :=
          by
    ext z
    simp only [mem_inter_iff, mem_iUnion, Metric.mem_closedBall]
    constructor
    · rintro ⟨⟨i, hz⟩, hzy⟩
      have hi2 : i.1 ∈ pidx S.M s S.k (u + 2) := pidx_mono hs (by linarith) i.2
      refine ⟨⟨⟨i.1, mem_actF.mpr ⟨hi2, ?_⟩⟩, hz⟩, hzy⟩
      by_contra hyi
      refine hball (show z ∈ Metric.ball y ε by
        rw [Metric.mem_ball]; linarith [half_lt_self hε]) ?_
      exact mem_iUnion₂.mpr ⟨i.1, Finset.mem_filter.mpr ⟨hi2, hyi⟩, hz⟩
    · rintro ⟨⟨i, hz⟩, hzy⟩
      have hzs : z ∈ ⋃ j : PI S.M s S.k u, piece Z s S W hW oW T u j.1 := by
        rw [iUnion_piece hZ hinj hpos hN hs S W hW oW hT u]
        exact piece_sub hZ hinj hpos hN hs S W hW oW hT u i.1 hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hzs
      exact ⟨⟨j, hj⟩, hzy⟩
  exact tau_local (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1)
    (fun i : AI Z s S W hW oW T u y => piece Z s S W hW oW T u i.1)
    (fun i => isCompact_piece hs S W hW oW T u i.1) (fun i => convex_piece S W hW oW T u i.1)
    (fun i => isCompact_piece hs S W hW oW T u i.1) (fun i => convex_piece S W hW oW T u i.1)
    (half_pos hε) hU θ

/-- **Germ at an interior level point** of a generic level: `0` or `−γ` for two transversal
active normals. -/
theorem germ_int_level {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N ×
    Fin N × Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ Topen s) (hyf : Fcl Z s S W hW oW T
        y = u)
        :
    ∫ θ in Ioc 0 (2 * π), (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ) = 0
        ∨
      ∃ a b : AI Z s S W hW oW T u y, crs (y - lp s S.k a.1.2.1) (y - lp s S.k b.1.2.1) ≠ 0 ∧
        ∫ θ in Ioc 0 (2 * π), (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)
            =
          -arccos (dotp (y - lp s S.k a.1.2.1) (y - lp s S.k b.1.2.1) /
            (‖y - lp s S.k a.1.2.1‖ * ‖y - lp s S.k b.1.2.1‖)) := by
  classical
  have e : (fun θ => (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)) =
      fun θ => (tau (fun i : AI Z s S W hW oW T u y => piece Z s S W hW oW T u i.1) θ y : ℝ) :=
    funext fun θ => by rw [tau_act hZ hinj hpos hN hs hT hu y θ]
  rw [e]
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
  exact germ_interior hK hG hcov hw hibp

omit hinj hpos hN hs in
/-- **Vertices are never level points** of a level `u ≠ f(Z j)`. -/
theorem not_vertex {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N × Fin N
    × Fin N} {u : ℝ}
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hyf : Fcl Z s S W hW oW T y = u) :
    ¬(coA s y = 0 ∧ coB s y = 0) ∧ ¬(coA s y = 1 ∧ coB s y = 0) ∧
      ¬(coA s y = 0 ∧ coB s y = 1) := by
  unfold Fcl at hyf
  obtain ⟨a1, h1⟩ := S.hasZ T.1
  obtain ⟨a2, h2⟩ := S.hasZ T.2.1
  obtain ⟨a3, h3⟩ := S.hasZ T.2.2
  refine ⟨fun ⟨ha, hb⟩ => hu a1 ?_, fun ⟨ha, hb⟩ => hu a2 ?_,
    fun ⟨ha, hb⟩ => hu a3 ?_⟩
  · rw [← hyf, ha, hb, h1]
    congr 1
    simp [ptT, Bary, bary, hZ]
  · rw [← hyf, ha, hb, h2]
    congr 1
    simp [ptT, Bary, bary, hZ]
  · rw [← hyf, ha, hb, h3]
    congr 1
    simp [ptT, Bary, bary, hZ]

/-- **Germ at an edge level point**, given the side `L` through `y` (and no other side). -/
theorem germ_edge_core {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M → NNReal}
    {T : Fin N ×
    Fin N × Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ Tcl s) (hyf : Fcl Z s S W hW oW T y
        = u)
    {L : ℂ × ℂ} (hL : L ∈ edgesT s) (hyL : OnL L y)
    (hoff : ∀ L' ∈ edgesT s, OnL L' y → L' = L) (i0 : AI Z s S W hW oW T u y) :
    ∃ c : AI Z s S W hW oW T u y,
      ∫ θ in Ioc 0 (2 * π), (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ) =
        arccos (dotp (y - lp s S.k c.1.2.1) (nvL L) / (‖y - lp s S.k c.1.2.1‖ * ‖nvL L‖)) := by
  classical
  have e : (fun θ => (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)) =
      fun θ => (tau (fun i : AI Z s S W hW oW T u y => piece Z s S W hW oW T u i.1) θ y : ℝ) :=
    funext fun θ => by rw [tau_act hZ hinj hpos hN hs hT hu y θ]
  rw [e]
  have hLL : L ∈ Lines s S.k R := edgesT_lines hs S.k_pos hL
  have hn0 : ((1 : ℝ) : ℂ) * nvL L ≠ 0 := mul_ne_zero (by simp) (nvL_ne hLL)
  have hG := gen2_active hZ hinj hpos hN hs hT hR hgen hu hyf hn0
    (fun _ => ⟨L, hLL, hyL, 1, one_ne_zero, rfl⟩)
  have hK := coneData_active hZ hinj hpos hN hs hT hu hyf hG
  have hn : ∀ i : AI Z s S W hW oW T u y,
      ((1 : ℝ) : ℂ) * nvL L ∈ flAt (pieceC Z s S W hW oW T u i.1) y := by
    intro i
    have hF := act_front hZ hinj hpos hN hs hT hu hyf i
    refine (flAt_pieceC hF.1).mpr ⟨1 * dotp (nv L.1 L.2) L.1,
      Finset.mem_union_left _ (halfX_edge_mem hL), ?_⟩
    have := dotp_halfX_sub L.1 L.2 y 1
    rw [show cross L.1 L.2 y = 0 from hyL, mul_zero, sub_eq_zero] at this
    exact this
  have hcov : ∀ v, dotp (((1 : ℝ) : ℂ) * nvL L) v ≤ 0 →
      ∃ i : AI Z s S W hW oW T u y, v ∈ flc (flAt (pieceC Z s S W hW oW T u i.1) y) := by
    intro v hv
    obtain ⟨t₀, ht₀, hray⟩ := small_step (tclC s) (fun c hc => tclC_half hc)
      (by rw [interC_tclC hs]; exact hy) fun n r hc hyr => by
        obtain ⟨L', hL', hyL', rfl⟩ := tclC_tight hc hyr
        rw [hoff L' hL' hyL']
        exact hv
    exact cover_active hZ hinj hpos hN hs hT hu hy hyf ht₀ fun t ht => by
      rw [← interC_tclC hs]; exact hray t ht
  obtain ⟨c, hc⟩ := germ_edge hK hG hn hcov i0
  refine ⟨c, ?_⟩
  rw [hc, Complex.ofReal_one, one_mul]

/-- **Germ at an edge level point** of a generic level: `y` lies on exactly one side `L`, and the
germ is the angle `γ(e_c, n_L)` between an active curved normal and the side normal. -/
theorem germ_edge_level {S : Src Z} {W : Finset (Fin S.M)} {hW : W.Nonempty} {oW : Fin S.M →
    NNReal} {T : Fin N ×
    Fin N × Fin N}
    (hT : T ∈ surfTri Z) {u R : ℝ} (hR : u + 2 ≤ R) (hgen : u ∉ Exc s S.k R (Dv Z s S W hW oW))
    (hu : ∀ j, u ≠ fW Z s S W hW oW (S.Y j)) {y : ℂ} (hy : y ∈ Tcl s) (hyo : y ∉ Topen s)
    (hyf : Fcl Z s S W hW oW T y = u) :
    ∃ L ∈ edgesT s, OnL L y ∧ (∀ L' ∈ edgesT s, OnL L' y → L' = L) ∧
      ∃ c : AI Z s S W hW oW T u y,
        ∫ θ in Ioc 0 (2 * π), (tau (fun i : PI S.M s S.k u => piece Z s S W hW oW T u i.1) θ y : ℝ)
            =
          arccos (dotp (y - lp s S.k c.1.2.1) (nvL L) / (‖y - lp s S.k c.1.2.1‖ * ‖nvL L‖)) := by
  classical
  have hy' : y ∈ ⋃ j : PI S.M s S.k u, piece Z s S W hW oW T u j.1 := by
    rw [iUnion_piece hZ hinj hpos hN hs S W hW oW hT u]
    exact ⟨hy, hyf.le⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
  let i0 : AI Z s S W hW oW T u y := ⟨j.1, mem_actF.mpr ⟨pidx_mono hs (by linarith) j.2, hj⟩⟩
  obtain ⟨hv1, hv2, hv3⟩ := not_vertex hZ hu hyf
  obtain ⟨e1, e2, e3⟩ := onL_edges hs y
  obtain ⟨ha, hb, hab⟩ := hy
  have m1 : (flatPos s 0 0, flatPos s 1 0) ∈ edgesT s := mem_edgesT.mpr (Or.inl rfl)
  have m2 : (flatPos s 1 0, flatPos s 0 1) ∈ edgesT s := mem_edgesT.mpr (Or.inr (Or.inl rfl))
  have m3 : (flatPos s 0 1, flatPos s 0 0) ∈ edgesT s := mem_edgesT.mpr (Or.inr (Or.inr rfl))
  have hcase : coB s y = 0 ∨ coA s y + coB s y = 1 ∨ coA s y = 0 := by
    by_contra h
    push Not at h
    exact hyo ⟨lt_of_le_of_ne ha (Ne.symm h.2.2), lt_of_le_of_ne hb (Ne.symm h.1),
      lt_of_le_of_ne hab h.2.1⟩
  obtain ⟨L, hL, hyL, hoff⟩ : ∃ L ∈ edgesT s, OnL L y ∧ ∀ L' ∈ edgesT s, OnL L' y → L' = L := by
    rcases hcase with h | h | h
    · refine ⟨_, m1, e1.mpr h, fun L' hL' hyL' => ?_⟩
      rcases mem_edgesT.mp hL' with rfl | rfl | rfl
      · rfl
      · exact absurd ⟨by linarith [e2.mp hyL'], h⟩ hv2
      · exact absurd ⟨e3.mp hyL', h⟩ hv1
    · refine ⟨_, m2, e2.mpr h, fun L' hL' hyL' => ?_⟩
      rcases mem_edgesT.mp hL' with rfl | rfl | rfl
      · exact absurd ⟨by linarith [e1.mp hyL'], e1.mp hyL'⟩ hv2
      · rfl
      · exact absurd ⟨e3.mp hyL', by linarith [e3.mp hyL']⟩ hv3
    · refine ⟨_, m3, e3.mpr h, fun L' hL' hyL' => ?_⟩
      rcases mem_edgesT.mp hL' with rfl | rfl | rfl
      · exact absurd ⟨h, e1.mp hyL'⟩ hv1
      · exact absurd ⟨h, by linarith [e2.mp hyL']⟩ hv3
      · rfl
  exact ⟨L, hL, hyL, hoff,
    germ_edge_core hZ hinj hpos hN hs hT hR hgen hu ⟨ha, hb, hab⟩ hyf hL hyL hoff i0⟩

end Surf

end RouteAGL
end RSZ
