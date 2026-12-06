import Mathlib
import RouteA.Fiala.Top

/-!
# Route A, item 8, M6 brick (c2): where the tops are


A *constraint* is a closed half-plane `{dotp n · ≤ c}` or a closed disc (`Cst`). For a finite
family `G` of constraints, `Xset G` is the set of points lying on the boundary curves of two
constraints whose boundaries meet in a finite set; it is finite (`finite_Xset`).

* `disc_top` : the top of `closedBall s r` in direction `θ` is `s + r e^{iθ}`.
* `top_loc` : a top of `⋂_{c∈F} c` (`F ⊆ G`) that is not in `Xset G` is the top `s + r e^{iθ}` of
  one of its discs, unless `θ` is normal to one of the lines of `G`.
* `hgen_cst` : **(c2)** for `K i = ⋂_{c ∈ F i} c` with every `F i ⊆ G` containing a disc, the
  hypothesis of `two_pi_chiN` holds, with the locations `ℓ` = the circle points `s + r e^{iθ}`
  (one per disc) and the fixed points of a finite set `P ⊇ Xset G`.
* `two_pi_chiN_cst` : (c1) + (c2).

The local-to-global step is concavity: a local max of a linear function on a convex set is a
global max (`IsMaxOn.of_isLocalMaxOn_of_concaveOn`).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory Real Complex

/-- The unit vector `e^{iθ}`. -/
def dir (θ : ℝ) : ℂ := Complex.exp (θ * I)

@[simp] theorem dir_re (θ : ℝ) : (dir θ).re = Real.cos θ := by simp [dir]
@[simp] theorem dir_im (θ : ℝ) : (dir θ).im = Real.sin θ := by simp [dir]

theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := norm_exp_ofReal_mul_I θ

theorem continuous_dir : Continuous dir := by unfold dir; fun_prop

/-- Euclidean dot product on `ℂ = ℝ²`. -/
def dotp (n z : ℂ) : ℝ := n.re * z.re + n.im * z.im

theorem hgt_add (θ : ℝ) (a b : ℂ) : hgt θ (a + b) = hgt θ a + hgt θ b := by
  simp only [hgt, Complex.add_re, Complex.add_im]; ring

theorem hgt_real_mul (θ t : ℝ) (a : ℂ) : hgt θ (t * a) = t * hgt θ a := by
  simp only [hgt, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem hgt_dir (θ : ℝ) : hgt θ (dir θ) = 1 := by
  simp only [hgt, dir_re, dir_im]; nlinarith [Real.sin_sq_add_cos_sq θ]

theorem continuous_hgt (θ : ℝ) : Continuous (hgt θ) := by unfold hgt; fun_prop

/-- `hgt θ` as a linear map. -/
def hgtL (θ : ℝ) : ℂ →ₗ[ℝ] ℝ where
  toFun := hgt θ
  map_add' a b := hgt_add θ a b
  map_smul' t a := by
    simp only [hgt, Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]; ring

/-! ### The top of a disc -/

theorem disc_top {s : ℂ} {r θ : ℝ} (hr : 0 ≤ r) {x : ℂ}
    (hx : IsTop (Metric.closedBall s r) θ x) : x = s + r * dir θ := by
  have hmem : s + r * dir θ ∈ Metric.closedBall s r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_dir,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
  have h1 := hx.2 _ hmem
  have h2 := Metric.mem_closedBall.mp hx.1
  rw [dist_eq_norm] at h2
  have h3 : ‖x - s‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h3
  simp only [hgt, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, dir_re, dir_im, Complex.sub_re, Complex.sub_im] at h1 h3
  have hsc := Real.sin_sq_add_cos_sq θ
  have key : (x.re - s.re - r * Real.cos θ) ^ 2 + (x.im - s.im - r * Real.sin θ) ^ 2 ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hr]
  have e1 : x.re - s.re - r * Real.cos θ = 0 := by
    nlinarith [sq_nonneg (x.re - s.re - r * Real.cos θ), sq_nonneg (x.im - s.im - r * Real.sin θ)]
  have e2 : x.im - s.im - r * Real.sin θ = 0 := by
    nlinarith [sq_nonneg (x.re - s.re - r * Real.cos θ), sq_nonneg (x.im - s.im - r * Real.sin θ)]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, dir_re, dir_im] <;> linarith

/-! ### Directions -/

/-- `θ ↦ e^{iθ}` is injective on `(0, 2π]`. -/
theorem dir_injOn : InjOn dir (Ioc 0 (2 * π)) := by
  intro θ hθ θ' hθ' h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im] at hi
  have hθ2 : θ = θ' + n * (2 * π) := by linarith
  have hlt : (n : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [Real.pi_pos, hθ.1, hθ.2, hθ'.1, hθ'.2]
  have hgt' : (-1 : ℝ) < n := by
    by_contra hc
    push Not at hc
    nlinarith [Real.pi_pos, hθ.1, hθ.2, hθ'.1, hθ'.2]
  have h0 : n = 0 := by
    have a : n < 1 := by exact_mod_cast hlt
    have b : -1 < n := by exact_mod_cast hgt'
    omega
  rw [hθ2, h0]; simp

theorem finite_dir_eq (u : ℂ) : {θ | θ ∈ Ioc 0 (2 * π) ∧ dir θ = u}.Finite := by
  refine Set.Subsingleton.finite fun θ hθ θ' hθ' => dir_injOn hθ.1 hθ'.1 ?_
  rw [hθ.2, hθ'.2]

/-- Directions normal to a nonzero vector: finitely many in `(0, 2π]`. -/
theorem finite_hgt_eq_zero {w : ℂ} (hw : w ≠ 0) :
    {θ | θ ∈ Ioc 0 (2 * π) ∧ hgt θ w = 0}.Finite := by
  rcases Set.eq_empty_or_nonempty {θ | θ ∈ Ioc 0 (2 * π) ∧ hgt θ w = 0} with h | ⟨θ₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  refine ((finite_dir_eq (dir θ₀)).union (finite_dir_eq (-dir θ₀))).subset ?_
  intro θ ⟨hθ, hz⟩
  have hab : w.re ≠ 0 ∨ w.im ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw (Complex.ext hc.1 hc.2)
  have hz0 := h₀.2
  simp only [hgt] at hz hz0
  set c := Real.cos θ
  set s := Real.sin θ
  set c0 := Real.cos θ₀
  set s0 := Real.sin θ₀
  have hcr : c * s0 - s * c0 = 0 := by
    rcases hab with ha | hb
    · apply (mul_left_cancel₀ ha)
      linear_combination s0 * hz - s * hz0
    · apply (mul_left_cancel₀ hb)
      linear_combination -c0 * hz + c * hz0
  have hu : c ^ 2 + s ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ
  have hu0 : c0 ^ 2 + s0 ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ₀
  have hdot : (c * c0 + s * s0) ^ 2 = 1 := by
    linear_combination (c0 ^ 2 + s0 ^ 2) * hu + hu0 - (c * s0 - s * c0) * hcr
  have hpm : (c * c0 + s * s0 - 1) * (c * c0 + s * s0 + 1) = 0 := by linear_combination hdot
  rcases mul_eq_zero.mp hpm with h | h
  · left
    refine ⟨hθ, Complex.ext ?_ ?_⟩ <;> simp only [dir_re, dir_im] <;>
      nlinarith [sq_nonneg (c - c0), sq_nonneg (s - s0)]
  · right
    refine ⟨hθ, Complex.ext ?_ ?_⟩ <;> simp only [dir_re, dir_im, Complex.neg_re,
      Complex.neg_im] <;> nlinarith [sq_nonneg (c + c0), sq_nonneg (s + s0)]

/-! ### Boundary curves -/

/-- A line meets a circle in finitely many points. -/
theorem finite_line_sphere {n : ℂ} (hn : n ≠ 0) (c : ℝ) (s : ℂ) (r : ℝ) :
    ({z | dotp n z = c} ∩ Metric.sphere s r).Finite := by
  rcases Set.eq_empty_or_nonempty ({z | dotp n z = c} ∩ Metric.sphere s r) with h | ⟨z0, hz0⟩
  · rw [h]; exact Set.finite_empty
  have hN : n.re ^ 2 + n.im ^ 2 ≠ 0 := by
    intro h0
    apply hn
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg n.re, sq_nonneg n.im]
  set N := n.re ^ 2 + n.im ^ 2
  set k := 2 * (n.im * (z0.re - s.re) - n.re * (z0.im - s.im))
  refine (Set.toFinite ({z0, z0 + ⟨-n.im * k / N, n.re * k / N⟩} : Set ℂ)).subset ?_
  rintro z ⟨hl, hs⟩
  have hl0 := hz0.1
  have hs0 := hz0.2
  simp only [mem_setOf_eq, dotp] at hl hl0
  rw [mem_sphere_iff_norm] at hs hs0
  have sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 := sq (z - s)
  have h0 := sq (z0 - s)
  rw [hs] at h1
  rw [hs0] at h0
  simp only [Complex.sub_re, Complex.sub_im] at h1 h0
  set p := z.re - z0.re with hpdef
  set q := z.im - z0.im with hqdef
  have hline : n.re * p + n.im * q = 0 := by rw [hpdef, hqdef]; linarith
  have hsph : 2 * ((z0.re - s.re) * p + (z0.im - s.im) * q) + p ^ 2 + q ^ 2 = 0 := by
    rw [hpdef, hqdef]; linear_combination h0 - h1
  set cr := n.re * q - n.im * p
  have hp : N * p = -n.im * cr := by linear_combination n.re * hline
  have hq : N * q = n.re * cr := by linear_combination n.im * hline
  have key : N * (cr * (cr - k)) = 0 := by
    linear_combination N ^ 2 * hsph - (2 * N * (z0.re - s.re) + N * p - n.im * cr) * hp
      - (2 * N * (z0.im - s.im) + N * q + n.re * cr) * hq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hN) with h | h
  · left
    have ep : p = 0 := by
      have : N * p = 0 := by rw [hp, h]; ring
      exact (mul_eq_zero.mp this).resolve_left hN
    have eq : q = 0 := by
      have : N * q = 0 := by rw [hq, h]; ring
      exact (mul_eq_zero.mp this).resolve_left hN
    apply Complex.ext <;> linarith
  · right
    have hck : cr = k := by linarith
    have ep : p = -n.im * k / N := by
      rw [eq_div_iff hN]; linear_combination hp - n.im * hck
    have eq : q = n.re * k / N := by
      rw [eq_div_iff hN]; linear_combination hq + n.re * hck
    apply Complex.ext
    · simp only [Complex.add_re]; linarith
    · simp only [Complex.add_im]; linarith

/-- Two different circles meet in finitely many points. -/
theorem finite_sphere_sphere {s s' : ℂ} {r r' : ℝ} (h : (s, r) ≠ (s', r')) :
    (Metric.sphere s r ∩ Metric.sphere s' r').Finite := by
  by_cases hs : s = s'
  · subst hs
    have hr : r ≠ r' := fun hr => h (by rw [hr])
    convert Set.finite_empty
    ext z
    simp only [mem_inter_iff, Metric.mem_sphere, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact hr (h1 ▸ h2)
  have hn : s' - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  refine (finite_line_sphere hn ((r ^ 2 - r' ^ 2 + (s'.re ^ 2 + s'.im ^ 2)
    - (s.re ^ 2 + s.im ^ 2)) / 2) s r).subset ?_
  rintro z ⟨h1, h2⟩
  refine ⟨?_, h1⟩
  rw [mem_sphere_iff_norm] at h1 h2
  have sq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e1 := sq (z - s)
  have e2 := sq (z - s')
  rw [h1] at e1
  rw [h2] at e2
  simp only [Complex.sub_re, Complex.sub_im] at e1 e2
  simp only [mem_setOf_eq, dotp, Complex.sub_re, Complex.sub_im]
  linear_combination (e2 - e1) / 2

/-- Two lines with infinitely many common points coincide. -/
theorem line_sub_of_infinite {n n' : ℂ} (hn : n ≠ 0) {c c' : ℝ}
    (h : ({z | dotp n z = c} ∩ {z | dotp n' z = c'}).Infinite) :
    {z | dotp n z = c} ⊆ {z | dotp n' z = c'} := by
  obtain ⟨y1, ⟨h11, h12⟩, y2, ⟨h21, h22⟩, hne⟩ := h.nontrivial
  have hN : n.re ^ 2 + n.im ^ 2 ≠ 0 := by
    intro h0
    apply hn
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg n.re, sq_nonneg n.im]
  intro z hz
  simp only [mem_setOf_eq, dotp] at h11 h12 h21 h22 hz ⊢
  set N := n.re ^ 2 + n.im ^ 2
  set p := y2.re - y1.re
  set q := y2.im - y1.im
  set u := z.re - y1.re
  set v := z.im - y1.im
  have hdn : n.re * p + n.im * q = 0 := by linarith
  have hdn' : n'.re * p + n'.im * q = 0 := by linarith
  have hwn : n.re * u + n.im * v = 0 := by linarith
  set K := n.re * n'.im - n'.re * n.im
  set cd := n.re * q - n.im * p
  have hcdK : cd * K = 0 := by
    linear_combination N * hdn' - (n'.re * n.re + n'.im * n.im) * hdn
  have hcd : cd ≠ 0 := by
    intro h0
    apply hne
    have hp : N * p = 0 := by linear_combination n.re * hdn - n.im * h0
    have hq : N * q = 0 := by linear_combination n.im * hdn + n.re * h0
    have := (mul_eq_zero.mp hp).resolve_left hN
    have := (mul_eq_zero.mp hq).resolve_left hN
    apply Complex.ext <;> linarith
  have hK : K = 0 := (mul_eq_zero.mp hcdK).resolve_left hcd
  have hw : N * (n'.re * u + n'.im * v) = 0 := by
    linear_combination (n.re * v - n.im * u) * hK + (n'.re * n.re + n'.im * n.im) * hwn
  have := (mul_eq_zero.mp hw).resolve_left hN
  linarith

/-! ### Constraints -/

/-- A closed half-plane `{dotp n · ≤ c}` or a closed disc. -/
inductive Cst
  | half (n : ℂ) (c : ℝ)
  | disc (s : ℂ) (r : ℝ)

namespace Cst

def set : Cst → Set ℂ
  | half n c => {z | dotp n z ≤ c}
  | disc s r => Metric.closedBall s r

/-- The boundary curve: a line or a circle. -/
def bd : Cst → Set ℂ
  | half n c => {z | dotp n z = c}
  | disc s r => Metric.sphere s r

def int : Cst → Set ℂ
  | half n c => {z | dotp n z < c}
  | disc s r => Metric.ball s r

def ok : Cst → Prop
  | half n _ => n ≠ 0
  | disc _ r => 0 < r

theorem continuous_dotp (n : ℂ) : Continuous (dotp n) := by unfold dotp; fun_prop

theorem isClosed_set : ∀ c : Cst, IsClosed c.set
  | half n _ => isClosed_le (continuous_dotp n) continuous_const
  | disc _ _ => Metric.isClosed_closedBall

theorem isOpen_int : ∀ c : Cst, IsOpen c.int
  | half n _ => isOpen_lt (continuous_dotp n) continuous_const
  | disc _ _ => Metric.isOpen_ball

theorem convex_set : ∀ c : Cst, Convex ℝ c.set
  | half n c => convex_halfSpace_le
      ⟨fun a b => by simp only [dotp, Complex.add_re, Complex.add_im]; ring,
       fun t a => by simp only [dotp, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring⟩ c
  | disc _ _ => convex_closedBall _ _

theorem int_sub_set : ∀ c : Cst, c.int ⊆ c.set
  | half n c => fun z h => show dotp n z ≤ c from le_of_lt (show dotp n z < c from h)
  | disc _ _ => Metric.ball_subset_closedBall

theorem bd_sub_set : ∀ c : Cst, c.bd ⊆ c.set
  | half n c => fun z h => show dotp n z ≤ c from le_of_eq (show dotp n z = c from h)
  | disc _ _ => Metric.sphere_subset_closedBall

theorem mem_int : ∀ (c : Cst) {x : ℂ}, x ∈ c.set → x ∉ c.bd → x ∈ c.int
  | half n c, z, h1, h2 =>
    show dotp n z < c from lt_of_le_of_ne (show dotp n z ≤ c from h1) h2
  | disc _ _, _, h1, h2 => Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp h1)
      fun h => h2 (Metric.mem_sphere.mpr h))

end Cst

/-- `⋂_{c ∈ F} c`. -/
def interC (F : Finset Cst) : Set ℂ := ⋂ c ∈ F, c.set

theorem convex_interC (F : Finset Cst) : Convex ℝ (interC F) :=
  convex_iInter₂ fun c _ => c.convex_set

theorem isClosed_interC (F : Finset Cst) : IsClosed (interC F) :=
  isClosed_biInter fun c _ => c.isClosed_set

/-- Points on two boundary curves that meet in a finite set. -/
def Xset (G : Finset Cst) : Set ℂ :=
  {y | ∃ c ∈ G, ∃ c' ∈ G, (c.bd ∩ c'.bd).Finite ∧ y ∈ c.bd ∩ c'.bd}

theorem finite_Xset (G : Finset Cst) : (Xset G).Finite := by
  refine (Set.Finite.biUnion G.finite_toSet fun c _ =>
    Set.Finite.biUnion G.finite_toSet fun c' _ =>
      (?_ : {y | (c.bd ∩ c'.bd).Finite ∧ y ∈ c.bd ∩ c'.bd}.Finite)).subset ?_
  · by_cases h : (c.bd ∩ c'.bd).Finite
    · exact h.subset fun y hy => hy.2
    · exact Set.finite_empty.subset fun y hy => (h hy.1).elim
  · rintro y ⟨c, hc, c', hc', h⟩
    simp only [mem_iUnion]
    exact ⟨c, hc, c', hc', h⟩

/-! ### Location of a top -/

/-- **Top location.** A top of `⋂_{c∈F} c` off `Xset G` is the top of one of its discs, unless
`θ` is normal to a line of `G`. -/
theorem top_loc {G F : Finset Cst} (hG : ∀ c ∈ G, c.ok) (hF : F ⊆ G) {θ : ℝ} {x : ℂ}
    (hx : IsTop (interC F) θ x) (hX : x ∉ Xset G)
    (hθ : ∀ n c, Cst.half n c ∈ G → hgt θ (I * n) ≠ 0) :
    ∃ s r, Cst.disc s r ∈ F ∧ x = s + r * dir θ := by
  classical
  have hxc : ∀ c ∈ F, x ∈ c.set := fun c hc => mem_iInter₂.mp hx.1 c hc
  set act := F.filter (fun c => x ∈ c.bd)
  set A := interC act
  have hxA : x ∈ A := mem_iInter₂.mpr fun c hc => hxc c (Finset.mem_filter.mp hc).1
  have hU : (⋂ c ∈ F.filter (fun c => x ∉ c.bd), c.int) ∈ nhds x := by
    refine (isOpen_biInter_finset fun c _ => c.isOpen_int).mem_nhds ?_
    exact mem_iInter₂.mpr fun c hc =>
      c.mem_int (hxc c (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hc).2
  have hloc : IsLocalMaxOn (hgt θ) A x := by
    refine Filter.eventually_of_mem (inter_mem_nhdsWithin A hU) ?_
    rintro y ⟨hyA, hyU⟩
    apply hx.2
    refine mem_iInter₂.mpr fun c hc => ?_
    by_cases hb : x ∈ c.bd
    · exact mem_iInter₂.mp hyA c (Finset.mem_filter.mpr ⟨hc, hb⟩)
    · exact c.int_sub_set (mem_iInter₂.mp hyU c (Finset.mem_filter.mpr ⟨hc, hb⟩))
  have hmax : ∀ y ∈ A, hgt θ y ≤ hgt θ x :=
    isMaxOn_iff.mp (IsMaxOn.of_isLocalMaxOn_of_concaveOn hxA hloc
      ((hgtL θ).concaveOn (convex_interC act)))
  rcases act.eq_empty_or_nonempty with he | ⟨c0, hc0⟩
  · exfalso
    have hy : x + dir θ ∈ A := by
      simp only [A, interC, he, Finset.notMem_empty, iInter_of_empty, iInter_univ, mem_univ]
    have := hmax _ hy
    rw [hgt_add, hgt_dir] at this
    linarith
  obtain ⟨hc0F, hxb0⟩ := Finset.mem_filter.mp hc0
  have hinf : ∀ c' ∈ act, (c0.bd ∩ c'.bd).Infinite := by
    intro c' hc' hfin
    obtain ⟨hc'F, hxb'⟩ := Finset.mem_filter.mp hc'
    exact hX ⟨c0, hF hc0F, c', hF hc'F, hfin, hxb0, hxb'⟩
  have hok : ∀ c ∈ act, c.ok := fun c hc => hG c (hF (Finset.mem_filter.mp hc).1)
  have hok0 := hok c0 hc0
  rcases c0 with ⟨n, c⟩ | ⟨s, r⟩
  · -- a line through `x`: `hgt` is bounded on it, so `θ` is normal to it
    exfalso
    have hn : n ≠ 0 := hok0
    have hsub : {z | dotp n z = c} ⊆ A := by
      intro z hz
      refine mem_iInter₂.mpr fun c' hc' => ?_
      have hi := hinf c' hc'
      rcases c' with ⟨n', c''⟩ | ⟨s', r'⟩
      · exact le_of_eq (line_sub_of_infinite hn hi hz)
      · exact absurd (finite_line_sphere hn c s' r') hi
    have hmem : ∀ t : ℝ, x + t * (I * n) ∈ A := by
      intro t
      apply hsub
      have hxl : dotp n x = c := hxb0
      simp only [mem_setOf_eq, dotp, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hxl ⊢
      linear_combination hxl
    have h1 := hmax _ (hmem 1)
    have h2 := hmax _ (hmem (-1))
    rw [hgt_add, hgt_real_mul] at h1 h2
    exact hθ n c (hF hc0F) (by linarith)
  · -- a circle through `x`: every active constraint is the same disc
    have hr : (0 : ℝ) < r := hok0
    have hsub : Metric.closedBall s r ⊆ A := by
      intro z hz
      refine mem_iInter₂.mpr fun c' hc' => ?_
      have hi := hinf c' hc'
      rcases c' with ⟨n', c''⟩ | ⟨s', r'⟩
      · have hn' : n' ≠ 0 := hok _ hc'
        exact absurd (by rw [inter_comm]; exact finite_line_sphere hn' c'' s r) hi
      · by_cases hsr : (s, r) = (s', r')
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsr
          exact hz
        · exact absurd (finite_sphere_sphere hsr) hi
    refine ⟨s, r, hc0F, disc_top hr.le ⟨hxc _ hc0F, fun y hy => hmax y (hsub hy)⟩⟩

/-! ### Uniqueness and the hypothesis of (c1) -/

/-- If all tops of a convex set lie in a finite set, the top is unique. -/
theorem top_unique {D : Set ℂ} (hD : Convex ℝ D) {θ : ℝ} {S : Set ℂ} (hS : S.Finite)
    (hloc : ∀ y, IsTop D θ y → y ∈ S) {x y : ℂ} (hx : IsTop D θ x) (hy : IsTop D θ y) :
    y = x := by
  by_contra hne
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hne
  refine Set.infinite_of_injOn_mapsTo (f := fun t : ℝ => x + (t : ℂ) * (y - x)) ?_ ?_
    (Set.Icc_infinite (zero_lt_one' ℝ)) hS
  · intro t _ t' _ h
    have := mul_right_cancel₀ hd (add_left_cancel h)
    exact_mod_cast this
  · intro t ht
    apply hloc
    have hmem : x + (t : ℂ) * (y - x) ∈ D := by
      have := hD.add_smul_sub_mem hx.1 hy.1 ht
      rwa [Complex.real_smul] at this
    have e1 := hx.2 y hy.1
    have e2 := hy.2 x hx.1
    refine ⟨hmem, fun z hz => ?_⟩
    rw [hgt_add, sub_eq_add_neg, hgt_real_mul, hgt_add, show -x = ((-1 : ℝ) : ℂ) * x by simp,
      hgt_real_mul]
    have := hx.2 z hz
    have h0 : t * (hgt θ y + -1 * hgt θ x) = 0 := by rw [le_antisymm e1 e2]; ring
    linarith

/-- Location functions: the circle points `s + r e^{iθ}` and the fixed points of `P`. -/
def ell (C : Finset (ℂ × ℝ)) (P : Finset ℂ) : ({p // p ∈ C} ⊕ {y // y ∈ P}) → ℝ → ℂ
  | Sum.inl p, θ => p.1.1 + p.1.2 * dir θ
  | Sum.inr y, _ => y.1

theorem continuous_ell (C : Finset (ℂ × ℝ)) (P : Finset ℂ) :
    ∀ k, Continuous (ell C P k)
  | Sum.inl _ => continuous_const.add (continuous_const.mul continuous_dir)
  | Sum.inr _ => continuous_const

theorem interJ_interC {ι : Type*} [DecidableEq Cst] (F : ι → Finset Cst) (J : Finset ι) :
    interJ (fun i => interC (F i)) J = interC (J.biUnion F) := by
  ext z
  simp only [interJ, interC, mem_iInter, Finset.mem_biUnion]
  constructor
  · rintro h c ⟨i, hi, hc⟩
    exact h i hi c hc
  · intro h i hi c hc
    exact h c ⟨i, hi, hc⟩

/-- Directions normal to the line of a half-plane. -/
def badL : Cst → Set ℝ
  | Cst.half n _ => {θ | θ ∈ Ioc 0 (2 * π) ∧ hgt θ (I * n) = 0}
  | Cst.disc _ _ => ∅

/-- Good directions: not normal to a line of `G`, no circle point in `P`, distinct circle
points. All but finitely many directions are good (`ae_goodDir`). -/
def GoodDir (G : Finset Cst) (P : Finset ℂ) (C : Finset (ℂ × ℝ)) (θ : ℝ) : Prop :=
  θ ∈ Ioc 0 (2 * π) ∧ (∀ n c, Cst.half n c ∈ G → hgt θ (I * n) ≠ 0) ∧
    (∀ p ∈ C, ∀ y ∈ P, p.1 + p.2 * dir θ ≠ y) ∧
    (∀ p ∈ C, ∀ p' ∈ C, p ≠ p' → p.1 + p.2 * dir θ ≠ p'.1 + p'.2 * dir θ)

theorem ae_goodDir (G : Finset Cst) (hG : ∀ c ∈ G, c.ok) (P : Finset ℂ) (C : Finset (ℂ × ℝ))
    (hC0 : ∀ p ∈ C, p.2 ≠ 0) :
    ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), GoodDir G P C θ := by
  classical
  -- the bad directions
  set B1 : Set ℝ := ⋃ c ∈ (G : Set Cst), badL c
  set B2 : Set ℝ := ⋃ p ∈ (C : Set (ℂ × ℝ)), ⋃ y ∈ (P : Set ℂ),
    {θ | θ ∈ Ioc 0 (2 * π) ∧ dir θ = (y - p.1) / p.2}
  set B3 : Set ℝ := ⋃ p ∈ (C : Set (ℂ × ℝ)), ⋃ p' ∈ (C : Set (ℂ × ℝ)),
    {θ | θ ∈ Ioc 0 (2 * π) ∧ p.2 ≠ p'.2 ∧ dir θ = (p'.1 - p.1) / (p.2 - p'.2)}
  have hB1 : B1.Finite := Set.Finite.biUnion G.finite_toSet fun c hc => by
    rcases c with ⟨n, c⟩ | ⟨s, r⟩
    · have hn : n ≠ 0 := hG _ hc
      exact finite_hgt_eq_zero (mul_ne_zero I_ne_zero hn)
    · exact Set.finite_empty
  have hB2 : B2.Finite := Set.Finite.biUnion C.finite_toSet fun p _ =>
    Set.Finite.biUnion P.finite_toSet fun y _ => finite_dir_eq _
  have hB3 : B3.Finite := Set.Finite.biUnion C.finite_toSet fun p _ =>
    Set.Finite.biUnion C.finite_toSet fun p' _ =>
      (finite_dir_eq ((p'.1 - p.1) / (p.2 - p'.2))).subset fun θ h => ⟨h.1, h.2.2⟩
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))), θ ∉ B1 ∪ B2 ∪ B3 :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
      (((hB1.union hB2).union hB3).measure_zero volume))
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with θ hθB hθ
  have n1 : θ ∉ B1 := fun h => hθB (Or.inl (Or.inl h))
  have n2 : θ ∉ B2 := fun h => hθB (Or.inl (Or.inr h))
  have n3 : θ ∉ B3 := fun h => hθB (Or.inr h)
  refine ⟨hθ, fun n c h h0 =>
    n1 (mem_biUnion (x := Cst.half n c) h (show θ ∈ badL (Cst.half n c) from ⟨hθ, h0⟩)),
    ?_, ?_⟩
  · intro p hp y hy h
    apply n2
    refine mem_biUnion (x := p) hp (mem_biUnion (x := y) hy ⟨hθ, ?_⟩)
    have h0 : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hC0 p hp
    rw [eq_div_iff h0, ← h]; ring
  · intro p hp p' hp' hne h
    by_cases h2 : p.2 = p'.2
    · apply hne
      have h1 : p.1 = p'.1 := by rw [h2] at h; exact add_right_cancel h
      exact Prod.ext h1 h2
    · apply n3
      refine mem_biUnion (x := p) hp (mem_biUnion (x := p') hp' ⟨hθ, h2, ?_⟩)
      have h0 : ((p.2 : ℂ) - p'.2) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
      rw [eq_div_iff h0]
      linear_combination h

/-- **(c2).** For pieces cut out by half-planes and discs, the hypothesis of `two_pi_chiN` holds
with the circle points of the discs and a finite set `P ⊇ Xset G` of fixed points. -/
theorem hgen_cst {ι : Type*} [Fintype ι] (G : Finset Cst) (hG : ∀ c ∈ G, c.ok)
    (F : ι → Finset Cst) (hF : ∀ i, F i ⊆ G) (hdisc : ∀ i, ∃ s r, Cst.disc s r ∈ F i)
    (P : Finset ℂ) (hP : Xset G ⊆ P) (C : Finset (ℂ × ℝ))
    (hC : ∀ s r, Cst.disc s r ∈ G → (s, r) ∈ C) (hC0 : ∀ p ∈ C, p.2 ≠ 0) :
    ∀ᵐ θ ∂(volume.restrict (Ioc 0 (2 * π))),
      (Pairwise fun k k' => ell C P k θ ≠ ell C P k' θ) ∧
      ∀ J : Finset ι, J.Nonempty → (interJ (fun i => interC (F i)) J).Nonempty →
        ∃ k, IsTop (interJ (fun i => interC (F i)) J) θ (ell C P k θ) ∧
          ∀ y, IsTop (interJ (fun i => interC (F i)) J) θ y → y = ell C P k θ := by
  classical
  filter_upwards [ae_goodDir G hG P C hC0] with θ hgd
  obtain ⟨-, hline, hcirc, hdist⟩ := hgd
  refine ⟨?_, ?_⟩
  · rintro (⟨p, hp⟩ | ⟨y, hy⟩) (⟨p', hp'⟩ | ⟨y', hy'⟩) hne h
    · exact hdist p hp p' hp' (fun e => hne (by subst e; rfl)) h
    · exact hcirc p hp y' hy' h
    · exact hcirc p' hp' y hy h.symm
    · exact hne (congrArg Sum.inr (Subtype.ext h))
  · intro J hJ hne
    rw [interJ_interC] at hne ⊢
    obtain ⟨i, hi⟩ := hJ
    obtain ⟨s, r, hsr⟩ := hdisc i
    have hFJ : J.biUnion F ⊆ G := fun c hc => by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hc
      exact hF j hj
    have hdJ : Cst.disc s r ∈ J.biUnion F := Finset.mem_biUnion.mpr ⟨i, hi, hsr⟩
    have hcpt : IsCompact (interC (J.biUnion F)) :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_interC _)
        (Metric.isBounded_closedBall.subset fun z hz => mem_iInter₂.mp hz _ hdJ)
    obtain ⟨x, hxD, hxmax⟩ := hcpt.exists_isMaxOn hne (continuous_hgt θ).continuousOn
    have hxtop : IsTop (interC (J.biUnion F)) θ x := ⟨hxD, isMaxOn_iff.mp hxmax⟩
    set S : Set ℂ := (P : Set ℂ) ∪ (fun p : ℂ × ℝ => p.1 + p.2 * dir θ) '' (C : Set (ℂ × ℝ))
    have hS : S.Finite := P.finite_toSet.union (C.finite_toSet.image _)
    have hloc : ∀ y, IsTop (interC (J.biUnion F)) θ y →
        y ∈ P ∨ ∃ p ∈ C, y = p.1 + p.2 * dir θ := by
      intro y hy
      by_cases hyP : y ∈ P
      · exact Or.inl hyP
      · obtain ⟨s', r', hd, hy'⟩ := top_loc hG hFJ hy (fun h => hyP (hP h)) hline
        exact Or.inr ⟨(s', r'), hC s' r' (hFJ hd), hy'⟩
    have hlocS : ∀ y, IsTop (interC (J.biUnion F)) θ y → y ∈ S := by
      intro y hy
      rcases hloc y hy with h | ⟨p, hp, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, hp, rfl⟩
    have huniq : ∀ y, IsTop (interC (J.biUnion F)) θ y → y = x :=
      fun y hy => top_unique (convex_interC _) hS hlocS hxtop hy
    rcases hloc x hxtop with hxP | ⟨p, hp, hxp⟩
    · exact ⟨Sum.inr ⟨x, hxP⟩, hxtop, huniq⟩
    · refine ⟨Sum.inl ⟨p, hp⟩, ?_, ?_⟩
      · simp only [ell]; rw [← hxp]; exact hxtop
      · intro y hy; simp only [ell]; rw [← hxp]; exact huniq y hy

/-! ### Circle points (abstract part of (c3)) -/

/-- `Σ_{∅ ≠ J ⊆ I} (−1)^{|J|+1} = [I ≠ ∅]`. -/
theorem sum_nerve_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) :
    ∑ J ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
      (-1 : ℤ) ^ (J.card + 1) * (if J ⊆ I then 1 else 0) = if I.Nonempty then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_filter]
  have e : (Finset.univ : Finset (Finset ι)).filter (fun J => J.Nonempty ∧ J ⊆ I) =
      I.powerset.erase ∅ := by
    ext J
    simp [Finset.nonempty_iff_ne_empty]
  rw [e]
  have h := Finset.sum_powerset_neg_one_pow_card (x := I)
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset I)] at h
  simp only [Finset.card_empty, pow_zero] at h
  have e2 : ∑ J ∈ I.powerset.erase ∅, (-1 : ℤ) ^ (J.card + 1) =
      -∑ J ∈ I.powerset.erase ∅, (-1 : ℤ) ^ J.card := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun J _ => by ring
  rw [e2]
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  · rw [if_neg hI.ne_empty] at h
    rw [if_pos hI]
    linarith

theorem hgt_le_norm (θ : ℝ) (w : ℂ) : hgt θ w ≤ ‖w‖ := by
  have h1 : hgt θ w ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold hgt
    nlinarith [sq_nonneg (w.re * Real.sin θ - w.im * Real.cos θ), Real.sin_sq_add_cos_sq θ]
  by_contra h
  push Not at h
  nlinarith [norm_nonneg w]

/-- Every point of `closedBall s r` is at most as high as the circle point `s + r e^{iθ}`. -/
theorem hgt_le_circle {s z : ℂ} {r : ℝ} (θ : ℝ) (hz : z ∈ Metric.closedBall s r) :
    hgt θ z ≤ hgt θ (s + r * dir θ) := by
  rw [hgt_add, hgt_real_mul, hgt_dir, mul_one]
  have h1 := hgt_le_norm θ (z - s)
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have h2 : hgt θ (z - s) = hgt θ z - hgt θ s := by
    rw [sub_eq_add_neg, hgt_add, show -s = ((-1 : ℝ) : ℂ) * s by simp, hgt_real_mul]; ring
  linarith

/-- At a good direction, a circle point is a top of `⋂_J K` iff it lies there and the disc
belongs to some member of `J`. -/
theorem isTop_circle_iff {ι : Type*} [Fintype ι] {G : Finset Cst} (hG : ∀ c ∈ G, c.ok)
    (F : ι → Finset Cst) (hF : ∀ i, F i ⊆ G) {P : Finset ℂ} (hP : Xset G ⊆ P)
    {C : Finset (ℂ × ℝ)} (hC : ∀ s r, Cst.disc s r ∈ G → (s, r) ∈ C) {θ : ℝ}
    (hθ : GoodDir G P C θ) {p : ℂ × ℝ} (hp : p ∈ C) (J : Finset ι) :
    IsTop (interJ (fun i => interC (F i)) J) θ (p.1 + p.2 * dir θ) ↔
      p.1 + p.2 * dir θ ∈ interJ (fun i => interC (F i)) J ∧
        ∃ i ∈ J, Cst.disc p.1 p.2 ∈ F i := by
  classical
  obtain ⟨-, hline, hcirc, hdist⟩ := hθ
  rw [interJ_interC]
  have hFJ : J.biUnion F ⊆ G := fun c hc => by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hc
    exact hF j hj
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hxP : p.1 + p.2 * dir θ ∉ Xset G := fun h => hcirc p hp _ (hP h) rfl
    obtain ⟨s', r', hd, he⟩ := top_loc hG hFJ hx hxP hline
    have hpe : p = (s', r') := by
      by_contra hne
      exact hdist p hp (s', r') (hC s' r' (hFJ hd)) hne he
    obtain ⟨i, hi, hdi⟩ := Finset.mem_biUnion.mp hd
    exact ⟨i, hi, by rw [hpe]; exact hdi⟩
  · rintro ⟨hx, i, hi, hdi⟩
    refine ⟨hx, fun z hz => hgt_le_circle θ ?_⟩
    exact mem_iInter₂.mp hz (Cst.disc p.1 p.2) (Finset.mem_biUnion.mpr ⟨i, hi, hdi⟩)

/-- **τ at a circle point.** At a good direction, `τ(x) = [x ∈ ⋃ K] − [x ∈ some K_i without the
disc]`; so `τ(x) = 1` iff `x` lies in some piece and every piece containing it has the disc. -/
theorem tau_circle {ι : Type*} [Fintype ι] {G : Finset Cst} (hG : ∀ c ∈ G, c.ok)
    (F : ι → Finset Cst) (hF : ∀ i, F i ⊆ G) {P : Finset ℂ} (hP : Xset G ⊆ P)
    {C : Finset (ℂ × ℝ)} (hC : ∀ s r, Cst.disc s r ∈ G → (s, r) ∈ C) {θ : ℝ}
    (hθ : GoodDir G P C θ) {p : ℂ × ℝ} (hp : p ∈ C) :
    open Classical in
    tau (fun i => interC (F i)) θ (p.1 + p.2 * dir θ) =
      (if ∃ i, p.1 + p.2 * dir θ ∈ interC (F i) then 1 else 0) -
        (if ∃ i, p.1 + p.2 * dir θ ∈ interC (F i) ∧ Cst.disc p.1 p.2 ∉ F i then 1 else 0) := by
  classical
  set x := p.1 + p.2 * dir θ
  set I1 := (Finset.univ : Finset ι).filter fun i => x ∈ interC (F i)
  set I2 := (Finset.univ : Finset ι).filter fun i => x ∈ interC (F i) ∧ Cst.disc p.1 p.2 ∉ F i
  have hmem : ∀ J : Finset ι, x ∈ interJ (fun i => interC (F i)) J ↔ J ⊆ I1 := by
    intro J
    simp only [interJ, mem_iInter, I1, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
  have hterm : ∀ J : Finset ι, (if IsTop (interJ (fun i => interC (F i)) J) θ x then (1 : ℤ)
      else 0) = (if J ⊆ I1 then 1 else 0) - (if J ⊆ I2 then 1 else 0) := by
    intro J
    rw [isTop_circle_iff hG F hF hP hC hθ hp J, hmem]
    have h2 : J ⊆ I2 ↔ J ⊆ I1 ∧ ∀ i ∈ J, Cst.disc p.1 p.2 ∉ F i := by
      simp only [I1, I2, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨fun i hi => (h hi).1, fun i hi => (h hi).2⟩
      · intro h i hi
        exact ⟨h.1 hi, h.2 i hi⟩
    by_cases h1 : J ⊆ I1
    · by_cases h3 : ∃ i ∈ J, Cst.disc p.1 p.2 ∈ F i
      · have h4 : ¬ J ⊆ I2 := fun h => by
          obtain ⟨i, hi, hd⟩ := h3
          exact (h2.mp h).2 i hi hd
        simp [h1, h3, h4]
      · have h4 : J ⊆ I2 := h2.mpr ⟨h1, fun i hi hd => h3 ⟨i, hi, hd⟩⟩
        simp [h1, h3, h4]
    · have h4 : ¬ J ⊆ I2 := fun h => h1 (h2.mp h).1
      simp [h1, h4]
  unfold tau
  simp_rw [hterm, mul_sub]
  rw [Finset.sum_sub_distrib, sum_nerve_sub, sum_nerve_sub]
  congr 1
  · simp only [I1, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]
  · simp only [I2, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]

/-- **(c1) + (c2).** For pieces cut out by half-planes and discs,
`2π χ_N = Σ_k ∫_0^{2π} τ(ℓ_k(θ), θ) dθ`, with `ℓ` the circle points and the fixed points. -/
theorem two_pi_chiN_cst {ι : Type*} [Fintype ι] (G : Finset Cst) (hG : ∀ c ∈ G, c.ok)
    (F : ι → Finset Cst) (hF : ∀ i, F i ⊆ G) (hdisc : ∀ i, ∃ s r, Cst.disc s r ∈ F i)
    (P : Finset ℂ) (hP : Xset G ⊆ P) (C : Finset (ℂ × ℝ))
    (hC : ∀ s r, Cst.disc s r ∈ G → (s, r) ∈ C) (hC0 : ∀ p ∈ C, p.2 ≠ 0) :
    2 * π * (chiN (fun i => interC (F i)) : ℝ) =
      ∑ k, ∫ θ in Ioc 0 (2 * π), (tau (fun i => interC (F i)) θ (ell C P k θ) : ℝ) :=
  two_pi_chiN _ (fun i => isClosed_interC (F i)) (ell C P) (continuous_ell C P)
    (hgen_cst G hG F hF hdisc P hP C hC hC0)

end RouteAGL
end RSZ
