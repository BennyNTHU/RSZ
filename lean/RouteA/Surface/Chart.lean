import Mathlib
import RouteA.Surface.Tri

/-!
# Route A, item 8, milestone M2: flat charts of the lattice metric


A triangle `t` of a chain metric is placed in `ℂ` by its *flat position* map
`(a, b) ↦ flatPos s a b = s · (a + b e^{iπ/3})`, followed by an isometry of `ℂ`. Steps inside `t`
then have length equal to the distance of the placed points.

* `norm_flatPos_sub` : the flat length of a step is the distance of the flat positions.
* `chart_lower` : **lower bound from a chart.** Let `pos` be a planar chart on a set `Dom` of
  the sphere such that every triangle through a point `p ∈ Dom` with `‖pos p − pos p₀‖ < D` is
  placed isometrically by `pos`. Then every chain from `p₀` costs at least `D`, or ends in `Dom`
  at a point `q` with `‖pos q − pos p₀‖ ≤ cost`.
* `dL_ge_chart` : the corresponding lower bound for `d_L`.
* `dL_le_segment` : **upper bound from a segment.** If a straight segment of `ℂ` is covered by
  finitely many placed triangles, and every point of a placed triangle on the segment is the
  image of a point of that triangle, then `d_L` between the end points is at most the length of
  the segment.

These cover the interior case, the rhombus at an edge, sectors at a vertex, and the unfolded
strips of the candidate functions (paper, proof of Theorem `fiala`, Step 2).
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec
open scoped RealInnerProductSpace

/-- The flat position of the point with coordinates `(a, b)` in the equilateral triangle of
side `s` with vertices `0`, `s`, `s e^{iπ/3}`. -/
def flatPos (s a b : ℝ) : ℂ := (s : ℂ) * flatVec a b

theorem flatPos_sub (s a b a' b' : ℝ) :
    flatPos s a b - flatPos s a' b' = (s : ℂ) * flatVec (a - a') (b - b') := by
  simp only [flatPos, flatVec, Complex.ofReal_sub]; ring

theorem norm_flatPos_sub (s a b a' b' : ℝ) :
    ‖flatPos s a b - flatPos s a' b'‖ = √(refSq s (a - a') (b - b')) := by
  rw [flatPos_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, sqrt_refSq_eq]

theorem continuous_flatPos (s : ℝ) : Continuous fun p : ℝ × ℝ => flatPos s p.1 p.2 := by
  unfold flatPos flatVec; fun_prop

/-- The closed standard simplex of coordinates. -/
def Simplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem isCompact_simplex : IsCompact Simplex := by
  have hb : Simplex ⊆ Set.Icc (0, 0) (1, 1) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    exact ⟨⟨h1, h2⟩, by constructor <;> simp <;> linarith⟩
  refine (isCompact_Icc.of_isClosed_subset ?_ hb)
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

section Charts

variable {ι : Type*} {V : ι → Space} {Tri : Finset (ι × ι × ι)} {s : ℝ}

/-- **Lower bound from a planar chart.** -/
theorem chart_lower {Dom : Set Space} {pos : Space → ℂ} {D : ℝ} {p₀ : Space}
    (hext : ∀ p ∈ Dom, ‖pos p - pos p₀‖ < D → ∀ t ∈ Tri, ∀ a b, OnTri V t p a b →
      ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧
        ∀ q a' b', OnTri V t q a' b' → q ∈ Dom ∧ pos q = φ (flatPos s a' b'))
    (hp₀ : p₀ ∈ Dom) {q : Space} (c : Chain V Tri s p₀ q) :
    D ≤ c.cost ∨ (q ∈ Dom ∧ ‖pos q - pos p₀‖ ≤ c.cost) := by
  have H : ∀ k ≤ c.m, D ≤ c.pcost k ∨ (c.pt k ∈ Dom ∧ ‖pos (c.pt k) - pos p₀‖ ≤ c.pcost k) := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      rw [c.start]
      exact ⟨hp₀, by simp [Chain.pcost]⟩
    | succ k ih =>
      intro hk
      have hkm : k < c.m := by omega
      have hmono := c.pcost_mono hkm
      rcases ih hkm.le with hD | ⟨hdom, hcost⟩
      · exact Or.inl (hD.trans hmono)
      · by_cases hin : ‖pos (c.pt k) - pos p₀‖ < D
        · obtain ⟨a, b, a', b', h1, h2, hlen⟩ := c.step k hkm
          obtain ⟨φ, hφ, hpos⟩ := hext _ hdom hin _ (c.mem k hkm) a b h1
          obtain ⟨-, e1⟩ := hpos _ a b h1
          obtain ⟨hdom', e2⟩ := hpos _ a' b' h2
          right
          refine ⟨hdom', ?_⟩
          have hstep : ‖pos (c.pt (k + 1)) - pos (c.pt k)‖ = c.len k := by
            rw [e1, e2, hφ, hlen, ← norm_flatPos_sub, norm_sub_rev]
          have tri := norm_sub_le_norm_sub_add_norm_sub (pos (c.pt (k + 1))) (pos (c.pt k))
            (pos p₀)
          unfold Chain.pcost at hcost ⊢
          rw [Finset.sum_range_succ]
          linarith
        · push Not at hin
          exact Or.inl ((hin.trans hcost).trans hmono)
  rcases H c.m le_rfl with hD | ⟨hdom, hcost⟩
  · exact Or.inl (hD.trans (c.pcost_le le_rfl))
  · rw [c.stop] at hdom hcost
    exact Or.inr ⟨hdom, hcost.trans (c.pcost_le le_rfl)⟩

/-- **`d_L` is at least the chart distance** inside the chart ball. -/
theorem dL_ge_chart {Dom : Set Space} {pos : Space → ℂ} {D : ℝ} {p₀ : Space}
    (hext : ∀ p ∈ Dom, ‖pos p - pos p₀‖ < D → ∀ t ∈ Tri, ∀ a b, OnTri V t p a b →
      ∃ φ : ℂ → ℂ, (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧
        ∀ q a' b', OnTri V t q a' b' → q ∈ Dom ∧ pos q = φ (flatPos s a' b'))
    (hp₀ : p₀ ∈ Dom) {q : Space} (hqD : ‖pos q - pos p₀‖ ≤ D)
    (hne : Nonempty (Chain V Tri s p₀ q)) :
    ‖pos q - pos p₀‖ ≤ dL V Tri s p₀ q := by
  obtain ⟨c₀⟩ := hne
  refine le_csInf ⟨_, c₀, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩
  rcases chart_lower hext hp₀ c with h | ⟨-, h⟩
  · exact hqD.trans h
  · exact h

/-- **Upper bound from a segment.** `seg τ = w₀ + τ (w₁ − w₀)`. Finitely many triangles
`tri k`, placed by isometries `φ k`, cover the segment; every point of a placed triangle on the
segment is the image under `pt` of the corresponding point of the triangle. Then
`d_L(pt w₀, pt w₁) ≤ ‖w₁ − w₀‖`. -/
theorem dL_le_segment {κ : Type*} (S : Finset κ) (tri : κ → ι × ι × ι)
    (φ : κ → ℂ → ℂ) (hiso : ∀ k ∈ S, ∀ x y, ‖φ k x - φ k y‖ = ‖x - y‖)
    (htri : ∀ k ∈ S, tri k ∈ Tri) (pt : ℂ → Space) {w₀ w₁ : ℂ}
    (hcov : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ k ∈ S, ∃ ab ∈ Simplex,
      φ k (flatPos s ab.1 ab.2) = w₀ + (τ : ℂ) * (w₁ - w₀))
    (hpt : ∀ k ∈ S, ∀ ab ∈ Simplex, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      φ k (flatPos s ab.1 ab.2) = w₀ + (τ : ℂ) * (w₁ - w₀) →
      OnTri V (tri k) (pt (w₀ + (τ : ℂ) * (w₁ - w₀))) ab.1 ab.2) :
    dL V Tri s (pt w₀) (pt w₁) ≤ ‖w₁ - w₀‖ := by
  classical
  set seg : ℝ → ℂ := fun τ => w₀ + (τ : ℂ) * (w₁ - w₀) with hseg
  have hsegc : Continuous seg := by rw [hseg]; fun_prop
  let I : κ → Set ℝ := fun k => seg ⁻¹' ((fun ab : ℝ × ℝ => φ k (flatPos s ab.1 ab.2)) '' Simplex)
  have hI : ∀ k ∈ S, IsClosed (I k) := fun k hk => by
    have hφc : Continuous (φ k) :=
      (Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, hiso k hk]).continuous
    exact ((isCompact_simplex.image (hφc.comp (continuous_flatPos s))).isClosed).preimage hsegc
  obtain ⟨m, τ, T, h0, hm, hk⟩ := greedy_chain S I hI 1
    (fun x hx => by
      obtain ⟨k, hkS, ab, hab, e⟩ := hcov x hx
      exact ⟨k, hkS, ab, hab, e⟩) 0 ⟨le_rfl, zero_le_one⟩
  have hmono := mono_of_steps (fun k hk' => (hk k hk').1.le)
  have hτ : ∀ k ≤ m, 0 ≤ τ k ∧ τ k ≤ 1 := fun k hkm =>
    ⟨h0 ▸ hmono k hkm 0 (Nat.zero_le _), hm ▸ hmono m le_rfl k hkm⟩
  have hex : ∀ k, k < m → ∃ ℓ, Step V s (tri (T k)) (pt (seg (τ k))) (pt (seg (τ (k + 1)))) ℓ ∧
      ℓ = (τ (k + 1) - τ k) * ‖w₁ - w₀‖ := by
    intro k hkm
    obtain ⟨hlt, hT, ⟨ab, hab, e⟩, ⟨ab', hab', e'⟩, -⟩ := hk k hkm
    simp only [hseg] at e e'
    have p1 := hpt _ hT ab hab (τ k) ⟨(hτ k hkm.le).1, (hτ k hkm.le).2⟩ e
    have p2 := hpt _ hT ab' hab' (τ (k + 1)) ⟨(hτ (k + 1) hkm).1, (hτ (k + 1) hkm).2⟩ e'
    refine ⟨_, ⟨ab.1, ab.2, ab'.1, ab'.2, p1, p2, rfl⟩, ?_⟩
    rw [← norm_flatPos_sub, ← hiso _ hT, e, e']
    rw [show w₀ + (τ k : ℂ) * (w₁ - w₀) - (w₀ + (τ (k + 1) : ℂ) * (w₁ - w₀)) =
      ((τ k - τ (k + 1) : ℝ) : ℂ) * (w₁ - w₀) by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  choose! len hlen using hex
  have hs0 : pt (seg (τ 0)) = pt w₀ := by simp [hseg, h0]
  have hs1 : pt (seg (τ m)) = pt w₁ := by simp [hseg, hm]
  let c : Chain V Tri s (pt w₀) (pt w₁) :=
    { m := m, pt := fun k => pt (seg (τ k)), tri := fun k => tri (T k), len := len,
      start := hs0, stop := hs1,
      mem := fun k hk' => htri _ (hk k hk').2.1, step := fun k hk' => (hlen k hk').1 }
  refine (dL_le c).trans (le_of_eq ?_)
  show ∑ k ∈ Finset.range m, len k = ‖w₁ - w₀‖
  rw [Finset.sum_congr rfl fun k hk => (hlen k (Finset.mem_range.mp hk)).2, ← Finset.sum_mul,
    Finset.sum_range_sub (fun k => τ k), hm, h0]
  ring

end Charts

end RouteAGL
end RSZ
