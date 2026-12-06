import Mathlib
import RouteA.Surface.Flat

/-!
# Route A, item 8, milestone M1: faces of the hull at an edge


Let `Z : ι → Space` be points with no three collinear on a face (`NoCol`; unit vectors and
generic radial rescalings qualify) whose hull contains `0` in its interior (`hpos`).

* `Supp Z u i` : the plane `⟪u, ·⟫ = ⟪u, Z i⟫` supports the hull at `Z i`.
* `rotate_core_t` : explicit form `u + t • v` of the rotation of `rotate_core`.
* `mem_span_of_perp`, `parallel_of_perp` : linear algebra in `ℝ³`.
* `edge_cone` : every supporting normal through an edge `Z i Z j` with two distinct faces
  `u₁, u₂` is a nonnegative combination of `u₁` and `u₂`.
* `edge_cone_face` : if it also passes through a third point, it is a positive multiple of
  `u₁` or of `u₂` (an edge lies on at most two faces).
* `two_faces` : a strictly exposed edge lies on two distinct faces.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Real ChandlerSpec InnerProductGeometry
open scoped RealInnerProductSpace

/-! ## Linear algebra in `ℝ³` -/

section LinAlg

theorem perp_pair_mem {u₁ u₂ y : Space} (h₁ : ⟪u₁, y⟫ = 0) (h₂ : ⟪u₂, y⟫ = 0) :
    y ∈ (Submodule.span ℝ (Set.range ![u₁, u₂]))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro s hs
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hs
  rw [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp [h₁, h₂]

theorem finrank_span_pair {u₁ u₂ : Space}
    (hind : ∀ s t : ℝ, s • u₁ + t • u₂ = 0 → s = 0 ∧ t = 0) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range ![u₁, u₂])) = 2 := by
  have hli : LinearIndependent ℝ ![u₁, u₂] := LinearIndependent.pair_iff.mpr hind
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Two independent vectors orthogonal to `d ≠ 0` span `dᗮ`. -/
theorem mem_span_of_perp {d u₁ u₂ u : Space} (hd : d ≠ 0) (h₁ : ⟪u₁, d⟫ = 0)
    (h₂ : ⟪u₂, d⟫ = 0) (hind : ∀ s t : ℝ, s • u₁ + t • u₂ = 0 → s = 0 ∧ t = 0)
    (hu : ⟪u, d⟫ = 0) : ∃ a b : ℝ, u = a • u₁ + b • u₂ := by
  haveI : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  have hfr := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hd
  have memK : ∀ y : Space, ⟪y, d⟫ = 0 → y ∈ (ℝ ∙ d)ᗮ := fun y hy => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm, hy]
  have hle : Submodule.span ℝ (Set.range ![u₁, u₂]) ≤ (ℝ ∙ d)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact memK _ h₁
    · exact memK _ h₂
  have hEq := Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_pair hind, hfr])
  have huK : u ∈ Submodule.span ℝ (Set.range ![u₁, u₂]) := by rw [hEq]; exact memK u hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huK
  exact ⟨c 0, c 1, by rw [← hc, Fin.sum_univ_two]; simp⟩

/-- Two vectors orthogonal to two independent vectors are parallel. -/
theorem parallel_of_perp {u₁ u₂ d x : Space}
    (hind : ∀ s t : ℝ, s • u₁ + t • u₂ = 0 → s = 0 ∧ t = 0) (hd : d ≠ 0)
    (hd₁ : ⟪u₁, d⟫ = 0) (hd₂ : ⟪u₂, d⟫ = 0) (hx₁ : ⟪u₁, x⟫ = 0) (hx₂ : ⟪u₂, x⟫ = 0) :
    ∃ c : ℝ, x = c • d := by
  set S := Submodule.span ℝ (Set.range ![u₁, u₂])
  have hsum := Submodule.finrank_add_finrank_orthogonal S
  rw [finrank_span_pair hind, finrank_euclideanSpace, Fintype.card_fin] at hsum
  have h1 : Module.finrank ℝ Sᗮ = 1 := by omega
  have hdS := perp_pair_mem hd₁ hd₂
  have hxS := perp_pair_mem hx₁ hx₂
  have hne : (⟨d, hdS⟩ : Sᗮ) ≠ 0 := fun h => hd (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp h1 ⟨x, hxS⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end LinAlg

/-! ## Supporting planes through an edge -/

section Faces

variable {ι : Type*} {Z : ι → Space}

/-- The plane `⟪u, ·⟫ = ⟪u, Z i⟫` supports the hull of `Z` at `Z i`. -/
def Supp (Z : ι → Space) (u : Space) (i : ι) : Prop := ∀ m, ⟪u, Z m⟫ ≤ ⟪u, Z i⟫

/-- `rotate_core` with the rotated normal in explicit form `u + t • v`, `t ≥ 0`. -/
theorem rotate_core_t [Fintype ι] {i : ι} {u v : Space} (hmax : Supp Z u i)
    (hrise : ∃ m, ⟪v, Z i⟫ < ⟪v, Z m⟫) :
    ∃ (t : ℝ) (k : ι), 0 ≤ t ∧ ⟪v, Z i⟫ < ⟪v, Z k⟫ ∧ ⟪u + t • v, Z k⟫ = ⟪u + t • v, Z i⟫ ∧
      Supp Z (u + t • v) i := by
  classical
  set S := Finset.univ.filter (fun m => ⟪v, Z i⟫ < ⟪v, Z m⟫) with hS
  have hSne : S.Nonempty := by
    obtain ⟨m, hm⟩ := hrise; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  let r : ι → ℝ := fun m => (⟪u, Z i⟫ - ⟪u, Z m⟫) / (⟪v, Z m⟫ - ⟪v, Z i⟫)
  obtain ⟨k, hkS, hkmin⟩ := S.exists_min_image r hSne
  have hk := (Finset.mem_filter.mp hkS).2
  have hdk : 0 < ⟪v, Z k⟫ - ⟪v, Z i⟫ := by linarith
  set t := r k with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hmax k)) hdk.le
  have hin : ∀ x, ⟪u + t • v, x⟫ = ⟪u, x⟫ + t * ⟪v, x⟫ := fun x => by
    rw [inner_add_left, real_inner_smul_left]
  refine ⟨t, k, ht0, hk, ?_, ?_⟩
  · rw [hin, hin]
    have : t * (⟪v, Z k⟫ - ⟪v, Z i⟫) = ⟪u, Z i⟫ - ⟪u, Z k⟫ := by
      rw [ht]; exact div_mul_cancel₀ _ hdk.ne'
    linarith
  · intro m
    rw [hin, hin]
    by_cases hm : ⟪v, Z i⟫ < ⟪v, Z m⟫
    · have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
      have hle : t ≤ r m := hkmin m hmS
      have hdm : 0 < ⟪v, Z m⟫ - ⟪v, Z i⟫ := by linarith
      have := (le_div_iff₀ hdm).mp hle
      linarith
    · push Not at hm
      have := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hm) ht0
      linarith [hmax m]

/-- With `0` inside the hull, a nonzero supporting normal leaves some point strictly below. -/
theorem exists_below (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) {u : Space} {i : ι}
    (hu : u ≠ 0) (hs : Supp Z u i) : 0 < ⟪u, Z i⟫ ∧ ∃ m, ⟪u, Z m⟫ < ⟪u, Z i⟫ := by
  obtain ⟨m₁, h₁⟩ := hpos u hu
  obtain ⟨m₂, h₂⟩ := hpos (-u) (neg_ne_zero.mpr hu)
  rw [inner_neg_left] at h₂
  exact ⟨lt_of_lt_of_le h₁ (hs m₁), m₂, by linarith [hs m₁]⟩

/-- Independence of two supporting normals through `Z i` that are not negative multiples of
each other, phrased through a direction `v ⊥ u₀`: `uᵣ = αᵣ u₀ + βᵣ v` with `β₁ > 0 > β₂`. -/
theorem indep_of_sides (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫) {i : ι}
    {u₀ v : Space} (hv : v ≠ 0) (hvu : ⟪v, u₀⟫ = 0) {α₁ β₁ α₂ β₂ : ℝ} (hβ₁ : 0 < β₁)
    (hβ₂ : β₂ < 0) (hs₁ : Supp Z (α₁ • u₀ + β₁ • v) i) (hs₂ : Supp Z (α₂ • u₀ + β₂ • v) i) :
    ∀ s t : ℝ, s • (α₁ • u₀ + β₁ • v) + t • (α₂ • u₀ + β₂ • v) = 0 → s = 0 ∧ t = 0 := by
  intro s t h
  set u₁ := α₁ • u₀ + β₁ • v
  set u₂ := α₂ • u₀ + β₂ • v
  have hvv : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
  -- the `v`-components
  have hcomp : s * β₁ + t * β₂ = 0 := by
    have := congrArg (fun x => ⟪v, x⟫) h
    simp only [u₁, u₂, inner_add_right, real_inner_smul_right, inner_zero_right,
      hvu, mul_zero, zero_add] at this
    have : (s * β₁ + t * β₂) * ⟪v, v⟫ = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hvv.ne'
  -- if `s, t` have the same strict sign, all points lie on the plane of `u₁`
  have same : ∀ s t : ℝ, 0 < s → 0 < t → s • u₁ + t • u₂ = 0 → False := by
    intro s t hs ht h
    have hu₁ : u₁ ≠ 0 := by
      intro h0
      have := congrArg (fun x => ⟪v, x⟫) h0
      simp only [u₁, inner_add_right, real_inner_smul_right, inner_zero_right,
        hvu, mul_zero, zero_add] at this
      exact (mul_pos hβ₁ hvv).ne' this
    obtain ⟨-, m, hm⟩ := exists_below hpos hu₁ hs₁
    have e := congrArg (fun x => ⟪x, Z m - Z i⟫) h
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, inner_sub_right] at e
    have a₂ := hs₂ m
    nlinarith
  by_cases hs0 : s = 0
  · subst hs0
    have : t * β₂ = 0 := by linarith
    exact ⟨rfl, (mul_eq_zero.mp this).resolve_right hβ₂.ne⟩
  · exfalso
    rcases lt_or_gt_of_ne hs0 with hs' | hs'
    · have ht : t < 0 := by nlinarith
      apply same (-s) (-t) (by linarith) (by linarith)
      rw [neg_smul, neg_smul, ← neg_add, h, neg_zero]
    · have ht : 0 < t := by nlinarith
      exact same s t hs' ht h

/-- **No three points of a face are collinear.** Three distinct points on a plane
`⟪n, ·⟫ = c` with `c > 0` are affinely independent. Holds for unit vectors (`noCol_of_unit`)
and for generic radial rescalings (`RouteAGeneric.noCol_rescale`). -/
def NoCol (Z : ι → Space) : Prop :=
  ∀ (n : Space) (i j k : ι), 0 < ⟪n, Z i⟫ → ⟪n, Z j⟫ = ⟪n, Z i⟫ → ⟪n, Z k⟫ = ⟪n, Z i⟫ →
    Z i ≠ Z j → Z i ≠ Z k → Z j ≠ Z k →
    ∀ α β : ℝ, α • (Z j - Z i) + β • (Z k - Z i) = 0 → α = 0 ∧ β = 0

theorem noCol_of_unit (hZ : ∀ i, ‖Z i‖ = 1) : NoCol Z :=
  fun _ i j k _ _ _ hij hik hjk _ _ h => lin_indep_of_unit (hZ i) (hZ j) (hZ k) hij hik hjk h

variable (hcol : NoCol Z)
include hcol

omit hcol in
/-- **The supporting cone of an edge.** Let `u₁, u₂` support the hull at `Z i` through the
edge `Z i Z j`, with third points `Z k₁` (on the face of `u₁`, strictly below `u₂`) and `Z k₂`
(on the face of `u₂`, strictly below `u₁`). Then every supporting normal through the edge is a
nonnegative combination of `u₁` and `u₂`. -/
theorem edge_cone {i j k₁ k₂ : ι} {u₁ u₂ u : Space} (hij : Z i ≠ Z j) (hs : Supp Z u i)
    (hj₁ : ⟪u₁, Z j⟫ = ⟪u₁, Z i⟫) (hj₂ : ⟪u₂, Z j⟫ = ⟪u₂, Z i⟫) (hj : ⟪u, Z j⟫ = ⟪u, Z i⟫)
    (hk₁ : ⟪u₁, Z k₁⟫ = ⟪u₁, Z i⟫) (hk₂ : ⟪u₂, Z k₂⟫ = ⟪u₂, Z i⟫)
    (hlt₁ : ⟪u₁, Z k₂⟫ < ⟪u₁, Z i⟫) (hlt₂ : ⟪u₂, Z k₁⟫ < ⟪u₂, Z i⟫) :
    (∀ s t : ℝ, s • u₁ + t • u₂ = 0 → s = 0 ∧ t = 0) ∧
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ u = a • u₁ + b • u₂ := by
  have hd : Z j - Z i ≠ 0 := sub_ne_zero.mpr hij.symm
  have perp : ∀ w : Space, ⟪w, Z j⟫ = ⟪w, Z i⟫ → ⟪w, Z j - Z i⟫ = 0 := fun w hw => by
    rw [inner_sub_right, hw, sub_self]
  have hind : ∀ s t : ℝ, s • u₁ + t • u₂ = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    have e₁ := congrArg (fun x => ⟪x, Z k₁ - Z i⟫) h
    have e₂ := congrArg (fun x => ⟪x, Z k₂ - Z i⟫) h
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, inner_sub_right] at e₁ e₂
    have e₁' : t * (⟪u₂, Z k₁⟫ - ⟪u₂, Z i⟫) = 0 := by linear_combination e₁ - s * hk₁
    have e₂' : s * (⟪u₁, Z k₂⟫ - ⟪u₁, Z i⟫) = 0 := by linear_combination e₂ - t * hk₂
    have ht : t = 0 := by
      rcases mul_eq_zero.mp e₁' with h | h
      · exact h
      · exact absurd h (by linarith)
    have hs : s = 0 := by
      rcases mul_eq_zero.mp e₂' with h | h
      · exact h
      · exact absurd h (by linarith)
    exact ⟨hs, ht⟩
  refine ⟨hind, ?_⟩
  obtain ⟨a, b, rfl⟩ := mem_span_of_perp hd (perp _ hj₁) (perp _ hj₂) hind (perp _ hj)
  refine ⟨a, b, ?_, ?_, rfl⟩
  · have := hs k₂
    simp only [inner_add_left, real_inner_smul_left, hk₂] at this
    nlinarith
  · have := hs k₁
    simp only [inner_add_left, real_inner_smul_left, hk₁] at this
    nlinarith

/-- **An edge lies on at most two faces.** In the situation of `edge_cone`, a nonzero
supporting normal through the edge and a third point `Z k` is a positive multiple of `u₁` or
of `u₂`. -/
theorem edge_cone_face {i j k k₁ k₂ : ι} {u₁ u₂ u : Space} (hij : Z i ≠ Z j)
    (hs₁ : Supp Z u₁ i) (hs₂ : Supp Z u₂ i) (hs : Supp Z u i)
    (hj₁ : ⟪u₁, Z j⟫ = ⟪u₁, Z i⟫) (hj₂ : ⟪u₂, Z j⟫ = ⟪u₂, Z i⟫) (hj : ⟪u, Z j⟫ = ⟪u, Z i⟫)
    (hk₁ : ⟪u₁, Z k₁⟫ = ⟪u₁, Z i⟫) (hk₂ : ⟪u₂, Z k₂⟫ = ⟪u₂, Z i⟫)
    (hlt₁ : ⟪u₁, Z k₂⟫ < ⟪u₁, Z i⟫) (hlt₂ : ⟪u₂, Z k₁⟫ < ⟪u₂, Z i⟫)
    (hu : u ≠ 0) (hk : ⟪u, Z k⟫ = ⟪u, Z i⟫) (hki : Z k ≠ Z i) (hkj : Z k ≠ Z j)
    (hp₁ : 0 < ⟪u₁, Z i⟫) :
    (∃ a : ℝ, 0 < a ∧ u = a • u₁) ∨ (∃ b : ℝ, 0 < b ∧ u = b • u₂) := by
  obtain ⟨hind, a, b, ha, hb, rfl⟩ :=
    edge_cone hij hs hj₁ hj₂ hj hk₁ hk₂ hlt₁ hlt₂
  have c₁ := hs₁ k
  have c₂ := hs₂ k
  have e : a * (⟪u₁, Z k⟫ - ⟪u₁, Z i⟫) + b * (⟪u₂, Z k⟫ - ⟪u₂, Z i⟫) = 0 := by
    simp only [inner_add_left, real_inner_smul_left] at hk; linarith
  rcases ha.lt_or_eq with ha' | rfl
  · rcases hb.lt_or_eq with hb' | rfl
    · -- both positive: `Z k` lies on both faces, hence on the line `Z i Z j`
      exfalso
      have f₁ : ⟪u₁, Z k⟫ = ⟪u₁, Z i⟫ := by nlinarith
      have f₂ : ⟪u₂, Z k⟫ = ⟪u₂, Z i⟫ := by nlinarith
      have hd : Z j - Z i ≠ 0 := sub_ne_zero.mpr hij.symm
      obtain ⟨c, hc⟩ := parallel_of_perp (x := Z k - Z i) hind hd
        (by rw [inner_sub_right, hj₁, sub_self]) (by rw [inner_sub_right, hj₂, sub_self])
        (by rw [inner_sub_right, f₁, sub_self]) (by rw [inner_sub_right, f₂, sub_self])
      have := hcol u₁ i j k hp₁ hj₁ f₁ hij (Ne.symm hki) (Ne.symm hkj) c (-1)
        (by rw [hc, neg_one_smul, add_neg_cancel])
      norm_num at this
    · exact Or.inl ⟨a, ha', by simp⟩
  · rcases hb.lt_or_eq with hb' | rfl
    · exact Or.inr ⟨b, hb', by simp⟩
    · exact absurd (by simp) hu

variable (hpos : ∀ v : Space, v ≠ 0 → ∃ m, 0 < ⟪v, Z m⟫)
include hpos

omit hcol in
/-- One side of a strictly exposed edge: rotating `u₀` towards `v` (or, if no point rises in
direction `v`, rotating `v` towards `-u₀`) gives a face `α • u₀ + β • v` with `β > 0`. -/
theorem side_face [Fintype ι] {i j : ι} {u₀ v : Space} (hu₀ : u₀ ≠ 0)
    (hs₀ : Supp Z u₀ i) (hj₀ : ⟪u₀, Z j⟫ = ⟪u₀, Z i⟫)
    (hstrict : ∀ m, ⟪u₀, Z m⟫ = ⟪u₀, Z i⟫ → Z m = Z i ∨ Z m = Z j)
    (hvj : ⟪v, Z j⟫ = ⟪v, Z i⟫) :
    ∃ (α β : ℝ) (k : ι), 0 < β ∧ Z k ≠ Z i ∧ Z k ≠ Z j ∧
      ⟪α • u₀ + β • v, Z k⟫ = ⟪α • u₀ + β • v, Z i⟫ ∧ Supp Z (α • u₀ + β • v) i := by
  have notij : ∀ k, ⟪v, Z i⟫ < ⟪v, Z k⟫ → Z k ≠ Z i ∧ Z k ≠ Z j := fun k hk =>
    ⟨fun h => by rw [h] at hk; exact lt_irrefl _ hk,
     fun h => by rw [h, hvj] at hk; exact lt_irrefl _ hk⟩
  by_cases hr : ∃ m, ⟪v, Z i⟫ < ⟪v, Z m⟫
  · obtain ⟨t, k, ht0, hk, e, hs⟩ := rotate_core_t hs₀ hr
    have ht : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · exfalso
        subst h
        simp only [zero_smul, add_zero] at e
        rcases hstrict k e with h | h
        · exact (notij k hk).1 h
        · exact (notij k hk).2 h
    exact ⟨1, t, k, ht, (notij k hk).1, (notij k hk).2, by rwa [one_smul],
      by rwa [one_smul]⟩
  · push Not at hr
    -- `v` itself supports; rotate it towards `-u₀`
    obtain ⟨-, m₀, hm₀⟩ := exists_below hpos hu₀ hs₀
    have hrise : ∃ m, ⟪-u₀, Z i⟫ < ⟪-u₀, Z m⟫ :=
      ⟨m₀, by rw [inner_neg_left, inner_neg_left]; linarith⟩
    obtain ⟨t, k, -, hk, e, hs⟩ := rotate_core_t (u := v) hr hrise
    have hki : Z k ≠ Z i := fun h => by rw [h] at hk; exact lt_irrefl _ hk
    have hkj : Z k ≠ Z j := fun h => by
      rw [h, inner_neg_left, inner_neg_left, hj₀] at hk; exact lt_irrefl _ hk
    have hform : v + t • -u₀ = (-t) • u₀ + (1 : ℝ) • v := by
      rw [smul_neg, neg_smul, one_smul]; abel
    exact ⟨-t, 1, k, one_pos, hki, hkj, by rwa [← hform], by rwa [← hform]⟩

/-- **A strictly exposed edge lies on two distinct faces** `u₁, u₂`, in the form required by
`edge_cone` and `edge_cone_face`. -/
theorem two_faces [Fintype ι] {i j : ι} {u₀ : Space} (hij : Z i ≠ Z j) (hu₀ : u₀ ≠ 0)
    (hs₀ : Supp Z u₀ i) (hj₀ : ⟪u₀, Z j⟫ = ⟪u₀, Z i⟫)
    (hstrict : ∀ m, ⟪u₀, Z m⟫ = ⟪u₀, Z i⟫ → Z m = Z i ∨ Z m = Z j) :
    ∃ (u₁ u₂ : Space) (k₁ k₂ : ι), Supp Z u₁ i ∧ Supp Z u₂ i ∧
      ⟪u₁, Z j⟫ = ⟪u₁, Z i⟫ ∧ ⟪u₂, Z j⟫ = ⟪u₂, Z i⟫ ∧
      ⟪u₁, Z k₁⟫ = ⟪u₁, Z i⟫ ∧ ⟪u₂, Z k₂⟫ = ⟪u₂, Z i⟫ ∧
      Z k₁ ≠ Z i ∧ Z k₁ ≠ Z j ∧ Z k₂ ≠ Z i ∧ Z k₂ ≠ Z j ∧
      ⟪u₁, Z k₂⟫ < ⟪u₁, Z i⟫ ∧ ⟪u₂, Z k₁⟫ < ⟪u₂, Z i⟫ ∧ 0 < ⟪u₁, Z i⟫ ∧ 0 < ⟪u₂, Z i⟫ := by
  classical
  -- a direction `v ⊥ u₀, Z j − Z i`
  set K := Submodule.span ℝ ({u₀, Z j - Z i} : Set Space) with hK
  have hKtop : K ≠ ⊤ := by
    intro htop
    have h2 : ({u₀, Z j - Z i} : Set Space).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le _ _).trans (by simp)
    have h1 : Module.finrank ℝ K ≤ 2 :=
      (finrank_span_le_card (R := ℝ) ({u₀, Z j - Z i} : Set Space)).trans h2
    rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  have hort : Kᗮ ≠ ⊥ := by rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hort
  have hvu : ⟪v, u₀⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hv
  have hvd : ⟪v, Z j - Z i⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (by simp)) hv
  have hvj : ⟪v, Z j⟫ = ⟪v, Z i⟫ := by rw [inner_sub_right] at hvd; linarith
  have hvj' : ⟪-v, Z j⟫ = ⟪-v, Z i⟫ := by rw [inner_neg_left, inner_neg_left, hvj]
  obtain ⟨α₁, β₁, k₁, hβ₁, hk₁i, hk₁j, e₁, hs₁⟩ :=
    side_face hpos hu₀ hs₀ hj₀ hstrict hvj
  obtain ⟨α₂, β₂', k₂, hβ₂', hk₂i, hk₂j, e₂, hs₂⟩ :=
    side_face hpos hu₀ hs₀ hj₀ hstrict hvj'
  have hform : α₂ • u₀ + β₂' • -v = α₂ • u₀ + (-β₂') • v := by rw [smul_neg, neg_smul]
  rw [hform] at e₂ hs₂
  set u₁ := α₁ • u₀ + β₁ • v
  set u₂ := α₂ • u₀ + (-β₂') • v
  have hind := indep_of_sides hpos hv0 hvu hβ₁ (by linarith : -β₂' < 0) hs₁ hs₂
  have hjr : ∀ (α β : ℝ), ⟪α • u₀ + β • v, Z j⟫ = ⟪α • u₀ + β • v, Z i⟫ := fun α β => by
    simp only [inner_add_left, real_inner_smul_left, hj₀, hvj]
  have hd : Z j - Z i ≠ 0 := sub_ne_zero.mpr hij.symm
  -- a third point on both faces would be on the line `Z i Z j`
  have hu₁ : u₁ ≠ 0 := by
    intro h0; have := hind 1 0 (by simp only [one_smul, zero_smul, add_zero]; exact h0); norm_num at this
  have hp₁ := (exists_below hpos hu₁ hs₁).1
  have off : ∀ k, Z k ≠ Z i → Z k ≠ Z j → ⟪u₁, Z k⟫ = ⟪u₁, Z i⟫ →
      ⟪u₂, Z k⟫ = ⟪u₂, Z i⟫ → False := by
    intro k hki hkj f₁ f₂
    obtain ⟨c, hc⟩ := parallel_of_perp (x := Z k - Z i) hind hd
      (by rw [inner_sub_right, hjr, sub_self]) (by rw [inner_sub_right, hjr, sub_self])
      (by rw [inner_sub_right, f₁, sub_self]) (by rw [inner_sub_right, f₂, sub_self])
    have := hcol u₁ i j k hp₁ (hjr _ _) f₁ hij (Ne.symm hki) (Ne.symm hkj) c (-1)
      (by rw [hc, neg_one_smul, add_neg_cancel])
    norm_num at this
  have hu₂ : u₂ ≠ 0 := by
    intro h0; have := hind 0 1 (by simp only [one_smul, zero_smul, zero_add]; exact h0); norm_num at this
  refine ⟨u₁, u₂, k₁, k₂, hs₁, hs₂, hjr _ _, hjr _ _, e₁, e₂, hk₁i, hk₁j, hk₂i, hk₂j,
    lt_of_le_of_ne (hs₁ k₂) (fun h => off k₂ hk₂i hk₂j h e₂),
    lt_of_le_of_ne (hs₂ k₁) (fun h => off k₁ hk₁i hk₁j e₁ h),
    hp₁, (exists_below hpos hu₂ hs₂).1⟩

end Faces

end RouteAGL
end RSZ
