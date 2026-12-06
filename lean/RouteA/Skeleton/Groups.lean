import RouteA.Skeleton.Rate

/-!
# Route A: charged groups, G4 and Lemma B′ from Lemma R_F

This file makes the combinatorial objects of Theorem A_rate concrete and derives two of the
hypotheses of `routeA_rate` from more primitive ones.

* `S` is a finite set of cone points in a metric space and `q i ∈ ℤ` its charge
  (in the application, `q i = 6 − z_i`).
* `grp S τ x` is the `τ`-group of `x`: the cone points joined to `x` by a chain of cone
  points with consecutive distances `≤ τ`.
* `Q q W = Σ_{i ∈ W} q i` is the integer charge.

Proved here:
* `exists_charged_subgrp`: a union of `τ'`-groups with nonzero charge contains a
  `τ'`-group with nonzero charge.
* `G4`: if `Σ_S q ≥ 12`, then at every threshold some group is charged.
* `dist_le_of_mem_grp`: a `τ`-group with `m` points has radius `≤ m τ`.
* `lemmaBprime`: **Lemma B′** from the conclusion of **Lemma R_F** (`hRF`).
* `routeA_rate_groups`: Theorem A_rate with the abstract hypotheses `hne`, `hcard`, `htop` and
  `hB` replaced by Euler's count `Σ q = 12`, `#S ≤ M` and Lemma R_F.

Status: FORMALIZED for the implications stated. Theorem A_rate stays CONDITIONAL on:
* Lemma R_F (its proof uses the lattice cone metric, the distance comparison and Fiala's
  inequality);
* Chandler's reduction A1;
* gap (v).
-/

namespace RSZ
namespace RouteA

open Filter Real Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {α : Type*} [MetricSpace α]

/-- The `τ`-graph on the cone points `S`. -/
def tauGraph (S : Finset α) (τ : ℝ) : SimpleGraph α where
  Adj x y := x ≠ y ∧ x ∈ S ∧ y ∈ S ∧ dist x y ≤ τ
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [dist_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma tauGraph_adj {S : Finset α} {τ : ℝ} {x y : α} :
    (tauGraph S τ).Adj x y ↔ x ≠ y ∧ x ∈ S ∧ y ∈ S ∧ dist x y ≤ τ := Iff.rfl

/-- The `τ`-group of `x`. -/
noncomputable def grp (S : Finset α) (τ : ℝ) (x : α) : Finset α :=
  S.filter (fun y => (tauGraph S τ).Reachable x y)

/-- Integer charge of a group. -/
def Q (q : α → ℤ) (W : Finset α) : ℤ := ∑ i ∈ W, q i

lemma mem_grp {S : Finset α} {τ : ℝ} {x y : α} :
    y ∈ grp S τ x ↔ y ∈ S ∧ (tauGraph S τ).Reachable x y := by
  simp [grp]

lemma self_mem_grp {S : Finset α} {τ : ℝ} {x : α} (hx : x ∈ S) : x ∈ grp S τ x :=
  mem_grp.2 ⟨hx, SimpleGraph.Reachable.refl x⟩

lemma grp_subset (S : Finset α) (τ : ℝ) (x : α) : grp S τ x ⊆ S := filter_subset _ _

lemma grp_eq_of_mem {S : Finset α} {τ : ℝ} {x y : α} (h : y ∈ grp S τ x) :
    grp S τ y = grp S τ x := by
  ext z
  simp only [mem_grp]
  constructor
  · rintro ⟨hz, hr⟩; exact ⟨hz, (mem_grp.1 h).2.trans hr⟩
  · rintro ⟨hz, hr⟩; exact ⟨hz, (mem_grp.1 h).2.symm.trans hr⟩

lemma tauGraph_mono {S : Finset α} {τ' τ : ℝ} (h : τ' ≤ τ) : tauGraph S τ' ≤ tauGraph S τ :=
  fun _ _ hxy => tauGraph_adj.2
    ⟨(tauGraph_adj.1 hxy).1, (tauGraph_adj.1 hxy).2.1, (tauGraph_adj.1 hxy).2.2.1,
      (tauGraph_adj.1 hxy).2.2.2.trans h⟩

lemma grp_mono {S : Finset α} {τ' τ : ℝ} {x : α} (h : τ' ≤ τ) : grp S τ' x ⊆ grp S τ x := by
  intro y hy
  rw [mem_grp] at hy ⊢
  exact ⟨hy.1, SimpleGraph.Reachable.mono (tauGraph_mono h) hy.2⟩

lemma mem_S_of_reachable {S : Finset α} {τ : ℝ} {x z : α}
    (h : (tauGraph S τ).Reachable x z) (hx : x ∈ S) : z ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (tauGraph_adj.1 h).2.2.1

/-- A union of `τ'`-groups with nonzero charge contains a charged `τ'`-group. -/
lemma exists_charged_subgrp (S : Finset α) (q : α → ℤ) (τ' : ℝ) (W : Finset α)
    (hWS : W ⊆ S) (hclosed : ∀ x ∈ W, grp S τ' x ⊆ W) (hQ : Q q W ≠ 0) :
    ∃ x ∈ W, Q q (grp S τ' x) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  apply hQ
  have key : ∑ G ∈ W.image (grp S τ'), ∑ x ∈ W with grp S τ' x = G, q x = ∑ x ∈ W, q x :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) q
  unfold Q
  rw [← key]
  apply Finset.sum_eq_zero
  intro G hG
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hG
  have hfib : (W.filter fun x => grp S τ' x = grp S τ' y) = grp S τ' y := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hzy⟩
      rw [← hzy]; exact self_mem_grp (hWS hz)
    · intro hz
      exact ⟨hclosed y hy hz, grp_eq_of_mem hz⟩
  rw [hfib]
  exact hcon y hy

/-- **G4.** If the total charge is at least `12`, some `τ`-group is charged. -/
theorem G4 (S : Finset α) (q : α → ℤ) (hq : 12 ≤ ∑ i ∈ S, q i) (τ : ℝ) :
    ∃ x ∈ S, Q q (grp S τ x) ≠ 0 :=
  exists_charged_subgrp S q τ S subset_rfl (fun x _ => grp_subset S τ x)
    (by unfold Q; intro h; rw [h] at hq; norm_num at hq)

lemma dist_le_of_walk {S : Finset α} {τ : ℝ} {u v : α} (p : (tauGraph S τ).Walk u v) :
    dist u v ≤ p.length * τ := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc dist a c ≤ dist a b + dist b c := dist_triangle _ _ _
      _ ≤ τ + p.length * τ := add_le_add (tauGraph_adj.1 h).2.2.2 ih
      _ = (p.length + 1) * τ := by ring

/-- A `τ`-group with `m` points has radius `≤ m τ` about each of its points. -/
lemma dist_le_of_mem_grp {S : Finset α} {τ : ℝ} (hτ : 0 ≤ τ) {x y : α} (hx : x ∈ S)
    (hy : y ∈ grp S τ x) : dist x y ≤ (grp S τ x).card * τ := by
  obtain ⟨-, hr⟩ := mem_grp.1 hy
  obtain ⟨p⟩ := hr
  set p' := p.bypass with hp'
  have hpath : p'.IsPath := p.bypass_isPath
  have hsub : p'.support.toFinset ⊆ grp S τ x := by
    intro z hz
    rw [List.mem_toFinset] at hz
    have hr' : (tauGraph S τ).Reachable x z := ⟨p'.takeUntil z hz⟩
    exact mem_grp.2 ⟨mem_S_of_reachable hr' hx, hr'⟩
  have hcard : p'.support.toFinset.card = p'.length + 1 := by
    rw [List.toFinset_card_of_nodup hpath.support_nodup, SimpleGraph.Walk.length_support]
  have hle : p'.length + 1 ≤ (grp S τ x).card := hcard ▸ Finset.card_le_card hsub
  calc dist x y ≤ p'.length * τ := dist_le_of_walk p'
    _ ≤ (grp S τ x).card * τ := by
        apply mul_le_mul_of_nonneg_right _ hτ
        exact_mod_cast (Nat.le_succ _).trans hle

/-- **Lemma B′** from the conclusion of Lemma R_F.

`hRF` is the output of Lemma R_F together with the failure analysis of its hypotheses
(b′) and (c), which give `M ≥ K/2`: for a charged `τ₁`-group `W′ = grp τ₁ x′` with `< K`
points, either `K ≤ 2M`, or some cone point `y ∉ W′` with `dist x′ y ≤ 21 K τ₁` has a
charged `τ_R`-group (hypothesis (a) fails). Here `τ₁ = τ/(25K)` and `τ_R = τ/(175K²)`. -/
theorem lemmaBprime (S : Finset α) (q : α → ℤ) (M K : ℕ) (hK : 1 ≤ K) (τ : ℝ) (hτ : 0 < τ)
    (hSM : S.card ≤ M) (x : α) (hQ : Q q (grp S τ x) ≠ 0)
    (hRF : ∀ x' ∈ S, (grp S (τ / (25 * K)) x').card < K →
      Q q (grp S (τ / (25 * K)) x') ≠ 0 →
      (K : ℝ) ≤ 2 * M ∨ ∃ y ∈ S, y ∉ grp S (τ / (25 * K)) x' ∧
        dist x' y ≤ 21 * K * (τ / (25 * K)) ∧ Q q (grp S (τ / (175 * K ^ 2)) y) ≠ 0) :
    (K : ℝ) ≤ 2 * M ∨ ∃ W₁ ⊆ grp S τ x, ∃ W₂ ⊆ grp S τ x, Disjoint W₁ W₂ ∧
      (∃ x₁ ∈ S, W₁ = grp S (τ / (25 * K)) x₁ ∧ Q q W₁ ≠ 0) ∧
      (∃ x₂ ∈ S, W₂ = grp S (τ / (175 * K ^ 2)) x₂ ∧ Q q W₂ ≠ 0) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  set τ₁ := τ / (25 * K) with hτ₁def
  set τR := τ / (175 * K ^ 2) with hτRdef
  have hτ₁pos : 0 < τ₁ := by positivity
  have hτRpos : 0 < τR := by positivity
  have hτ₁le : τ₁ ≤ τ := by
    rw [hτ₁def, div_le_iff₀ (by positivity)]; nlinarith
  have hτR1 : τR ≤ τ₁ := by
    rw [hτRdef, hτ₁def, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hK1 hτ.le]
  have hcardM : ∀ W ⊆ S, K ≤ W.card → (K : ℝ) ≤ 2 * M := by
    intro W hW hKW
    have : K ≤ M := hKW.trans ((Finset.card_le_card hW).trans hSM)
    have : (K : ℝ) ≤ M := by exact_mod_cast this
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  -- x ∈ S, since the charge of grp S τ x is nonzero
  have hxS : x ∈ S := by
    by_contra hxS
    apply hQ
    have : grp S τ x = ∅ := by
      ext z
      simp only [mem_grp, Finset.notMem_empty, iff_false, not_and]
      intro hz hr
      exact hxS (mem_S_of_reachable hr.symm hz)
    rw [this]; rfl
  by_cases hW : K ≤ (grp S τ x).card
  · exact Or.inl (hcardM _ (grp_subset S τ x) hW)
  rw [not_le] at hW
  -- a charged τ₁-subgroup
  obtain ⟨x', hx'W, hQ'⟩ := exists_charged_subgrp S q τ₁ (grp S τ x) (grp_subset S τ x)
    (fun y hy => (grp_mono hτ₁le).trans (grp_eq_of_mem hy).le) hQ
  have hx'S : x' ∈ S := grp_subset S τ x hx'W
  have hW'sub : grp S τ₁ x' ⊆ grp S τ x := (grp_mono hτ₁le).trans (grp_eq_of_mem hx'W).le
  have hcard' : (grp S τ₁ x').card < K := lt_of_le_of_lt (Finset.card_le_card hW'sub) hW
  rcases hRF x' hx'S hcard' hQ' with h | ⟨y, hyS, hyW', hdist, hQ''⟩
  · exact Or.inl h
  by_cases hW'' : K ≤ (grp S τR y).card
  · exact Or.inl (hcardM _ (grp_subset S τR y) hW'')
  rw [not_le] at hW''
  right
  refine ⟨grp S τ₁ x', hW'sub, grp S τR y, ?_, ?_, ⟨x', hx'S, rfl, hQ'⟩, ⟨y, hyS, rfl, hQ''⟩⟩
  · -- W″ ⊆ W: every point of W″ is within τ of x′
    intro z hz
    have hzS : z ∈ S := grp_subset S τR y hz
    have h1 : dist y z ≤ (grp S τR y).card * τR := dist_le_of_mem_grp hτRpos.le hyS hz
    have h2 : ((grp S τR y).card : ℝ) ≤ K := by exact_mod_cast hW''.le
    have h3 : dist y z ≤ K * τR :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hτRpos.le)
    have h4 : 21 * K * τ₁ + K * τR ≤ τ := by
      have e1 : 21 * K * τ₁ = 21 / 25 * τ := by rw [hτ₁def]; field_simp
      have e2 : K * τR = τ / (175 * K) := by rw [hτRdef]; field_simp; try ring
      have e3 : τ / (175 * K) ≤ τ / 175 := by
        apply div_le_div_of_nonneg_left hτ.le (by norm_num); nlinarith
      rw [e1, e2]; nlinarith
    have hxz : dist x' z ≤ τ :=
      (dist_triangle x' y z).trans (by linarith)
    have hreach : (tauGraph S τ).Reachable x' z := by
      by_cases hxz' : x' = z
      · rw [hxz']
      · exact SimpleGraph.Adj.reachable (tauGraph_adj.2 ⟨hxz', hx'S, hzS, hxz⟩)
    rw [← grp_eq_of_mem hx'W]
    exact mem_grp.2 ⟨hzS, hreach⟩
  · -- W′ and W″ are disjoint
    rw [Finset.disjoint_left]
    intro z hz' hz''
    have hzy : z ∈ grp S τ₁ y := grp_mono hτR1 hz''
    have e1 : grp S τ₁ z = grp S τ₁ y := grp_eq_of_mem hzy
    have e2 : grp S τ₁ z = grp S τ₁ x' := grp_eq_of_mem hz'
    apply hyW'
    rw [← e2, e1]
    exact self_mem_grp hyS

/-- **Theorem A_rate, group form, any floor constant `c > 0`.** The hypotheses of `routeA_rate` on charged groups are
replaced by:
* Euler's count `Σ_{i ∈ S_N} q_N i = 12`;
* `#S_N ≤ M_N` (cone points are bad cells);
* Lemma R_F (`hRF`) at every threshold `τ ∈ [c·K·ρ_N, 1/100]` with `K = Kpar N`.
-/
theorem routeA_rate_groupsC (c : ℝ) (hc : 0 < c) (S : ℕ → Finset α) (q : ℕ → α → ℤ) (Nbox : ℕ → ℝ)
    (M : ℕ → ℕ) (η₁ : ℝ) (hη : 0 < η₁)
    (hq : ∀ᶠ N : ℕ in atTop, 12 ≤ ∑ i ∈ S N, q N i)
    (hSM : ∀ᶠ N : ℕ in atTop, (S N).card ≤ M N)
    (hRF : ∀ᶠ N : ℕ in atTop, ∀ τ, tauFloorC c N ≤ τ → τ ≤ 1 / 100 →
      ∀ x' ∈ S N, (grp (S N) (τ / (25 * Kpar N)) x').card < Kpar N →
      Q (q N) (grp (S N) (τ / (25 * Kpar N)) x') ≠ 0 →
      (Kpar N : ℝ) ≤ 2 * M N ∨ ∃ y ∈ S N, y ∉ grp (S N) (τ / (25 * Kpar N)) x' ∧
        dist x' y ≤ 21 * Kpar N * (τ / (25 * Kpar N)) ∧
        Q (q N) (grp (S N) (τ / (175 * (Kpar N : ℝ) ^ 2)) y) ≠ 0)
    (hgap : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ 13 * Nbox N)
    (hA1 : ∀ᶠ N : ℕ in atTop, η₁ / 4 * (Nbox N - 12) - 24089534 / 10 ≤ Vstar N - AN N) :
    Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop := by
  let charged : ℕ → Finset α → ℝ → Prop := fun N W τ =>
    ∃ x ∈ S N, W = grp (S N) τ x ∧ Q (q N) W ≠ 0
  refine routeA_rateC c hc Nbox M η₁ hη charged ?_ ?_ ?_ ?_ hgap hA1
  · exact Eventually.of_forall fun N W τ ⟨x, hx, hW, _⟩ => ⟨x, hW ▸ self_mem_grp hx⟩
  · filter_upwards [hSM] with N hN
    rintro W τ ⟨x, _, rfl, _⟩
    exact (Finset.card_le_card (grp_subset _ _ _)).trans hN
  · filter_upwards [hq] with N hN
    obtain ⟨x, hx, hQx⟩ := G4 (S N) (q N) hN (1 / 100)
    exact ⟨_, x, hx, rfl, hQx⟩
  · filter_upwards [hSM, hRF, eventually_depth_boundC c hc] with N hSMN hRFN hdep
    rintro W τ ⟨x, hx, rfl, hQx⟩ h1 h2
    have hτpos : 0 < τ := lt_of_lt_of_le hdep.1 h1
    have hK : 1 ≤ Kpar N := by
      have h := (Kpar_bounds N).1
      have : (1 : ℝ) ≤ Kpar N :=
        le_trans (Real.one_le_exp (by positivity)) h
      exact_mod_cast this
    have hK1 : (1 : ℝ) ≤ Kpar N := by exact_mod_cast hK
    rcases lemmaBprime (S N) (q N) (M N) (Kpar N) hK τ hτpos hSMN x hQx
        (hRFN τ h1 h2) with h | ⟨W₁, hW₁, W₂, hW₂, hd, ⟨x₁, hx₁, rfl, hQ₁⟩,
          ⟨x₂, hx₂, rfl, hQ₂⟩⟩
    · exact Or.inl h
    right
    have hL : ratioL N = 175 * (Kpar N : ℝ) ^ 2 := rfl
    refine ⟨_, hW₁, _, hW₂, hd, ⟨τ / (25 * Kpar N), ?_, ?_, x₁, hx₁, rfl, hQ₁⟩,
      ⟨τ / (175 * (Kpar N : ℝ) ^ 2), ?_, ?_, x₂, hx₂, rfl, hQ₂⟩⟩
    · rw [hL, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hK1 hτpos.le]
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [hL]
    · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- **Theorem A_rate, group form** (floor `250 K ρ_N`). -/
theorem routeA_rate_groups (S : ℕ → Finset α) (q : ℕ → α → ℤ) (Nbox : ℕ → ℝ)
    (M : ℕ → ℕ) (η₁ : ℝ) (hη : 0 < η₁)
    (hq : ∀ᶠ N : ℕ in atTop, 12 ≤ ∑ i ∈ S N, q N i)
    (hSM : ∀ᶠ N : ℕ in atTop, (S N).card ≤ M N)
    (hRF : ∀ᶠ N : ℕ in atTop, ∀ τ, tauFloor N ≤ τ → τ ≤ 1 / 100 →
      ∀ x' ∈ S N, (grp (S N) (τ / (25 * Kpar N)) x').card < Kpar N →
      Q (q N) (grp (S N) (τ / (25 * Kpar N)) x') ≠ 0 →
      (Kpar N : ℝ) ≤ 2 * M N ∨ ∃ y ∈ S N, y ∉ grp (S N) (τ / (25 * Kpar N)) x' ∧
        dist x' y ≤ 21 * Kpar N * (τ / (25 * Kpar N)) ∧
        Q (q N) (grp (S N) (τ / (175 * (Kpar N : ℝ) ^ 2)) y) ≠ 0)
    (hgap : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ 13 * Nbox N)
    (hA1 : ∀ᶠ N : ℕ in atTop, η₁ / 4 * (Nbox N - 12) - 24089534 / 10 ≤ Vstar N - AN N) :
    Tendsto (fun N : ℕ => (Vstar N - AN N) / Real.log N) atTop atTop :=
  routeA_rate_groupsC 250 (by norm_num) S q Nbox M η₁ hη hq hSM hRF hgap hA1

/-- **Corollary (group form).** Under the hypotheses of `routeA_rate_groups` and the
Bétermin–Sandier bound `V*_N ≤ A_N + o(N)`, the Rakhmanov–Saff–Zhou conjecture (α = 0)
is false. -/
theorem routeA_groups_refutes_RSZ (S : ℕ → Finset α) (q : ℕ → α → ℤ) (Nbox : ℕ → ℝ)
    (M : ℕ → ℕ) (η₁ : ℝ) (hη : 0 < η₁)
    (hq : ∀ᶠ N : ℕ in atTop, 12 ≤ ∑ i ∈ S N, q N i)
    (hSM : ∀ᶠ N : ℕ in atTop, (S N).card ≤ M N)
    (hRF : ∀ᶠ N : ℕ in atTop, ∀ τ, tauFloor N ≤ τ → τ ≤ 1 / 100 →
      ∀ x' ∈ S N, (grp (S N) (τ / (25 * Kpar N)) x').card < Kpar N →
      Q (q N) (grp (S N) (τ / (25 * Kpar N)) x') ≠ 0 →
      (Kpar N : ℝ) ≤ 2 * M N ∨ ∃ y ∈ S N, y ∉ grp (S N) (τ / (25 * Kpar N)) x' ∧
        dist x' y ≤ 21 * Kpar N * (τ / (25 * Kpar N)) ∧
        Q (q N) (grp (S N) (τ / (175 * (Kpar N : ℝ) ^ 2)) y) ≠ 0)
    (hgap : ∀ᶠ N : ℕ in atTop, (M N : ℝ) ≤ 13 * Nbox N)
    (hA1 : ∀ᶠ N : ℕ in atTop, η₁ / 4 * (Nbox N - 12) - 24089534 / 10 ≤ Vstar N - AN N)
    (hBS : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, Vstar N - AN N ≤ ε * N) :
    ¬ RSZConjecture :=
  not_RSZ_of_tendsto hBS (routeA_rate_groups S q Nbox M η₁ hη hq hSM hRF hgap hA1)

end RouteA
end RSZ
