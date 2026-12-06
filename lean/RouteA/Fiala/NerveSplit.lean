import Mathlib
import RouteA.Fiala.Nerve

/-!
# Route A, item 8, brick (h2a): splitting a nerve sum by groups

The global family of pieces is indexed by `α × κ` (triangle, piece). The nerve sum
`χN K = Σ_{J ≠ ∅} (−1)^{|J|+1} [⋂_J K ≠ ∅]` is grouped by the set `S = J.image Prod.fst` of
triangles used by `J`, giving `χN K = Σ_S Φ(S)`. This file holds the purely combinatorial
facts about the group sums `Φ(S)`:

* `chiN_eq_sum_Phi` : `χN K = Σ_S Φ(S)`.
* `Phi_single` : `Φ({a}) = χN(K(a, ·))`.
* `Phi_pair` : `Φ({a, b}) = χN(K(a, ·) ⊔ K(b, ·)) − χN(K(a, ·)) − χN(K(b, ·))`.
* `Phi_restrict` : for `|S| ≥ 2`, `Φ(S)` only sees the members cut down to any `D` that
  contains all intersections of members from different triangles of `S`.
* `sum_Phi_point` : if all members over `A` lie in one point and every `a ∈ A` has a nonempty
  member, then `Σ_{S ⊆ A, |S| ≥ 2, S ∉ 𝒜} Φ(S) = 1 − |A| + |𝒜|` for any set `𝒜` of pairs.
-/

namespace RSZ
namespace RouteAGL

open Set

set_option linter.unusedSectionVars false

section Split

variable {α κ X : Type*} [Fintype α] [Fintype κ] [DecidableEq α] [DecidableEq κ]

open Classical in
/-- The term of `J` in the nerve sum. -/
noncomputable def epsN {ι : Type*} (K : ι → Set X) (J : Finset ι) : ℤ :=
  (-1) ^ (J.card + 1) * (if (interJ K J).Nonempty then 1 else 0)

/-- The nerve sum restricted to the members indexed by `F`. -/
noncomputable def chiF {ι : Type*} (K : ι → Set X) (F : Finset ι) : ℤ :=
  ∑ J ∈ F.powerset.filter Finset.Nonempty, epsN K J

/-- The group sum: all `J` that use exactly the triangles `S`. -/
noncomputable def PhiN (K : α × κ → Set X) (S : Finset α) : ℤ :=
  ∑ J ∈ (Finset.univ : Finset (Finset (α × κ))).filter
    (fun J => J.Nonempty ∧ J.image Prod.fst = S), epsN K J

theorem epsN_map {ι ι' : Type*} (K : ι → Set X) (e : ι' ↪ ι) (J : Finset ι') :
    epsN K (J.map e) = epsN (K ∘ e) J := by
  classical
  have h : interJ K (J.map e) = interJ (K ∘ e) J := by
    ext x
    simp [interJ]
  simp only [epsN, Finset.card_map, h]

theorem chiF_map {ι ι' : Type*} [Fintype ι'] (K : ι → Set X) (e : ι' ↪ ι) :
    chiF K (Finset.univ.map e) = chiN (K ∘ e) := by
  classical
  unfold chiF chiN
  symm
  refine Finset.sum_nbij' (fun J => J.map e) (fun J => J.preimage e e.injective.injOn)
    ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.map_subset_map.mpr (Finset.subset_univ _), hJ.map⟩
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨x, hx⟩ := hJ.2
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp (hJ.1 hx)
    exact ⟨y, by simpa using hx⟩
  · intro J _
    ext y
    simp
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    ext x
    simp only [Finset.mem_map, Finset.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp (hJ.1 hx)
      exact ⟨y, hx, rfl⟩
  · intro J _
    exact (epsN_map K e J).symm

theorem chiN_eq_chiF_univ {ι : Type*} [Fintype ι] (K : ι → Set X) :
    chiN K = chiF K Finset.univ := by
  classical
  have := chiF_map K (Function.Embedding.refl ι)
  rw [Finset.map_refl] at this
  rw [this]
  rfl

theorem PhiN_empty (K : α × κ → Set X) : PhiN K ∅ = 0 := by
  unfold PhiN
  refine Finset.sum_eq_zero fun J hJ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
  exact absurd hJ.2 (hJ.1.image _).ne_empty

/-- **Grouping** over full fibers: `chiF K (A × κ) = Σ_{S ⊆ A} Φ(S)`. -/
theorem chiF_eq_sum_Phi (K : α × κ → Set X) (A : Finset α) :
    chiF K (A ×ˢ Finset.univ) = ∑ S ∈ A.powerset, PhiN K S := by
  classical
  unfold chiF PhiN
  rw [← Finset.sum_fiberwise_of_maps_to (s := (A ×ˢ Finset.univ).powerset.filter Finset.Nonempty)
    (t := A.powerset) (g := fun J => J.image Prod.fst)]
  · refine Finset.sum_congr rfl fun S hS => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun p hp => ?_, h1⟩, h2⟩
      have : p.1 ∈ S := h2 ▸ Finset.mem_image_of_mem _ hp
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mp hS this, Finset.mem_univ _⟩
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (hJ.1 hp)).1

theorem chiN_eq_sum_Phi (K : α × κ → Set X) :
    chiN K = ∑ S ∈ (Finset.univ : Finset α).powerset, PhiN K S := by
  rw [chiN_eq_chiF_univ, ← chiF_eq_sum_Phi, Finset.univ_product_univ]

/-- The members of the triangle `a`. -/
def fibK (K : α × κ → Set X) (a : α) : κ → Set X := fun k => K (a, k)

theorem chiF_single (K : α × κ → Set X) (a : α) :
    chiF K ({a} ×ˢ Finset.univ) = chiN (fibK K a) := by
  have e : ({a} ×ˢ Finset.univ : Finset (α × κ)) =
      Finset.univ.map ⟨fun k => (a, k), fun k k' h => by simpa using h⟩ := by
    ext p
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true,
      Finset.mem_map, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro h
      exact ⟨p.2, by rw [← h]⟩
    · rintro ⟨k, rfl⟩
      rfl
  rw [e, chiF_map]
  rfl

theorem Phi_single (K : α × κ → Set X) (a : α) : PhiN K {a} = chiN (fibK K a) := by
  rw [← chiF_single, chiF_eq_sum_Phi, show ({a} : Finset α) = insert a ∅ from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty a), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton, PhiN_empty, zero_add]

theorem chiF_pair (K : α × κ → Set X) {a b : α} (hab : a ≠ b) :
    chiF K ({a, b} ×ˢ Finset.univ) = chiN (Sum.elim (fibK K a) (fibK K b)) := by
  set e : κ ⊕ κ ↪ α × κ := ⟨Sum.elim (fun k => (a, k)) (fun k => (b, k)), by
    rintro (k | k) (k' | k') h <;> simp_all⟩ with he
  have e' : ({a, b} ×ˢ Finset.univ : Finset (α × κ)) = Finset.univ.map e := by
    ext p
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      and_true, Finset.mem_map, true_and, he, Function.Embedding.coeFn_mk]
    constructor
    · rintro (h | h)
      · exact ⟨Sum.inl p.2, by rw [Sum.elim_inl, ← h]⟩
      · exact ⟨Sum.inr p.2, by rw [Sum.elim_inr, ← h]⟩
    · rintro ⟨k | k, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [e', chiF_map]
  congr 1
  ext (k | k) <;> rfl

/-- **Pairs**: the mixed term of two triangles. -/
theorem Phi_pair (K : α × κ → Set X) {a b : α} (hab : a ≠ b) :
    PhiN K {a, b} = chiN (Sum.elim (fibK K a) (fibK K b)) - chiN (fibK K a) -
      chiN (fibK K b) := by
  rw [← chiF_pair K hab, chiF_eq_sum_Phi, ← Phi_single, ← Phi_single,
    show ({a, b} : Finset α) = insert a (insert b ∅) from rfl,
    Finset.sum_powerset_insert (by simpa using hab),
    Finset.sum_powerset_insert (Finset.notMem_empty b), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_powerset_insert (Finset.notMem_empty b),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton, PhiN_empty]
  have e1 : (insert a ∅ : Finset α) = {a} := rfl
  have e2 : (insert b ∅ : Finset α) = {b} := rfl
  rw [e1, e2]
  ring

/-- **Restriction**: for `|S| ≥ 2`, the group sum `Φ(S)` only sees the members cut down to a
set `D` containing all intersections of members of different triangles of `S`. -/
theorem Phi_restrict (K : α × κ → Set X) {S : Finset α} (hS : 2 ≤ S.card) {D : Set X}
    (hD : ∀ i j : α × κ, i.1 ∈ S → j.1 ∈ S → i.1 ≠ j.1 → K i ∩ K j ⊆ D) :
    PhiN K S = PhiN (fun i => K i ∩ D) S := by
  unfold PhiN
  refine Finset.sum_congr rfl fun J hJ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
  obtain ⟨hJne, hJS⟩ := hJ
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rw [← hJS] at ha hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  have hsub : interJ K J ⊆ D := by
    intro x hx
    simp only [interJ, mem_iInter] at hx
    have hi1 : i.1 ∈ S := hJS ▸ Finset.mem_image_of_mem _ hi
    have hj1 : j.1 ∈ S := hJS ▸ Finset.mem_image_of_mem _ hj
    exact hD i j hi1 hj1 hab ⟨hx i hi, hx j hj⟩
  have heq : interJ (fun i => K i ∩ D) J = interJ K J := by
    ext x
    simp only [interJ, mem_iInter, mem_inter_iff]
    constructor
    · intro h k hk
      exact (h k hk).1
    · intro h k hk
      exact ⟨h k hk, hsub (by simp only [interJ, mem_iInter]; exact h)⟩
  unfold epsN
  congr 2
  exact propext (by rw [heq])

/-- **Restriction, set form**: if every `J` using exactly `S` has its common part in `D`, then
`Φ(S)` is unchanged by cutting all members down to `D`. -/
theorem Phi_restrictJ (K : α × κ → Set X) {S : Finset α} {D : Set X}
    (hD : ∀ J : Finset (α × κ), J.Nonempty → J.image Prod.fst = S → interJ K J ⊆ D) :
    PhiN K S = PhiN (fun i => K i ∩ D) S := by
  unfold PhiN
  refine Finset.sum_congr rfl fun J hJ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
  have hsub := hD J hJ.1 hJ.2
  have heq : interJ (fun i => K i ∩ D) J = interJ K J := by
    ext x
    simp only [interJ, mem_iInter, mem_inter_iff]
    constructor
    · intro h k hk
      exact (h k hk).1
    · intro h k hk
      exact ⟨h k hk, hsub (by simp only [interJ, mem_iInter]; exact h)⟩
  unfold epsN
  congr 2
  exact propext (by rw [heq])

/-- `Φ(S) = 0` when no `J` using exactly `S` has a common point. -/
theorem Phi_eq_zero (K : α × κ → Set X) {S : Finset α}
    (h : ∀ J : Finset (α × κ), J.Nonempty → J.image Prod.fst = S → interJ K J = ∅) :
    PhiN K S = 0 := by
  unfold PhiN
  refine Finset.sum_eq_zero fun J hJ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
  simp [epsN, h J hJ.1 hJ.2]

/-- `chiF` over a finset equals `χN` of the subfamily. -/
theorem chiF_eq_chiN_subtype {ι : Type*} (K : ι → Set X) (F : Finset ι) :
    chiF K F = chiN (fun p : F => K p) := by
  classical
  have := chiF_map K (Function.Embedding.subtype (· ∈ F))
  rw [Finset.univ_eq_attach, Finset.attach_map_val] at this
  exact this

/-- **Vertex stars.** If all members over `A` lie in `{x₀}` and each `a ∈ A` has a nonempty
member, then for any set `𝒜` of pairs in `A`,
`Σ_{S ⊆ A, |S| ≥ 2, S ∉ 𝒜} Φ(S) = 1 − |A| + |𝒜|`. -/
theorem sum_Phi_point (K : α × κ → Set X) {A : Finset α} (hA : A.Nonempty) {x₀ : X}
    (hK : ∀ i : α × κ, i.1 ∈ A → K i ⊆ {x₀}) (hne : ∀ a ∈ A, ∃ k, (K (a, k)).Nonempty)
    {𝒜 : Finset (Finset α)} (h𝒜 : ∀ S ∈ 𝒜, S ⊆ A ∧ S.card = 2) :
    ∑ S ∈ A.powerset.filter (fun S => 2 ≤ S.card ∧ S ∉ 𝒜), PhiN K S =
      1 - A.card + 𝒜.card := by
  classical
  have htot : ∑ S ∈ A.powerset, PhiN K S = 1 := by
    rw [← chiF_eq_sum_Phi, chiF_eq_chiN_subtype, chiN_point _ x₀]
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨k, hk⟩ := hne a ha
      rw [if_pos ⟨⟨(a, k), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩⟩, hk⟩]
    · intro p
      exact hK p.1 (Finset.mem_product.mp p.2).1
  have hsingle : ∀ a ∈ A, PhiN K {a} = 1 := by
    intro a ha
    rw [Phi_single, chiN_point (fibK K a) x₀ fun k => hK (a, k) ha,
      if_pos (show ∃ k, (fibK K a k).Nonempty from hne a ha)]
  have hpair : ∀ S ∈ 𝒜, PhiN K S = -1 := by
    intro S hS
    obtain ⟨hSA, hS2⟩ := h𝒜 S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2
    have ha : a ∈ A := hSA (by simp)
    have hb : b ∈ A := hSA (by simp)
    rw [Phi_pair K hab, chiN_point (fibK K a) x₀ fun k => hK (a, k) ha,
      if_pos (show ∃ k, (fibK K a k).Nonempty from hne a ha),
      chiN_point (fibK K b) x₀ fun k => hK (b, k) hb,
      if_pos (show ∃ k, (fibK K b k).Nonempty from hne b hb), chiN_point _ x₀]
    · obtain ⟨k, hk⟩ := hne a ha
      rw [if_pos ⟨Sum.inl k, hk⟩]
      norm_num
    · rintro (k | k)
      · exact hK (a, k) ha
      · exact hK (b, k) hb
  -- split the powerset into card 0, card 1, 𝒜, and the rest
  have hsplit : ∑ S ∈ A.powerset, PhiN K S =
      ∑ S ∈ A.powerset.filter (fun S => S.card < 2), PhiN K S +
      ∑ S ∈ 𝒜, PhiN K S +
      ∑ S ∈ A.powerset.filter (fun S => 2 ≤ S.card ∧ S ∉ 𝒜), PhiN K S := by
    rw [← Finset.sum_filter_add_sum_filter_not A.powerset (fun S => S.card < 2), add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (A.powerset.filter fun S => ¬S.card < 2)
      (fun S => S ∈ 𝒜)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, not_lt]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        exact ⟨⟨(h𝒜 S h).1, (h𝒜 S h).2.ge⟩, h⟩
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, not_lt]
      tauto
  have hsmall : ∑ S ∈ A.powerset.filter (fun S => S.card < 2), PhiN K S = A.card := by
    have : A.powerset.filter (fun S => S.card < 2) = insert ∅ (A.image fun a => {a}) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hSA, hS⟩
        interval_cases h : S.card
        · exact Or.inl (Finset.card_eq_zero.mp h)
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
          exact Or.inr ⟨a, hSA (Finset.mem_singleton_self a), rfl⟩
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · simp
        · simp [ha]
    rw [this, Finset.sum_insert (by simp), PhiN_empty, zero_add,
      Finset.sum_image (fun a _ b _ h => Finset.singleton_inj.mp h),
      Finset.sum_congr rfl hsingle]
    simp
  rw [Finset.sum_congr rfl hpair] at hsplit
  rw [htot, hsmall] at hsplit
  simp only [Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one] at hsplit
  linarith

end Split

end RouteAGL
end RSZ
