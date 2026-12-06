import Mathlib

/-!
# Route A, item 8, milestone M6 (topology core): nerve Euler characteristic ≤ components

Jordan or Hopf").

For a finite family `K` of sets, the *nerve Euler characteristic* is
`χN K = Σ_{∅ ≠ J} (−1)^{|J|+1} [⋂_{i∈J} K i ≠ ∅]`, and `b0 K` is the number of connected
components of the intersection graph on the nonempty members. Main results:

* `card_le_quot_add`: for a multigraph, `#vertices ≤ #components + #edges`.
* `b0P_step`: the combinatorial heart of the slice induction (a bipartite multigraph count).
* `chiN_slice`: slice formula `χN K = Σ_{t ∈ E} (χN(K ∩ {h = t}) − χN(K ∩ {h = t + ε}))`
  when every nonempty intersection has height image `[lo, hi]` with `lo, hi ∈ E`.
* `chiN_point`: for families inside one point, `χN = [some member is nonempty]`.
* `chiN_eq_b0_real` (1D lemma): for compact convex subsets of `ℝ`, `χN = b0`.
* `chiN_le_b0_plane`: for compact convex subsets of `ℂ`, `χN ≤ b0`.

Only slices and finite combinatorics are used: no Jordan curve theorem, no homology.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set

section Graph

/-- **Components versus edges.** For a multigraph on a finite vertex type with edge set `S`,
`#V ≤ #components + #S`. -/
theorem card_le_quot_add {V Ed : Type*} [Finite V] (ends : Ed → V × V) (S : Finset Ed) :
    Nat.card V ≤ Nat.card (Quot fun v w : V => ∃ e ∈ S, ends e = (v, w)) + S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hb : Function.Bijective
        (Quot.mk fun v w : V => ∃ e ∈ (∅ : Finset Ed), ends e = (v, w)) := by
      refine ⟨fun v w h => ?_, Quot.mk_surjective⟩
      have hE := Quot.eqvGen_exact h
      clear h
      induction hE with
      | rel x y hxy => obtain ⟨e, he, -⟩ := hxy; simp at he
      | refl => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    rw [← Nat.card_eq_of_bijective _ hb]
    simp
  | insert e S he ih =>
    set r : V → V → Prop := fun v w => ∃ e ∈ S, ends e = (v, w) with hr
    set r' : V → V → Prop := fun v w => ∃ e' ∈ insert e S, ends e' = (v, w) with hr'
    have hrr : ∀ v w, r v w → r' v w := fun v w ⟨e', he', h⟩ =>
      ⟨e', Finset.mem_insert_of_mem he', h⟩
    let π : Quot r → Quot r' := Quot.map id hrr
    let a := (ends e).1
    let b := (ends e).2
    let c : Quot r → Quot r := fun x => if x = Quot.mk r b then Quot.mk r a else x
    have hca : c (Quot.mk r a) = Quot.mk r a := by
      simp only [c]; split_ifs with h
      · rfl
      · rfl
    have hcb : c (Quot.mk r b) = Quot.mk r a := if_pos rfl
    have hc : ∀ v w, Quot.mk r' v = Quot.mk r' w → c (Quot.mk r v) = c (Quot.mk r w) := by
      intro v w h
      have hE := Quot.eqvGen_exact h
      clear h
      induction hE with
      | rel x y hxy =>
        obtain ⟨e', he', h'⟩ := hxy
        rcases Finset.mem_insert.1 he' with rfl | hS
        · have hx : x = a := by simp [a, h']
          have hy : y = b := by simp [b, h']
          rw [hx, hy, hca, hcb]
        · rw [Quot.sound ⟨e', hS, h'⟩]
      | refl => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    have hπ : ∀ x y, π x = π y → c x = c y := by
      intro x y
      induction x using Quot.ind
      induction y using Quot.ind
      exact hc _ _
    let ψ : Quot r → Option (Quot r') := fun x => if x = Quot.mk r b then none else some (π x)
    have hψ : Function.Injective ψ := by
      intro x y h
      simp only [ψ] at h
      split_ifs at h with hx hy hy
      · rw [hx, hy]
      · have := hπ x y (Option.some.inj h)
        simpa [c, hx, hy] using this
    have h1 := Nat.card_le_card_of_injective ψ hψ
    rw [Finite.card_option] at h1
    rw [Finset.card_insert_of_notMem he]
    omega

/-- Number of connected components of a pattern `P` (an intersection pattern), counted on the
indices with `P i i`. -/
def b0P {ι : Type*} (P : ι → ι → Prop) : ℕ := Nat.card (Quot fun a b : {i // P i i} => P a b)

/-- **The slice step, combinatorially.** `PA`: slice at level `t`; `PC`: slice just above;
`PB`: the part above `t`; `PG`: the part at or above `t`. Then
`b0(A) + b0(B) ≤ b0(G) + b0(C)`: the components of `A ⊔ B`, joined by the edges `C`, form a
multigraph whose components are images of the components of `G`. -/
theorem b0P_step {ι : Type*} [Finite ι] (PA PB PC PG : ι → ι → Prop)
    (h1 : ∀ i j, PC i j → PA i j) (h2 : ∀ i j, PC i j → PB i j)
    (h3 : ∀ i j, PG i j → ¬PA i j → PB i j) (h4 : ∀ i, PA i i → PB i i → PC i i)
    (h5A : ∀ i, PA i i → PG i i) (h5B : ∀ i, PB i i → PG i i)
    (hA : ∀ i j, PA i j → PA i i ∧ PA j j) (hB : ∀ i j, PB i j → PB i i ∧ PB j j) :
    b0P PA + b0P PB ≤ b0P PG + b0P PC := by
  classical
  set rA : {i // PA i i} → {i // PA i i} → Prop := fun a b => PA a b
  set rB : {i // PB i i} → {i // PB i i} → Prop := fun a b => PB a b
  set rC : {i // PC i i} → {i // PC i i} → Prop := fun a b => PC a b
  set rG : {i // PG i i} → {i // PG i i} → Prop := fun a b => PG a b
  let mA : {i // PC i i} → {i // PA i i} := fun i => ⟨i, h1 _ _ i.2⟩
  let mB : {i // PC i i} → {i // PB i i} := fun i => ⟨i, h2 _ _ i.2⟩
  let πA : Quot rC → Quot rA := Quot.map mA fun a b h => h1 _ _ h
  let πB : Quot rC → Quot rB := Quot.map mB fun a b h => h2 _ _ h
  haveI : Fintype (Quot rC) := Fintype.ofFinite _
  let ends : Quot rC → (Quot rA ⊕ Quot rB) × (Quot rA ⊕ Quot rB) :=
    fun e => (Sum.inl (πA e), Sum.inr (πB e))
  set rH : (Quot rA ⊕ Quot rB) → (Quot rA ⊕ Quot rB) → Prop :=
    fun v w => ∃ e ∈ (Finset.univ : Finset (Quot rC)), ends e = (v, w) with hrH
  have hH : Nat.card (Quot rA ⊕ Quot rB) ≤ Nat.card (Quot rH) + Finset.univ.card :=
    card_le_quot_add ends Finset.univ
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_sum] at hH
  -- the edge of an index lying in both `A` and `B`
  have hedge : ∀ i (ha : PA i i) (hb : PB i i),
      Quot.mk rH (Sum.inl (Quot.mk rA ⟨i, ha⟩)) = Quot.mk rH (Sum.inr (Quot.mk rB ⟨i, hb⟩)) :=
    fun i ha hb => Quot.sound ⟨Quot.mk rC ⟨i, h4 i ha hb⟩, Finset.mem_univ _, rfl⟩
  let φ0 : {i // PG i i} → (Quot rA ⊕ Quot rB) := fun i =>
    if h : PA i i then Sum.inl (Quot.mk rA ⟨i, h⟩) else Sum.inr (Quot.mk rB ⟨i, h3 _ _ i.2 h⟩)
  have hresp : ∀ a b : {i // PG i i}, rG a b → Quot.mk rH (φ0 a) = Quot.mk rH (φ0 b) := by
    intro a b hab
    have hab' : PG a b := hab
    simp only [φ0]
    split_ifs with ha hb hb
    · by_cases hAab : PA a b
      · rw [Quot.sound (show rA ⟨a, ha⟩ ⟨b, hb⟩ from hAab)]
      · have hBab := h3 _ _ hab' hAab
        rw [hedge a ha (hB _ _ hBab).1, hedge b hb (hB _ _ hBab).2,
          Quot.sound (show rB ⟨a, (hB _ _ hBab).1⟩ ⟨b, (hB _ _ hBab).2⟩ from hBab)]
    · have hAab : ¬PA a b := fun h => hb (hA _ _ h).2
      have hBab := h3 _ _ hab' hAab
      rw [hedge a ha (hB _ _ hBab).1,
        Quot.sound (show rB ⟨a, (hB _ _ hBab).1⟩ ⟨b, (hB _ _ hBab).2⟩ from hBab)]
    · have hAab : ¬PA a b := fun h => ha (hA _ _ h).1
      have hBab := h3 _ _ hab' hAab
      rw [hedge b hb (hB _ _ hBab).2,
        Quot.sound (show rB ⟨a, (hB _ _ hBab).1⟩ ⟨b, (hB _ _ hBab).2⟩ from hBab)]
    · have hAab : ¬PA a b := fun h => ha (hA _ _ h).1
      have hBab := h3 _ _ hab' hAab
      rw [Quot.sound (show rB ⟨a, (hB _ _ hBab).1⟩ ⟨b, (hB _ _ hBab).2⟩ from hBab)]
  let φ : Quot rG → Quot rH := Quot.lift (fun i => Quot.mk rH (φ0 i)) hresp
  have hφ : Function.Surjective φ := by
    intro x
    induction x using Quot.ind with
    | mk v =>
      rcases v with q | q
      · induction q using Quot.ind with
        | mk i =>
          refine ⟨Quot.mk rG ⟨i, h5A _ i.2⟩, ?_⟩
          show Quot.mk rH (φ0 _) = _
          simp only [φ0, dif_pos i.2]
      · induction q using Quot.ind with
        | mk i =>
          refine ⟨Quot.mk rG ⟨i, h5B _ i.2⟩, ?_⟩
          show Quot.mk rH (φ0 _) = _
          simp only [φ0]
          split_ifs with h
          · exact hedge i h i.2
          · rfl
  have hG := Nat.card_le_card_of_surjective φ hφ
  show Nat.card (Quot rA) + Nat.card (Quot rB) ≤ Nat.card (Quot rG) + Nat.card (Quot rC)
  omega

end Graph

section Nerve

variable {ι X : Type*} [Fintype ι]

/-- Intersection of the members indexed by `J`. -/
def interJ (K : ι → Set X) (J : Finset ι) : Set X := ⋂ i ∈ J, K i

open Classical in
/-- **Nerve Euler characteristic** `Σ_{∅ ≠ J} (−1)^{|J|+1} [⋂_J K ≠ ∅]`. -/
def chiN (K : ι → Set X) : ℤ :=
  ∑ J ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
    (-1) ^ (J.card + 1) * (if (interJ K J).Nonempty then 1 else 0)

/-- Number of components of the intersection graph of the nonempty members. -/
def b0 (K : ι → Set X) : ℕ := b0P fun i j => (K i ∩ K j).Nonempty

omit [Fintype ι] in
theorem interJ_inter_preimage (K : ι → Set X) (h : X → ℝ) (t : ℝ) {J : Finset ι}
    (hJ : J.Nonempty) : interJ (fun i => K i ∩ h ⁻¹' {t}) J = interJ K J ∩ h ⁻¹' {t} := by
  ext x
  simp only [interJ, mem_iInter, mem_inter_iff, mem_preimage, mem_singleton_iff]
  obtain ⟨i₀, hi₀⟩ := hJ
  exact ⟨fun H => ⟨fun i hi => (H i hi).1, (H i₀ hi₀).2⟩, fun H i hi => ⟨H.1 i hi, H.2⟩⟩

theorem inter_preimage_nonempty_iff (S : Set X) (h : X → ℝ) (t : ℝ) :
    (S ∩ h ⁻¹' {t}).Nonempty ↔ t ∈ h '' S :=
  ⟨fun ⟨x, hx, hxt⟩ => ⟨x, hx, hxt⟩, fun ⟨x, hx, hxt⟩ => ⟨x, hx, hxt⟩⟩

/-- A finite set of reals has a positive gap. -/
theorem exists_gap (E : Finset ℝ) : ∃ ε > 0, ∀ a ∈ E, ∀ b ∈ E, a < b → a + ε < b := by
  classical
  set D := ((E ×ˢ E).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1) with hDdef
  have hmem : ∀ a ∈ E, ∀ b ∈ E, a < b → b - a ∈ D := fun a ha b hb hab =>
    Finset.mem_image.2 ⟨(a, b), by simp [ha, hb, hab], rfl⟩
  by_cases hD : D.Nonempty
  · have hpos : 0 < D.min' hD := by
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.1 (D.min'_mem hD)
      simp only [Finset.mem_filter] at hp
      linarith [hp.2]
    refine ⟨D.min' hD / 2, by positivity, fun a ha b hb hab => ?_⟩
    have := D.min'_le _ (hmem a ha b hb hab)
    linarith
  · exact ⟨1, one_pos, fun a ha b hb hab => absurd ⟨_, hmem a ha b hb hab⟩ hD⟩

theorem eq_Icc_of_compact_convex {s : Set ℝ} (hc : IsCompact s) (hv : Convex ℝ s)
    (hne : s.Nonempty) : s = Icc (sInf s) (sSup s) := by
  ext x
  refine ⟨fun hx => ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩, fun hx => ?_⟩
  exact hv.ordConnected.out (hc.sInf_mem hne) (hc.sSup_mem hne) hx

open Classical in
/-- One slice term of an interval `[lo, hi]` with endpoints in `E`: only `t = hi` counts. -/
theorem icc_term {E : Finset ℝ} {ε : ℝ} (hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → a + ε < b)
    (hε : 0 < ε) {lo hi t : ℝ} (hlo : lo ∈ E) (hhi : hi ∈ E) (hlh : lo ≤ hi) (ht : t ∈ E) :
    ((if t ∈ Icc lo hi then 1 else 0 : ℤ) - if t + ε ∈ Icc lo hi then 1 else 0) =
      if t = hi then 1 else 0 := by
  rcases lt_trichotomy t hi with h | h | h
  · have h1 := hgap t ht hi hhi h
    by_cases hl : lo ≤ t
    · rw [if_pos ⟨hl, h.le⟩, if_pos ⟨by linarith, h1.le⟩, if_neg h.ne]; simp
    · have h2 := hgap t ht lo hlo (lt_of_not_ge hl)
      rw [if_neg (fun hm => hl hm.1), if_neg (fun hm => by linarith [hm.1]), if_neg h.ne]
      simp
  · subst h
    rw [if_pos ⟨hlh, le_rfl⟩, if_neg (fun hm => by linarith [hm.2]), if_pos rfl]; simp
  · rw [if_neg (fun hm => by linarith [hm.2]), if_neg (fun hm => by linarith [hm.2]),
      if_neg h.ne']
    simp

open Classical in
/-- **Slice formula.** If every nonempty intersection has height image `[lo, hi]` with
`lo, hi ∈ E`, and `ε` is below the gaps of `E`, then
`χN K = Σ_{t ∈ E} (χN(K ∩ {h = t}) − χN(K ∩ {h = t + ε}))`. -/
theorem chiN_slice (K : ι → Set X) (h : X → ℝ) (E : Finset ℝ) {ε : ℝ}
    (hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → a + ε < b) (hε : 0 < ε)
    (hint : ∀ J : Finset ι, J.Nonempty → (interJ K J).Nonempty →
      ∃ lo ∈ E, ∃ hi ∈ E, h '' interJ K J = Icc lo hi) :
    chiN K = ∑ t ∈ E, (chiN (fun i => K i ∩ h ⁻¹' {t}) -
      chiN (fun i => K i ∩ h ⁻¹' {t + ε})) := by
  have hJ : ∀ J ∈ (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty,
      (if (interJ K J).Nonempty then 1 else 0 : ℤ) =
        ∑ t ∈ E, ((if (interJ (fun i => K i ∩ h ⁻¹' {t}) J).Nonempty then 1 else 0 : ℤ) -
          if (interJ (fun i => K i ∩ h ⁻¹' {t + ε}) J).Nonempty then 1 else 0) := by
    intro J hJm
    have hJne : J.Nonempty := (Finset.mem_filter.1 hJm).2
    simp only [interJ_inter_preimage K h _ hJne, inter_preimage_nonempty_iff]
    by_cases hne : (interJ K J).Nonempty
    · obtain ⟨lo, hlo, hi, hhi, hIcc⟩ := hint J hJne hne
      have hlh : lo ≤ hi := by
        have : (h '' interJ K J).Nonempty := hne.image h
        rw [hIcc] at this
        exact nonempty_Icc.1 this
      rw [if_pos hne, hIcc]
      symm
      calc _ = ∑ t ∈ E, (if t = hi then 1 else 0 : ℤ) :=
            Finset.sum_congr rfl fun t ht => by convert icc_term hgap hε hlo hhi hlh ht
        _ = 1 := by rw [Finset.sum_ite_eq' E hi (fun _ => (1 : ℤ)), if_pos hhi]
    · have h0 : ∀ u, u ∉ h '' interJ K J := fun u ⟨x, hx, _⟩ => hne ⟨x, hx⟩
      simp [hne, h0]
  unfold chiN
  rw [Finset.sum_congr rfl fun J hJm => by rw [hJ J hJm], ]
  simp only [Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib]

open Classical in
/-- **Point slices.** If all members lie in one point, `χN K = [some member is nonempty]`. -/
theorem chiN_point (K : ι → Set X) (x₀ : X) (hK : ∀ i, K i ⊆ {x₀}) :
    chiN K = if ∃ i, (K i).Nonempty then 1 else 0 := by
  set S := (Finset.univ : Finset ι).filter fun i => (K i).Nonempty with hS
  have hinter : ∀ J : Finset ι, J.Nonempty → ((interJ K J).Nonempty ↔ J ⊆ S) := by
    intro J hJ
    constructor
    · rintro ⟨x, hx⟩ i hi
      simp only [interJ, mem_iInter] at hx
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx i hi⟩
    · intro hJS
      refine ⟨x₀, ?_⟩
      simp only [interJ, mem_iInter]
      intro i hi
      have := hJS hi
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at this
      obtain ⟨y, hy⟩ := this
      have := hK i hy
      rw [mem_singleton_iff] at this
      rwa [← this]
  have hfilt : (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty =
      (Finset.univ : Finset (Finset ι)).erase ∅ := by
    ext J; simp [Finset.nonempty_iff_ne_empty]
  unfold chiN
  rw [Finset.sum_congr rfl fun J hJm => by
    rw [if_congr (hinter J (Finset.mem_filter.1 hJm).2) rfl rfl]]
  rw [hfilt, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hpow : (Finset.univ : Finset (Finset ι)).filter (fun J => J ⊆ S) = S.powerset := by
    ext J; simp
  rw [hpow]
  have hsum : ∑ J ∈ S.powerset, (-1 : ℤ) ^ (J.card + 1) = -(if S = ∅ then 1 else 0) := by
    simp only [pow_succ, mul_neg, mul_one, Finset.sum_neg_distrib,
      Finset.sum_powerset_neg_one_pow_card]
  rw [hsum]
  have hSe : S = ∅ ↔ ¬∃ i, (K i).Nonempty := by
    simp [hS, Finset.filter_eq_empty_iff]
  by_cases hex : ∃ i, (K i).Nonempty
  · rw [if_neg (fun h => hSe.1 h hex), if_pos hex]; simp
  · rw [if_pos (hSe.2 hex), if_neg hex]; simp

omit [Fintype ι] in
theorem interJ_singleton (K : ι → Set X) (i : ι) : interJ K {i} = K i := by
  simp [interJ]

omit [Fintype ι] in
theorem interJ_pair [DecidableEq ι] (K : ι → Set X) (i j : ι) :
    interJ K {i, j} = K i ∩ K j := by
  simp [interJ]

omit [Fintype ι] in
theorem isCompact_interJ [TopologicalSpace X] [T2Space X] {K : ι → Set X}
    (hc : ∀ i, IsCompact (K i)) {J : Finset ι} (hJ : J.Nonempty) : IsCompact (interJ K J) := by
  obtain ⟨i₀, hi₀⟩ := hJ
  exact (hc i₀).of_isClosed_subset (isClosed_biInter fun i _ => (hc i).isClosed)
    (biInter_subset_of_mem hi₀)

open Classical in
/-- **The 1D lemma.** For finitely many compact convex subsets of `ℝ`, the nerve Euler
characteristic equals the number of components of the intersection graph. -/
theorem chiN_eq_b0_real (I : ι → Set ℝ) (hc : ∀ i, IsCompact (I i))
    (hv : ∀ i, Convex ℝ (I i)) : chiN I = b0 I := by
  have hJv : ∀ J : Finset ι, Convex ℝ (interJ I J) := fun J => convex_iInter₂ fun i _ => hv i
  set 𝒥 := (Finset.univ : Finset (Finset ι)).filter
    (fun J => J.Nonempty ∧ (interJ I J).Nonempty) with h𝒥
  set E := 𝒥.image (fun J => sInf (interJ I J)) ∪ 𝒥.image (fun J => sSup (interJ I J)) with hE
  obtain ⟨ε, hε, hgap⟩ := exists_gap E
  have hend : ∀ J : Finset ι, J.Nonempty → (interJ I J).Nonempty →
      sInf (interJ I J) ∈ E ∧ sSup (interJ I J) ∈ E ∧
        interJ I J = Icc (sInf (interJ I J)) (sSup (interJ I J)) := by
    intro J hJ hne
    have hm : J ∈ 𝒥 := by simp [h𝒥, hJ, hne]
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm),
      eq_Icc_of_compact_convex (isCompact_interJ hc hJ) (hJv J) hne⟩
  have hmem : ∀ i, (I i).Nonempty →
      sInf (I i) ∈ E ∧ sSup (I i) ∈ E ∧ I i = Icc (sInf (I i)) (sSup (I i)) := by
    intro i hi
    have := hend {i} (Finset.singleton_nonempty i) (by rwa [interJ_singleton])
    rwa [interJ_singleton] at this
  have hsl := chiN_slice I id E hgap hε fun J hJ hne =>
    ⟨_, (hend J hJ hne).1, _, (hend J hJ hne).2.1, by rw [image_id]; exact (hend J hJ hne).2.2⟩
  have hpt : ∀ y, chiN (fun i => I i ∩ id ⁻¹' {y}) = if ∃ i, y ∈ I i then 1 else 0 := by
    intro y
    rw [chiN_point _ y (fun i x hx => hx.2)]
    simp only [inter_preimage_nonempty_iff, image_id]
  -- monotonicity of point slices just above an event
  have hmono : ∀ t ∈ E, (∃ i, t + ε ∈ I i) → ∃ i, t ∈ I i := by
    rintro t ht ⟨i, hi⟩
    obtain ⟨hlo, -, hIi⟩ := hmem i ⟨_, hi⟩
    rw [hIi] at hi
    refine ⟨i, ?_⟩
    rw [hIi]
    refine ⟨?_, by linarith [hi.2]⟩
    by_contra hlt
    have := hgap t ht _ hlo (lt_of_not_ge hlt)
    linarith [hi.1]
  set R := E.filter (fun t => (∃ i, t ∈ I i) ∧ ¬∃ i, t + ε ∈ I i) with hR
  have hchi : chiN I = R.card := by
    rw [hsl, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hpt, hpt]
    by_cases h1 : ∃ i, t ∈ I i
    · by_cases h2 : ∃ i, t + ε ∈ I i
      · rw [if_pos h1, if_pos h2, if_neg (fun h => h.2 h2)]; simp
      · rw [if_pos h1, if_neg h2, if_pos ⟨h1, h2⟩]; simp
    · have h2 : ¬∃ i, t + ε ∈ I i := fun h => h1 (hmono t ht h)
      rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1)]; simp
  -- the bijection between right ends and components
  set r : {i // (I i ∩ I i).Nonempty} → {i // (I i ∩ I i).Nonempty} → Prop :=
    fun a b => (I a ∩ I b).Nonempty with hr
  have hF : ∀ t ∈ R, ∀ k, ∀ z ∈ I k, z ≤ t → ∀ y ∈ I k, y ≤ t := by
    intro t htR k z hz hzt y hy
    by_contra hyt
    push Not at hyt
    have htE := (Finset.mem_filter.1 htR).1
    obtain ⟨hlo, hhi, hIk⟩ := hmem k ⟨z, hz⟩
    rw [hIk] at hz hy
    have := hgap t htE _ hhi (lt_of_lt_of_le hyt hy.2)
    refine (Finset.mem_filter.1 htR).2.2 ⟨k, ?_⟩
    rw [hIk]
    exact ⟨by linarith [hz.1], this.le⟩
  have hQ : ∀ t ∈ R, ∀ a b, Relation.EqvGen r a b →
      ((∀ y ∈ I a, y ≤ t) ↔ (∀ y ∈ I b, y ≤ t)) := by
    intro t htR a b hab
    induction hab with
    | rel a b h =>
      obtain ⟨z, hza, hzb⟩ := h
      exact ⟨fun Qa => hF t htR b z hzb (Qa z hza), fun Qb => hF t htR a z hza (Qb z hzb)⟩
    | refl => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hpick : ∀ t : R, ∃ i, (t : ℝ) ∈ I i := fun t => (Finset.mem_filter.1 t.2).2.1
  let f : R → Quot r := fun t =>
    Quot.mk r ⟨Classical.choose (hpick t),
      ⟨t, Classical.choose_spec (hpick t), Classical.choose_spec (hpick t)⟩⟩
  have hinj : Function.Injective f := by
    intro t t' h
    have hE' := Quot.eqvGen_exact h
    have h1 := (hQ t t.2 _ _ hE').1
      (hF t t.2 _ t (Classical.choose_spec (hpick t)) le_rfl)
    have h2 := (hQ t' t'.2 _ _ hE').2
      (hF t' t'.2 _ t' (Classical.choose_spec (hpick t')) le_rfl)
    exact Subtype.ext (le_antisymm (h2 _ (Classical.choose_spec (hpick t)))
      (h1 _ (Classical.choose_spec (hpick t'))))
  have hsurj : Function.Surjective f := by
    intro x
    induction x using Quot.ind with
    | mk j =>
      set C := (Finset.univ : Finset ι).filter
        (fun k => ∃ hk : (I k ∩ I k).Nonempty, Quot.mk r ⟨k, hk⟩ = Quot.mk r j) with hC
      have hjC : j.1 ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2, rfl⟩
      obtain ⟨k₀, hk₀C, hk₀eq⟩ := C.exists_mem_eq_sup' ⟨j.1, hjC⟩ (fun k => sSup (I k))
      set M := C.sup' ⟨j.1, hjC⟩ (fun k => sSup (I k)) with hM
      obtain ⟨hk₀, hk₀j⟩ := (Finset.mem_filter.1 hk₀C).2
      have hk₀ne : (I k₀).Nonempty := by rw [← inter_self (I k₀)]; exact hk₀
      obtain ⟨-, hhi0, -⟩ := hmem k₀ hk₀ne
      have hMI : M ∈ I k₀ := by rw [hk₀eq]; exact (hc k₀).sSup_mem hk₀ne
      have hME : M ∈ E := by rw [hk₀eq]; exact hhi0
      have hMR : M ∈ R := by
        refine Finset.mem_filter.2 ⟨hME, ⟨k₀, hMI⟩, ?_⟩
        rintro ⟨i, hi⟩
        obtain ⟨hloi, -, hIi⟩ := hmem i ⟨_, hi⟩
        rw [hIi] at hi
        have hloM : sInf (I i) ≤ M := by
          by_contra hlt
          have := hgap M hME _ hloi (lt_of_not_ge hlt)
          linarith [hi.1]
        have hMi : M ∈ I i := by rw [hIi]; exact ⟨hloM, by linarith [hi.2]⟩
        have hii : (I i ∩ I i).Nonempty := ⟨M, hMi, hMi⟩
        have hiC : i ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ _, hii,
          (Quot.sound (show r ⟨i, hii⟩ ⟨k₀, hk₀⟩ from ⟨M, hMi, hMI⟩)).trans hk₀j⟩
        have := C.le_sup' (fun k => sSup (I k)) hiC
        rw [← hM] at this
        linarith [hi.2]
      refine ⟨⟨M, hMR⟩, ?_⟩
      have hc0 := Classical.choose_spec (hpick ⟨M, hMR⟩)
      exact (Quot.sound (show r ⟨_, ⟨M, hc0, hc0⟩⟩ ⟨k₀, hk₀⟩ from ⟨M, hc0, hMI⟩)).trans hk₀j
  rw [hchi, ← Nat.card_eq_finsetCard, Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩]
  rfl

omit [Fintype ι] in
theorem b0_congr {Y : Type*} (K : ι → Set X) (K' : ι → Set Y)
    (h : ∀ i j, (K i ∩ K j).Nonempty ↔ (K' i ∩ K' j).Nonempty) : b0 K = b0 K' := by
  have : (fun i j => (K i ∩ K j).Nonempty) = fun i j => (K' i ∩ K' j).Nonempty :=
    funext fun i => funext fun j => propext (h i j)
  unfold b0
  rw [this]

omit [Fintype ι] in
theorem b0P_eq_zero {P : ι → ι → Prop} (h : ∀ i, ¬P i i) : b0P P = 0 := by
  haveI : IsEmpty (Quot fun a b : {i // P i i} => P a b) :=
    ⟨fun q => by induction q using Quot.ind with | mk a => exact h a.1 a.2⟩
  exact Nat.card_of_isEmpty

omit [Fintype ι] in
theorem interJ_image_nonempty_iff {Y : Type*} (K : ι → Set X) (g : X → Y) {L : Set X}
    (hg : InjOn g L) (hK : ∀ i, K i ⊆ L) {J : Finset ι} (hJ : J.Nonempty) :
    (interJ (fun i => g '' K i) J).Nonempty ↔ (interJ K J).Nonempty := by
  simp only [interJ]
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_iInter₂] at hy
    obtain ⟨i₀, hi₀⟩ := hJ
    obtain ⟨x, hx, rfl⟩ := hy i₀ hi₀
    refine ⟨x, mem_iInter₂.2 fun i hi => ?_⟩
    obtain ⟨x', hx', he⟩ := hy i hi
    rwa [← hg (hK i hx') (hK i₀ hx) he]
  · rintro ⟨x, hx⟩
    rw [mem_iInter₂] at hx
    exact ⟨g x, mem_iInter₂.2 fun i hi => mem_image_of_mem g (hx i hi)⟩

open Classical in
/-- `χN` is unchanged by a map injective on a set containing all members. -/
theorem chiN_image {Y : Type*} (K : ι → Set X) (g : X → Y) {L : Set X} (hg : InjOn g L)
    (hK : ∀ i, K i ⊆ L) : chiN (fun i => g '' K i) = chiN K := by
  unfold chiN
  refine Finset.sum_congr rfl fun J hJm => ?_
  rw [if_congr (interJ_image_nonempty_iff K g hg hK (Finset.mem_filter.1 hJm).2) rfl rfl]

omit [Fintype ι] in
/-- `b0` is unchanged by a map injective on a set containing all members. -/
theorem b0_image {Y : Type*} (K : ι → Set X) (g : X → Y) {L : Set X} (hg : InjOn g L)
    (hK : ∀ i, K i ⊆ L) : b0 (fun i => g '' K i) = b0 K :=
  b0_congr _ _ fun i j =>
    ⟨fun ⟨_, ⟨x, hx, hxy⟩, ⟨x', hx', hx'y⟩⟩ =>
      ⟨x, hx, by rwa [← hg (hK j hx') (hK i hx) (hx'y.trans hxy.symm)]⟩,
    fun ⟨x, hx, hx'⟩ => ⟨g x, mem_image_of_mem g hx, mem_image_of_mem g hx'⟩⟩

end Nerve

section Plane

variable {ι : Type*} [Fintype ι]

/-- The slice of a planar family at height `t`. -/
def hslice (K : ι → Set ℂ) (t : ℝ) : ι → Set ℂ := fun i => K i ∩ Complex.im ⁻¹' {t}

/-- The part of a planar family at height `≥ s`. -/
def hup (K : ι → Set ℂ) (s : ℝ) : ι → Set ℂ := fun i => K i ∩ Complex.im ⁻¹' Ici s

/-- Slices of compact convex families obey the 1D lemma. -/
theorem chiN_hslice (K : ι → Set ℂ) (hc : ∀ i, IsCompact (K i)) (hv : ∀ i, Convex ℝ (K i))
    (t : ℝ) : chiN (hslice K t) = b0 (hslice K t) := by
  have hinj : InjOn Complex.re (Complex.im ⁻¹' {t}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff] at hz hw
    exact Complex.ext h (hz.trans hw.symm)
  have hsub : ∀ i, hslice K t i ⊆ Complex.im ⁻¹' {t} := fun i => inter_subset_right
  rw [← chiN_image _ _ hinj hsub, ← b0_image _ _ hinj hsub]
  refine chiN_eq_b0_real _ (fun i => ?_) (fun i => ?_)
  · exact ((hc i).inter_right (isClosed_singleton.preimage Complex.continuous_im)).image
      Complex.continuous_re
  · have h1 : Convex ℝ (hslice K t i) := (hv i).inter (by
      have := (convex_singleton t).linear_preimage Complex.imLm
      rwa [Complex.imLm_coe] at this)
    have := h1.linear_image Complex.reLm
    rwa [Complex.reLm_coe] at this

/-- Interval facts for a set whose height image is `[lo, hi]` with endpoints in `E`. -/
theorem im_facts {S : Set ℂ} {E : Finset ℝ} {ε : ℝ}
    (hgap : ∀ a ∈ E, ∀ b ∈ E, a < b → a + ε < b) (hε : 0 < ε) {t : ℝ} (ht : t ∈ E)
    (hS : S.Nonempty → ∃ lo ∈ E, ∃ hi ∈ E, Complex.im '' S = Icc lo hi) :
    ((S ∩ Complex.im ⁻¹' {t + ε}).Nonempty → (S ∩ Complex.im ⁻¹' {t}).Nonempty) ∧
    ((S ∩ Complex.im ⁻¹' Ici t).Nonempty → ¬(S ∩ Complex.im ⁻¹' {t}).Nonempty →
      (S ∩ Complex.im ⁻¹' Ici (t + ε)).Nonempty) ∧
    ((S ∩ Complex.im ⁻¹' {t}).Nonempty → (S ∩ Complex.im ⁻¹' Ici (t + ε)).Nonempty →
      (S ∩ Complex.im ⁻¹' {t + ε}).Nonempty) := by
  simp only [← image_inter_nonempty_iff]
  by_cases hne : S.Nonempty
  · obtain ⟨lo, hlo, hi, hhi, hIcc⟩ := hS hne
    have hlh : lo ≤ hi := by
      have : (Complex.im '' S).Nonempty := hne.image _
      rw [hIcc] at this
      exact nonempty_Icc.1 this
    rw [hIcc]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, ⟨h1, h2⟩, hy⟩
      rw [mem_singleton_iff] at hy
      subst hy
      refine ⟨t, ⟨?_, by linarith⟩, rfl⟩
      by_contra hlt
      have := hgap t ht lo hlo (lt_of_not_ge hlt)
      linarith
    · rintro ⟨y, ⟨h1, h2⟩, hy⟩ hnot
      rw [mem_Ici] at hy
      have hlt : t < lo := by
        by_contra hle
        exact hnot ⟨t, ⟨le_of_not_gt hle, by linarith⟩, rfl⟩
      exact ⟨lo, ⟨le_rfl, hlh⟩, (hgap t ht lo hlo hlt).le⟩
    · rintro ⟨y, ⟨h1, h2⟩, hy⟩ ⟨y', ⟨h1', h2'⟩, hy'⟩
      rw [mem_singleton_iff] at hy
      rw [mem_Ici] at hy'
      subst hy
      exact ⟨y + ε, ⟨by linarith, by linarith⟩, rfl⟩
  · rw [not_nonempty_iff_eq_empty.1 hne]
    simp

/-- Upper parts are determined by the top endpoint. -/
theorem im_up_iff {S : Set ℂ} {lo hi : ℝ} (hS : Complex.im '' S = Icc lo hi) (hlh : lo ≤ hi)
    (a : ℝ) : (S ∩ Complex.im ⁻¹' Ici a).Nonempty ↔ a ≤ hi := by
  rw [← image_inter_nonempty_iff, hS]
  exact ⟨fun ⟨y, ⟨_, h2⟩, hy⟩ => le_trans hy h2, fun h => ⟨hi, ⟨hlh, le_rfl⟩, h⟩⟩

omit [Fintype ι] in
theorem pat_inter (K : ι → Set ℂ) (U : Set ℂ) (i j : ι) :
    ((K i ∩ U) ∩ (K j ∩ U)).Nonempty ↔ ((K i ∩ K j) ∩ U).Nonempty :=
  ⟨fun ⟨x, ⟨a, b⟩, ⟨c, _⟩⟩ => ⟨x, ⟨a, c⟩, b⟩, fun ⟨x, ⟨a, c⟩, b⟩ => ⟨x, ⟨a, b⟩, ⟨c, b⟩⟩⟩

open Classical in
/-- **Euler characteristic ≤ components in the plane.** For finitely many compact convex sets
in `ℂ`, the nerve Euler characteristic is at most the number of components of the
intersection graph. The proof slices by height: `χN = Σ_t (c(t) − c(t⁺))` (slice formula and
the 1D lemma), and a downward induction over the events bounds the partial sums by the number
of components of the part above `t` (`b0P_step`). No Jordan curve theorem is used. -/
theorem chiN_le_b0_plane (K : ι → Set ℂ) (hc : ∀ i, IsCompact (K i))
    (hv : ∀ i, Convex ℝ (K i)) : chiN K ≤ b0 K := by
  have hJv : ∀ J : Finset ι, Convex ℝ (interJ K J) := fun J => convex_iInter₂ fun i _ => hv i
  set 𝒥 := (Finset.univ : Finset (Finset ι)).filter
    (fun J => J.Nonempty ∧ (interJ K J).Nonempty) with h𝒥
  set E := 𝒥.image (fun J => sInf (Complex.im '' interJ K J)) ∪
    𝒥.image (fun J => sSup (Complex.im '' interJ K J)) with hE
  obtain ⟨ε, hε, hgap⟩ := exists_gap E
  have hend : ∀ J : Finset ι, J.Nonempty → (interJ K J).Nonempty →
      ∃ lo ∈ E, ∃ hi ∈ E, Complex.im '' interJ K J = Icc lo hi := by
    intro J hJ hne
    have hm : J ∈ 𝒥 := by simp [h𝒥, hJ, hne]
    refine ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm), _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm), ?_⟩
    refine eq_Icc_of_compact_convex ((isCompact_interJ hc hJ).image Complex.continuous_im) ?_
      (hne.image _)
    have := (hJv J).linear_image Complex.imLm
    rwa [Complex.imLm_coe] at this
  have hpair : ∀ i j, (K i ∩ K j).Nonempty →
      ∃ lo ∈ E, ∃ hi ∈ E, Complex.im '' (K i ∩ K j) = Icc lo hi := by
    intro i j hne
    rw [← interJ_pair] at hne ⊢
    exact hend _ (Finset.insert_nonempty _ _) hne
  have hpairlh : ∀ i j, ∀ lo hi, Complex.im '' (K i ∩ K j) = Icc lo hi →
      (K i ∩ K j).Nonempty → lo ≤ hi := by
    intro i j lo hi h hne
    have : (Complex.im '' (K i ∩ K j)).Nonempty := hne.image _
    rw [h] at this
    exact nonempty_Icc.1 this
  set c : ℝ → ℤ := fun s => (b0 (hslice K s) : ℤ) with hcdef
  have hsl : chiN K = ∑ t ∈ E, (c t - c (t + ε)) := by
    rw [chiN_slice K Complex.im E hgap hε hend]
    refine Finset.sum_congr rfl fun t _ => ?_
    show chiN (hslice K t) - chiN (hslice K (t + ε)) = _
    rw [chiN_hslice K hc hv, chiN_hslice K hc hv]
  -- the slice step at an event
  have hstep : ∀ t ∈ E, c t + (b0 (hup K (t + ε)) : ℤ) ≤ b0 (hup K t) + c (t + ε) := by
    intro t ht
    have key := b0P_step (fun i j => (hslice K t i ∩ hslice K t j).Nonempty)
      (fun i j => (hup K (t + ε) i ∩ hup K (t + ε) j).Nonempty)
      (fun i j => (hslice K (t + ε) i ∩ hslice K (t + ε) j).Nonempty)
      (fun i j => (hup K t i ∩ hup K t j).Nonempty) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show ((b0 (hslice K t) : ℕ) : ℤ) + (b0 (hup K (t + ε)) : ℤ) ≤
        (b0 (hup K t) : ℤ) + ((b0 (hslice K (t + ε)) : ℕ) : ℤ)
      exact_mod_cast key
    all_goals simp only [hslice, hup, pat_inter]
    · intro i j h; exact (im_facts hgap hε ht (hpair i j)).1 h
    · rintro i j ⟨x, hx, hxt⟩
      exact ⟨x, hx, (mem_singleton_iff.1 hxt).ge⟩
    · intro i j h1 h2; exact (im_facts hgap hε ht (hpair i j)).2.1 h1 h2
    · intro i h1 h2; exact (im_facts hgap hε ht (hpair i i)).2.2 h1 h2
    · rintro i ⟨x, hx, hxt⟩
      exact ⟨x, hx, (mem_singleton_iff.1 hxt).ge⟩
    · rintro i ⟨x, hx, hxt⟩
      have hxt' : t + ε ≤ x.im := hxt
      exact ⟨x, hx, show t ≤ x.im by linarith⟩
    · rintro i j ⟨x, ⟨hi, hj⟩, hxt⟩
      exact ⟨⟨x, ⟨hi, hi⟩, hxt⟩, ⟨x, ⟨hj, hj⟩, hxt⟩⟩
    · rintro i j ⟨x, ⟨hi, hj⟩, hxt⟩
      exact ⟨⟨x, ⟨hi, hi⟩, hxt⟩, ⟨x, ⟨hj, hj⟩, hxt⟩⟩
  -- between events nothing changes
  have hinv : ∀ t ∈ E, ∀ t₁ ∈ E, t < t₁ → (∀ t' ∈ E, t < t' → t₁ ≤ t') →
      b0 (hup K (t + ε)) = b0 (hup K t₁) := by
    intro t ht t₁ ht₁ htt₁ hmin
    refine b0_congr _ _ fun i j => ?_
    simp only [hup, pat_inter]
    by_cases hne : (K i ∩ K j).Nonempty
    · obtain ⟨lo, hlo, hi, hhi, hIcc⟩ := hpair i j hne
      have hlh := hpairlh i j lo hi hIcc hne
      rw [im_up_iff hIcc hlh, im_up_iff hIcc hlh]
      constructor
      · intro h; exact hmin hi hhi (by linarith)
      · intro h; exact (hgap t ht hi hhi (lt_of_lt_of_le htt₁ h)).le
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  have hzero : ∀ t ∈ E, (∀ t' ∈ E, ¬t < t') → b0 (hup K (t + ε)) = 0 := by
    intro t ht hU
    unfold b0
    refine b0P_eq_zero fun i => ?_
    simp only [hup, pat_inter]
    intro hne'
    have hne : (K i ∩ K i).Nonempty := hne'.mono inter_subset_left
    obtain ⟨lo, hlo, hi, hhi, hIcc⟩ := hpair i i hne
    have hlh := hpairlh i i lo hi hIcc hne
    rw [im_up_iff hIcc hlh] at hne'
    exact hU hi hhi (by linarith)
  have hlast : ∀ t ∈ E, (∀ t' ∈ E, ¬t < t') →
      ∑ t' ∈ E.filter (fun t' => t ≤ t'), (c t' - c (t' + ε)) ≤ b0 (hup K t) := by
    intro t ht hU
    have hfilt : E.filter (fun t' => t ≤ t') = {t} := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ht', hle⟩; exact le_antisymm (not_lt.1 (hU t' ht')) hle
      · rintro rfl; exact ⟨ht, le_rfl⟩
    rw [hfilt, Finset.sum_singleton]
    have := hstep t ht
    rw [hzero t ht hU, Nat.cast_zero] at this
    linarith
  have hind : ∀ n : ℕ, ∀ t ∈ E, (E.filter (fun t' => t < t')).card ≤ n →
      ∑ t' ∈ E.filter (fun t' => t ≤ t'), (c t' - c (t' + ε)) ≤ b0 (hup K t) := by
    intro n
    induction n with
    | zero =>
      intro t ht hcard
      refine hlast t ht fun t' ht' hlt => ?_
      have := Finset.card_pos.2 ⟨t', Finset.mem_filter.2 ⟨ht', hlt⟩⟩
      exact absurd (lt_of_lt_of_le this hcard) (lt_irrefl 0)
    | succ n ih =>
      intro t ht hcard
      by_cases hU : (E.filter (fun t' => t < t')).Nonempty
      · set t₁ := (E.filter (fun t' => t < t')).min' hU with ht₁def
        have ht₁ := Finset.min'_mem _ hU
        rw [← ht₁def] at ht₁
        obtain ⟨ht₁E, htt₁⟩ := Finset.mem_filter.1 ht₁
        have hmin : ∀ t' ∈ E, t < t' → t₁ ≤ t' := fun t' h1 h2 =>
          Finset.min'_le _ _ (Finset.mem_filter.2 ⟨h1, h2⟩)
        have hsub : E.filter (fun t' => t₁ < t') ⊂ E.filter (fun t' => t < t') := by
          refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨t₁, ht₁, ?_⟩
          · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
            exact Finset.mem_filter.2 ⟨hx1, htt₁.trans hx2⟩
          · simp
        have hcard' : (E.filter (fun t' => t₁ < t')).card ≤ n := by
          have := Finset.card_lt_card hsub
          omega
        have hIH := ih t₁ ht₁E hcard'
        have hfilt : E.filter (fun t' => t ≤ t') =
            insert t (E.filter (fun t' => t₁ ≤ t')) := by
          ext t'
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨ht', hle⟩
            rcases hle.eq_or_lt with h | h
            · exact Or.inl h.symm
            · exact Or.inr ⟨ht', hmin t' ht' h⟩
          · rintro (rfl | ⟨ht', hle⟩)
            · exact ⟨ht, le_rfl⟩
            · exact ⟨ht', htt₁.le.trans hle⟩
        have hnot : t ∉ E.filter (fun t' => t₁ ≤ t') := fun h => by
          have := (Finset.mem_filter.1 h).2
          linarith
        rw [hfilt, Finset.sum_insert hnot]
        have := hstep t ht
        rw [hinv t ht t₁ ht₁E htt₁ hmin] at this
        linarith
      · exact hlast t ht fun t' ht' hlt => hU ⟨t', Finset.mem_filter.2 ⟨ht', hlt⟩⟩
  rw [hsl]
  by_cases hEne : E.Nonempty
  · have ht₀ := E.min'_mem hEne
    have hfilt : E.filter (fun t' => E.min' hEne ≤ t') = E :=
      Finset.filter_true_of_mem fun t' ht' => E.min'_le t' ht'
    have := hind _ _ ht₀ le_rfl
    rw [hfilt] at this
    have hinit : b0 K = b0 (hup K (E.min' hEne)) := by
      refine b0_congr _ _ fun i j => ?_
      simp only [hup, pat_inter]
      constructor
      · intro hne
        obtain ⟨lo, hlo, hi, hhi, hIcc⟩ := hpair i j hne
        obtain ⟨z, hz⟩ := hne
        have hzI : z.im ∈ Icc lo hi := hIcc ▸ mem_image_of_mem _ hz
        exact ⟨z, hz, le_trans (E.min'_le lo hlo) hzI.1⟩
      · intro h; exact h.mono inter_subset_left
    rw [hinit]
    exact this
  · rw [Finset.not_nonempty_iff_eq_empty.1 hEne, Finset.sum_empty]
    positivity

end Plane

end RouteAGL
end RSZ
