import Mathlib

/-!
# Route A, item 8, milestone M7a: area of a sublevel set by candidate arcs (planar part)


Let `F : ℂ → ℝ` be measurable and `K ⊆ ℂ` measurable. Suppose that at every point of `K` below
level `t`, `F` agrees with one of finitely many *candidates* `g(z) = d + |z − p|`
(`(p, d) ∈ G`, `d ≥ 0`). Then (`area_le_arcs`)

  `area {z ∈ K : F z < t} ≤ Σ_{(p,d) ∈ G} ∫_0^t (u − d)_+ · |arc(p, d, u)| du`,

where `arc(p, d, u)` is the set of angles `θ ∈ (−π, π)` such that the point at distance `u − d`
from `p` in direction `θ` lies in `K` and has `F = u`. This is the `≤` half of Fiala (i): the
front length `Λ(u)` is the sum of the arc lengths `(u − d)|arc|`.

The proof is polar coordinates around each centre `p` (`Complex.lintegral_comp_polarCoord_symm`),
followed by the substitution `u = d + r`.
-/

noncomputable section

namespace RSZ
namespace RouteAGL

open Set MeasureTheory
open scoped ENNReal

/-- The point at distance `r` from `p` in direction `θ`. -/
def circ (p : ℂ) (r θ : ℝ) : ℂ := p + (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)

theorem continuous_circ (p : ℂ) (r : ℝ) : Continuous (circ p r) := by
  unfold circ; fun_prop

theorem norm_cos_add_sin_mul_I (θ : ℝ) :
    ‖((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem norm_circ_sub {p : ℂ} {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖circ p r θ - p‖ = r := by
  unfold circ
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    norm_cos_add_sin_mul_I, mul_one]

/-- The arc of a candidate `(p, d)` at level `u`. -/
def arcSet (K : Set ℂ) (F : ℂ → ℝ) (p : ℂ) (d u : ℝ) : Set ℝ :=
  {θ | θ ∈ Ioo (-Real.pi) Real.pi ∧ circ p (u - d) θ ∈ K ∧ F (circ p (u - d) θ) = u}

variable {K : Set ℂ} {F : ℂ → ℝ}

theorem measurableSet_arcSet (hK : MeasurableSet K) (hF : Measurable F) (p : ℂ) (d u : ℝ) :
    MeasurableSet (arcSet K F p d u) := by
  have hc := (continuous_circ p (u - d)).measurable
  exact measurableSet_Ioo.inter ((hc hK).inter
    (measurableSet_eq_fun (hF.comp hc) measurable_const))

/-- **One candidate.** The part of `{F < t} ∩ K` where `F` equals the candidate `d + |z − p|`
has area at most `∫_0^t (u − d)|arc(p, d, u)| du`. -/
theorem area_piece_le (hK : MeasurableSet K) (hF : Measurable F) (p : ℂ) {d : ℝ} (hd : 0 ≤ d)
    (t : ℝ) :
    volume {z | z ∈ K ∧ F z = d + ‖z - p‖ ∧ F z < t} ≤
      ∫⁻ u in Ioo 0 t, ENNReal.ofReal (u - d) * volume (arcSet K F p d u) := by
  set E := {z | z ∈ K ∧ F z = d + ‖z - p‖ ∧ F z < t} with hEdef
  have hE : MeasurableSet E :=
    hK.inter ((measurableSet_eq_fun hF (measurable_const.add
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable)).inter
      (measurableSet_lt hF measurable_const))
  let φ : ℝ → ℝ≥0∞ := (Ioo 0 t).indicator
    (fun u => ENNReal.ofReal (u - d) * volume (arcSet K F p d u))
  have hpol : ∀ q : ℝ × ℝ, Complex.polarCoord.symm q = circ 0 q.1 q.2 := by
    intro q; simp [circ]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * E.indicator 1 (p + circ 0 r θ) ≤
        φ (r + d) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have hpc : ∀ θ, p + circ 0 r θ = circ p (r + d - d) θ := by
      intro θ; simp [circ]
    by_cases ht : r + d < t
    · have hmem : r + d ∈ Ioo 0 t := ⟨by linarith, ht⟩
      simp only [φ, indicator_of_mem hmem, add_sub_cancel_right]
      calc ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * E.indicator 1 (p + circ 0 r θ)
          ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r * (arcSet K F p d (r + d)).indicator 1 θ := by
            refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => ?_
            gcongr
            by_cases hθE : p + circ 0 r θ ∈ E
            · have h1 : (arcSet K F p d (r + d)).indicator (1 : ℝ → ℝ≥0∞) θ = 1 := by
                refine indicator_of_mem ?_ _
                obtain ⟨k1, k2, -⟩ := hθE
                rw [hpc] at k1 k2
                refine ⟨hθ, k1, ?_⟩
                rw [k2, norm_circ_sub (by linarith)]
                ring
              rw [h1, indicator_of_mem hθE]
              rfl
            · rw [indicator_of_notMem hθE]; exact bot_le
        _ = ENNReal.ofReal r *
              ∫⁻ θ in Ioo (-Real.pi) Real.pi, (arcSet K F p d (r + d)).indicator 1 θ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal r * volume (arcSet K F p d (r + d)) := by
            gcongr
            calc ∫⁻ θ in Ioo (-Real.pi) Real.pi, (arcSet K F p d (r + d)).indicator 1 θ
                ≤ ∫⁻ θ, (arcSet K F p d (r + d)).indicator 1 θ := setLIntegral_le_lintegral _ _
              _ = volume (arcSet K F p d (r + d)) :=
                  lintegral_indicator_one (measurableSet_arcSet hK hF p d _)
    · have h0 : ∀ θ, E.indicator (1 : ℂ → ℝ≥0∞) (p + circ 0 r θ) = 0 := by
        intro θ
        refine indicator_of_notMem ?_ _
        rintro ⟨-, k2, k3⟩
        rw [hpc] at k2 k3
        rw [norm_circ_sub (by linarith)] at k2
        push Not at ht
        linarith
      simp only [h0, mul_zero, lintegral_zero]
      exact bot_le
  calc volume E = ∫⁻ z, E.indicator 1 z := (lintegral_indicator_one hE).symm
    _ = ∫⁻ w, E.indicator 1 (p + w) := (lintegral_add_left_eq_self _ p).symm
    _ = ∫⁻ q in polarCoord.target,
          ENNReal.ofReal q.1 • E.indicator 1 (p + Complex.polarCoord.symm q) :=
        (Complex.lintegral_comp_polarCoord_symm _).symm
    _ = ∫⁻ r in Ioi 0, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * E.indicator 1 (p + circ 0 r θ) := by
        simp only [hpol, smul_eq_mul]
        rw [polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
        refine ((ENNReal.measurable_ofReal.comp measurable_fst).mul ?_).aemeasurable
        refine (measurable_one.indicator hE).comp (measurable_const.add ?_)
        exact (show Continuous fun q : ℝ × ℝ => circ 0 q.1 q.2 by
          unfold circ; fun_prop).measurable
    _ ≤ ∫⁻ r in Ioi 0, φ (r + d) := setLIntegral_mono' measurableSet_Ioi hinner
    _ ≤ ∫⁻ r, φ (r + d) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ u, φ u := lintegral_add_right_eq_self φ d
    _ = ∫⁻ u in Ioo 0 t, ENNReal.ofReal (u - d) * volume (arcSet K F p d u) :=
        lintegral_indicator measurableSet_Ioo _

/-- **Area by candidate arcs.** If below level `t` every point of `K` is realized by one of the
candidates in `G`, the area of `{F < t} ∩ K` is at most the sum of the arc integrals. -/
theorem area_le_arcs (hK : MeasurableSet K) (hF : Measurable F) (G : Finset (ℂ × ℝ))
    (hG : ∀ g ∈ G, 0 ≤ g.2) (t : ℝ)
    (hcov : ∀ z ∈ K, F z < t → ∃ g ∈ G, F z = g.2 + ‖z - g.1‖) :
    volume {z | z ∈ K ∧ F z < t} ≤
      ∑ g ∈ G, ∫⁻ u in Ioo 0 t, ENNReal.ofReal (u - g.2) * volume (arcSet K F g.1 g.2 u) := by
  calc volume {z | z ∈ K ∧ F z < t}
      ≤ volume (⋃ g ∈ G, {z | z ∈ K ∧ F z = g.2 + ‖z - g.1‖ ∧ F z < t}) := by
        refine measure_mono fun z ⟨hz, hzt⟩ => ?_
        obtain ⟨g, hg, he⟩ := hcov z hz hzt
        exact mem_biUnion hg ⟨hz, he, hzt⟩
    _ ≤ ∑ g ∈ G, volume {z | z ∈ K ∧ F z = g.2 + ‖z - g.1‖ ∧ F z < t} :=
        measure_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun g hg => area_piece_le hK hF g.1 (hG g hg) t

end RouteAGL
end RSZ
