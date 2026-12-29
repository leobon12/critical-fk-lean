import CriticalFK.P1331Nuisance
import CriticalFK.P162WalkCoupling
import CriticalFK.P33Paths

/-! P1507. A uniformly small step path is close to the zero path in the local J1 topology. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P1507
open I01

lemma step_eval (t₀ : ℝ≥0) (t : ℝ≥0) : ∃ k : ℕ, ∀ x : ℕ → EuclideanSpace ℝ (Fin 2),
    (GMCTilings.stepPath t₀ x : S12.SidePath) t = x k := by
  by_cases h : 0 < t₀
  · exact ⟨⌊t / t₀⌋₊, fun x => P33.stepPath_eval h x t⟩
  · refine ⟨0, fun x => ?_⟩
    unfold GMCTilings.stepPath
    rw [dite_eq_right h]

/-- All prefixes of the word have displacement at most η P in both coordinates. -/
def Flat (η P : ℝ) (w : List S08.RawMove) : Prop :=
  ∀ k, |((wordEndpoint (w.take k)).1 : ℝ) / P| ≤ η ∧ |((wordEndpoint (w.take k)).2 : ℝ) / P| ≤ η

lemma flat_nhds {U : Set S12.SidePath} (hU : U ∈ 𝓝 P1331.zeroPath) :
    ∃ η : ℝ, 0 < η ∧ ∀ (P : ℝ) (w : List S08.RawMove), Flat η P w → stepWordPath P w ∈ U := by
  obtain ⟨ε, hε, hsub⟩ := EMetric.mem_nhds_iff.1 hU
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨T, hT⟩ := ENNReal.exists_inv_two_pow_lt hε2.ne'
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε2
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨r / 2, by positivity, fun P w hw => hsub ?_⟩
  rw [← P1331.empty_path P]
  have H : GMCTilings.CadlagPath.luDist (stepWordPath P w) (stepWordPath P []) ≤
      (r : ℝ≥0∞) + 2⁻¹ ^ T := by
    refine GMCTilings.CadlagPath.luDist_le_of_forall_le fun t _ => ?_
    obtain ⟨k, hk⟩ := step_eval (Real.toNNReal (1 / F05.peelingTime P)) t
    unfold stepWordPath
    rw [hk, hk, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have h1 := P162.pairVector_dist_le
      (((wordEndpoint (w.take k)).1 : ℝ) / P, ((wordEndpoint (w.take k)).2 : ℝ) / P)
      (((wordEndpoint (([] : List S08.RawMove).take k)).1 : ℝ) / P,
        ((wordEndpoint (([] : List S08.RawMove).take k)).2 : ℝ) / P)
    have h2 := hw k
    have e : wordEndpoint (([] : List S08.RawMove).take k) = (0, 0) := by simp [wordEndpoint]
    refine h1.trans ?_
    simp only [e, Int.cast_zero, zero_div, sub_zero]
    linarith [h2.1, h2.2]
  exact (GMCTilings.CadlagPath.edist_le_luDist _ _).trans_lt
    (H.trans_lt ((ENNReal.add_lt_add hr hT).trans_eq (ENNReal.add_halves ε)))

attribute [local instance] P1331.pathMetric

lemma flat_dist {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ (P : ℝ) (w : List S08.RawMove),
    Flat η P w → dist (stepWordPath P w) P1331.zeroPath ≤ δ := by
  obtain ⟨η, hη, H⟩ := flat_nhds (Metric.closedBall_mem_nhds P1331.zeroPath hδ)
  exact ⟨η, hη, fun P w hw => H P w hw⟩

end CriticalFK.P1507
