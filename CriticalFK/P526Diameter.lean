import CriticalFK.P526Endpoint
import CriticalFK.P387Chains

/-! P526: the diameter is tight (p. 180). Vertices are dense on the common space. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

theorem U10_10_diameter_sphere_core (hE : CommonExtractionExists) (hR : P9_9) (hP : P8_5)
    (hmod : I01.U10_10_contradiction) : I01.U10_10_diameter_sphere := by
  intro η hη
  obtain ⟨r, hr0, hr⟩ := hmod 1 one_pos (η/4) (by linarith)
  obtain ⟨M, hM0, hM⟩ := P387.deterministic_diameter (X := ST1.Sphere) hr0
  refine ⟨M, hM0, ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  have hstep : ∀ k : ℕ, ∃ n ≥ k, ENNReal.ofReal η < ST1.sampleMeasure (S19.size n)
      {s : S19.FiniteSample n | ∃ u v, M * b n < S19.primalDistance s u v} := fun k => by
    obtain ⟨n, hn, h⟩ := frequently_atTop.mp hcon k
    exact ⟨n, hn, not_le.mp h⟩
  choose n hn hfail using hstep
  obtain ⟨Ω, mΩ, x, s, ξ, D, c, hs, hidx, hx, hD, hc, hloc⟩ := rigid_extraction hE hR n
    (tendsto_atTop_mono hn tendsto_id)
  have hprob : IsProbabilityMeasure x.law := hx.1.2.1
  have hmeas : ∀ n, MeasurableSet
      {s : S19.FiniteSample n | ∃ u v, M * b n < S19.primalDistance s u v} := fun n => by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
      measurableSet_lt measurable_const (P508.primalDistance_measurable n u v)
  let B : ℕ → ℕ → Set Ω := fun m j => if m = 0 then
    {ω | samp x ω j ∈ S19.EndpointFailure b (x.index j) r 1} else ∅
  have hB : ∀ m, ∀ᶠ j in atTop, x.law (B m j) ≤ ENNReal.ofReal (η / 4 * (1/2)^m) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      filter_upwards [(index_tendsto hx).eventually hr] with j hj
      simp only [B, ite_true, pow_zero, mul_one]
      rw [law_preimage hx j (P508.endpointFailure_measurable b _ _ _)]
      exact hj
    · exact Eventually.of_forall fun j => by simp [B, hm]
  obtain ⟨ω, hf, q, hq, hbad, hgood⟩ := exists_sample x.law
    (fun j => samp_measurable hx j (hmeas (x.index j))) (η := ENNReal.ofReal η)
    (fun j => by
      refine le_of_le_of_eq ?_ (law_preimage hx j (hmeas _)).symm
      rw [hidx]
      exact (hfail (s j)).le) hB (tail_sum hη) (flagFine_ae hP x hx)
  obtain ⟨k, h1, h2⟩ := ((hgood 0).and
    (hq.tendsto_atTop.eventually (hf.dense (ε := r/3) (by linarith)))).exists
  obtain ⟨u, v, huv⟩ := hbad k
  have hb := b_pos (x.index (q k))
  have h3 := hM (fun u => loc x ω (q k) u) (fun u v => cost x ω (q k) u v)
    (fun u v w => by
      unfold cost
      rw [← add_div]
      exact div_le_div_of_nonneg_right (primal_triangle (samp x ω (q k)) u v w) hb.le)
    h2 (fun u v h => by
      unfold cost
      rw [div_le_iff₀ hb]
      by_contra hlt
      refine h1 ?_
      simp only [B, ite_true]
      exact ⟨u, v, h, not_le.mp hlt⟩) u v
  unfold cost at h3
  rw [div_le_iff₀ hb] at h3
  exact absurd huv (not_lt.mpr h3)

end CriticalFK.P526
