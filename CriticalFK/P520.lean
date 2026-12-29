import CriticalFK.P520Ring
import CriticalFK.P514
import CriticalFK.P514Marginals
import CriticalFK.P377Quantiles
import CriticalFK.P418Finite

/-! P520: E9.1, p.157. The winding cost of the prototype band is at least 1 at every size, and finite with
probability tending to 1: otherwise a common extraction along bad sizes has a vanishing flag mesh, and then a
primal walk winds in the band. So every winding quantile is eventually positive and finite. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P520
open I01 S17

/-- The winding cost of one Palm sample. -/
def cost (z : PalmSample) : ℝ≥0∞ := windingCost palmPassage z 0 shellGeometry prototypeShell

theorem cost_measurable : Measurable cost :=
  P372.measurable_windingCost P514.palmPassage_reader 0 _ _

theorem windingLaw_probability (j : ℕ) : IsProbabilityMeasure (windingLaw j) := by
  have := (P514.OrdinaryProbability_of ((2 : ℝ) ^ j) (by positivity)).2.2.2
  exact (Measure.isProbabilityMeasure_map_iff cost_measurable.aemeasurable).2 this

theorem windingLaw_zero (j : ℕ) : windingLaw j {0} = 0 := by
  change (ordinaryLaw ((2 : ℝ) ^ j)).map cost {0} = 0
  rw [Measure.map_apply cost_measurable (measurableSet_singleton _)]
  have : cost ⁻¹' {0} = ∅ := eq_empty_of_forall_notMem fun z hz => by
    have h1 : (1 : ℝ≥0∞) ≤ cost z := winding_pos z
    rw [show cost z = 0 from hz] at h1
    exact absurd h1 (by simp)
  rw [this, measure_empty]

/-- Along an ordinary extraction the winding cost is eventually finite. -/
theorem cost_eventually (hS : I01.PrimalReaders) {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    {ω : Ω} (h : x.NormalizedComparison 0 ω) : ∀ᶠ j in atTop, cost (x.finite 0 j ω) < ∞ := by
  obtain ⟨H, -, hmesh, -, -, -, hunif⟩ := h
  obtain ⟨m, hm, hw⟩ := winding_of_mesh hS
  have hm3 : 0 < m / 3 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous
    (S16.prescribedNormalization (x.limit ω).1.2).continuous) (m / 3) hm3
  filter_upwards [hmesh δ hδ, Metric.tendstoUniformly_iff.1 hunif (m / 3) hm3] with j h1 h2
  obtain ⟨e, he⟩ := P502.uniformization_homeomorph
    (ST1.representative (x.finite 0 j ω).2.1.1.1).1 (x.finite 0 j ω).2.1.1.2
  refine hw (x.finite 0 j ω) e he ?_
  have hnear : ∀ y, dist (S16.prescribedNormalization (x.limit ω).1.2 (H j y)) (e y) < m / 3 := by
    intro y
    have h3 := h2 (H j y)
    rw [Homeomorph.symm_apply_apply] at h3
    rw [← he y]
    first
    | exact h3
    | (rw [P418.uniformization_eq] at h3; exact h3)
  rintro t _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
  have h4 := hcont (h1 t p p')
  have h5 := hnear (ST1.flagInclusion _ t p)
  have h6 := hnear (ST1.flagInclusion _ t p')
  rw [dist_comm] at h5
  have h7 := (dist_triangle4 _ _ _ _).trans_lt (add_lt_add (add_lt_add h5 h4) h6)
  exact h7.le.trans (by linarith)

/-- The winding cost is finite with probability tending to one. -/
theorem windingLaw_top (hS : I01.PrimalReaders) (hE : I01.OrdinaryExtractionExists) {δ : ℝ≥0∞}
    (hδ : 0 < δ) : ∀ᶠ j in atTop, windingLaw j {∞} < δ := by
  by_contra hcon
  have hcon : ∃ᶠ j in atTop, δ ≤ windingLaw j {∞} := by simpa [Filter.Frequently] using hcon
  obtain ⟨n, hn, hbad⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨Ω, _, x, r, hr, hidx, -, hx, -⟩ := hE n (fun _ => 1) hn fun _ => one_pos
  obtain ⟨-, hprob, -, -, -, -, -, hfin, hae, -⟩ := hx
  have hF : ∀ j, MeasurableSet {ω | cost (x.finite 0 j ω) = ∞} := fun j =>
    (cost_measurable.comp (hfin 0 j).1) (measurableSet_singleton _)
  have hlaw : ∀ j, x.law {ω | cost (x.finite 0 j ω) = ∞} = windingLaw (n (r j)) {∞} := by
    intro j
    have hp : x.perimeter 0 j = (2 : ℝ) ^ (n (r j)) := by
      simp [OrdinaryData.perimeter, hidx]
    change _ = (ordinaryLaw ((2 : ℝ) ^ (n (r j)))).map cost {∞}
    rw [Measure.map_apply cost_measurable (measurableSet_singleton _), ← hp, ← (hfin 0 j).2,
      Measure.map_apply (hfin 0 j).1 (cost_measurable (measurableSet_singleton _))]
    rfl
  have hlim := P372.limsup_measure_le (μ := x.law) hF (A := univ) (by
    filter_upwards [hae] with ω hω _
    filter_upwards [cost_eventually hS (hω 0).2.2] with j hj
    exact hj.ne)
  rw [measure_univ, tsub_self] at hlim
  have h2 : δ ≤ limsup (fun j => x.law {ω | cost (x.finite 0 j ω) = ∞}) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun j => (hbad (r j)).trans (hlaw j).symm.le)
  exact absurd (h2.trans hlim) (not_le.2 hδ)

/-- `P377.Quantile_bands_of` for every level below 1. -/
theorem bands (ν : ℕ → Measure ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (h : ∀ᶠ j in atTop, IsProbabilityMeasure (ν j) ∧
      ν j {0} < ENNReal.ofReal (1 - ε) ∧ ν j {∞} < ENNReal.ofReal ε) : S18.QuantileBands ν ε := by
  by_cases h2 : ε < 1 / 2
  · exact P377.Quantile_bands_of ν ε hε h2 h
  filter_upwards [h] with j ⟨hp, h0, htop⟩
  obtain ⟨hq0, hqt⟩ := P377.Quantile_nonzero_finite_of (ν j) ε hp hε hε1 h0 htop
  have hA : S18.A ν ε j = (S18.windingQuantile (ν j) ε).toReal := by
    simp only [S18.A]
    rw [ite_eq_left ⟨hq0, hqt⟩]
  have hpos := S18.A_pos ν ε j
  constructor
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    exact zero_le
  · have hlow : ν j (Iic (ENNReal.ofReal (S18.A ν ε j / 2))) < ENNReal.ofReal (1 - ε) := by
      apply P377.lt_of_lt_quantile
      rw [← ENNReal.ofReal_toReal hqt.ne, ← hA]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
    have hsum : 1 ≤ ν j (Iic (ENNReal.ofReal (S18.A ν ε j / 2))) +
        ν j (Ici (ENNReal.ofReal (S18.A ν ε j / 2))) := by
      rw [← measure_univ (μ := ν j), ← Iic_union_Ici (a := ENNReal.ofReal (S18.A ν ε j / 2))]
      exact measure_union_le _ _
    refine (ENNReal.ofReal_le_ofReal (by linarith : ε / 2 ≤ ε)).trans ?_
    by_contra hc
    have := ENNReal.add_lt_add hlow (not_le.1 hc)
    rw [← ENNReal.ofReal_add (by linarith) hε.le, sub_add_cancel, ENNReal.ofReal_one] at this
    exact (not_le.2 this) hsum

theorem WindingQuantiles_of (h1 : CriticalFK.I01.PrimalReaders)
    (h2 : CriticalFK.I01.OrdinaryExtractionExists) : CriticalFK.I01.WindingQuantiles := by
  intro ε hε hε1
  have h : ∀ᶠ j in atTop, IsProbabilityMeasure (windingLaw j) ∧
      windingLaw j {0} < ENNReal.ofReal (1 - ε) ∧ windingLaw j {∞} < ENNReal.ofReal ε := by
    filter_upwards [windingLaw_top h1 h2 (ENNReal.ofReal_pos.2 hε)] with j hj
    refine ⟨windingLaw_probability j, ?_, hj⟩
    rw [windingLaw_zero]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have hb := bands windingLaw hε hε1 h
  filter_upwards [h] with j ⟨hp, h0, htop⟩
  obtain ⟨hq0, hqt⟩ := P377.Quantile_nonzero_finite_of (windingLaw j) ε hp hε hε1 h0 htop
  refine ⟨hp, hq0, hqt, ?_, hb⟩
  simp only [S18.A]
  rw [ite_eq_left ⟨hq0, hqt⟩]

end CriticalFK.P520

#print axioms CriticalFK.P520.WindingQuantiles_of
#print axioms CriticalFK.P520.bands
#print axioms CriticalFK.I01.WindingQuantiles
