import CriticalFK.P335Sweep
import CriticalFK.P335RingChart
import CriticalFK.P30RingRec

/-! P335: exact minimum-energy flows in deterministic Jordan annuli. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

theorem ae_map_interval_mem {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {η : ℝ → X} (hη : Continuous η) {Γ : Set X}
    (hΓ : ∀ s ∈ Icc (0 : ℝ) 1, η s ∈ Γ) :
    ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)).map η, x ∈ Γ := by
  have hK : MeasurableSet (η '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hη).isClosed.measurableSet
  have hk : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)).map η,
      x ∈ η '' Icc (0 : ℝ) 1 := by
    apply (ae_map_iff hη.measurable.aemeasurable hK).2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs
    exact mem_image_of_mem η hs
  filter_upwards [hk] with x hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact hΓ s hs

/-- The flow of the radial rays, with its finite traffic. -/
theorem ring_flow_ray {L : ℝ} {h : ℂ → ℂ} {D Γa Γb : Set ℂ}
    (H : RingPar L h D Γa Γb) :
    IsProbabilityMeasure ((volume.restrict (Icc (0 : ℝ) 1)).map (ringRay H)) ∧
    (volume.restrict (Icc (0 : ℝ) 1)).map (ringRay H) (crossingFamily D Γa Γb) = 1 ∧
    ∃ σ : ℂ → ℝ≥0∞,
      IsTrafficDensity volume ((volume.restrict (Icc (0 : ℝ) 1)).map (ringRay H)) σ ∧
      energy volume σ = extremalLength volume (crossingFamily D Γa Γb) ∧
      ∫⁻ z, σ z < ∞ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  let Q := μ.map (ringRay H)
  have hQ : IsProbabilityMeasure Q := inferInstance
  let σ := chartDensity (ringChart H) (ENNReal.ofReal (1 / (2 * Real.pi)))
  have ht : IsTrafficDensity volume Q σ := by
    have hd : crs (⟨0, 2 * Real.pi⟩ : ℂ) (⟨L, 0⟩ : ℂ) ≠ 0 := by
      rw [ring_crs]; exact neg_ne_zero.2 (by have := H.pos; positivity)
    have hvS : volume (strip L 0 (0 + 2 * Real.pi)) < ∞ :=
      (volume_strip_le H.pos.le).trans_lt ENNReal.ofReal_lt_top
    have ht := sweep_flow (ringChart H) (⟨-L, 0⟩ : ℂ)
      (⟨0, 2 * Real.pi⟩ : ℂ) (⟨L, 0⟩ : ℂ) hd (ring_strip_subset H.pos)
      (ringRay H) (continuous_ringRay H).measurable
      (fun _ hs => ringChart_corr H hs) hvS (ring_chart_volume_lt_top H)
    rwa [ring_coefficient H.pos] at ht
  have hae : ∀ᵐ γ ∂Q, γ ∈ crossingFamily D Γa Γb :=
    ae_map_interval_mem (continuous_ringRay H) (fun s _ => ringRay_through H s)
  refine ⟨hQ, ?_, σ, ht, ?_, ?_⟩
  · calc Q (crossingFamily D Γa Γb) = Q univ := by
           apply measure_congr
           filter_upwards [hae] with γ hγ
           simp only [mem_univ, hγ]
         _ = 1 := measure_univ
  · apply le_antisymm
    · rw [H.through_eq]; exact ring_density_energy_le H
    · exact extremalLength_le_of_traffic ht.1
        (aemeasurable_arcMeasure Q ht.2.1) hae (le_of_eq ht.2.2)
  · refine lintegral_lt_top_of_energy (measurable_chartDensity _ _) (ringChart H).hT
      (ring_chart_volume_lt_top H) (fun z hz => ?_)
      ((ring_density_energy_le H).trans_lt ENNReal.ofReal_lt_top)
    exact indicator_of_notMem hz _

theorem ring_flow {L : ℝ} {h : ℂ → ℂ} {D Γa Γb : Set ℂ}
    (H : RingPar L h D Γa Γb) :
    ∃ (Q : Measure (Curve ℂ)) (σ : ℂ → ℝ≥0∞),
      IsProbabilityMeasure Q ∧ Q (crossingFamily D Γa Γb) = 1 ∧
      IsTrafficDensity volume Q σ ∧
      energy volume σ = extremalLength volume (crossingFamily D Γa Γb) := by
  obtain ⟨h1, h2, σ, h3, h4, -⟩ := ring_flow_ray H
  exact ⟨_, σ, h1, h2, h3, h4⟩

/-- The first clause of U8.1-cylinder, with no hypotheses from the statement map. -/
theorem jordan_ring_flow (a : JordanRing ℂ) (ha : a.Jordan) :
    ∃ (Q : Measure (Curve ℂ)) (σ : ℂ → ℝ≥0∞),
      IsProbabilityMeasure Q ∧ Q a.through = 1 ∧
      IsTrafficDensity volume Q σ ∧ energy volume σ = extremalLength volume a.through := by
  obtain ⟨g, H, e0, e1, e2⟩ := exists_topRing ha
  obtain ⟨L, h, P⟩ := H.uniform
  have hf := ring_flow P
  rw [← e0, ← e1, ← e2] at hf
  exact hf

end CriticalFK.P335
