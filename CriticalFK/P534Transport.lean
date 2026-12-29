import CriticalFK.I01DefsCommon
import CriticalFK.P191MarkedBundle

/-! Transport of the early extraction along a map preserving the sample law.
The geometric assertions are transferred on sample spaces, without requiring
measurability of their uncountable pointwise predicates. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P534
open I01

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

def pullSpatial (x : SpatialData Ω) (ν : Measure Ω') (f : Ω' → Ω) :
    SpatialData Ω' where
  index := x.index
  law := ν
  finite j := x.finite j ∘ f
  limit := x.limit ∘ f
  placement ω j := x.placement (f ω) j

theorem spatial_pullback (x : SpatialData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (hf : Measurable f) (hν : ν.map f = x.law) (hx : IsSpatialExtraction x) :
    IsSpatialExtraction (pullSpatial x ν f) := by
  rcases hx with ⟨hi, hp, hfinite, hlimit, hlaw, hgood⟩
  have : IsProbabilityMeasure (ν.map f) := hν.symm ▸ hp
  have hprob : IsProbabilityMeasure ν :=
    ⟨by simpa only [Measure.map_apply hf MeasurableSet.univ, preimage_univ] using
      (measure_univ (μ := ν.map f))⟩
  refine ⟨hi, hprob, ?_, hlimit.comp hf, ?_, ?_⟩
  · intro j
    refine ⟨(hfinite j).1.comp hf, ?_⟩
    change ν.map (x.finite j ∘ f) = finiteLaw (x.index j)
    rw [← Measure.map_map (hfinite j).1 hf, hν, (hfinite j).2]
  · change ν.map (x.limit ∘ f) = _
    rw [← Measure.map_map hlimit hf, hν, hlaw]
  · exact ae_of_ae_map hf.aemeasurable (hν.symm ▸ hgood)

theorem observations_pullback (x : SpatialData Ω) (ν : Measure Ω')
    (f : Ω' → Ω) (hf : Measurable f) (hν : ν.map f = x.law)
    (T : ℕ → ℝ) (h : HasObservationLimits x T) :
    HasObservationLimits (pullSpatial x ν f) T := by
  refine ⟨fun j q k => (h.1 j q k).comp hf, ?_⟩
  exact ae_of_ae_map hf.aemeasurable (hν.symm ▸ h.2)

theorem variational_pullback (x : SpatialData Ω) (ν : Measure Ω')
    (f : Ω' → Ω) (hf : Measurable f) (hν : ν.map f = x.law)
    (T : ℕ → ℝ) (h : HasVariationalLimits x T) :
    HasVariationalLimits (pullSpatial x ν f) T := by
  refine ⟨fun j q k => (h.1 j q k).comp hf,
    fun j q k => (h.2.1 j q k).comp hf, ?_⟩
  exact ae_of_ae_map hf.aemeasurable (hν.symm ▸ h.2.2)

theorem charts_pullback (x : SpatialData Ω) (ν : Measure Ω')
    (f : Ω' → Ω) (hf : Measurable f)
    (h : ∀ j, @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
      (fun ω => ⟨x.coordinate ω j,(x.coordinate ω j).continuous⟩)) :
    ∀ j, @Measurable Ω' C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
      (fun ω => ⟨(pullSpatial x ν f).coordinate ω j,
        ((pullSpatial x ν f).coordinate ω j).continuous⟩) :=
  fun j => (h j).comp hf

theorem fieldPast_measurable (x : SpatialData Ω)
    (hfinite : ∀ j, Measurable (x.finite j)) (hlimit : Measurable x.limit)
    (hchart : ∀ j, @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
      (fun ω => ⟨x.coordinate ω j,(x.coordinate ω j).continuous⟩)) :
    Measurable (fieldPast x) := by
  exact hlimit.prodMk ((Measurable.of_eval fun j =>
    (P191.measurable_sigma_in _).comp (hfinite j)).prodMk (Measurable.of_eval hchart))

end CriticalFK.P534
