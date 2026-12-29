import CriticalFK.P534Transport
import CriticalFK.I01StatementsFieldKernels

/-! Preservation of the full conditional field law under a change of sample
space which preserves the original law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P534
open I01

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem measurable_kernel_pair {E F G : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G] (K : Kernel E F) [IsSFiniteKernel K]
    (target : Ω → E) (past : Ω → G) (ht : Measurable target) (hp : Measurable past) :
    Measurable (fun ω => (K (target ω)).map (fun w => (past ω, w))) := by
  let κ := (Kernel.deterministic past hp) ×ₖ (K.comap target ht)
  have he : (fun ω => (K (target ω)).map (fun w => (past ω, w))) = κ := by
    funext ω
    simp only [κ, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.comap_apply, Measure.dirac_prod]
  rw [he]
  exact κ.measurable

theorem bind_pullback {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) (ν : Measure Ω') (f : Ω' → Ω) (hf : Measurable f)
    (hν : ν.map f = μ) (K : Ω → Measure E) (hK : Measurable K) :
    ν.bind (K ∘ f) = μ.bind K := by
  rw [Measure.bind, ← Measure.map_map hK hf, hν]
  rfl

theorem field_pullback (hk : FieldCompanionExtension)
    (x : SpatialData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (hf : Measurable f) (hν : ν.map f = x.law)
    (ht : Measurable x.target) (hp : Measurable (fieldPast x))
    (h : HasFieldCompanion x) : HasFieldCompanion (pullSpatial x ν f) := by
  haveI : IsMarkovKernel fieldCompanionKernel := hk.1
  obtain ⟨J, walls, hJ, hw, hlaw, he, hfull⟩ := h
  refine ⟨J ∘ f, walls ∘ f, hJ.comp hf, hw.comp hf, ?_, ?_, ?_⟩
  · change ν.map ((fun ω => (x.state ω, J ω, walls ω)) ∘ f) = _
    have hm : Measurable (fun ω => (x.state ω, J ω, walls ω)) :=
      ht.fst.prodMk (hJ.prodMk hw)
    rw [← Measure.map_map hm hf, hν, hlaw]
  · exact ae_of_ae_map hf.aemeasurable (hν.symm ▸ he)
  · change ν.map ((fun ω => (fieldPast x ω, J ω, walls ω)) ∘ f) =
      ν.bind ((fun ω => (fieldCompanionKernel (x.target ω)).map
        (fun w => (fieldPast x ω, w))) ∘ f)
    rw [← Measure.map_map (hp.prodMk (hJ.prodMk hw)) hf, hν, hfull,
      bind_pullback x.law ν f hf hν _ (measurable_kernel_pair _ _ _ ht hp)]

theorem unitCompanion_pullback (x : SpatialData Ω) (ν : Measure Ω') (f : Ω' → Ω)
    (hf : Measurable f) (hν : ν.map f = x.law) (T : ℕ → ℝ)
    (hm : Measurable (fun ω => (x.limit ω, fun g => spatialProfiles g x T ω)))
    (h : HasUnitCompanion x T) : HasUnitCompanion (pullSpatial x ν f) T := by
  obtain ⟨E, m, y, c, c', w, hy, hs, hc, hc', hw, hpos, hprofile⟩ := h
  let _ := m
  refine ⟨E, m, y, c ∘ f, c', w, hy, hs, hc.comp hf, hc', hw,
    ae_of_ae_map hf.aemeasurable (hν.symm ▸ hpos), ?_⟩
  change y.primary.law.map _ =
    (ν.map ((fun ω => ((x.limit ω, c ω), fun g => spatialProfiles g x T ω)) ∘ f)).withDensity _
  rw [← Measure.map_map ((hm.fst.prodMk hc).prodMk hm.snd) hf, hν]
  exact hprofile

end CriticalFK.P534
