import CriticalFK.P01Field
import NonposCharge.Proofs.S16Rea

/-! Transfer from a white-noise realization to any normalized field, including
nonmeasurable almost-sure predicates. The coordinate-realization argument is
unchanged; normalization now includes dimension two. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric PositiveQMetric.Bridges HigherDimLQGMetric NonposCharge
open NonposCharge.Proofs
open scoped NNReal ENNReal
namespace CriticalFK.P01.Law
variable {d : ℕ}
theorem ae_mem_of_noise [NeZero d] (hd : 2 ≤ d) {K : NoiseKernel d} (A : Set (Distribution d))
    (hA : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, S.h ω ∈ A)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} (S₀ : Setup K P₀)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) (h' : Ω₁ → Distribution d) (hm : Measurable h') (hlaw : P₁.map h' = P₀.map S₀.h) :
    ∀ᵐ ω ∂P₁, h' ω ∈ A := by
  have := S₀.isProbabilityMeasure
  have mh : Measurable S₀.h := (Field.normalized_setup hd S₀).1.measurable
  let Y : Ω₀ → ℕ → ℝ := fun ω i => S₀.W (coordBasis d i) ω
  have mY : Measurable Y := measurable_pi_iff.2 fun i => S₀.whiteNoise.measurable _
  let T : Ω₀ → Distribution d × (ℕ → ℝ) := fun ω => (S₀.h ω, Y ω)
  have mT : Measurable T := mh.prodMk mY
  let W' : WhiteNoiseIndex d → Distribution d × (ℕ → ℝ) → ℝ := fun f p => coordLim (coordBasis d) f p.2
  have mW : ∀ f, Measurable (W' f) := fun f => (measurable_coordLim _ f).comp measurable_snd
  have hWT : ∀ f, (fun ω => W' f (T ω)) =ᵐ[P₀] S₀.W f := fun f => ae_coordLim_eq S₀.whiteNoise hasCoordExpansion_coordBasis f
  have hW' : IsWhiteNoise (P₀.map T) W' := isWhiteNoise_map mW mT (isWhiteNoise_congr S₀.whiteNoise (fun f => (mW f).comp mT) hWT)
  obtain ⟨S', hS'⟩ := Setup.exists_setup hW' K
  have e : ∀ᵐ ω ∂P₀, S'.h (T ω) = S₀.h ω := h_comp_ae_eq mT S₀ S' (by rw [hS']; exact hWT)
  have mh' : Measurable S'.h := (Field.normalized_setup hd S').1.measurable
  have e' : S'.h =ᵐ[P₀.map T] Prod.fst := S14.distribution_ae_eq_of_pairings fun φ => by
    have m1 : Measurable fun p => S'.h p φ := (measurable_distOn_apply φ).comp mh'
    have m2 : Measurable fun p : Distribution d × (ℕ → ℝ) => p.1 φ := (measurable_distOn_apply φ).comp measurable_fst
    refine (ae_map_iff mT.aemeasurable (measurableSet_eq_fun m1 m2)).2 ?_
    filter_upwards [e] with ω h
    exact congrArg (fun η : Distribution d => η φ) h
  have h1 : ∀ᵐ x ∂(P₀.map S₀.h), x ∈ A := by
    refine ae_fst_of_ae_joint P₀ mh mY A ?_
    filter_upwards [hA S', e'] with p h1 h2
    rwa [h2] at h1
  exact ae_of_ae_map hm.aemeasurable (hlaw ▸ h1)

end CriticalFK.P01.Law
