import CriticalFK.P206CollarProduct
import CriticalFK.P200Field
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Removing the unobserved parent-wall mark from the arc intensity. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10

/-- Equality of the joint measures determines each measurable window's
intensity almost everywhere, even for kernels of infinite total mass. -/
theorem kernel_window_ae_eq_of_joint_map
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [SigmaFinite μ]
    (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel A C) [IsSFiniteKernel η]
    (f : B → C) (hf : Measurable f)
    (h : (μ.compProd κ).map (fun x => (x.1, f x.2)) = μ.compProd η)
    {E : Set C} (hE : MeasurableSet E) :
    (fun a => κ a (f ⁻¹' E)) =ᵐ[μ] (fun a => η a E) := by
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (κ.measurable_coe (hf hE)) (η.measurable_coe hE)
  intro T hT _
  have he := congrArg (fun ν : Measure (A × C) => ν (T ×ˢ E)) h
  have hm : Measurable (fun x : A × B => (x.1, f x.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  rw [Measure.map_apply hm (hT.prod hE)] at he
  have hs : (fun x : A × B => (x.1, f x.2)) ⁻¹' (T ×ˢ E) = T ×ˢ (f ⁻¹' E) := rfl
  rw [hs, Measure.compProd_apply_prod hT (hf hE),
    Measure.compProd_apply_prod hT hE] at he
  exact he

/-- The two chosen arc kernels have the same unmarked window masses.
Only their defining joint-measure identities in `L6_2_initial` are used. -/
theorem markedArc_window_ae_eq (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    {E : Set ArcData} (hE : MeasurableSet E) :
    (fun J => markedArcIntensity p B J (Prod.snd ⁻¹' E)) =ᵐ[auxiliaryLaw]
      (fun J => arcIntensity p B J E) := by
  have h := hL p B hball
  let := h.2.2.2.1.1
  let := h.2.1.1
  apply kernel_window_ae_eq_of_joint_map auxiliaryLaw
    (markedArcIntensity p B) (arcIntensity p B) Prod.snd measurable_snd _ hE
  rw [h.2.2.2.1.2, Measure.map_map
    (measurable_fst.prodMk measurable_snd.snd)
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)),
    h.2.1.2]
  rfl

/-- Collar localization applies to observed arcs without retaining or
restricting their unobserved parent loops. -/
theorem markedArc_collar_window (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B) (V : Window) :
    ∃ K : Kernel (LocalAuxiliaryField V) ArcData,
      ∀ E : Set ArcData, MeasurableSet E →
        (∀ a ∈ E, a.arc.trace ⊆ onSphere V) →
        (fun J => markedArcIntensity p B J (Prod.snd ⁻¹' E)) =ᵐ[auxiliaryLaw]
          (fun J => K (localField V J) E) := by
  obtain ⟨K, hK⟩ := (hL p B hball).2.2.2.2.2.2.2.2.2.1 V
  refine ⟨K, fun E hE hEV => ?_⟩
  filter_upwards [markedArc_window_ae_eq hL p B hball hE, hK] with J hJ hloc
  rw [hJ, ← hloc, Measure.restrict_apply hE]
  congr 1
  exact (inter_eq_left.mpr hEV).symm

/-- The actual product intensity satisfies the collar rectangle bound.
The remaining input is a bound on the first loop's local-field law. -/
theorem doubleLaw_rectangle_le_of_collar_density
    (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) (V : Window)
    {E : Set S10.Wall} {F : Set ArcData} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) (c : ℝ≥0∞)
    (hbound : ((auxiliaryLaw.compProd (loopIntensity p)).restrict
      (Prod.snd ⁻¹' E)).map (fun x => localField V x.1) ≤
        c • auxiliaryLaw.map (localField V)) :
    doubleLaw p q B {x | x.outer ∈ E ∧ x.observed ∈ F} ≤
      c * arcCampbell q B (Prod.snd ⁻¹' F) := by
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  obtain ⟨K, hK⟩ := markedArc_collar_window hL q B hball V
  have h := conditional_product_rectangle_le_of_local_density auxiliaryLaw
    (loopIntensity p) (markedArcIntensity q B) hE (measurable_snd hF)
    (localField V) (P200.Aux.measurable_part V) (fun J => K J F)
    (K.measurable_coe hF) (hK F hF hFV) c hbound
  have he : (auxiliaryLaw.compProd (markedArcIntensity q B))
      (Prod.snd ⁻¹' (Prod.snd ⁻¹' F)) = arcCampbell q B (Prod.snd ⁻¹' F) := by
    rw [(hL q B hball).2.2.2.1.2, Measure.map_apply
      (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
      (measurable_snd (measurable_snd hF))]
    rfl
  rw [he] at h
  exact h

end CriticalFK.P206
