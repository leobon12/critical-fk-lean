import CriticalFK.P208CarpetExperiment
import CriticalFK.P208LayerCountJoint

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- Counted loops supported on the observed layer, in the original
field/layer experiment. The restriction is unnormalized. -/
def carpetJoint {U : Window} (P : Measure (Fld U × Layer))
    (K : Kernel (Fld U) Wall) : Measure ((Fld U × Layer) × Wall) :=
  (P.compProd ((finitePart K).comap Prod.fst measurable_fst)).restrict
    {x | x.2 ∈ carpetLoopEvent U x.1.2}

theorem measurable_carpetJoint_event (U : Window) :
    MeasurableSet {x : (Fld U × Layer) × Wall |
      x.2 ∈ carpetLoopEvent U x.1.2} :=
  (measurable_carpetLoopEvent U).preimage (measurable_fst.snd.prodMk measurable_snd)

instance carpetJoint_sfinite {U : Window} (P : Measure (Fld U × Layer))
    [SFinite P] (K : Kernel (Fld U) Wall) : SFinite (carpetJoint P K) := by
  unfold carpetJoint
  infer_instance

/-- Restricting to loops on the carpet preserves finite expected mass. -/
theorem carpetJoint_finite_expected {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    (K : Kernel (Fld U) Wall)
    [IsFiniteMeasure ((P.map Prod.fst).compProd (finitePart K))] :
    IsFiniteMeasure (carpetJoint P K) := by
  have := counted_joint_finite P measurable_fst (finitePart K)
  unfold carpetJoint
  infer_instance

theorem carpetJoint_eq_compProd {U : Window} (P : Measure (Fld U × Layer))
    [SFinite P] (K : Kernel (Fld U) Wall) :
    carpetJoint P K = P.compProd ((carpetFieldCount K).comap Prod.swap measurable_swap) := by
  rw [carpetJoint, ← compProd_eventKernel _ _ (measurable_carpetJoint_event U)]
  congr 1
  apply Kernel.ext
  intro x
  rw [eventKernel_apply _ (measurable_carpetJoint_event U)]
  simp only [Kernel.comap_apply]
  rw [carpetFieldCount_apply]
  rfl

/-- The fibre construction is exactly a permutation of the original
counted experiment; in particular the layer has not been resampled. -/
theorem carpetJoint_disintegration {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    (K : Kernel (Fld U) Wall) :
    (carpetJoint P K).map (fun x => (x.1.2, (x.1.1, x.2))) =
      (P.map Prod.snd).compProd (carpetCountFibre P K) := by
  have h := map_compProd_readout P measurable_swap
    ((carpetFieldCount K).comap Prod.swap measurable_swap) (carpetFieldCount K)
    (ae_of_all _ fun _ => rfl)
  rw [carpetJoint_eq_compProd]
  unfold carpetCountFibre
  rw [← Measure.compProd_assoc', fibre_joint, ← h]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Observing the layer and counted loop leaves the field's original
layer fibre. This identity is on the actual original joint measure. -/
theorem carpetJoint_exchange {U : Window}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (K : Kernel (Fld U) Wall)
    (hfin : ∀ᵐ T ∂P.map Prod.fst, K T univ < ⊤)
    (hc : ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure Wall, IsFiniteMeasure ν ∧
      ∀ᵐ T ∂fibre U P A, (K T).restrict (carpetLoopEvent U A) = ν) :
    (carpetJoint P K).map (fun x => ((x.1.2, x.2), x.1.1)) =
      ((P.map Prod.snd).compProd ((carpetCountFibre P K).map Prod.snd)).compProd
        ((fibre U P).comap Prod.fst measurable_fst) := by
  have h := congrArg (fun μ : Measure (Layer × (Fld U × Wall)) =>
    μ.map (fun x => ((x.1, x.2.2), x.2.1))) (carpetJoint_disintegration P K)
  rw [Measure.map_map (by fun_prop) (by fun_prop), carpet_count_exchange K hfin hc] at h
  exact h

/-- Counting and the incidence restriction preserve null events of the
original whole field law. This does not assert fibrewise absolute continuity. -/
theorem carpetJoint_field_ac {U : Window}
    (P : Measure (Fld U × Layer)) [SFinite P] (K : Kernel (Fld U) Wall) :
    (carpetJoint P K).map (fun x => x.1.1) ≪ P.map Prod.fst := by
  rw [carpetJoint_eq_compProd]
  exact map_compProd_first_ac P
    ((carpetFieldCount K).comap Prod.swap measurable_swap) measurable_fst

end CriticalFK.P208
