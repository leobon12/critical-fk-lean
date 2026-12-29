import CriticalFK.P208CarpetSide
import CriticalFK.P208CountExchange

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open S10 P202 P209

/-- The count of loops supported on a recorded carpet. Infinite-mass
junk values of the original count are first set to zero. -/
def carpetFieldCount {U : Window} (K : Kernel (Fld U) Wall) :
    Kernel (Layer × Fld U) Wall :=
  eventKernel ((finitePart K).comap Prod.snd measurable_snd)
    {x | x.2 ∈ carpetLoopEvent U x.1.1}

instance carpetFieldCount_sfinite {U : Window} (K : Kernel (Fld U) Wall) :
    IsSFiniteKernel (carpetFieldCount K) := by unfold carpetFieldCount; infer_instance

theorem carpetFieldCount_apply {U : Window} (K : Kernel (Fld U) Wall)
    (A : Layer) (T : Fld U) :
    carpetFieldCount K (A, T) = (finitePart K T).restrict (carpetLoopEvent U A) := by
  have hE : MeasurableSet {x : (Layer × Fld U) × Wall |
      x.2 ∈ carpetLoopEvent U x.1.1} :=
    (measurable_carpetLoopEvent U).preimage (measurable_fst.fst.prodMk measurable_snd)
  rw [carpetFieldCount, eventKernel_apply _ hE]
  rfl

/-- The field and its eligible loop count, in one layer fibre. -/
def carpetCountFibre {U : Window} (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    (K : Kernel (Fld U) Wall) : Kernel Layer (Fld U × Wall) :=
  (fibre U P).compProd (carpetFieldCount K)

instance carpetCountFibre_sfinite {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P] (K : Kernel (Fld U) Wall) :
    IsSFiniteKernel (carpetCountFibre P K) := by unfold carpetCountFibre; infer_instance

theorem carpetCountFibre_apply {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    (K : Kernel (Fld U) Wall) (A : Layer) :
    carpetCountFibre P K A = (fibre U P A).compProd
      ((finitePart K).restrict (measurableSet_carpetLoopEvent U A)) := by
  rw [carpetCountFibre, Kernel.compProd_apply_eq_compProd_sectR]
  congr 1
  apply Kernel.ext
  intro T
  exact carpetFieldCount_apply K A T

/-- Constancy of the carpet-supported count is independence of the full
field from that count in its original layer fibre. -/
theorem carpetCountFibre_product {U : Window}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (K : Kernel (Fld U) Wall)
    (hfin : ∀ᵐ T ∂P.map Prod.fst, K T univ < ∞)
    (hc : ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure Wall, IsFiniteMeasure ν ∧
      ∀ᵐ T ∂fibre U P A, (K T).restrict (carpetLoopEvent U A) = ν) :
    ∀ᵐ A ∂P.map Prod.snd,
      carpetCountFibre P K A = (fibre U P A).prod (carpetCountFibre P K A).snd := by
  filter_upwards [hc, fibre_ae_of_field_ae hfin] with A hA hf
  obtain ⟨ν, hν, he⟩ := hA
  let := hν
  rw [carpetCountFibre_apply]
  apply constant_count_product (fibre U P A)
    ((finitePart K).restrict (measurableSet_carpetLoopEvent U A)) (ν := ν)
  filter_upwards [hf, he] with T hT hE
  rw [Kernel.restrict_apply, finitePart_eq K hT]
  exact hE

/-- The selected loop can be observed jointly with the layer before the
field is sampled from its original Gaussian layer fibre. This is an
unnormalized identity, including zero-mass observations. -/
theorem carpet_count_exchange {U : Window}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (K : Kernel (Fld U) Wall)
    (hfin : ∀ᵐ T ∂P.map Prod.fst, K T univ < ∞)
    (hc : ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure Wall, IsFiniteMeasure ν ∧
      ∀ᵐ T ∂fibre U P A, (K T).restrict (carpetLoopEvent U A) = ν) :
    ((P.map Prod.snd).compProd (carpetCountFibre P K)).map
        (fun x => ((x.1, x.2.2), x.2.1)) =
      ((P.map Prod.snd).compProd ((carpetCountFibre P K).map Prod.snd)).compProd
        ((fibre U P).comap Prod.fst measurable_fst) :=
  count_exchange _ _ _ (carpetCountFibre_product K hfin hc)

end CriticalFK.P208
