import CriticalFK.P208CarpetJoint
import CriticalFK.P208MarkedCount

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
namespace CriticalFK.P208
open S10 P202 P209

/-- Retain the relative lift when deciding whether a counted loop is
supported on a revealed carpet. -/
def markedCarpetEvent (U : Window) (A : Layer) : Set (Wall × ℝ) :=
  Prod.fst ⁻¹' carpetLoopEvent U A

theorem measurable_markedCarpetEvent (U : Window) :
    MeasurableSet {x : Layer × (Wall × ℝ) | x.2 ∈ markedCarpetEvent U x.1} :=
  (measurable_carpetLoopEvent U).preimage (measurable_fst.prodMk measurable_snd.fst)

theorem measurableSet_markedCarpetEvent (U : Window) (A : Layer) :
    MeasurableSet (markedCarpetEvent U A) :=
  measurable_fst (measurableSet_carpetLoopEvent U A)

/-- The count-constancy argument also retains an arbitrary real mark;
its local versions must retain that same mark. -/
theorem fibre_marked_carpet_count_constant {U : Window} (hU : ZBAdmissible U)
    (hne : (points U).Nonempty) {c a b : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c a b P)
    (K : Kernel (Fld U) (Wall × ℝ))
    (hfin : ∀ᵐ T ∂P.map Prod.fst, K T univ < ⊤)
    (hlocal : ∀ F : Finset (ℕ × ℕ), ∃ C : Window, C ≤ U ∧
      Disjoint (points C) (points (fb F)) ∧
      ∃ L : Kernel (Fld C) (Wall × ℝ), ∀ᵐ T ∂P.map Prod.fst,
        (K.restrict (measurable_fst (measurableSet_inside (oc F)))) T =
          L (restrictField C T)) :
    ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure (Wall × ℝ), IsFiniteMeasure ν ∧
      ∀ᵐ T ∂fibre U P A,
        (K.restrict (measurableSet_markedCarpetEvent U A)) T = ν := by
  let := P206.wall_standardBorel
  exact fibre_carpet_count_constant hU hne hP K hfin
    (markedCarpetEvent U) (measurableSet_markedCarpetEvent U)
    (fun F => {z : Wall × ℝ | z.1.loop.trace ⊆ onSphere (oc F)})
    (fun F => measurable_fst (measurableSet_inside (oc F)))
    (fun A F hF z hz => (carpetLoopEvent_iff U A z.1).1 hz |>.2 F hF) hlocal

def markedCarpetFieldCount {U : Window} (K : Kernel (Fld U) (Wall × ℝ))
    [IsSFiniteKernel K] :
    Kernel (Layer × Fld U) (Wall × ℝ) :=
  eventKernel (K.comap Prod.snd measurable_snd)
    {x | x.2 ∈ markedCarpetEvent U x.1.1}

instance markedCarpetFieldCount_sfinite {U : Window}
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] :
    IsSFiniteKernel (markedCarpetFieldCount K) := by
  unfold markedCarpetFieldCount
  infer_instance

theorem markedCarpetFieldCount_apply {U : Window}
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] (A : Layer) (T : Fld U) :
    markedCarpetFieldCount K (A, T) = (K T).restrict (markedCarpetEvent U A) := by
  have hE : MeasurableSet {x : (Layer × Fld U) × (Wall × ℝ) |
      x.2 ∈ markedCarpetEvent U x.1.1} :=
    (measurable_markedCarpetEvent U).preimage (measurable_fst.fst.prodMk measurable_snd)
  rw [markedCarpetFieldCount, eventKernel_apply _ hE]
  rfl

def markedCarpetCountFibre {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] :
    Kernel Layer (Fld U × (Wall × ℝ)) :=
  (fibre U P).compProd (markedCarpetFieldCount K)

instance markedCarpetCountFibre_sfinite {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] :
    IsSFiniteKernel (markedCarpetCountFibre P K) := by
  unfold markedCarpetCountFibre
  infer_instance

theorem markedCarpetCountFibre_apply {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] (A : Layer) :
    markedCarpetCountFibre P K A = (fibre U P A).compProd
      (K.restrict (measurableSet_markedCarpetEvent U A)) := by
  rw [markedCarpetCountFibre, Kernel.compProd_apply_eq_compProd_sectR]
  congr 1
  apply Kernel.ext
  intro T
  exact markedCarpetFieldCount_apply K A T

theorem markedCarpetCountFibre_product {U : Window}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K]
    (hc : ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure (Wall × ℝ), IsFiniteMeasure ν ∧
      ∀ᵐ T ∂fibre U P A, (K T).restrict (markedCarpetEvent U A) = ν) :
    ∀ᵐ A ∂P.map Prod.snd,
      markedCarpetCountFibre P K A =
        (fibre U P A).prod (markedCarpetCountFibre P K A).snd := by
  filter_upwards [hc] with A hA
  obtain ⟨ν, hν, he⟩ := hA
  let := hν
  rw [markedCarpetCountFibre_apply]
  exact constant_count_product (fibre U P A)
    (K.restrict (measurableSet_markedCarpetEvent U A)) he

def markedCarpetJoint {U : Window} (P : Measure (Fld U × Layer))
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] :
    Measure ((Fld U × Layer) × (Wall × ℝ)) :=
  P.compProd ((markedCarpetFieldCount K).comap Prod.swap measurable_swap)

instance markedCarpetJoint_sfinite {U : Window} (P : Measure (Fld U × Layer))
    [SFinite P] (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] :
    SFinite (markedCarpetJoint P K) := by unfold markedCarpetJoint; infer_instance

/-- This is the original counted experiment, restricted to incidence;
the real mark is neither discarded nor resampled. -/
theorem markedCarpetJoint_eq_restrict {U : Window} (P : Measure (Fld U × Layer))
    [SFinite P] (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] :
    markedCarpetJoint P K = (P.compProd (K.comap Prod.fst measurable_fst)).restrict
      {x | x.2 ∈ markedCarpetEvent U x.1.2} := by
  have hE : MeasurableSet {x : (Fld U × Layer) × (Wall × ℝ) |
      x.2 ∈ markedCarpetEvent U x.1.2} :=
    (measurable_markedCarpetEvent U).preimage (measurable_fst.snd.prodMk measurable_snd)
  rw [markedCarpetJoint, ← compProd_eventKernel _ _ hE]
  congr 1
  apply Kernel.ext
  intro x
  rw [eventKernel_apply _ hE]
  exact markedCarpetFieldCount_apply K x.2 x.1

theorem markedCarpetJoint_disintegration {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K] :
    (markedCarpetJoint P K).map (fun x => (x.1.2, (x.1.1, x.2))) =
      (P.map Prod.snd).compProd (markedCarpetCountFibre P K) := by
  have h := map_compProd_readout P measurable_swap
    ((markedCarpetFieldCount K).comap Prod.swap measurable_swap) (markedCarpetFieldCount K)
    (ae_of_all _ fun _ => rfl)
  unfold markedCarpetJoint markedCarpetCountFibre
  rw [← Measure.compProd_assoc', fibre_joint, ← h]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Observing the carpet and the marked loop preserves the full Gaussian
field fibre specified by that carpet. Zero count masses need no convention. -/
theorem markedCarpetJoint_exchange {U : Window}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (K : Kernel (Fld U) (Wall × ℝ)) [IsSFiniteKernel K]
    (hc : ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure (Wall × ℝ), IsFiniteMeasure ν ∧
      ∀ᵐ T ∂fibre U P A, (K T).restrict (markedCarpetEvent U A) = ν) :
    (markedCarpetJoint P K).map (fun x => ((x.1.2, x.2), x.1.1)) =
      ((P.map Prod.snd).compProd ((markedCarpetCountFibre P K).map Prod.snd)).compProd
        ((fibre U P).comap Prod.fst measurable_fst) := by
  have h := congrArg (fun μ : Measure (Layer × (Fld U × (Wall × ℝ))) =>
    μ.map (fun x => ((x.1, x.2.2), x.2.1))) (markedCarpetJoint_disintegration P K)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    count_exchange _ _ _ (markedCarpetCountFibre_product K hc)] at h
  exact h

end CriticalFK.P208
