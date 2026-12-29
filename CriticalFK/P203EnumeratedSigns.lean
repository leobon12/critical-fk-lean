import CriticalFK.P203CellEnumeration
import CriticalFK.P203CountableFairLaw

/-! The occupied first-layer cells are listed without inspecting their labels.
Every finite part of this list has the fair law jointly with the entire
oriented future. The exceptional finite-cell configurations have zero mass. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

def enumeratedSigns (U : Window) (c : ℝ) (h : Fld U) : ℕ → Bool :=
  fun n => layerSign c (rootLayer U c h)
    (activeCellEnumeration U (rootLayer U c h) n)

theorem measurable_enumeratedSigns (hF : S43.U6_1a) (U : Window) (c : ℝ) :
    Measurable (enumeratedSigns U c) := by
  apply measurable_pi_iff.2
  intro n
  exact (P201.meas_diag ((measurable_activeCellEnumeration U).eval (a := n))
    (fun i => (measurable_layerSign c).eval (a := i))).comp
      (measurable_rootLayer hF.1 U c)

theorem enumeratedSigns_finite_joint_law (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} (hfair : S43.FairLabels U c)
    {n : ℕ} (i : Fin n → ℕ) (hi : Function.Injective i) :
    (gffLaw U (fun _ => c)).map
      (fun h => (hierarchyFuture U c h, fun k => enumeratedSigns U c h (i k))) =
    ((gffLaw U (fun _ => c)).map (hierarchyFuture U c)).prod (fairSignLaw n) := by
  let I : Layer → Fin n → ℕ := fun A k => activeCellEnumeration U A (i k)
  have hIm : Measurable I := measurable_pi_iff.2 fun k =>
    (measurable_pi_apply (i k)).comp (measurable_activeCellEnumeration U)
  have hIt : ∀ A A', A.trace = A'.trace → I A = I A' := by
    intro A A' ht
    exact congrArg (fun f k => f (i k)) (activeCellEnumeration_trace U ht)
  have hBt : ∀ A A', A.trace = A'.trace →
      (A ∈ infiniteCellLayers U ↔ A' ∈ infiniteCellLayers U) := by
    intro A A' ht
    change {j | CellIndex U A j}.Infinite ↔ {j | CellIndex U A' j}.Infinite
    rw [show {j | CellIndex U A j} = {j | CellIndex U A' j} from
      Set.ext (fun j => cellIndex_of_trace_eq U ht j)]
  have he := hierarchyFuture_signs_joint_law hF hU hfair I hIm hIt
    (measurable_infiniteCellLayers U) hBt
    (fun A hA => (activeCellEnumeration_injective hA).comp hi)
    (fun A hA k => activeCellEnumeration_active hA (i k))
  have hr : (gffLaw U (fun _ => c)).restrict (rootLayer U c ⁻¹' infiniteCellLayers U) =
      gffLaw U (fun _ => c) :=
    Measure.restrict_eq_self_of_ae_mem (ae_infinite_root_cells hF hU c)
  rw [hr] at he
  exact he

/-- The entire first-layer sign sequence is independent of the unsigned
layer and of every oriented strict descendant, jointly. -/
theorem enumeratedSigns_joint_law (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} (hfair : S43.FairLabels U c) :
    (gffLaw U (fun _ => c)).map
      (fun h => (hierarchyFuture U c h, enumeratedSigns U c h)) =
    ((gffLaw U (fun _ => c)).map (hierarchyFuture U c)).prod fairSequenceLaw := by
  letI : IsProbabilityMeasure (gffLaw U (fun _ => c)) := P201.gff_prob hU.2 c
  have hT := measurable_hierarchyFuture hF hU.2 c
  have hS := measurable_enumeratedSigns hF U c
  apply measure_eq_prod_fairSequence
  intro n i hi C hC ε
  have hm : Measurable (fun a : ℕ → Bool => fun k => a (i k)) :=
    measurable_pi_iff.2 (fun k => measurable_pi_apply (i k))
  have he := congrArg (fun ρ => ρ (C ×ˢ {ε}))
    (enumeratedSigns_finite_joint_law hF hU hfair i hi)
  have hj : Measurable (fun h =>
      (hierarchyFuture U c h, fun k => enumeratedSigns U c h (i k))) :=
    hT.prodMk (hm.comp hS)
  rw [Measure.map_apply hj (hC.prod (measurableSet_singleton _)),
    Measure.prod_prod, fairSignLaw_singleton] at he
  have hE : MeasurableSet {a : ℕ → Bool | (fun k => a (i k)) = ε} :=
    hm (measurableSet_singleton ε)
  rw [Measure.map_apply (hT.prodMk hS) (hC.prod hE)]
  exact he

end CriticalFK.P203
