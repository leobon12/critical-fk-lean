import CriticalFK.P221PunctRim

/-! A measurable boundary-avoidance event for the full layer and all raw
descendants. The test uses local exhaustion, so no boundedness is imposed. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P211

theorem measurableSet_fullRim :
    MeasurableSet {x : Window × Layer | ∀ n, CellIndex x.1 x.2 n →
      closure (points (cell x.1 x.2 n)) ⊆ points x.1} := by
  simp only [ofPred_forall]
  exact .iInter fun n => P212.meas_imp (P202.measurableSet_cellIndex n)
    (measurable_closure_sub (P202.measurable_cell n) measurable_fst)

theorem scalar_rim_meas :
    ScalarPropertyMeas (fun E m h => Rim (rootNode E m h)) := by
  intro U
  let f : Window × ℝ × Fld U → Window × ℝ × Fld U :=
    fun y => (y.1, y.2.1 * heightGap, y.2.2)
  have hf : Measurable f := by fun_prop
  have hm := (measurable_fst.prodMk
    ((meas_lay P201.U6_1a_new.1 U (2 * heightGap) (2 * heightGap)).comp hf))
      measurableSet_fullRim
  convert (measurable_fst (Lib.N25_1.measurableSet_le_window U)).inter hm using 1
  ext y
  exact and_congr_right fun hle => by
    change (∀ n, CellIndex y.1 (fullLayer y.1 y.2.1 (restrictField y.1 y.2.2)) n →
      closure (points (cell y.1 (fullLayer y.1 y.2.1 (restrictField y.1 y.2.2)) n)) ⊆
        points y.1) ↔ (∀ n,
      CellIndex y.1 (lay U (2 * heightGap) (2 * heightGap) (f y)) n →
      closure (points (cell y.1 (lay U (2 * heightGap) (2 * heightGap) (f y)) n)) ⊆
        points y.1)
    rw [show f y = (y.1, y.2.1 * heightGap, y.2.2) from rfl, lay_of_le hle]
    rfl

theorem scalar_rim_ae :
    ScalarPropertyAE (fun E m h => Rim (rootNode E m h)) :=
  fun E hE m => full_rim_ae hE m

theorem raw_rim_ae (E : Window) (hE : IsDirichletDomain E) (m : ℝ) :
    ∀ᵐ h ∂gffLaw E (fun _ => m * heightGap),
      ∀ a : List ℕ, (points (sweepNode E m h a).domain).Nonempty →
        Rim (sweepNode E m h a) := by
  filter_upwards [raw_property_ae P201.U6_1a_new.1
    scalar_rim_meas scalar_rim_ae E hE m] with h hh a ha
  exact hh a ha

end CriticalFK.P221
