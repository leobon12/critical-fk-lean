import CriticalFK.S48DefsNear

/-! The integer perimeter is fixed under the finite disk law. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48

theorem finiteLaw_perimeter (k : ℕ) : ∀ᵐ x ∂finiteLaw k, x.1.1 = k := by
  haveI : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance
  have hmk : Measurable (Sigma.mk k : S03.Disk k → S08.Filling) := measurable_of_countable _
  have hf : Measurable (fun D : S08.Filling => D.1) := measurable_of_countable _
  apply ae_iff.2
  change (((S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)).prod tapeLaw)
    {x | x.1.1 ≠ k} = 0
  have he : {x : FDisk | x.1.1 ≠ k} = {D : S08.Filling | D.1 ≠ k} ×ˢ univ := by ext x; simp
  have hs : MeasurableSet {D : S08.Filling | D.1 ≠ k} :=
    (measurableSet_eq_fun hf (measurable_const (a := k))).compl
  rw [he, Measure.prod_prod, Measure.map_apply hmk hs]
  simp

#print axioms finiteLaw_perimeter
end CriticalFK.P492
