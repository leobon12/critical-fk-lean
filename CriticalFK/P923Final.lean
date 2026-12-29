import CriticalFK.P923Heights
import CriticalFK.P923Null
import CriticalFK.P555Plan

/-! P923: `P555.Gap5`, the zero-one law for the completed germ of the ordinary pair at every centre.
For constant heights the event is a germ event of two independent plane fields, so it has probability zero or one;
Cameron-Martin with a bump which is constant near the centre shows that the value does not depend on the heights;
Fubini integrates the heights. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P923
open P555 MoT.S11ZG

theorem two_probability : IsProbabilityMeasure two := by
  have : IsProbabilityMeasure plane0 := P53.wholePlane_probability
  infer_instance

attribute [local irreducible] psi

/-- **The zero-one law for the germ of the ordinary pair**, before completion. -/
theorem ordinary_germ (x : ℂ) : S15.TrivialSigma ordinaryReference (⨅ n, lo x n) := by
  intro L hL'
  have hP := ordinary_probability
  have hL := MeasurableSpace.measurableSet_iInf.1 hL'
  have hLm : MeasurableSet L := lo_le x 0 _ (hL 0)
  have hW := two_probability
  have m0 : Measurable (psi x 0 0) :=
    Measurable.comp (g := fun q : (PlaneField × PlaneField) × (ℝ × ℝ) => psi x q.2.1 q.2.2 q.1)
      (f := fun p => (p, ((0 : ℝ), (0 : ℝ)))) (measurable_psi x) (measurable_id.prodMk measurable_const)
  rcases zero_one hL 0 0 with h | h
  · exact Or.inl (null_of hLm (null_all hL h))
  · refine Or.inr ((prob_compl_eq_zero_iff hLm).1 ?_)
    refine null_of hLm.compl (null_all (fun n => @MeasurableSet.compl _ _ (lo x n) (hL n)) ?_)
    rw [preimage_compl]
    exact (prob_compl_eq_zero_iff (m0 hLm)).2 h

theorem Gap5_of : CriticalFK.P555.Gap5 :=
  ⟨ordinary_probability, fun x => trivial_completed ordinaryReference (lo_anti x) (ordinary_germ x)⟩

end CriticalFK.P923

#print axioms CriticalFK.P923.Gap5_of
