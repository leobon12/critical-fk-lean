import CriticalFK.ST1Witnesses
import CriticalFK.ST1FiniteModel
import Mathlib.Tactic.NormNum

namespace CriticalFK.ST1
open FiniteModel

/-- On F_1, isomorphism-invariance of the weights is kernel-computed. -/
theorem one_weight_isom : ∀ x y : Decorated 1, Isom x y →
    weight x.1.val x.2 = weight y.1.val y.2 := by decide

def oneClassWeight : F 1 → ℕ :=
  Quotient.lift (fun x : Decorated 1 => weight x.1.val x.2) one_weight_isom

theorem oneClassWeight_eq (c : F 1) : oneClassWeight c = classWeight c := by
  conv_lhs => rw [← Quotient.out_eq c]
  rfl

theorem partitionFunction_one : partitionFunction 1 = 12 := by
  unfold partitionFunction
  simp_rw [← oneClassWeight_eq]
  decide

theorem oneClassWeight_table :
    [oneClassWeight ⟦bridgeEmpty⟧, oneClassWeight ⟦bridgeFull⟧,
     oneClassWeight ⟦loopEmpty⟧, oneClassWeight ⟦loopFull⟧] = [4,2,2,4] := by decide

/-- All four masses of (1.1), with the isomorphism-class normalizer. -/
theorem one_probability_table :
    ((oneClassWeight ⟦bridgeEmpty⟧ : ℚ) / partitionFunction 1 = 1/3) ∧
    ((oneClassWeight ⟦bridgeFull⟧ : ℚ) / partitionFunction 1 = 1/6) ∧
    ((oneClassWeight ⟦loopEmpty⟧ : ℚ) / partitionFunction 1 = 1/6) ∧
    ((oneClassWeight ⟦loopFull⟧ : ℚ) / partitionFunction 1 = 1/3) := by
  have h0 : oneClassWeight ⟦bridgeEmpty⟧ = 4 := by decide
  have h1 : oneClassWeight ⟦bridgeFull⟧ = 2 := by decide
  have h2 : oneClassWeight ⟦loopEmpty⟧ = 2 := by decide
  have h3 : oneClassWeight ⟦loopFull⟧ = 4 := by decide
  norm_num [partitionFunction_one, h0, h1, h2, h3]

/-- For the bridge, the two dart tails are distinct vertices and are adjacent. -/
theorem oneBridge_adj :
    (primalGraph oneBridge).Adj
      ((vertexGraph oneBridge).connectedComponentMk (0, false))
      ((vertexGraph oneBridge).connectedComponentMk (0, true)) := by
  refine ⟨?_, Or.inl ⟨(0, false), rfl, rfl⟩⟩
  rw [ne_eq, SimpleGraph.ConnectedComponent.eq]
  decide

theorem oneBridge_distance :
    graphDistance oneBridge
      ((vertexGraph oneBridge).connectedComponentMk (0, false))
      ((vertexGraph oneBridge).connectedComponentMk (0, true)) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr oneBridge_adj

theorem oneLoop_vertex_eq :
    (vertexGraph oneLoop).connectedComponentMk (0, false) =
      (vertexGraph oneLoop).connectedComponentMk (0, true) := by
  apply SimpleGraph.ConnectedComponent.sound
  decide

theorem oneLoop_distance :
    graphDistance oneLoop
      ((vertexGraph oneLoop).connectedComponentMk (0, false))
      ((vertexGraph oneLoop).connectedComponentMk (0, true)) = 0 := by
  rw [oneLoop_vertex_eq]
  exact SimpleGraph.dist_self

open MeasureTheory
open scoped ENNReal

theorem weighted_dirac_atom {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (w : ι → ℝ≥0∞) (Z : ℝ≥0∞) (c : ι) :
    (Z⁻¹ • ∑ i : ι, w i • Measure.dirac i) {c} = w c / Z := by
  simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff,
    Pi.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, div_eq_mul_inv, mul_comm]

theorem finiteModelMeasure_one_atom (c : F 1) :
    finiteModelMeasure 1 {c} = (oneClassWeight c : ℝ≥0∞) / 12 := by
  change (((partitionFunction 1 : ℝ≥0∞))⁻¹ •
    ∑ x : F 1, (classWeight x : ℝ≥0∞) • Measure.dirac x) {c} = _
  rw [weighted_dirac_atom, partitionFunction_one, oneClassWeight_eq]
  norm_num

theorem finiteModelMeasure_one_univ : finiteModelMeasure 1 Set.univ = 1 := by
  simp only [finiteModelMeasure, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← Nat.cast_sum]
  change (partitionFunction 1 : ℝ≥0∞)⁻¹ * (partitionFunction 1 : ℝ≥0∞) = 1
  rw [partitionFunction_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

#print axioms finiteModelMeasure_one_atom
#print axioms finiteModelMeasure_one_univ

#print axioms partitionFunction_one
#print axioms one_probability_table
#print axioms oneBridge_distance
#print axioms oneLoop_distance

end CriticalFK.ST1
