import CriticalFK.P46Chains
import CriticalFK.P02Restriction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! A countable outer parametrization of the finite-chain distance. The remaining
infimum is over a separable space of vertices, with continuous cost. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P02

/-- The geometric constraints are independent of the field. -/
abbrev ChainVertices (U : Window) (x y : U) {n : ℕ} (r : Fin n → RationalDisk) :=
  {v : ℕ → U // v 0 = x ∧ v n = y ∧ ∀ i : Fin n,
    0 < (r i).2.2 ∧
    Metric.closedBall (diskCenter (r i)) ((r i).2.2 : ℝ) ⊆ (U : Set ℂ) ∧
    (v i : ℂ) ∈ (diskWindow (r i) : Set ℂ) ∧
    (v (i + 1) : ℂ) ∈ (diskWindow (r i) : Set ℂ)}

def chainCost (M : MetricRule) {U : Window} (h : Fld U) {x y : U}
    {n : ℕ} {r : Fin n → RationalDisk} (v : ChainVertices U x y r) : ℝ≥0∞ :=
  ∑ i : Fin n, M (diskWindow (r i)) (restrictField (diskWindow (r i)) h)
    (⟨v.1 i, (v.2.2.2 i).2.2.1⟩, ⟨v.1 (i + 1), (v.2.2.2 i).2.2.2⟩)

theorem chainDistance_eq_iInf_cost (M : MetricRule) {U : Window} (h : Fld U)
    (x y : U) : chainDistance M h x y =
      ⨅ (n : ℕ) (r : Fin n → RationalDisk) (v : ChainVertices U x y r), chainCost M h v := by
  apply le_antisymm
  · refine le_iInf fun n => le_iInf fun r => le_iInf fun v => ?_
    let a : ℕ → ℝ≥0∞ := fun i => if hi : i < n then
      M (diskWindow (r ⟨i, hi⟩)) (restrictField (diskWindow (r ⟨i, hi⟩)) h)
        (⟨v.1 i, (v.2.2.2 ⟨i, hi⟩).2.2.1⟩,
          ⟨v.1 (i + 1), (v.2.2.2 ⟨i, hi⟩).2.2.2⟩) else 0
    have hs : ∀ i < n, LocalStep M h (v.1 i) (v.1 (i + 1)) (a i) := by
      intro i hi
      exact ⟨r ⟨i, hi⟩, (v.2.2.2 ⟨i, hi⟩).1, (v.2.2.2 ⟨i, hi⟩).2.1,
        ⟨_, (v.2.2.2 ⟨i, hi⟩).2.2.1⟩, ⟨_, (v.2.2.2 ⟨i, hi⟩).2.2.2⟩,
        rfl, rfl, by simp [a, hi]⟩
    have he : (∑ i ∈ Finset.range n, a i) = chainCost M h v := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp [a, i.2]
    simpa only [v.2.1, v.2.2.1, he] using P46.chainDistance_le_sum M h n v.1 a hs
  · refine le_iInf fun n => le_iInf fun v => le_iInf fun a =>
      le_iInf fun hv0 => le_iInf fun hvn => le_iInf fun hs => ?_
    choose r hr hsub u w hu hw ha using fun i : Fin n => hs i i.2
    let v' : ChainVertices U x y r := ⟨v, hv0, hvn, fun i =>
      ⟨hr i, hsub i, hu i ▸ (u i).2, hw i ▸ (w i).2⟩⟩
    have he : chainCost M h v' = ∑ i ∈ Finset.range n, a i := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [ha i]
      congr 2 <;> apply Subtype.ext
      · exact (hu i).symm
      · exact (hw i).symm
    exact iInf_le_of_le n <| iInf_le_of_le r <| iInf_le_of_le v' he.le

theorem continuous_chainCost (M : MetricRule) {U : Window} (h : Fld U)
    {x y : U} {n : ℕ} {r : Fin n → RationalDisk} :
    Continuous (chainCost M h : ChainVertices U x y r → ℝ≥0∞) := by
  apply continuous_finsetSum
  intro i _
  apply (M (diskWindow (r i)) (restrictField (diskWindow (r i)) h)).continuous.comp
  apply Continuous.prodMk
  · exact (continuous_subtype_val.comp ((continuous_apply (i : ℕ)).comp
      continuous_subtype_val)).subtype_mk _
  · exact (continuous_subtype_val.comp ((continuous_apply ((i : ℕ) + 1)).comp
      continuous_subtype_val)).subtype_mk _

theorem measurable_chainCost (M : MetricRule) (hM : ∀ U, Measurable (M U))
    {U : Window} {x y : U} {n : ℕ} {r : Fin n → RationalDisk}
    (v : ChainVertices U x y r) : Measurable (fun h : Fld U => chainCost M h v) := by
  apply Finset.measurable_sum
  intro i _
  have hs : diskWindow (r i) ≤ U :=
    Metric.ball_subset_closedBall.trans (v.2.2.2 i).2.1
  exact ((ContinuousMap.measurable_eval _).comp (hM _)).comp
    (IGBlueprint.Lib.N2_3R.measurable_restrictField hs)

/-- Measurability holds for any measurable family of continuous disk codes;
no metric or compatibility assumption is needed. -/
theorem measurable_chainDistance (M : MetricRule) (hM : ∀ U, Measurable (M U))
    (U : Window) (x y : U) : Measurable (fun h : Fld U => chainDistance M h x y) := by
  simp only [chainDistance_eq_iInf_cost]
  refine Measurable.iInf fun n : ℕ =>
    Measurable.iInf fun r : Fin n → RationalDisk => ?_
  have : SecondCountableTopology (ChainVertices U x y r) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  convert
    (measurable_iInf_of_upperSemicontinuous
      (measurable_chainCost M hM (U := U) (x := x) (y := y) (r := r))
      (fun h => (continuous_chainCost M h).upperSemicontinuous)) using 1
  ext h
  simp only [iInf_apply]

/-- Pasting commutes with every additive constant, before any field law is
chosen. This includes infinite distances between components. -/
theorem chainDistance_shift (M : MetricRule) (ξ : ℝ)
    (hM : ∀ U (h : Fld U) c p,
      M U (shift h c) p = ENNReal.ofReal (Real.exp (ξ * c)) * M U h p)
    {U : Window} (h : Fld U) (c : ℝ) (x y : U) :
    chainDistance M (shift h c) x y =
      ENNReal.ofReal (Real.exp (ξ * c)) * chainDistance M h x y := by
  have hcost {n : ℕ} {r : Fin n → RationalDisk} (v : ChainVertices U x y r) :
      chainCost M (shift h c) v =
        ENNReal.ofReal (Real.exp (ξ * c)) * chainCost M h v := by
    unfold chainCost
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [restrictField_shift_general
      (Metric.ball_subset_closedBall.trans (v.2.2.2 i).2.1), hM]
  simp only [chainDistance_eq_iInf_cost, hcost,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top]

end CriticalFK.P02
