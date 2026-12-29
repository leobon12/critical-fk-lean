import CriticalFK.S45StatementsCurve
import IGBlueprint.Lib.N43_3FinChoHit

/-!
# P300: the box count is a Borel function of the curve
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal NNReal

namespace CriticalFK.P300

open InteractingSLE.Dimension

/-! ### Measurability of the count -/

theorem count_eq_sum {S : Set (ℤ × ℤ)} {F : Finset (ℤ × ℤ)} (h : S ⊆ F) [DecidablePred (· ∈ S)] :
    S.ncard = ∑ k ∈ F, if k ∈ S then 1 else 0 := by
  have e : S = ↑(F.filter (· ∈ S)) := by
    ext k; simp only [Finset.coe_filter, mem_ofPred_eq]
    exact ⟨fun hk => ⟨h hk, hk⟩, fun hk => hk.2⟩
  conv_lhs => rw [e]
  rw [Set.ncard_coe_finset, Finset.card_filter]

theorem measurable_count (n : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    Measurable fun c : Curve => dyadicCount n (c.finiteTrace ∩ K) := by
  classical
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hsub : ∀ c : Curve, dyadicHits n (c.finiteTrace ∩ K) ⊆ dyadicBox n R := fun c =>
    dyadicHits_subset_box (inter_subset_right.trans hR)
  have e : (fun c : Curve => dyadicCount n (c.finiteTrace ∩ K)) =
      fun c => ∑ k ∈ dyadicBox n R, if k ∈ dyadicHits n (c.finiteTrace ∩ K) then 1 else 0 :=
    funext fun c => count_eq_sum (hsub c)
  rw [e]
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
  have hc : IsClosed (dyadicSquare n k) := by
    unfold dyadicSquare
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le Complex.continuous_im continuous_const)))
  have hA : IsClosed (pt '' (dyadicSquare n k ∩ K)) :=
    ((hK.inter_left hc).image OnePoint.continuous_coe).isClosed
  convert Lib.N43_3Fin.Cho.measurableSet_meets hA using 1
  ext c
  constructor
  · rintro ⟨z, hz, hzc, hzK⟩
    exact ⟨pt z, hzc, z, ⟨hz, hzK⟩, rfl⟩
  · rintro ⟨_, hp, z, ⟨hz, hzK⟩, rfl⟩
    exact ⟨z, hz, hp, hzK⟩

/-- The bound with some constant on one compact set. -/
def Few (K : Set ℂ) (c : Curve) : Prop := ∃ m n₀ : ℕ, ∀ n ≥ n₀,
  (dyadicCount n (c.finiteTrace ∩ K) : ℝ) ≤ m * ((2 : ℝ) ^ n) ^ (15 / 8 : ℝ)

theorem measurableSet_few {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {c : Curve | Few K c} := by
  simp only [Few, ofPred_exists, ofPred_forall]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n₀ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (measurable_from_nat.comp (measurable_count n hK)) measurable_const

end CriticalFK.P300
