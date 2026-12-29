import CriticalFK.P715Weak
import CriticalFK.P715Limit
import CriticalFK.P715Finite
import CriticalFK.P493Plan

/-! P715: `P493.Gap5`, the area outside of the selected piece in both directions. The weak convergence is
proved directly from the finite sums, so `S09.WeakAreaTransfer` is not used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P715
open S48 P493

theorem Gap5_of : CriticalFK.P493.Gap5 := by
  intro hCap _ hA hT Ω _ T ω L j hL hj F hF H hH hE ε hε
  have hS := hL.2.2.2.1
  have hk := hL.2.2.2.2.1
  have hν := exteriorLimit_finite hS hk j
  have hfin (n : ℕ) : IsFiniteMeasure (H n).area := area_univ_lt hA (H n)
  have hX (n : ℕ) : IsFiniteMeasure (outerArea L H j n) := isFiniteMeasure_of_le _ Measure.sub_le
  have hκ (i : ℕ) : S09.FiniteWeakly (fun n => if (T.piece ω i).isSome ∧ i ≠ j then
      planCoreAt (H n) (L.pieces n) (L.step i n) else 0) (otherArea T ω j i) := by
    unfold otherArea
    by_cases h : (T.piece ω i).isSome ∧ i ≠ j
    · simpa only [ite_eq_left h] using hT Ω T ω L j hL F hF H hH i h.1 h.2
    · simp only [ite_eq_right h]
      exact ⟨fun _ => inferInstance, inferInstance, fun f _ _ => by simp⟩
  have hm : Tendsto (fun n => (outerArea L H j n univ).toReal) atTop
      (𝓝 (exteriorLimit T ω j univ).toReal) := by
    rw [exteriorLimit_univ hS hk]
    exact outer_univ hA hL H hj hE
  filter_upwards [uniform_closed hX hν
      (fun f hf h0 h1 => test_tendsto hX hν (sum_le_outer hA hL H hj) hκ rfl hm hf h0 h1) hε,
    holeCore_off hCap hL F H hH hj hε] with n hn hoff
  have hle := holeCore_le hA hL H j n
  have : IsFiniteMeasure (holeCore L H j n) := isFiniteMeasure_of_le _ hle
  have hopen : IsOpen (Metric.thickening ε ((OnePoint.some : ℂ → ST3.Sphere) '' planHole T ω j)) :=
    Metric.isOpen_thickening
  constructor
  · intro S hSc
    have hms := hSc.measurableSet.diff hopen.measurableSet
    have h0 : holeCore L H j n (S \ Metric.thickening ε (OnePoint.some '' planHole T ω j)) = 0 :=
      measure_mono_null (fun _ h => h.2) hoff
    have he : outerArea L H j n (S \ Metric.thickening ε (OnePoint.some '' planHole T ω j)) =
        (H n).area (S \ Metric.thickening ε (OnePoint.some '' planHole T ω j)) := by
      rw [outerArea, Measure.sub_apply hms hle, h0, tsub_zero]
    rw [← he]
    refine (measure_mono sdiff_subset).trans ((hn S hSc).1.trans ?_)
    gcongr
    exact exteriorLimit_le hS hk j
  · intro S hSc
    have hms := hSc.measurableSet.diff hopen.measurableSet
    have hd : Disjoint (S \ Metric.thickening ε (OnePoint.some '' planHole T ω j))
        (OnePoint.some '' planHole T ω j) :=
      disjoint_sdiff_left.mono_right (Metric.self_subset_thickening hε _)
    refine (area_le_exterior hS hk j hms hd).trans ((measure_mono sdiff_subset).trans
      ((hn S hSc).2.trans ?_))
    gcongr
    exact Measure.sub_le

#print axioms Gap5_of
end CriticalFK.P715
