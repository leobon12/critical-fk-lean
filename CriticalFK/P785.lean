import CriticalFK.P785Free
import CriticalFK.P785Perim
import CriticalFK.P281Height

/-! P785: `P605.Gap1`. The offset is the logarithm of the perimeter, read in the outer collar. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P785
open S49 P603 P612

/-- **The perimeter of the lateral field is positive and finite.** -/
theorem perim_good : ∀ᵐ G ∂halfLat, 0 < perim 2 G ∧ perim 2 G < ⊤ ∧ perim 2 (P605.collar G) = perim 2 G := by
  filter_upwards [fine_lat, fine_rot π, fine_rot (-π)] with G H H1 H2
  have hs := ENNReal.ofReal_pos.2 (P281.scale_pos P149.local_chaos)
  refine ⟨?_, ?_, perim_collar H.1⟩ <;> rw [perim_angles]
  · exact ENNReal.mul_pos hs.ne' fun h0 => H.2 (Measure.measure_univ_eq_zero.1 h0)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (angles_fin H.2 H1.2 H2.2)

/-- The offset: the logarithm of the perimeter, read in the collar. -/
def offset (c : P605.Collar) : ℝ := Real.log (perim 2 c).toReal

theorem offset_factor : P605.BoundaryFactor offset := by
  refine ⟨(measurable_perim (Real.exp_lt_one_iff.2 (by norm_num))).ennreal_toReal.log, ?_⟩
  filter_upwards [perim_good] with G hG l hl
  unfold edgeValue P605.edge offset
  rw [hG.2.2, Real.log_div hl.ne' (ENNReal.toReal_pos hG.1.ne' hG.2.1.ne).ne']

theorem Gap1_of : CriticalFK.P605.Gap1 := ⟨offset, offset_factor⟩

end CriticalFK.P785

#print axioms CriticalFK.P785.Gap1_of
