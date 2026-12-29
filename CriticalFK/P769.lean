import CriticalFK.P769Link
import CriticalFK.P769Scale
import CriticalFK.P469Plan
import CriticalFK.P290Final
import CriticalFK.P432R
import CriticalFK.P433Bound
import CriticalFK.P433Real
import CriticalFK.P435Main

/-! P769: `CriticalFK.P469.Gap6`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace CriticalFK.P769
open S44 P469

/-- **Given all nested lengths the disks at finitely many addresses are independent rooted critical disks**, for almost every split of every
perimeter. -/
theorem Gap6_of_C2 (c2 : CriticalFK.S41.C2) : CriticalFK.P469.Gap6 := by
  intro hL hB hF hS h12 hC _ c
  have h : ForSplits fun z => ∀ l : ℝ, 0 < l → RootedCellLaw c (l * z.1, l * z.2) := by
    refine forSplits_of_scale (fun l hl z _ hr t ht => ?_) ?_
    · have := hr (t * l) (mul_pos ht hl)
      rwa [mul_assoc, mul_assoc] at this
    · filter_upwards [law_ae hL hB hF h12 hC c2 c, input_scale_ready hL hB hF h12 c, input_Ok hL hB hF h12 c2 c,
        ae_restrict_mem measurableSet_quadrant] with z h1 h2 h3 hz l hl
      exact law_scale hS c hz h2 h3 h1 hl
  intro s hs
  refine (h s hs).mono fun u hu => ?_
  have := hu 1 one_pos
  rwa [one_mul, one_mul] at this

/-- `S41.C2` from the finished files P290, P432, P433, P435. -/
theorem c2_holds : CriticalFK.S41.C2 := P435.C2_of_inputs (P432.Q7_R_of P290.Q6_law_of) P433.Q8_Z_of P433.Q8_bound_of

theorem Gap6_of : CriticalFK.P469.Gap6 := Gap6_of_C2 c2_holds

end CriticalFK.P769

#print axioms CriticalFK.P769.Gap6_of
