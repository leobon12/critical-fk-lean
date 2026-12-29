import CriticalFK.P230Boundary
import CriticalFK.P230Callers
import CriticalFK.P230Marginal
import CriticalFK.P149CornerLaw
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Limit
import CriticalFK.S07RepairP156

/-! P230: U6.weylLength. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S11

theorem disk_limit : S04.L4_4_limit :=
  P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt

/-- **U6.weylLength, path**, with fewer hypotheses than `U6_weylLength_path_of`. -/
theorem U6_weylLength_path_of' (h1 : CriticalFK.S07.P5_3) (h2 : CriticalFK.S07.P5_7_repaired)
    (h3 : CriticalFK.S44.CritMap_exists) : CriticalFK.S11.U6_weylLength_path :=
  U6_weylLength_path_of h1 h2 disk_limit h3

/-- **U6.weylLength, local.** -/
theorem U6_weylLength_local_of (h1 : CriticalFK.S11.U6_lengthReadout_comparison)
    (h2 : CriticalFK.S07.P5_3) (h3 : CriticalFK.S07.P5_7_repaired) (h5 : CriticalFK.S44.CritMap_exists) :
    CriticalFK.S11.U6_weylLength_local := by
  intro d hd K U p q a P hP Q hQ hPQ
  have h4 := disk_limit
  have h6 := P149.L5_1_of
  have hP' := comparison_unsh h4 hP
  have hPQ' := coupling_unsh hPQ a
  have hQ' : IsProbabilityMeasure (Q.map (unshS a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_unshS a).aemeasurable).2 hQ
  have h := ae_of_ae_map (measurable_unshS a).aemeasurable (h1 d hd K U p q _ hP' _ hQ' hPQ')
  filter_upwards [h, slots_good h2 h3 h4 h5 h6 hP.2.2.2.2 hPQ] with w a1 a2
  exact weylReadouts_of a2 a1

/-- **U6.weylLength.** -/
theorem U6_weylLength_of (h1 : CriticalFK.S11.U6_lengthReadout_comparison)
    (h2 : CriticalFK.S07.P5_3) (h3 : CriticalFK.S07.P5_7_repaired) (h4 : CriticalFK.S44.CritMap_exists) :
    CriticalFK.S11.U6_weylLength :=
  ⟨U6_weylLength_boundary_of, U6_weylLength_clock_of P229.U6_clockReadout_of,
    U6_weylLength_path_of' h2 h3 h4, U6_weylLength_local_of h1 h2 h3 h4⟩

end CriticalFK.P230
