import CriticalFK.P53PinnedLaws
import MoT.S03F4

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.S03F1 MoT.S03S2

theorem shift_add_field {U : Window} (h k : Fld U) (c : ℝ) :
    shift h c + k = shift (h + k) c := by
  apply fext
  intro φ
  simp only [add_app, shift_eval]
  ring

theorem pin_add_pin {U : Window} (ρ : Test U) (hρ : (∫ z, ρ z) = 1) (h k : Fld U) :
    pin ρ (pin ρ h + k) = pin ρ (h + k) := by
  change pin ρ (shift h (-(h ρ)) + k) = _
  rw [shift_add_field]
  exact P02.centered_shift ρ hρ _ _

theorem disk_inside {z : ℂ} {r s : ℝ} (hsr : s < r) :
    insideCompactly (diskWindow z s) (diskWindow z r) :=
  ⟨(isCompact_closedBall z s).of_isClosed_subset isClosed_closure
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall),
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hsr)⟩

theorem reference_add_ac {z : ℂ} {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (ρ : Test (diskWindow z s)) (hρ : (∫ w, ρ w) = 1) {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ 1 F (points (diskWindow z r))) :
    (pinnedReference (diskWindow z s) ρ).map
      (fun h => pin ρ (h + regular (diskWindow z s) F)) ≪
      pinnedReference (diskWindow z s) ρ := by
  have hr : 0 < r := hs.trans hsr
  have hsub : diskWindow z s ≤ diskWindow z r := Metric.ball_subset_ball hsr.le
  have he := pinned_gff_equivalent (disk_greenian z hr) (disk_inside hsr)
    ⟨z, Metric.mem_ball_self hs⟩ ρ hρ
  have hm := (measurable_pin ρ).comp (Lib.N25_2.measurable_add_fld (regular (diskWindow z s) F))
  have hleft := he.2.map hm
  have hZ := Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero (disk_greenian z hr).2
  have hc := MoT.S03F4.local_equiv (MoT.S03F2.Cell.disk z r) hs hsr hZ
    (MoT.S03F4.reg_of_contDiffOn _ hF)
  dsimp only [MoT.S03F2.Cell.conc, MoT.S03F2.Cell.dom] at hc
  have hc' := hc.1.map (measurable_pin ρ)
  change (((gffLaw (diskWindow z r) 0).map (fun h => restrictField (diskWindow z s)
    (h + regular (diskWindow z r) F))).map (pin ρ)) ≪
    (((gffLaw (diskWindow z r) 0).map (restrictField (diskWindow z s))).map (pin ρ)) at hc'
  erw [Measure.map_map (measurable_pin ρ)
    (show Measurable (fun h => restrictField (diskWindow z s) (h + regular (diskWindow z r) F)) from
      (Lib.N2_3R.measurable_restrictField hsub).comp
        (Lib.N25_2.measurable_add_fld (regular (diskWindow z r) F))),
    Measure.map_map (measurable_pin ρ) (Lib.N2_3R.measurable_restrictField hsub)] at hc'
  rw [Measure.map_map hm (P40.measurable_pin_restrict hsub ρ)] at hleft
  have heq (h : Fld (diskWindow z r)) :
      pin ρ (pin ρ (restrictField (diskWindow z s) h) + regular (diskWindow z s) F) =
      pin ρ (restrictField (diskWindow z s) (h + regular (diskWindow z r) F)) := by
    rw [pin_add_pin ρ hρ, rest_add hsub, rest_reg hsub (loc_cont hF.continuousOn)]
  simp only [Function.comp_def, heq] at hleft
  exact hleft.trans (hc'.trans he.1)

theorem localAC_add {U : Window} {P : Measure (Fld U)} (H : LocalAC U P)
    {F : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F (points U)) :
    LocalAC U (P.map (fun h => h + regular U F)) := by
  apply (P40.D2_1_of U _).mpr
  intro x hx
  obtain ⟨W, ρ, hxW, hW, -⟩ := (P40.D2_1_of U P).mp H x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp W.isOpen x hxW
  let V := diskWindow x (r / 2)
  have hs : 0 < r / 2 := by linarith
  have hsr : r / 2 < r := by linarith
  have hVW : V ≤ W := (Metric.ball_subset_ball hsr.le).trans hball
  have hVU := hVW.trans hW.1
  have hσ := Lib.N25_2Pin.mass_unitTest (show (points V).Nonempty from ⟨x, Metric.mem_ball_self hs⟩)
  have hp := P54.pinnedAC_mono hW hVW (unitTest V) hσ
  have hm := Lib.N25_2.measurable_add_fld (regular U F)
  have ht := (measurable_pin (unitTest V)).comp (Lib.N25_2.measurable_add_fld (regular V F))
  have ha := hp.2.2.map ht
  have hb := reference_add_ac hs hsr (unitTest V) hσ
    (hF.mono (hball.trans hW.1))
  have hac := ha.trans hb
  rw [Measure.map_map ht (P40.measurable_pin_restrict hVU _)] at hac
  refine ⟨V, unitTest V, Metric.mem_ball_self hs, ⟨hVU, hσ, ?_⟩,
    P40.measurable_pin_restrict hVU _⟩
  rw [Measure.map_map (P40.measurable_pin_restrict hVU _) hm]
  simpa only [Function.comp_def, pin_add_pin _ hσ, rest_add hVU,
    rest_reg hVU (loc_cont hF.continuousOn)] using hac

end CriticalFK.P53
