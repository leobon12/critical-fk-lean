import CriticalFK.P601RootGeometry
import CriticalFK.P607Marks

/-! P601: invariance under moving the root by a deterministic length fraction. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P601
open S04 S49
attribute [local irreducible] chg P607.centered P607.pointField

abbrev UnitPoint := {w : ℂ // ‖w‖ = 1}

def finiteLabel (t : ℝ) (h : PField) : UnitPoint :=
  ⟨boundaryLabel (finiteVersion (circleLen 2 h)) 1 t,
    P91.label_mem _ (x := 1) (show ‖(1 : ℂ)‖ = 1 from norm_one) t⟩

def moveVersion (t : ℝ) (h : PField) : PField :=
  chg 2 pWin (fun u => (finiteLabel t h : ℂ)*u) h

theorem measurable_finiteLabel (t : ℝ) : Measurable (finiteLabel t) :=
  (P91.measurable_label.comp
    ((P91.measurable_finiteVersion.comp measurable_circleLen).prodMk
      (measurable_const.prodMk measurable_const))).subtype_mk

theorem measurable_moveVersion (t : ℝ) : Measurable (moveVersion t) := by
  have hm : Measurable fun q : PField × UnitPoint => chg 2 pWin (fun u => (q.2 : ℂ)*u) q.1 :=
    S05M6.measurable_chg_family 2 (fun w => P603.conf_rot w.property)
      (fun u _ => measurable_subtype_coe.mul_const u)
  exact hm.comp (measurable_id.prodMk (measurable_finiteLabel t))

theorem moveVersion_eq {h : PField} {l : ℝ} (H : CircleLength (circleLen 2 h) l) (t : ℝ) :
    moveVersion t h = moveRoot 2 t h := by
  have := P91.CircleLength.finite H
  change chg 2 pWin (fun u => boundaryLabel (finiteVersion (circleLen 2 h)) 1 t * u) h =
    chg 2 pWin (fun u => boundaryLabel (circleLen 2 h) 1 t * u) h
  rw [P91.finiteVersion_coe]

attribute [local irreducible] moveVersion

theorem rooted_ready {l : ℝ} (hl : 0 < l) :
    ∀ᵐ d ∂S05.K 2 l, CriticalReady d.1 ∧ CircleLength d.1.2.2 l ∧ ‖d.2‖ = 1 := by
  have hC := (P430.disk_limit l hl).2.1.mono fun d hd => hd.1
  have he : (S05.K 2 l).map Prod.fst = diskLaw 2 l :=
    P91.graph_fst (P91.lenOf id measurable_id) (hC.mono fun d hd =>
      P91.lenOf_one hl id measurable_id hd)
  have hr := critical_ready hl
  rw [← he] at hr
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hr, P91.sampled_good hl hC] with d hd hc
  exact ⟨hd, hc⟩

theorem rootedTest_move {l : ℝ} (hl : 0 < l) {d : S05.D}
    (H : CriticalReady d.1) (hC : CircleLength d.1.2.2 l) (hr : ‖d.2‖ = 1)
    (G : PField → ℝ≥0∞) (t : ℝ) :
    P607.rootedTest (fun p => G (moveVersion t p.1)) 0 d =
      P607.rootedTest (fun p => G p.1) 0 (d.1, boundaryLabel d.1.2.2 d.2 t) := by
  have hr' : ‖boundaryLabel d.1.2.2 d.2 t‖ = 1 := P91.label_mem _ hr t
  simp only [P607.rootedTest, hr, hr', ite_true]
  apply setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro z hz
  obtain ⟨hc, he⟩ := move_centered H hl hC (mem_ball_zero_iff.1 hz) hr t
  exact congrArg G ((moveVersion_eq hc t).trans he)

theorem moveVersion_law {l : ℝ} (hl : 0 < l) (t : ℝ) :
    (discLaw 2 l).map (moveVersion t) = discLaw 2 l := by
  apply Measure.ext_of_lintegral
  intro G hG
  rw [lintegral_map hG (measurable_moveVersion t)]
  have hF : Measurable (fun p : PField × ℝ => G p.1) := hG.comp measurable_fst
  have hFt : Measurable (fun p : PField × ℝ => G (moveVersion t p.1)) :=
    (hG.comp (measurable_moveVersion t)).comp measurable_fst
  have hm : Measurable fun d : S05.D => P607.rootedTest (fun p => G p.1) 0 d :=
    (P607.measurable_rootedTest hF).comp (measurable_id.prodMk measurable_const)
  have hT : Measurable fun d : S05.D => (d.1, boundaryLabel d.1.2.2 d.2 t) :=
    measurable_fst.prodMk (P91.measurable_mark t).snd
  calc
    _ = ∫⁻ d, P607.rootedTest (fun p => G (moveVersion t p.1)) 0 d ∂S05.K 2 l :=
      (P607.root_integral_disc hl hFt 0).symm
    _ = ∫⁻ d, P607.rootedTest (fun p => G p.1) 0
        (d.1, boundaryLabel d.1.2.2 d.2 t) ∂S05.K 2 l :=
      lintegral_congr_ae ((rooted_ready hl).mono fun d hd => rootedTest_move hl hd.1 hd.2.1 hd.2.2 G t)
    _ = ∫⁻ d, P607.rootedTest (fun p => G p.1) 0 d
        ∂(S05.K 2 l).map (fun d => (d.1, boundaryLabel d.1.2.2 d.2 t)) :=
      (lintegral_map hm hT).symm
    _ = ∫⁻ h, G h ∂discLaw 2 l := by
      rw [P468.sampled_shift hl ((P430.disk_limit l hl).2.1.mono fun d hd => hd.1)]
      exact P607.root_integral_disc hl hF 0

theorem disc_reroot {l : ℝ} (hl : 0 < l) (t : ℝ) :
    AEMeasurable (moveRoot 2 t) (discLaw 2 l) ∧
    (discLaw 2 l).map (moveRoot 2 t) = discLaw 2 l := by
  have he : ∀ᵐ h ∂discLaw 2 l, moveVersion t h = moveRoot 2 t h :=
    (disc_basic hl).2.mono fun h hh => moveVersion_eq hh.1 t
  exact ⟨(measurable_moveVersion t).aemeasurable.congr he,
    (Measure.map_congr he).symm.trans (moveVersion_law hl t)⟩

#print axioms disc_reroot
end CriticalFK.P601
