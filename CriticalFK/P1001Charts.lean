import CriticalFK.P1001Joint
import CriticalFK.P607Marks

/-! Borel representatives of the chart action used in the marking argument. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1001
open S49 ST3 P719
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann IGBlueprint.Lib.HydroBdry

def mark (w : ℂ) : ℂ := if w ∈ H then w else Complex.I

theorem mark_mem (w : ℂ) : mark w ∈ H := by
  unfold mark
  split_ifs with hw
  · exact hw
  · change 0 < Complex.I.im
    simp

theorem measurable_mark : Measurable mark :=
  measurable_id.ite QuantumZipper.isOpen_H.measurableSet measurable_const

def chart (w : ℂ) : Sph ≃ₜ Sph := P612.diskChart (mark w) (mark_mem w)

theorem chart_eq {w : ℂ} (hw : w ∈ H) : chart w = P612.diskChart w hw := by
  simp [chart, mark, hw]

theorem diskChart_code : Measurable (fun w : H =>
    (⟨P612.diskChart w w.property, (P612.diskChart w w.property).continuous⟩ : C(Sph, Sph))) := by
  have ms : Measurable (fun w : H => star (w : ℂ)) :=
    continuous_star.measurable.comp measurable_subtype_coe
  have mp : Measurable (fun w : H => P612.rootPhase w) :=
    ms.div measurable_subtype_coe
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  induction z using OnePoint.rec with
  | infty =>
    change Measurable (fun w : H => P612.diskChart w w.property pole)
    simp only [P612.diskChart, Lib.N34_5Fin.rmob_pole]
    exact P49.measurable_pt.comp mp
  | coe z =>
    have he (w : H) : P612.diskChart w w.property (pt z) =
        if z = star (w : ℂ) then pole else
          pt (P612.rootPhase w * (-((w : ℂ) - star (w : ℂ)) *
            (z - star (w : ℂ))⁻¹ + 1)) := by
      change mulH _ _ (shiftH 1 (mulH _ _ (toPole (star (w : ℂ)) (pt z)))) = _
      split_ifs with hz
      · rw [hz, toPole_self]
        rfl
      · rw [toPole_pt (sub_ne_zero.2 hz), mulH_pt, shiftH_pt, mulH_pt]
        rfl
    change Measurable (fun w : H => P612.diskChart w w.property (pt z))
    simp only [he]
    apply Measurable.ite (measurableSet_eq_fun measurable_const ms)
      measurable_const
    apply P49.measurable_pt.comp
    exact mp.mul (((measurable_subtype_coe.sub ms).neg.mul
      (measurable_const.sub ms).inv).add measurable_const)

attribute [local irreducible] P612.diskChart P607.centered

theorem chart_code : Measurable (fun w => (⟨chart w, (chart w).continuous⟩ : C(Sph, Sph))) := by
  unfold chart
  exact diskChart_code.comp (measurable_mark.subtype_mk (h := mark_mem))

def chartLoops (p : ℂ × LoopCollection) : LoopCollection := mapCollection (chart p.1) p.2

theorem measurable_chartLoops : Measurable chartLoops := by
  unfold chartLoops
  letI := collection_secondCountable
  have hc : Measurable (fun w => P589.homeoCode (chart w)) := chart_code.subtype_mk
  simpa only [Function.comp_def, P589.homeoCode_homeo] using
    P589.mapCollection_joint_continuous.measurable.comp
      ((hc.comp measurable_fst).prodMk measurable_snd)

def fieldView (p : HField × ℂ) : PField :=
  P607.centered 2 (chg 2 dWin S04.uncayley p.1) (S04.cayley p.2) (-1)

theorem measurable_fieldView : Measurable fieldView := by
  unfold fieldView
  exact (P607.measurable_centered 2).comp
    (((measurable_chg 2 P88.conf_uncayley).comp measurable_fst).prodMk
      ((P88.measurable_cayley.comp measurable_snd).prodMk measurable_const))

theorem fieldView_eq (h : HField) {w : ℂ} (hw : w ∈ H) :
    fieldView (h, w) = chg 2 pWin (rootH w) h := P607.centered_half 2 h hw

def markedTest (Φ : ℝ × Core → ℝ≥0∞) (p : Decor × ℂ) : ℝ≥0∞ :=
  Φ (total p.1.1, (fieldView (p.1.1, p.2), chartLoops (p.2, p.1.2)))

theorem measurable_markedTest {Φ : ℝ × Core → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable (markedTest Φ) :=
  hΦ.comp ((P888.measurable_total.comp measurable_fst.fst).prodMk
    ((measurable_fieldView.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (measurable_chartLoops.comp (measurable_snd.prodMk measurable_fst.snd))))

theorem markedTest_eq {R : Reader} (hR : Reads R) {V : MDuo → Core}
    (hV : P888.ViewVersion R V) (Φ : ℝ × Core → ℝ≥0∞) :
    (fun p : MDuo => Φ (total p.1.1, V p)) =ᵐ[markedLaw]
      fun p => markedTest Φ ((p.1.1, R.disk p.1), p.2) := by
  filter_upwards [hV.root, P607.mark_in_half, P607.ae_mark (root_simple hR),
    P607.ae_mark hR.inside] with p hv hw hs hi
  rw [hv]
  dsimp only [markedTest, chartLoops, view, discView]
  rw [fieldView_eq _ hw, chart_eq hw, P609.pull_eq hw hs hi]

theorem halfAM_eq {h : HField} (hh : S41.area 2 h univ < ⊤) :
    (P607.halfAM h : Measure ℂ) = S41.area 2 h := by
  letI : IsFiniteMeasure (S01.criticalChaos h) := ⟨by rwa [P291.area_two] at hh⟩
  rw [P607.halfAM, P91.finiteVersion_coe, P291.area_two]

end CriticalFK.P1001
#print axioms CriticalFK.P1001.markedTest_eq
