import CriticalFK.P605Defs
import CriticalFK.P44CouplingPaths
import MoT.S04L2
import MoT.S04B1K

/-! Last passage is measurable even on the totalized exceptional paths;
on the Wiener full set it escapes to infinity with its level. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P605
open S49

theorem deficit_nonneg_time (w : Rad) {t : ℝ} (ht : 0 ≤ t) :
    deficit w t = condPos 1 0 w.1 t.toNNReal := by
  simp [deficit, S01.radialDeficit, ht]

theorem lastTime_eq_lastZero (w : Rad) (M : ℝ) :
    lastTime w M = QuantumZipper.lastZero
      (fun t => max (condPos 1 0 w.1 t.toNNReal - M) 0) := by
  unfold lastTime QuantumZipper.lastZero
  congr 1
  ext t
  simp only [mem_setOf_eq]
  apply and_congr_right
  intro ht
  rw [deficit_nonneg_time w ht]
  exact (max_eq_right_iff.trans sub_nonpos).symm

theorem measurable_lastTime : Measurable (fun p : Rad × ℝ => lastTime p.1 p.2) := by
  have h := QuantumZipper.WedgeMeas.measurable_lastZero
    (f := fun (p : Rad × ℝ) t => max (condPos 1 0 p.1.1 t.toNNReal - p.2) 0)
    (fun p => (((continuous_condPos 1 0 p.1.1).comp
      continuous_real_toNNReal).sub continuous_const).max continuous_const)
    (fun t => ((P44.measurable_condPos_general (fun _ : Rad × ℝ => 0)
      (fun p => p.1.1) (fun _ => t.toNNReal) measurable_const
      measurable_fst.fst measurable_const).sub measurable_snd).max measurable_const)
  simpa only [← lastTime_eq_lastZero] using h

theorem level_bdd {w : Rad} (hw : Tendsto (deficit w) atTop atTop) (M : ℝ) :
    BddAbove {t : ℝ | 0 ≤ t ∧ deficit w t ≤ M} := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hw.eventually_gt_atTop M)
  refine ⟨R, fun t ht => ?_⟩
  by_contra h
  exact (not_lt_of_ge ht.2) (hR t (not_le.1 h).le)

theorem lastTime_ge {w : Rad} (hw : Tendsto (deficit w) atTop atTop)
    {M t : ℝ} (ht : 0 ≤ t) (hM : deficit w t ≤ M) : t ≤ lastTime w M :=
  le_csSup (level_bdd hw M) ⟨ht, hM⟩

theorem tendsto_lastTime {w : Rad} (hw : Tendsto (deficit w) atTop atTop) :
    Tendsto (lastTime w) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  filter_upwards [eventually_ge_atTop (deficit w (max R 0))] with M hM
  exact (le_max_left R 0).trans (lastTime_ge hw (le_max_right R 0) hM)

theorem ae_deficit_tendsto : ∀ᵐ w ∂radLaw, Tendsto (deficit w) atTop atTop := by
  have hv : ∀ᵐ w ∂S01.vectorWiener, Tendsto (condPos 1 0 w) atTop atTop :=
    S04B1.ae_tendsto_condPos (fun M hM => S04L2.last_passage (by norm_num) le_rfl hM)
      (by norm_num)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv] with w hw
  apply (hw.comp tendsto_real_toNNReal_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (deficit_nonneg_time w ht).symm

theorem ae_lastTime_tendsto : ∀ᵐ w ∂radLaw, Tendsto (lastTime w) atTop atTop :=
  ae_deficit_tendsto.mono fun _ hw => tendsto_lastTime hw

end CriticalFK.P605
