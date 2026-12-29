import CriticalFK.P468Area
import CriticalFK.P468BoundaryLaw
import CriticalFK.P104Rep

/-! P468: covariance of the full critical disk state, including both observed measures. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open S04 MoT.Anc6 P88

theorem finiteVersion_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) :
    (finiteVersion (μ.map f) : Measure Y) = (finiteVersion μ : Measure X).map f := by
  by_cases hm : IsFiniteMeasure μ
  · haveI := hm
    simp [finiteVersion, hm, Measure.isFiniteMeasure_map μ f]
  · have hn : ¬ IsFiniteMeasure (μ.map f) := by
      intro H
      apply hm
      constructor
      have ht := H.measure_univ_lt_top
      rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ] at ht
    simp [finiteVersion, hm, hn]

theorem finiteVersion_le {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (finiteVersion μ : Measure X) ≤ μ := by
  by_cases hm : IsFiniteMeasure μ
  · haveI := hm
    simp [finiteVersion, hm]
  · simpa [finiteVersion, hm] using (show (0 : Measure X) ≤ μ from fun s => by simp)

def criticalAM (h : HField) : Measure ℂ := (S01.criticalChaos h).map S04.cayley
def criticalLM (h : HField) : Measure ℂ := (halfLength 2 h).map (fun x : ℝ => S04.cayley x)

theorem critical_state_area {f : StripField} (H : P47.CriticalGood (ofStrip 2 f)) :
    ((diskState 2 f).2.1 : Measure ℂ) = finiteVersion (criticalAM (ofStrip 2 f)) := by
  have hconf : ConfOnto Complex.exp quantumStrip hWin :=
    ⟨S06P9.conf_exp.diff, S06P9.conf_exp.maps, S06P9.conf_exp.inj,
      fun z hz => by simpa only [P90.image_exp] using hz⟩
  have he := critical_area_map H hconf
  change (S01.criticalChaos (toStrip 2 (ofStrip 2 f))).map Complex.exp = _ at he
  rw [S06P9.toStrip_ofStrip] at he
  have hm : (S04.stripArea 2 f).map compactify = criticalAM (ofStrip 2 f) := by
    unfold S04.stripArea criticalAM
    rw [ite_eq_left rfl, ← he,
      Measure.map_map measurable_cayley Complex.measurable_exp]
    rfl
  change (finiteVersion ((stripArea 2 f).map compactify) : Measure ℂ) = _
  rw [hm]

theorem critical_state_length {f : StripField} (H : CriticalBoundaryFull1 (ofStrip 2 f)) :
    ((diskState 2 f).2.2 : Measure ℂ) = finiteVersion (criticalLM (ofStrip 2 f)) := by
  rw [P91.lengthState_eq]
  have he : (halfLength 2 (ofStrip 2 f)).map P91.bd = criticalLM (ofStrip 2 f) := by
    apply Measure.map_congr
    have h0 : halfLength 2 (ofStrip 2 f) {0} = 0 := by
      unfold halfLength boundaryInitial
      rw [ite_eq_left rfl, critical_boundary_puncture H, Measure.smul_apply, H.2, smul_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
    exact P91.bd_ne hx
  change (finiteVersion ((halfLength 2 (ofStrip 2 f)).map P91.bd) : Measure ℂ) = _
  rw [he]

theorem critical_AM_supported (h : HField) : criticalAM h (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
  unfold criticalAM
  rw [Measure.map_apply measurable_cayley Metric.isClosed_closedBall.measurableSet.compl]
  apply measure_mono_null (t := (points hWin)ᶜ) _ (P47.criticalChaos_local h).1
  intro z hz hzh
  exact hz (mem_closedBall_zero_iff.2 (P88.mem_disk.1 (conf_cayley.maps hzh)).le)

theorem critical_LM_supported (h : HField) : criticalLM h boundaryCircleᶜ = 0 := by
  unfold criticalLM
  rw [Measure.map_apply measurable_circleMap P91.measurableSet_circle.compl]
  have he : (fun x : ℝ => S04.cayley x) ⁻¹' boundaryCircleᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
    exact not_not.2 (cayley_real x)
  rw [he, measure_empty]

theorem critical_state_supported {f : StripField} (HA : P47.CriticalGood (ofStrip 2 f))
    (HL : CriticalBoundaryFull1 (ofStrip 2 f)) : S05.DiskDataSupported (diskState 2 f) := by
  constructor
  · rw [critical_state_area HA]
    exact le_antisymm ((finiteVersion_le _ _).trans (critical_AM_supported _).le) zero_le
  · rw [critical_state_length HL]
    exact le_antisymm ((finiteVersion_le _ _).trans (critical_LM_supported _).le) zero_le

theorem critical_AM_cov {h : HField} (H : P47.CriticalGood h) (g : DiskAut) :
    (criticalAM (moved 2 g h)).map (autMap g) = criticalAM h := by
  have he := critical_area_map H (P104.act_onto g)
  have hm : Measurable (act g) :=
    measurable_act2.comp (f := fun z : ℂ => (g, z)) (measurable_const.prodMk measurable_id)
  unfold criticalAM moved
  rw [Measure.map_map (measurable_autMap g) measurable_cayley, ← he,
    Measure.map_map measurable_cayley hm]
  apply Measure.map_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P47.criticalChaos_local (chg 2 hWin (act g) h)).1] with z hz
  exact (cayley_act (not_not.1 hz)).symm

theorem critical_LM_cov {h : HField} (H : CriticalBoundaryFull2 h) (g : DiskAut) :
    (criticalLM (moved 2 g h)).map (autMap g) = criticalLM h := by
  unfold criticalLM
  rw [Measure.map_map (measurable_autMap g) measurable_circleMap]
  exact critical_half_boundary_cov H g

theorem critical_root_moved {f : StripField} (HA : P47.CriticalGood (ofStrip 2 f))
    (HL : CriticalBoundaryFull2 (ofStrip 2 f)) (g : DiskAut) {x : ℂ} (hx : ‖x‖ ≤ 1)
    {F : S05.D → ℝ≥0∞} (hF : S05.RootInvariant 2 F) :
    F (diskState 2 f, autMap g x) = F (diskState 2 (toStrip 2 (moved 2 g (ofStrip 2 f))), x) := by
  let f' := toStrip 2 (moved 2 g (ofStrip 2 f))
  have hf' : ofStrip 2 f' = moved 2 g (ofStrip 2 f) := S06P9.ofStrip_toStrip 2 _
  have HA' : P47.CriticalGood (ofStrip 2 f') := by
    rw [hf']; exact critical_good_chg HA (conf_act g)
  have HL' : CriticalBoundaryFull2 (ofStrip 2 f') := by
    rw [hf']; exact critical_boundary_full_moved HL g
  refine hF _ _ (autMap g) (critical_state_supported HA HL.1)
    (critical_state_supported HA' HL'.1) (P104.aut_onto g)
    (fun w hw => (P104.cont_autMap g (mem_closedBall_zero_iff.1 hw)).continuousWithinAt) ?_ ?_ ?_
  · unfold S05.rootSurface Srf.pull
    have e1 : S05.unitField 2 (diskState 2 f') = chg 2 dWin (autMap g) (S05.unitField 2 (diskState 2 f)) := by
      rw [P104.unit_eq rfl, P104.unit_eq rfl, hf', chg_comp 2 conf_uncayley (conf_aut g)]
      unfold moved
      rw [chg_comp 2 (conf_act g) conf_uncayley]
      apply S03S2.chg_congr' 2
      intro w hw
      show uncayley (autMap g (S04.cayley (uncayley w))) = uncayley (autMap g w)
      rw [cayley_uncayley (ne_one_of (mem_disk.1 hw))]
    have e2 : (fun _ : Fin 1 => bdryMark dWin x) =
        fun _ : Fin 1 => (bdryMark dWin (autMap g x)).comap (autMap g) ⊓ 𝓟 (points dWin) :=
      funext fun _ => P104.mark_aut g hx
    simp only
    rw [e1, e2]
  · rw [critical_state_area HA, critical_state_area HA', hf',
      ← finiteVersion_map _ (measurable_autMap g), critical_AM_cov HA g]
  · rw [critical_state_length HL.1, critical_state_length HL'.1, hf',
      ← finiteVersion_map _ (measurable_autMap g), critical_LM_cov HL g]

#print axioms critical_root_moved
end CriticalFK.P468
