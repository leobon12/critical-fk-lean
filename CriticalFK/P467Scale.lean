import CriticalFK.S44Splits
import CriticalFK.P230Law
import CriticalFK.P158Law
import CriticalFK.P104Law
import CriticalFK.P463Chord
import CriticalFK.P212Charts
import MoT.S08JH
import MoT.S27CBA

/-! P467: `S44.Q14_scale`. The disk of another perimeter is the disk with a constant added (`P230.criticalDisk_resc`); the length probability and the
label of the second mark do not see a factor of the length; the chart of `duoOf` depends on the marks only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S04 S44

theorem fac_ne (a : ℝ) : (P230.fac a : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 (P230.fac_pos a)).ne'

theorem resc_len (a : ℝ) (D : DiskState) : ((P230.resc a D).2.2 : Measure ℂ) = (P230.fac a : ℝ≥0∞) • (D.2.2 : Measure ℂ) := FiniteMeasure.toMeasure_smul _ _

theorem label_smul {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) (ν : Measure ℂ) (x : ℂ) (t : ℝ) : boundaryLabel (c • ν) x t = boundaryLabel ν x t := by
  unfold boundaryLabel
  simp only [Measure.smul_apply, smul_eq_mul, mul_left_comm _ c, ENNReal.mul_le_mul_iff_right h0 h1]

/-- The disk with a sampled root. -/
theorem root_resc {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    (sampledRootLaw 2 s).map (Prod.map (P230.resc (Real.log l)) id) = sampledRootLaw 2 (l * s) := by
  have mk : Measurable fun d : DiskState => (lengthProbability d.2.2).map (Prod.mk d) := P91.measurable_graph (P91.lenOf id measurable_id)
  have h := P230.map_mixture (μ := diskLaw 2 s) (κ := fun d : DiskState => lengthProbability d.2.2) (κ' := fun d : DiskState => lengthProbability d.2.2)
    (T := P230.resc (Real.log l)) (S := id) (P230.measurable_resc _) measurable_id mk mk (ae_of_all _ fun d => by
      rw [resc_len, P104.lenProb_smul (fac_ne _) ENNReal.coe_ne_top, Measure.map_id])
  have e : diskLaw 2 (l * s) = (diskLaw 2 s).map (P230.resc (Real.log l)) := by
    have := P230.criticalDisk_resc P158.l44 hs (Real.log l)
    rwa [Real.exp_log hl] at this
  unfold sampledRootLaw
  rw [e]; exact h

/-- The disk with both marks. -/
theorem J_resc {l : ℝ} (hl : 0 < l) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    (S05.J 2 z).map (fun d => ((P230.resc (Real.log l) d.1.1, d.1.2), d.2)) = S05.J 2 (l * z.1, l * z.2) := by
  have hs : 0 < S05.total z := add_pos hz.1 hz.2
  have e1 : S05.total (l * z.1, l * z.2) = l * S05.total z := by unfold S05.total; ring
  have e2 : l * z.1 / (l * S05.total z) = z.1 / S05.total z := mul_div_mul_left _ _ hl.ne'
  show Measure.map _ (prescribedTargetLaw 2 (S05.total z) (z.1 / S05.total z)) = prescribedTargetLaw 2 (S05.total (l * z.1, l * z.2)) (l * z.1 / S05.total (l * z.1, l * z.2))
  rw [e1, e2]
  have m1 : Measurable fun d : S05.MarkedD => ((P230.resc (Real.log l) d.1.1, d.1.2), d.2) :=
    (((P230.measurable_resc _).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  unfold prescribedTargetLaw
  rw [← root_resc hl hs, Measure.map_map m1 (P91.measurable_mark _), Measure.map_map (P91.measurable_mark _) ((P230.measurable_resc _).prodMap measurable_id)]
  congr 1
  funext p
  refine Prod.ext rfl ?_
  show boundaryLabel p.1.2.2 p.2 _ = boundaryLabel (P230.resc (Real.log l) p.1).2.2 p.2 _
  rw [resc_len, label_smul (fac_ne _) ENNReal.coe_ne_top]

theorem Q14_scale_of : CriticalFK.S44.Q14_scale := by
  intro l hl z hz c
  constructor
  · have m1 : Measurable fun d : S05.MarkedD => ((P230.resc (Real.log l) d.1.1, d.1.2), d.2) :=
      (((P230.measurable_resc _).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
    have : IsProbabilityMeasure (gffLaw dWin fun _ => c) := 
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (P202.admissible_of_dirichlet S10.round_isDirichletDomain) ((locallyIntegrable_const _).locallyIntegrableOn _)
    have : SFinite (S05.J 2 z) := by
      have : IsProbabilityMeasure (S05.J 2 z) := P101.J_prob P158.l44 (Or.inr rfl) (add_pos hz.1 hz.2) (z.1 / S05.total z)
      infer_instance
    unfold S07.signedInputLaw
    rw [← J_resc hl hz]
    have h := Measure.map_prod_map (S05.J 2 z) (gffLaw dWin fun _ => c) m1 measurable_id
    rw [Measure.map_id] at h
    exact h.symm
  · have h1 : ∀ᵐ w ∂S07.signedInputLaw z c, GoodMarks w.1.1.2 w.1.2 := Measure.quasiMeasurePreserving_fst.ae (P463.ae_marks hz)
    filter_upwards [h1] with w hw
    refine Prod.ext ?_ rfl
    show chg 2 hWin (localCoord (S05.parentChart (scaleInput l w).1)) (chg 2 dWin _ (shift w.1.1.1.1 (Real.log l))) = shift (chg 2 hWin (localCoord (S05.parentChart w.1)) (chg 2 dWin _ w.1.1.1.1)) _
    have hc : EqOn (localCoord (S05.parentChart w.1)) (P110.Mo w.1.1.2 (P101.mid w.1.1.2 w.1.2)) (points hWin) := fun y hy =>
      P463.chart_value hw (le_of_lt (show 0 < y.im from hy))
    rw [show S05.parentChart (scaleInput l w).1 = S05.parentChart w.1 from rfl, S27CB.chg_congr hc, S27CB.chg_congr hc, S08J.chg_shift P104.conf_strip, S08J.chg_shift (P463.mo_conf hw)]

end CriticalFK.P467
