import CriticalFK.P131Law
import CriticalFK.P99Critical
import CriticalFK.P101DiskLaw
import CriticalFK.P104Law
import CriticalFK.P129Radial
import CriticalFK.P158Law
import CriticalFK.P189Borel
import CriticalFK.P170Cut
import CriticalFK.S48DefsLimit

/-! P494: scaling of the critical disk states: `scaleDisk` is jointly measurable, the disk of perimeter `s` is the scaled disk of
perimeter 1, and scaling back gives the same disk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S04 S08

theorem standard_state : StandardBorelSpace DiskState := by
  have := P189.finite_standard (X := ℂ)
  have : StandardBorelSpace StripField := LQGMetric.standardBorelSpace_distOn _
  exact inferInstanceAs (StandardBorelSpace (StripField × FiniteMeasure ℂ × FiniteMeasure ℂ))

theorem standard_loops : StandardBorelSpace S48.LoopDisk := by
  have := standard_state
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  exact inferInstanceAs (StandardBorelSpace ((DiskState × ℂ) × ST3.LoopCollection))

theorem finiteVersion_self (μ : FiniteMeasure ℂ) : finiteVersion (μ : Measure ℂ) = μ :=
  Subtype.ext (P99.finiteVersion_coe (μ : Measure ℂ))

/-- The scaling without the fallback of `finiteVersion`. -/
theorem scaleDisk_eq {A : ℝ} (hA : 0 < A) (d : DiskState) :
    scaleDisk A d = (IGBlueprint.shift d.1 (Real.log A / 2), A.toNNReal • d.2.1, (Real.sqrt A).toNNReal • d.2.2) := by
  rw [scaleDisk, P99.finiteVersion_smul hA, P99.finiteVersion_smul (Real.sqrt_pos.2 hA), finiteVersion_self, finiteVersion_self]

theorem measurable_smulM {X : Type*} [MeasurableSpace X] {c : X → ℝ≥0∞} {μ : X → FiniteMeasure ℂ} (hc : Measurable c) (hμ : Measurable μ) :
    Measurable fun x => c x • (μ x : Measure ℂ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hc.mul ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hμ))

theorem measurable_scaleDisk : Measurable fun p : ℝ × DiskState => scaleDisk p.1 p.2 := by
  unfold scaleDisk
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact MoT.S04C3.meas_shift (measurable_fst.comp measurable_snd) (measurable_fst.log.div_const 2)
  · exact P91.measurable_finiteVersion.comp (measurable_smulM measurable_fst.ennreal_ofReal measurable_snd.snd.fst)
  · exact P91.measurable_finiteVersion.comp (measurable_smulM measurable_fst.sqrt.ennreal_ofReal measurable_snd.snd.snd)

theorem measurable_scaleAt (A : ℝ) : Measurable (scaleDisk A) := measurable_scaleDisk.comp measurable_prodMk_left

theorem shift_shift (h : StripField) (a b : ℝ) : IGBlueprint.shift (IGBlueprint.shift h a) b = IGBlueprint.shift h (a + b) := by
  ext φ
  rw [P99.shift_apply, P99.shift_apply, P99.shift_apply]; ring

theorem scale_back {A : ℝ} (hA : 0 < A) (d : DiskState) : scaleDisk A⁻¹ (scaleDisk A d) = d := by
  rw [scaleDisk_eq hA, scaleDisk_eq (inv_pos.2 hA)]
  have h1 : IGBlueprint.shift (IGBlueprint.shift d.1 (Real.log A / 2)) (Real.log A⁻¹ / 2) = d.1 := by
    rw [shift_shift, Real.log_inv, neg_div, add_neg_cancel]
    ext φ
    rw [P99.shift_apply, zero_mul, add_zero]
  have h2 : (A⁻¹).toNNReal • A.toNNReal • d.2.1 = d.2.1 := by
    rw [smul_smul, ← Real.toNNReal_mul (inv_pos.2 hA).le, inv_mul_cancel₀ hA.ne', Real.toNNReal_one, one_smul]
  have h3 : (Real.sqrt A⁻¹).toNNReal • (Real.sqrt A).toNNReal • d.2.2 = d.2.2 := by
    rw [smul_smul, ← Real.toNNReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (inv_pos.2 hA).le, inv_mul_cancel₀ hA.ne',
      Real.sqrt_one, Real.toNNReal_one, one_smul]
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem area_scale {A : ℝ} (hA : 0 < A) (d : DiskState) : diskArea (scaleDisk A d) = A * diskArea d := by
  rw [scaleDisk_eq hA, diskArea, diskArea]
  change ((A.toNNReal • d.2.1 : FiniteMeasure ℂ) : Measure ℂ).real univ = _
  rw [FiniteMeasure.toMeasure_smul, Measure.real, Measure.smul_apply]
  change ((A.toNNReal : ℝ≥0∞) * _).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hA.le]
  rfl

theorem label_scale {A : ℝ} (hA : 0 < A) (d : DiskState) (x : ℂ) (t : ℝ) :
    boundaryLabel (scaleDisk A d).2.2 x t = boundaryLabel d.2.2 x t := by
  rw [scaleDisk_eq hA]
  change boundaryLabel (((Real.sqrt A).toNNReal • d.2.2 : FiniteMeasure ℂ) : Measure ℂ) x t = _
  rw [FiniteMeasure.toMeasure_smul]
  exact P104.label_smul (c := ((Real.sqrt A).toNNReal : ℝ≥0∞)) (by simpa using hA) ENNReal.coe_ne_top _ _ _

/-- The disk of perimeter `s` is the scaled disk of perimeter 1. -/
theorem disk_scale {s : ℝ} (hs : 0 < s) : diskLaw 2 s = (diskLaw 2 1).map (scaleDisk (s ^ 2)) := by
  have m1 : Measurable fun ω => diskState 2 (diskField 2 1 ω) :=
    (P130.measurable_state 2).comp (P130.measurable_disk 2 (s := fun _ => 1) measurable_const)
  have hb : 0 < boundaryScale 2 := (P129.critical_facts P158.l44).1
  have h0 : ∀ᵐ ω ∂shapeLaw 2, CircleLength (diskState 2 (diskField 2 1 ω)).2.2 1 :=
    ae_of_ae_map m1.aemeasurable (P101.disk_good P158.l44 (Or.inr rfl) one_pos)
  have h2 : 0 < s ^ 2 := by positivity
  rw [diskLaw, diskLaw, Measure.map_map (measurable_scaleAt _) m1]
  refine Measure.map_congr (h0.mono fun ω hω => ?_)
  have h1 : ((diskState 2 (diskField 2 1 ω)).2.2 : Measure ℂ) univ ≠ 0 := by rw [hω.2.1]; simp
  have e1 : diskField 2 s ω = IGBlueprint.shift (diskField 2 1 ω) (Real.log s) := by
    rw [P131.shift_eq h1 hs one_pos, Real.log_one, sub_zero, div_self two_ne_zero, one_mul]
  have e2 : Real.log (s ^ 2) / 2 = Real.log s := by rw [Real.log_pow]; push_cast; ring
  have e3 : Real.exp (2 * Real.log s) = s ^ 2 := by rw [mul_comm, Real.exp_mul, Real.exp_log hs]; norm_num
  have e4 : Real.exp (2 / 2 * Real.log s) = s := by rw [div_self two_ne_zero, one_mul, Real.exp_log hs]
  simp only [Function.comp_apply]
  rw [scaleDisk_eq h2, e1, P99.diskState_eq hb, P99.diskState_eq hb, P99.areaOf_shift, P99.lenOf_shift_two, e2, e3, e4,
    Real.sqrt_sq hs.le, smul_comm]

end CriticalFK.P494
