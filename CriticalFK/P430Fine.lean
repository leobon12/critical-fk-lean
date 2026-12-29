import CriticalFK.P430Exch
import CriticalFK.P430Int

/-! P430, part G: almost surely under `D_2` the length of S04 is `nu`, also after the marks are exchanged; and the exchange of three
marks under `D_2 = ∫ ds/s` (critical disk of perimeter `s`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430
open S04

/-- The fields on which the length of S04 agrees with the intrinsic one, without atoms. -/
def Fine : Set HField := disk ⁻¹' ({d | d ∈ intrinsicGood 2 ∧ intrinsicDiskBoundary 2 d = diskChartBoundary 2 d} ∩ okDisk)

theorem measurable_Fine : MeasurableSet Fine := measurable_disk ((P88.measurable_event le_rfl).inter measurable_ok)

theorem nu_fine {h : HField} (H : h ∈ Fine) : nu h = halfLength 2 h := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  have e : ind (disk h) = (halfLength 2 h).map fun x : ℝ => S04.cayley x := by
    rw [ind, indicator_of_mem h1, h2]; exact P88.base_eq 2 h
  unfold nu
  rw [ite_eq_left h3, e, Measure.map_map P99.measurable_line P88.measurable_circleMap]
  have e2 : (P99.line ∘ fun x : ℝ => S04.cayley x) = id := funext line_cayley
  rw [e2, Measure.map_id]

variable {s : ℝ}

theorem disk_fine (hs : 0 < s) : ∀ᵐ h ∂diskHalfLaw 2 s, h ∈ Fine := by
  have hc := P149.local_chaos
  have hl := disk_limit
  have h1 := ((P88.U4_3_intrinsic_version_of hc hl (P87.U4_3_critical_covariance_of hc)).2.2 2 (Or.inr rfl)).2.2.1 s hs
  have h2 : ∀ᵐ h ∂diskHalfLaw 2 s, disk h ∈ intrinsicGood 2 ∧ intrinsicDiskBoundary 2 (disk h) = diskChartBoundary 2 (disk h) :=
    ae_of_ae_map measurable_disk.aemeasurable h1
  have h3 := P88.half_good (Or.inr rfl) hs ((hl s hs).2.1.mono fun d hd => hd.1)
  filter_upwards [h2, h3] with h e1 e2
  refine ⟨e1, e1.1, fun z => ?_⟩
  have e3 : diskChartBoundary 2 (disk h) = (halfLength 2 h).map fun x : ℝ => S04.cayley x := P88.base_eq 2 h
  rw [e1.2, e3, Measure.map_apply P88.measurable_circleMap (measurableSet_singleton z)]
  refine measure_mono_null (t := {P99.line z}) (fun x hx => ?_) (e2.2.1 _)
  have hx : S04.cayley x = z := hx
  show x = P99.line z
  rw [← hx, line_cayley]

theorem D2_fine : ∀ᵐ h ∂S41.D2, h ∈ Fine := by
  have mI : Measurable (Fineᶜ.indicator fun _ : HField => (1 : ℝ≥0∞)) := measurable_const.indicator measurable_Fine.compl
  have h := D2_int mI
  rw [ae_iff]
  show S41.D2 Fineᶜ = 0
  rw [← lintegral_indicator_one measurable_Fine.compl]
  refine h.trans ?_
  have e : ∀ l ∈ Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * ∫⁻ h, Fineᶜ.indicator (fun _ => (1 : ℝ≥0∞)) h ∂diskHalfLaw 2 l = 0 := fun l hl => by
    have h0 : diskHalfLaw 2 l Fineᶜ = 0 := disk_fine hl
    have h1 := lintegral_indicator_one (μ := diskHalfLaw 2 l) measurable_Fine.compl
    rw [h0] at h1
    exact mul_eq_zero_of_right _ h1
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_zero]

theorem D2_turn : S41.D2.map (S41.turnField 2) = S41.D2 := P281.beadLaw_refl (P281.refl_turn 2) 2

/-- Also for the field with exchanged marks. -/
theorem D2_fine_turn : ∀ᵐ h ∂S41.D2, S41.turnField 2 h ∈ Fine := by
  refine ae_of_ae_map (P281.meas_turn 2).aemeasurable ?_
  rw [D2_turn]; exact D2_fine

/-- **Exchange of three marks** under `D_2`. -/
theorem exch_D2 {F : Bead 2 × ℝ → ℝ≥0∞} (hF : Measurable F) (i : Fin 3) : ∫⁻ h, Phi F i h ∂S41.D2 = ∫⁻ h, Phi F 0 h ∂S41.D2 := by
  have hc := P149.local_chaos
  have key : ∀ i, ∫⁻ h, Phi F i h ∂S41.D2 = ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * ∫⁻ h, Phi F i h ∂diskHalfLaw 2 l :=
    fun i => D2_int (measurable_Phi hF i)
  rw [key i, key 0]
  refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  rw [exch_s hF hc P149.untilted_limit P149.vanishing_tilt hl ((disk_fine hl).mono fun h hh => nu_fine hh) i]

end CriticalFK.P430
