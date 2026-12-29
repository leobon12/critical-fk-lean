import CriticalFK.S42Statements
import CriticalFK.F04StandardBorel
import CriticalFK.F04RawCauchy
import CriticalFK.P142Enumeration
import CriticalFK.P143Transfer
import MoT.FullVB

/-! # P459, part 1: the Cauchy side exists; the two sides of a corner path as elements of `SidePath` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

/-! ## Existence of the Cauchy side -/

theorem exists_cauchySide : ∃ μ, IsCauchySide μ := by
  obtain ⟨P, hP⟩ := F04.raw_cauchy_exists
  obtain ⟨ν, hν, -⟩ := P143.raw_pair hP
  have := hν.prob
  let c : ℝ≥0 := ⟨2 / Real.pi, by positivity⟩
  have hc : 0 < c := by
    rw [← NNReal.coe_pos]; show 0 < 2 / Real.pi; positivity
  let Z : SidePath → SidePath := fun w => ⟨fun t => w.val (c * t), P143.cadlag_time_scale w.property hc⟩
  have hZ : Measurable Z := Measurable.subtype_mk (Measurable.of_eval fun _ => P143.measurable_eval _)
  have hl : Lev.IsLevy (fun t (w : SidePath) => (Z w).val t) ν := P143.levy_time_scale hν hc
  refine ⟨ν.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance, P143.levy_map hZ hl, fun t => ?_⟩
  refine ⟨(P143.measurable_eval t).aemeasurable, ?_⟩
  rw [Measure.map_map (P143.measurable_eval t) hZ]
  refine ((hν.law (c * t)).map_eq).trans ?_
  congr 1
  apply NNReal.eq
  show Real.pi / 2 * (2 / Real.pi * (t : ℝ)) = t
  field_simp

/-! ## The side of a corner path in trunk time -/

def speed : ℝ≥0 := ⟨2 / Real.pi, by positivity⟩

lemma speed_pos : 0 < speed := by
  rw [← NNReal.coe_pos]; show 0 < 2 / Real.pi; positivity

def sideOf (v : S07.CornerPath) (s : S07.Side) : SidePath :=
  ⟨fun t => S07.sidePath v s (speed * t), P143.cadlag_time_scale (P142.cadlag_side v s) speed_pos⟩

lemma measurable_sideOf (s : S07.Side) : Measurable fun v => sideOf v s :=
  Measurable.subtype_mk (Measurable.of_eval fun _ => P142.measurable_side s _)

lemma trunkPath_coe (v : S07.CornerPath) (s : S07.Side) (t : ℝ≥0) : trunkPath v s t = (sideOf v s).val t := by
  show S07.sidePath v s _ = S07.sidePath v s _
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]; rfl

lemma onLine_sideOf (v : S07.CornerPath) (s : S07.Side) : onLine (sideOf v s).val = trunkPath v s := by
  funext u
  show (sideOf v s).val u.toNNReal = _
  rw [← trunkPath_coe]
  show S07.sidePath v s _ = S07.sidePath v s _
  congr 1
  rcases le_or_gt 0 u with h | h
  · rw [Real.coe_toNNReal _ h]
  · rw [Real.toNNReal_of_nonpos h.le, Real.toNNReal_of_nonpos (by simp),
      Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le)]

lemma onLine_rightCont (x : SidePath) (u : ℝ) : ContinuousWithinAt (onLine x.val) (Ici u) u := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  exact (MoT.Full.cadlag_line x.property).isRightContinuous u

lemma trunkPath_rightCont (v : S07.CornerPath) (s : S07.Side) (u : ℝ) :
    ContinuousWithinAt (trunkPath v s) (Ici u) u := by
  rw [← onLine_sideOf]; exact onLine_rightCont _ _

end CriticalFK.P459
