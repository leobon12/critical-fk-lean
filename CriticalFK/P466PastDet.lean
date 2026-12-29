import CriticalFK.P466Lift
import InteractingSLE.Spec.Sec5.Aux61R45LifeLimit
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# The chart of the rest is a function of the path up to the time
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P466
open S44 S05
open P106 (Gen)

variable {g g' : Geometry} {t : ℝ≥0}

theorem driver_past (hg : Gen g) (hg' : Gen g') (h : ∀ r ≤ t, g.full r = g'.full r) : ∀ r ≤ t, g.driver r = g'.driver r := by
  have hU : InteractingSLE.IsGeneratingTrace g.driver (t : ℝ≥0∞) g.full :=
    ⟨hg.gen.1, hg.gen.2.1.mono fun r _ => (le_top : (r : ℝ≥0∞) ≤ ⊤), fun r _ => hg.gen.2.2 r ENNReal.coe_lt_top⟩
  have hU' : InteractingSLE.IsGeneratingTrace g'.driver (t : ℝ≥0∞) g.full := by
    refine ⟨hg.gen.1, hU.2.1, fun r hr => ?_⟩
    have hr' : r ≤ t := (ENNReal.coe_lt_coe.1 hr).le
    rw [show g.full '' Icc 0 r = g'.full '' Icc 0 r from image_congr fun q hq => h q (hq.2.trans hr')]
    exact hg'.gen.2.2 r ENNReal.coe_lt_top
  have h1 : ∀ r < t, g.driver r = g'.driver r := fun r hr =>
    InteractingSLE.Sec5.Aux61R45.driver_eq_before_of_common_trace hg.cont.continuousOn hg.zero hg'.cont hg'.zero hU hU' (ENNReal.coe_lt_coe.2 hr)
  intro r hr
  rcases hr.lt_or_eq with k | rfl
  · exact h1 r k
  · rcases (zero_le (a := r)).eq_or_lt with e | e
    · rw [← e, hg.zero, hg'.zero]
    · have hc : r ∈ closure (Iio r) := by
        have : (Iio r).Nonempty := ⟨0, e⟩
        rw [closure_Iio' this]; exact mem_Iic.2 le_rfl
      exact (show EqOn g.driver g'.driver (Iio r) from h1).closure hg.cont hg'.cont hc

/-- **The chart.** -/
theorem rmap_past {x y : ℂ} (hg : Gen g) (hg' : Gen g') (h : ∀ r ≤ t, g.full r = g'.full r) :
    rmap x y g t = rmap x y g' t ∧ restChart x y g t = restChart x y g' t ∧ restTip x y g t = restTip x y g' t ∧
      restEnd x y g t = restEnd x y g' t := by
  have h1 : targetComponent (S07.geometricMarks x y) g t = targetComponent (S07.geometricMarks x y) g' t :=
    target_congr rfl (image_congr fun r hr => by unfold parentTrace; rw [h r hr.2])
  have h2 : restChart x y g t = restChart x y g' t := by unfold restChart; rw [h1]
  have h3 := driver_past hg hg' h
  have h4 : restTip x y g t = restTip x y g' t := by
    unfold restTip
    rw [h2]
    unfold tipPrime
    congr 1; funext n
    congr 4
    refine InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc hg.drv_cont hg'.drv_cont hg.drv_zero hg'.drv_zero t.coe_nonneg (fun r hr => ?_) ?_
    · exact h3 _ (Real.toNNReal_le_iff_le_coe.2 hr.2)
    · show 0 < (Complex.I / ((n : ℂ) + 1)).im
      have : (Complex.I / ((n : ℂ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; exact P114.iy_mem (by positivity)
  have h5 : restEnd x y g t = restEnd x y g' t := by unfold restEnd; rw [h2]
  refine ⟨?_, h2, h4, h5⟩
  funext z; unfold rmap; rw [h2, h4, h5]

end CriticalFK.P466
