import CriticalFK.P335CodeCoords
import CriticalFK.P335RingChart

/-! P335: the radial rays as a continuous function of the chart code; the law of the ray of a
uniform angle is a measurable function of the code. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

instance : SecondCountableTopology ClosedCode := inferInstance

def sray (κ : ClosedCode) (s : ℝ) : Curve ℂ :=
  ⟨fun t => κ (unitInterval.symm t, Circle.exp (s * (2 * Real.pi))),
    κ.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)⟩

theorem continuous_sray : Continuous fun q : ClosedCode × ℝ => sray q.1 q.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous fun p : (ClosedCode × ℝ) × Time =>
      (p.1.1, ((unitInterval.symm p.2, Circle.exp (p.1.2 * (2 * Real.pi))) : Cyl)) := by
    refine continuous_fst.fst.prodMk ((unitInterval.continuous_symm.comp continuous_snd).prodMk ?_)
    exact Circle.exp.continuous.comp (continuous_fst.snd.mul continuous_const)
  exact continuous_eval.comp h

theorem ringRay_eq_sray {L : ℝ} {κ : ClosedCode} {D Γa Γb : Set ℂ}
    (H : RingPar L (cfun κ L) D Γa Γb) : ringRay H = sray κ := by
  funext s
  ext t
  have he : Complex.exp (ringZ L s t) =
      cunplace L (unitInterval.symm t, Circle.exp (s * (2 * Real.pi))) := by
    rw [ringZ, Complex.exp_add, cunplace, Circle.coe_exp, ← Complex.ofReal_exp]
    congr 3
    change -L + t * L = -L * (1 - t)
    ring
  change cfun κ L (Complex.exp (ringZ L s t)) = _
  rw [he, cfun, cplace_cunplace H.pos]
  rfl

theorem measurable_rayLaw :
    Measurable fun κ : ClosedCode => (volume.restrict (Icc (0 : ℝ) 1)).map (sray κ) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hm : ∀ κ, Measurable (sray κ) := fun κ =>
    (continuous_sray.comp (Continuous.prodMk_right κ)).measurable
  simp only [Measure.map_apply (hm _) hB]
  exact measurable_measure_prodMk_left (continuous_sray.measurable hB)

end CriticalFK.P335
