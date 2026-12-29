import CriticalFK.P45PrefixLimit
import CriticalFK.P45Loss
import CriticalFK.P45Approximation
import CriticalFK.P41Harmonic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31

/-- The normalization is half the harmonic mass because `weight 0 r = 2*r`. -/
theorem shLimit_of_joint_late (h3 : S31.B3_JointLimit) (h4 : S31.B4_LateVisits) :
    S31.B4_SHLimit := by
  intro a ha R
  have ha0 : 0 < a := by linarith
  obtain ⟨hlo,hhi,hq⟩ := (h3 a ha).2 R
  rcases le_or_gt R 0 with hR | hR
  · have hzero : brownQInf a R = 0 := by
      rw [max_eq_left hR] at hhi
      linarith
    simp only [hzero,mul_zero,zero_div]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop a] with T hT
    simp only [good_zero_nonpos ha0 hT hR, ENNReal.toReal_zero, mul_zero]
  · obtain ⟨C,hC,hbound⟩ := h4
    let c := Real.sqrt (2/Real.pi)
    let f := fun T => Real.sqrt T*(brownLaw (brownGood 0 a T R)).toReal
    let F := fun v T => Real.sqrt T*
      (brownLaw (brownGood 0 a v R ∩ brownAlive 0 a T R)).toReal
    let g := fun v => c*brownQ 0 a v R/2
    let e := fun v => C*(1+R)*v^(-1/8 : ℝ)
    have hparam : Tendsto (fun T : ℝ => ((0 : ℝ),T)) atTop criticalFilter :=
      (tendsto_const_nhdsWithin (by norm_num : (0 : ℝ) ∈ Icc 0 1)).prodMk tendsto_id
    have hg : Tendsto g atTop (𝓝 (c*brownQInf a R/2)) :=
      (tendsto_const_nhds.mul (hq.comp hparam)).div_const 2
    have he : Tendsto e atTop (𝓝 0) := by
      dsimp only [e]
      convert (tendsto_const_nhds (x := C*(1+R))).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)) using 1 <;> norm_num
    apply tendsto_approximation (v₀ := 2*a+2) hg he
    · intro v hv
      exact prefix_survival_limit P41.B2_KilledDensity_of ha0 (by linarith)
    · intro v hv
      filter_upwards [eventually_ge_atTop v] with T hT
      have hl := prefix_survival_loss (R := R) ha0 (by linarith : a ≤ v) hT
      have hb := hbound a ha0.le v hv T hT R hR
      exact hl.trans (by simpa only [e, mul_add] using hb)

end CriticalFK.P45
