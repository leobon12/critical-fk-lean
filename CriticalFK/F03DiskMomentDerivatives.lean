import CriticalFK.F03CubicMoment
import CriticalFK.F03DiskMomentFormulas
import CriticalFK.F03EndpointDerivatives

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- Both disk moment identities in the proof of Lemma 3.4. -/
theorem disk_moment_derivatives {A B : ℝ → ℝ} {s c : ℝ}
    (hs : cStar < s) (hc : c ∈ Ioo cStar s)
    (hA : ∀ q ∈ Ioo cStar s, 0 < A q)
    (hAB : ∀ q ∈ Ioo cStar s, A q < B q)
    (hmean : ∀ q ∈ Ioo cStar s, moment (A q) (B q) 1 = q)
    (hnorm : ∀ q ∈ Ioo cStar s,
      q ^ 2 - A q * B q * moment (A q) (B q) (-1) ^ 2 = 8) :
    HasDerivAt (fun q => diskMoment (A q) (B q) q 1)
      (1 + (c / moment (A c) (B c) (-1) - moment (A c) (B c) 2) / 4) c ∧
    HasDerivAt (fun q => diskMoment (A q) (B q) q 2)
      (2 * diskMoment (A c) (B c) c 1 +
        (moment (A c) (B c) 3 - 2 * c * moment (A c) (B c) 2 +
          c * (c / moment (A c) (B c) (-1))) / 4) c := by
  obtain ⟨ha, hb⟩ := endpoints_differentiableAt hc hA hAB hmean hnorm
  have hm2 : HasDerivAt (fun q => moment (A q) (B q) 2) ((deriv A c + deriv B c) / 2) c := by
    apply ((ha.hasDerivAt.fun_add hb.hasDerivAt).div_const 2).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hc] with q hq
    exact moment_two (hA q hq).le (hAB q hq).le
  have hm3 := cubic_mean_hasDerivAt (hA c hc) (hAB c hc) ha.hasDerivAt hb.hasDerivAt
  rw [hmean c hc] at hm3
  have hform (q : ℝ) (hq : q ∈ Ioo cStar s) :=
    disk_moments_closed_form (hA q hq) (hAB q hq) (hmean q hq) (hnorm q hq)
  obtain ⟨he1, he2⟩ := endpoint_derivative_equations hc hA hAB hmean hnorm
  have hd1 := (hasDerivAt_id c).fun_add
    (((hasDerivAt_id c).mul hm2).fun_sub hm3 |>.div_const 4)
  have heq1 : (fun q => diskMoment (A q) (B q) q 1) =ᶠ[𝓝 c]
      (fun q => q + (q * moment (A q) (B q) 2 - moment (A q) (B q) 3) / 4) := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with q hq
    exact (hform q hq).1
  have hfirst : HasDerivAt (fun q => diskMoment (A q) (B q) q 1)
      (1 + (c / moment (A c) (B c) (-1) - moment (A c) (B c) 2) / 4) c := by
    convert! hd1.congr_of_eventuallyEq heq1 using 1
    simp only [id_eq, one_mul]
    rw [moment_two (hA c hc).le (hAB c hc).le]
    linear_combination ((A c + B c) * he1 - he2) / 4
  refine ⟨hfirst, ?_⟩
  have hd2 := (hasDerivAt_id c).mul hfirst
  have heq2 : (fun q => diskMoment (A q) (B q) q 2) =ᶠ[𝓝 c]
      (fun q => q * diskMoment (A q) (B q) q 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hc] with q hq
    rw [(hform q hq).1, (hform q hq).2]
    ring
  convert! hd2.congr_of_eventuallyEq heq2 using 1
  simp only [id_eq, one_mul]
  linear_combination (hform c hc).1

end CriticalFK.F03
