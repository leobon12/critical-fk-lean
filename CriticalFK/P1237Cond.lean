import CriticalFK.P1187Gauss
import CriticalFK.P1156Defs
import InteractingSLE.Spec.Sec6.Prop65Gauss

/-! P1237: the second moment of the residual of one test, from the full record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1237
open S10 P801

variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- On a recorded event where the variance is at most `δ`, the recorded mean is square
integrable and close to the value of the field. -/
theorem residual_sq {U : Window} (hU : Bornology.IsBounded (points U)) {G C : Set Ω}
    {h g : Ω → Fld U} {O : Ω → Window} (hr : FullRecordOn 𝒢 P U G h g O) (hCG : C ⊆ G)
    (hC : MeasurableSet[𝒢] C) (ψ : Test U) (h2 : MemLp (fun ω => h ω ψ) 2 P) {δ : ℝ}
    (hδ : 0 ≤ δ) (hq : ∀ ω ∈ C, P201.gv (points (O ω ⊓ U)) ψ ≤ δ) :
    MemLp (C.indicator fun ω => g ω ψ) 2 P ∧
      ∫ ω in C, (h ω ψ - g ω ψ) ^ 2 ∂P ≤ δ * P.real C := by
  have hCm := hr.le _ hC
  have hX : Measurable fun ω => h ω ψ := (LQGMetric.measurable_distOn_apply ψ).comp hr.hm
  have hm : Measurable[𝒢] fun ω => g ω ψ := (LQGMetric.measurable_distOn_apply ψ).comp hr.gm
  set q : Ω → ℝ := fun ω => P201.gv (points (O ω ⊓ U)) ψ with hqd
  have hqm : Measurable[𝒢] q := (P201.meas_gv hU ψ).comp hr.om
  have hq0 : ∀ ω, 0 ≤ q ω := fun ω => P201.gv_nonneg hU inf_le_right ψ
  have hs := P1131.scalarLaw_of_record (P201.adm hU) hr hCG ψ (q := q) (by
    filter_upwards [hr.sub] with ω hω k
    show _ = P201.gv (points (O ω ⊓ U)) ψ
    rw [inf_eq_left.2 (hω (hCG k))]; rfl)
  have hc := P1187.condGauss_of_scalar hr.le hC hX hm hqm (ae_of_all _ fun ω _ => hq0 ω) hs
  set X : Ω → ℝ := C.indicator fun ω => h ω ψ with hXd
  set m : Ω → ℝ := C.indicator fun ω => g ω ψ with hmd
  set V : Ω → ℝ := C.indicator fun ω => max (q ω) 0 with hVd
  have hY : Measurable fun ω => X ω - m ω :=
    (hX.indicator hCm).sub ((hm.mono hr.le le_rfl).indicator hCm)
  have hVm : Measurable V := hc.varM.mono hr.le le_rfl
  have hVδ : ∀ ω, V ω ≤ δ := fun ω => by
    by_cases k : ω ∈ C
    · rw [hVd, indicator_of_mem k]; exact max_le (hq ω k) hδ
    · rw [hVd, indicator_of_notMem k]; exact hδ
  have hi := InteractingSLE.Sec6.Prop65.integrable_pow_of_condCharFun hr.le hY hVm hc.var0 hVδ
    hc.char 2
  have he := InteractingSLE.Sec6.Prop65.setIntegral_pow_eq_of_condCharFun hr.le hY hVm hc.var0 hVδ
    hc.char hC 2
  have hYL : MemLp (fun ω => X ω - m ω) 2 P := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hi
  refine ⟨?_, ?_⟩
  · have h3 := (h2.indicator hCm).sub hYL
    refine h3.ae_eq (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply, hXd, hmd]; ring
  · have e1 : ∫ ω in C, (h ω ψ - g ω ψ) ^ 2 ∂P = ∫ ω in C, (X ω - m ω) ^ 2 ∂P :=
      setIntegral_congr_fun hCm fun ω hω => by
        simp only [hXd, hmd, indicator_of_mem hω]
    rw [e1, he]
    have e2 : ∀ ω, Real.sqrt (V ω) ^ 2 * InteractingSLE.Sec6.Prop65.gmom 2 = V ω := fun ω => by
      rw [InteractingSLE.Sec6.Prop65.gmom_two, mul_one, Real.sq_sqrt (hc.var0 ω)]
    simp only [e2]
    have hVi : Integrable V P := Integrable.of_bound hVm.aestronglyMeasurable δ
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hc.var0 ω)]; exact hVδ ω)
    calc _ ≤ ∫ _ω in C, δ ∂P := setIntegral_mono hVi.integrableOn (integrable_const _).integrableOn hVδ
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

end CriticalFK.P1237
