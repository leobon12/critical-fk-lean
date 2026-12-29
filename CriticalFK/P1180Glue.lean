import CriticalFK.P1180Conv
import CriticalFK.P1180Decoder
import CriticalFK.P1180Kernel
import CriticalFK.P1180Resample

/-! P1180: the field is glued from its kept part and an independent noise, which can be drawn again. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric LQGMetric.Blueprint
open scoped ENNReal

namespace CriticalFK.P1180
open S10 P206

/-- The pair after a new draw avoids null sets. -/
theorem exchange_null {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {R : X → Y} {N : X → Z} (hR : Measurable R) (hN : Measurable N) {Ψ : Y × Z → X} (hΨ : Measurable Ψ)
    (hind : μ.map (fun x => (R x, N x)) = (μ.map R).prod ρ) (hrec : ∀ x, Ψ (R x, N x) = x)
    {S : Set X} (hS : MeasurableSet S) (h0 : μ S = 0) : ∀ᵐ x ∂μ, ∀ᵐ z ∂ρ, Ψ (R x, z) ∉ S := by
  have h1 := exchange hR hN hΨ hind hrec (F := fun q => S.indicator 1 q.2)
    ((measurable_one.indicator hS).comp measurable_snd)
  simp only [lintegral_const, measure_univ, mul_one] at h1
  rw [lintegral_indicator_one hS, h0] at h1
  have hm : Measurable fun q : X × Z => S.indicator (1 : X → ℝ≥0∞) (Ψ (R q.1, q.2)) :=
    (measurable_one.indicator hS).comp (hΨ.comp ((hR.comp measurable_fst).prodMk measurable_snd))
  filter_upwards [(lintegral_eq_zero_iff hm.lintegral_prod_right').1 h1] with x hx
  have hmx : Measurable fun z => S.indicator (1 : X → ℝ≥0∞) (Ψ (R x, z)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  filter_upwards [(lintegral_eq_zero_iff hmx).1 hx] with z hz hn
  have h5 : S.indicator (1 : X → ℝ≥0∞) (Ψ (R x, z)) = 0 := hz
  rw [indicator_of_mem hn] at h5
  exact one_ne_zero h5

/-- The law of the noise. -/
def noiseLaw {V : Window} (P : AuxiliaryProjection V) : Measure PlaneField :=
  auxiliaryLaw.map fun J => P.map J.rep

/-- The kept part together with a noise. -/
def glue (q : AuxiliaryField × PlaneField) : AuxiliaryField := reduceField commonPeriod (q.1.rep + q.2)

section
variable {V : Window} (P : AuxiliaryProjection V)

theorem measurable_noise : Measurable fun J : AuxiliaryField => P.map J.rep :=
  P.measurable.comp (Lib.N21_2Fin.measurable_rep commonPeriod_pos)

instance : IsProbabilityMeasure (noiseLaw P) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_noise P).aemeasurable).2 inferInstance

theorem noise_char (χ : PlaneTest) :
    ∫ z, cis (z χ) ∂noiseLaw P = charGaussian 0 (greenCov (points V) χ χ) := by
  unfold noiseLaw
  rw [integral_map (measurable_noise P).aemeasurable (measurable_cis χ).aestronglyMeasurable]
  exact extended_gaussian_character P.noise χ

theorem measurable_glue : Measurable glue := by
  refine (Lib.N21_2Fin.measurable_reduce commonPeriod).comp (measurable_distOn_iff.2 fun φ => ?_)
  exact ((measurable_distOn_apply φ).comp ((Lib.N21_2Fin.measurable_rep commonPeriod_pos).comp measurable_fst)).add
    ((measurable_distOn_apply φ).comp measurable_snd)

theorem measurable_move : Measurable fun q : PlaneField × PlaneField => q.1 - P.map q.1 + q.2 :=
  measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_fst |>.sub
    ((measurable_distOn_apply φ).comp (P.measurable.comp measurable_fst))).add
    ((measurable_distOn_apply φ).comp measurable_snd)

theorem measurable_resid : Measurable (resid P) := by
  refine (Lib.N21_2Fin.measurable_reduce commonPeriod).comp (measurable_distOn_iff.2 fun φ => ?_)
  exact ((measurable_distOn_apply φ).comp (Lib.N21_2Fin.measurable_rep commonPeriod_pos)).sub
    ((measurable_distOn_apply φ).comp (measurable_noise P))

theorem glue_resid {J : AuxiliaryField} {T : PlaneField} (h : IsRealLift J T) (z : PlaneField) :
    glue (resid P J, z) = reduceField commonPeriod (T - P.map T + z) := by
  obtain ⟨k, hk, hG⟩ := lift_sub P h
  obtain ⟨j, hj⟩ := P205.lift_eq (J := resid P J) (h := J.rep - P.map J.rep) rfl
  refine Lib.N21_2.reduce_eq_iff.2 ⟨k + j, ?_⟩
  refine Lib.N25_2Pin.fld_ext fun φ => ?_
  have h1 := congrArg (fun S : PlaneField => S φ) hj
  have h2 := congrArg (fun S : PlaneField => S φ) hk
  simp only [Lib.N25_2Pin.shift_apply] at h1 h2
  have h1' : J.rep φ - P.map J.rep φ = (resid P J).rep φ + j * commonPeriod * mass φ := h1
  rw [Lib.N25_2Pin.shift_apply]
  show T φ - P.map T φ + z φ = (resid P J).rep φ + z φ + _
  rw [hG, h2]
  push_cast
  linear_combination h1'

theorem glue_noise (J : AuxiliaryField) : glue (resid P J, P.map J.rep) = J := by
  rw [glue_resid P (J := J) (T := J.rep) (Lib.N21_2.reduce_rep commonPeriod_pos J), sub_add_cancel]
  exact Lib.N21_2.reduce_rep commonPeriod_pos J

theorem indep_law : auxiliaryLaw.map (fun J => (resid P J, P.map J.rep)) =
    (auxiliaryLaw.map (resid P)).prod (noiseLaw P) :=
  (indepFun_iff_map_prod_eq_prod_map_map (measurable_resid P).aemeasurable
    (measurable_noise P).aemeasurable).1 P.independent.symm

/-- Fields with the noise drawn again avoid null sets. -/
theorem ae_moved {N : Set AuxiliaryField} (hNm : MeasurableSet N) (hN0 : auxiliaryLaw N = 0) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ T, IsRealLift J T →
      ∀ᵐ z ∂noiseLaw P, reduceField commonPeriod (T - P.map T + z) ∉ N := by
  have h := exchange_null (measurable_resid P) (measurable_noise P) measurable_glue (indep_law P)
    (glue_noise P) hNm hN0
  refine h.mono fun J hJ T hT => hJ.mono fun z hz => ?_
  rw [← glue_resid P hT z]
  exact hz
end

end CriticalFK.P1180
