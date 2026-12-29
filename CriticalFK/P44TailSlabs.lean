import CriticalFK.P44Coupling
import CriticalFK.P44Radial
import CriticalFK.P44TailSeries
import Mathlib.Probability.Independence.Integration

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

/-- Measurability of a lateral mass as a function of the complementary sample. -/
theorem measurable_lateral_mass (γ u v : ℝ) : Measurable
    (fun x : VectorPath × PlaneField =>
      cylinderChaos γ (restrictField deletedPlane x.2) (cylinderSlab u v)) := by
  have hr : Measurable (fun x : VectorPath × PlaneField => restrictField deletedPlane x.2) :=
    (Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd
  have hc := (measurable_chargedCylinder (ST2.QGamma γ)).comp hr
  exact (Measure.measurable_coe (measurableSet_slab u v)).comp
    ((P53.measurable_normalizedChaos γ deletedPlane).comp hc)

/-- A slab mass is bounded by its radial supremum times the lateral mass. -/
theorem slab_mass_bound {γ : ℝ} (hγ : 0 ≤ γ) (a u v : ℝ) {ω : ShapeSample}
    (hw : shapeMeasure γ a ω = (cylinderChaos γ (lateralField ω)).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-γ * radialDeficit a ω (Real.log ‖z‖))))) :
    shapeMeasure γ a ω (cylinderSlab u v) ≤
      ENNReal.ofReal (Real.exp (-γ * radialInf a ω u v)) *
        cylinderChaos γ (lateralField ω) (cylinderSlab u v) := by
  rw [hw, withDensity_apply _ (measurableSet_slab u v)]
  refine (setLIntegral_mono measurable_const fun z hz => ?_).trans_eq (setLIntegral_const _ _)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hγ)
  apply csInf_le
  · exact ⟨0, fun r ⟨t, ht, he⟩ => he ▸ radial_nonneg a ω t⟩
  · exact ⟨Real.log ‖z‖, hz.2, rfl⟩

/-- Raising the radial exponential produces the fractional exponent γs. -/
theorem slab_power_bound {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 < s)
    (a u v : ℝ) {ω : ShapeSample}
    (hw : shapeMeasure γ a ω = (cylinderChaos γ (lateralField ω)).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-γ * radialDeficit a ω (Real.log ‖z‖))))) :
    (shapeMeasure γ a ω (cylinderSlab u v)) ^ s ≤
      ENNReal.ofReal (Real.exp (-(γ * s) * radialInf a ω u v)) *
        (cylinderChaos γ (lateralField ω) (cylinderSlab u v)) ^ s := by
  have h := ENNReal.rpow_le_rpow (slab_mass_bound hγ a u v hw) hs.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h
  convert h using 1
  congr 3
  ring

/-- Independence factors the radial envelope and a lateral fractional mass. -/
theorem slab_factor {γ a b s u v D C : ℝ} {k : ℕ}
    {r : ShapeSample → VectorPath} {q : ShapeSample → VectorPath × PlaneField}
    (hr : MeasurePreserving r shapeLaw vectorWiener)
    (hq : Measurable q) (hi : IndepFun r q shapeLaw)
    (he : ∀ ω, lateralField ω = restrictField deletedPlane (q ω).2)
    (hD : ∫⁻ w, radialEnvelope b a k w ∂vectorWiener ≤ ENNReal.ofReal D)
    (hC : Moment shapeLaw s (fun ω => cylinderChaos γ (lateralField ω)
      (cylinderSlab u v)) ≤ ENNReal.ofReal C) :
    (∫⁻ ω, radialEnvelope b a k (r ω) *
      (cylinderChaos γ (lateralField ω) (cylinderSlab u v)) ^ s ∂shapeLaw) ≤
      ENNReal.ofReal D * ENNReal.ofReal C := by
  have hf : Measurable (fun ω => radialEnvelope b a k (r ω)) :=
    (measurable_radialEnvelope b a k).comp hr.measurable
  have hg := (measurable_lateral_mass γ u v).pow_const s
  have hj := hi.comp (measurable_radialEnvelope b a k) hg
  have hl : Measurable (fun ω =>
      (cylinderChaos γ (lateralField ω) (cylinderSlab u v)) ^ s) := by
    simpa only [Function.comp_def, he] using hg.comp hq
  have hj' : IndepFun (fun ω => radialEnvelope b a k (r ω))
      (fun ω => (cylinderChaos γ (lateralField ω) (cylinderSlab u v)) ^ s) shapeLaw := by
    simpa only [Function.comp_def, he] using hj
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hl hj'
  simp only [Pi.mul_apply] at hprod
  rw [hprod, hr.lintegral_comp (measurable_radialEnvelope b a k)]
  exact mul_le_mul' hD hC

/-- Both unit-slab estimates, with the constants uniform in drift and γ. -/
theorem unit_slab_moments {γ₀ s C : ℝ} (hγ₀ : 0 < γ₀) (hs : 0 < s)
    (hC : 0 < C)
    (H : ∀ γ ∈ Ioo γ₀ 2, ∀ k : ℤ,
      Moment shapeLaw s (fun ω => cylinderChaos γ (lateralField ω)
        (cylinderSlab k (k + 1))) ≤ ENNReal.ofReal C) :
    ∃ D > 0, ∀ γ ∈ Ioo γ₀ 2, ∀ a ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      Moment shapeLaw s (fun ω => shapeMeasure γ a ω (cylinderSlab k (k + 1))) ≤
        ENNReal.ofReal (D * (1 + (k : ℝ)) ^ (-3 / 2 : ℝ)) ∧
      Moment shapeLaw s (fun ω => shapeMeasure γ a ω
        (cylinderSlab (-(k : ℝ) - 1) (-(k : ℝ)))) ≤
        ENNReal.ofReal (D * (1 + (k : ℝ)) ^ (-3 / 2 : ℝ)) := by
  obtain ⟨B, hB⟩ := MoT.S04L5A.decay_uniform (v := 1) (by norm_num) (mul_pos hγ₀ hs) 1
  let D := max B 1 * C
  refine ⟨D, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hC, ?_⟩
  intro γ hγ a ha k hk
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.trans hγ.1, hγ.2⟩
  have hdec : ∫⁻ w, radialEnvelope (γ₀ * s) a k w ∂vectorWiener ≤
      ENNReal.ofReal (max B 1 * (1 + (k : ℝ)) ^ (-3 / 2 : ℝ)) := by
    refine (hB a ha k).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [neg_div] using mul_le_mul_of_nonneg_right (le_max_left B (1 : ℝ))
      (show 0 ≤ (1 + (k : ℝ)) ^ (-3 / 2 : ℝ) from by positivity)
  have hb : γ₀ * s ≤ γ * s := mul_le_mul_of_nonneg_right hγ.1.le hs.le
  have hp := slab_factor (r := fun ω => ω.1) (q := fun ω => ω.2)
    measurePreserving_fst measurable_snd U2_2_Coupling_of.2.2.2.2.1
    (fun _ => rfl) hdec (H γ hγ k)
  have hn := slab_factor (r := fun ω => ω.2.1) (q := fun ω => (ω.1, ω.2.2))
    (measurePreserving_fst.comp measurePreserving_snd) (measurable_fst.prodMk measurable_snd.snd)
    U2_2_Coupling_of.2.2.2.2.2.1 (fun _ => rfl) hdec (H γ hγ (- (k : ℤ) - 1))
  have he : ENNReal.ofReal (max B 1 * (1 + (k : ℝ)) ^ (-3 / 2 : ℝ)) * ENNReal.ofReal C =
      ENNReal.ofReal (D * (1 + (k : ℝ)) ^ (-3 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [D]
    ring
  constructor
  · refine (lintegral_mono_ae ?_).trans (hp.trans_eq he)
    filter_upwards [shapeMeasure_weyl hγ' a] with ω hω
    exact (slab_power_bound hγ'.1.le hs a _ _ hω).trans
      (mul_le_mul' (radialInf_pos_envelope hb a k ω) le_rfl)
  · have hn' : (∫⁻ ω, radialEnvelope (γ₀ * s) a k ω.2.1 *
        (cylinderChaos γ (lateralField ω) (cylinderSlab (-(k : ℝ) - 1) (-(k : ℝ)))) ^ s ∂shapeLaw) ≤
          ENNReal.ofReal (max B 1 * (1 + (k : ℝ)) ^ (-3 / 2 : ℝ)) * ENNReal.ofReal C := by
      simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one, sub_add_cancel] using hn
    refine (lintegral_mono_ae ?_).trans (hn'.trans_eq he)
    filter_upwards [shapeMeasure_weyl hγ' a] with ω hω
    exact (slab_power_bound hγ'.1.le hs a _ _ hω).trans
      (mul_le_mul' (radialInf_neg_envelope hb a k hk ω) le_rfl)

end CriticalFK.P44
