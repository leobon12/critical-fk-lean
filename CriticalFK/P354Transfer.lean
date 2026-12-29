import CriticalFK.S16DefsGaussianSamplers
import MoT.S03S2A

/-! P354: a shift formula for a field stays true after an independent field is added on which the pairing vanishes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P354

theorem measurable_likelihood {U : Window} (ρ : Test U) (E : ℝ) :
    Measurable fun h : Fld U => S16.gaussianLikelihood E (h ρ) :=
  (Real.measurable_exp.comp ((MoT.S03F1.measurable_eval ρ).sub_const _)).ennreal_ofReal

section
variable {A : Type} [MeasurableSpace A] {U : Window} (η : Measure A) [IsProbabilityMeasure η] (μ : Measure (Fld U))
  [IsProbabilityMeasure μ] {d : A → Fld U} (hd : Measurable d) {ρ : Test U} (h0 : ∀ a, d a ρ = 0)
include hd h0

theorem pairing_sum : ((η.prod μ).map fun p => d p.1 + p.2).map (fun h => h ρ) = μ.map fun h => h ρ := by
  have mF : Measurable fun p : A × Fld U => d p.1 + p.2 := MoT.S03S2.meas_add (hd.comp measurable_fst) measurable_snd
  have mρ : Measurable fun h : Fld U => h ρ := MoT.S03F1.measurable_eval ρ
  have e : ((fun h : Fld U => h ρ) ∘ fun p : A × Fld U => d p.1 + p.2) = (fun h : Fld U => h ρ) ∘ Prod.snd := by
    funext p
    change d p.1 ρ + p.2 ρ = p.2 ρ
    rw [h0, zero_add]
  rw [Measure.map_map mρ mF, e, ← Measure.map_map mρ measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

theorem shift_sum (r : Fld U) (E : ℝ)
    (hμ : (μ.map fun h => h + r) = μ.withDensity fun h => S16.gaussianLikelihood E (h ρ)) :
    ((η.prod μ).map fun p => d p.1 + p.2).map (fun h => h + r) =
      ((η.prod μ).map fun p => d p.1 + p.2).withDensity fun h => S16.gaussianLikelihood E (h ρ) := by
  have mF : Measurable fun p : A × Fld U => d p.1 + p.2 := MoT.S03S2.meas_add (hd.comp measurable_fst) measurable_snd
  have mr : Measurable fun h : Fld U => h + r := Lib.N25_2.measurable_add_fld r
  have mL := measurable_likelihood ρ E
  have e : ((fun h : Fld U => h + r) ∘ fun p : A × Fld U => d p.1 + p.2) =
      (fun p : A × Fld U => d p.1 + p.2) ∘ Prod.map id fun h => h + r := by
    funext p; exact add_assoc _ _ _
  have e2 : (η.prod μ).map (Prod.map id fun h => h + r) =
      (η.prod μ).withDensity fun p => S16.gaussianLikelihood E (p.2 ρ) := by
    rw [← Measure.map_prod_map _ _ measurable_id mr, Measure.map_id, hμ, prod_withDensity_right mL]
  rw [Measure.map_map mr mF, e, ← Measure.map_map mF (measurable_id.prodMap mr), e2]
  ext s hs
  rw [Measure.map_apply mF hs, withDensity_apply _ (mF hs), withDensity_apply _ hs, setLIntegral_map hs mL mF]
  refine lintegral_congr fun p => ?_
  change _ = S16.gaussianLikelihood E (d p.1 ρ + p.2 ρ)
  rw [h0, zero_add]

end
end CriticalFK.P354
