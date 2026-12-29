import CriticalFK.P602Area
import CriticalFK.S49Statements1
import CriticalFK.P54EndArea
import CriticalFK.F12HeightChange
import MoT.Anc_3_text2

/-! Independent remaining pieces for the two-ended sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P602
open S49

/-- The logarithm of the total area is uniform in `[0,1]`; the third point
is drawn from the normalized cylinder area. -/
def windowSamples : Measure (ℝ × (S01.ShapeSample × ℂ)) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod P54.planeSampleLaw

def windowReadout (p : ℝ × (S01.ShapeSample × ℂ)) : CField × ℂ × ST2.State :=
  (twoEndedAt ((p.1 - Real.log (S01.criticalTotal p.2.1).toReal) / 2, p.2.1),
    p.2.2, S01.endMarkedState (p.2.1, pt p.2.2))

def windowCoupling : Measure (CField × ℂ × ST2.State) :=
  windowSamples.map windowReadout

/-- Use F12.height_area_product (F12HeightChange.lean) at gamma 2 and drift 0.
The density is `1/(2v)` before multiplying the height law by 2.
P602.total_positiveFinite gives positivity; P47.measurable_criticalTotal gives
measurability. Swap the two product factors and project to area. -/
def Gap1 : Prop :=
  heightLaw.map (fun p => Real.exp (2 * p.1) * (S01.criticalTotal p.2).toReal) =
    (volume.restrict (Ioi 0)).withDensity (fun v => ENNReal.ofReal v⁻¹)

/-- Interchange the two independent vector Wiener paths and invert the lateral
field. MoT.Anc.anc_3_text_symm supplies the lateral law on the deleted plane.
Use a product of the two paths and the restricted lateral field: a global
plane-field inverse is unnecessary. The charge cancels the inversion Jacobian.
This uses no area or sampling assertion. -/
def Gap2 : Prop := twoEnded.map (chg 2 deletedPlane inv) = twoEnded

/-- The first marginal follows by substituting `t = 2m + log(criticalTotal)`
and restricting to `0 ≤ t ≤ 1`. Integrate out the sampled point using
P602.total_positiveFinite and the definition of normalizedCylinderArea.
For the state marginal use P54.planeSample_state_law and that `[0,1]` has length 1.
This is independent of the inversion and the StateOf identity. -/
def Gap3 : Prop := S01.P2_6_ends →
  windowCoupling.map Prod.fst =
    twoEnded.restrict {h | (mass 2 h).toReal ∈ Icc 1 (Real.exp 1)} ∧
  windowCoupling.map (fun x => x.2.2) = (ST2.Pcrit : Measure ST2.State)

/-- P54.endMarked_localField and critical_round_rep identify the field.
P602.baseArea_eq and criticalChaos_shift identify the area; normalize by its
positive finite total. P49.resampledState_area and
P54.normalizing_end_inverse_pt identify the pushed-forward probability measure.
Transfer the pathwise equality through the explicit measurable readout; the
P2_6_ends input supplies its state measurability. -/
def Gap4 : Prop := S01.P2_6_ends →
  ∀ᵐ x ∂windowCoupling, StateOf x.1 x.2.1 x.2.2

theorem E1_twoEnded_plan (h1 : Gap1) (h2 : Gap2) : S49.E1_twoEnded := by
  refine ⟨measurable_twoEndedAt.aemeasurable, inferInstance,
    measurable_massReal.aemeasurable, twoEnded_positiveFinite, ?_, twoEnded_shift, h2⟩
  rw [twoEnded, Measure.map_map measurable_massReal measurable_twoEndedAt]
  calc
    heightLaw.map ((fun h : CField => (mass 2 h).toReal) ∘ twoEndedAt) =
        heightLaw.map (fun p => Real.exp (2 * p.1) *
          (S01.criticalTotal p.2).toReal) := by
      apply Measure.map_congr
      have h := (Measure.quasiMeasurePreserving_snd
        (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := S01.shapeLaw)).ae baseMass_eq
      filter_upwards [h] with p hp
      change (mass 2 (twoEndedAt p)).toReal = _
      rw [mass_twoEndedAt, hp, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    _ = _ := h1

theorem E5_sphere_plan (h3 : Gap3) (h4 : Gap4)
    (hends : S01.P2_6_ends) : S49.E5_sphere :=
  ⟨windowCoupling, (h3 hends).1, (h3 hends).2, h4 hends⟩

end CriticalFK.P602
