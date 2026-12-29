import CriticalFK.P708Base

/-! Inversion invariance of the two-ended sphere, including its free height. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P708
open S49

def addHeight (p : ℝ × CField) : CField := shift p.2 p.1

theorem measurable_addHeight : Measurable addHeight :=
  P02.measurable_shift.comp (measurable_snd.prodMk measurable_fst)

theorem twoEnded_representation :
    twoEnded = (((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod baseLaw).map addHeight := by
  have he : heightLaw.map (Prod.map id baseField) =
      ((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod baseLaw := by
    simpa only [Measure.map_id, heightLaw, baseLaw] using
      (Measure.map_prod_map ((2 : ℝ≥0∞) • (volume : Measure ℝ)) S01.shapeLaw
        measurable_id measurable_baseField).symm
  rw [← he, Measure.map_map measurable_addHeight (measurable_id.prodMap measurable_baseField)]
  unfold twoEnded
  congr 1
  funext p
  exact F12.charged_shift 2 p.1 (S01.cylinderShape 0 p.2)

/-- The outline has two independent inputs: the base-law identification and
the inversion law for its restricted maximum-zero representative. -/
theorem Gap2_from
    (he : baseLaw = restrictedLaw)
    (hi : restrictedLaw.map (chg 2 deletedPlane S49.inv) = restrictedLaw) : P602.Gap2 := by
  have hb : baseLaw.map (chg 2 deletedPlane S49.inv) = baseLaw := by rw [he, hi]
  have ht : (((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod baseLaw).map
      (Prod.map id (chg 2 deletedPlane S49.inv)) =
      ((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod baseLaw := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_inverse, Measure.map_id, hb]
  have hc : (chg 2 deletedPlane S49.inv) ∘ addHeight =
      addHeight ∘ (Prod.map id (chg 2 deletedPlane S49.inv)) := by
    funext p
    have he : (fun z : ℂ => 1 / z) = S49.inv := by funext z; simp [S49.inv]
    change chg 2 deletedPlane S49.inv (shift p.2 p.1) =
      shift (chg 2 deletedPlane S49.inv p.2) p.1
    rw [← he]
    exact Anc8.chg_shift (γ := 2) S04C1.conf_inv_plane p.2 p.1
  change twoEnded.map (chg 2 deletedPlane S49.inv) = twoEnded
  rw [twoEnded_representation, Measure.map_map measurable_inverse measurable_addHeight, hc,
    ← Measure.map_map measurable_addHeight (measurable_id.prodMap measurable_inverse), ht]

theorem Gap2_of : CriticalFK.P602.Gap2 :=
  Gap2_from baseLaw_eq_restrictedLaw restrictedLaw_inverse

end CriticalFK.P708
