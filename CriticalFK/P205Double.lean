import CriticalFK.P205Lift
import CriticalFK.P205Level
import CriticalFK.P205Join
import CriticalFK.S10StatementsPalm

/-! P205: U6.1f, measurability of the selected objects under the arc and the double law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology CriticalFK.S10
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal
namespace CriticalFK.P205

/-- The complementary arm, from the outer-measure form of its conditional law. -/
theorem arm_aem (hl : S10.L6_2_initial) (p : Bool) {B : Window} (hB : CoordinateBall B) :
    AEMeasurable (fun x : ArcSample => complementaryArm x.1.2 x.2.arc) (arcCampbell p B) := by
  obtain ⟨-, -, -, -, -, -, -, harm, -, -, -, hs⟩ := hl p B hB
  set ν := (arcCampbell p B).map Prod.snd with hν
  have hU : ⋃ n, (Prod.snd ⁻¹' spanningSets ν n : Set ArcSample) = univ := by
    rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]
  refine aem_of_windows hU fun n => ?_
  have hf : arcCampbell p B (Prod.snd ⁻¹' spanningSets ν n) < ∞ := by
    rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ _)]
    exact measure_spanningSets_lt_top _ _
  exact aem_of_law (measurable_snd (measurableSet_spanningSets _ _)) hf
    (fun x => complementaryArmLaw x.2.arc)
    fun A hA => harm _ (measurableSet_spanningSets _ _) hf A hA

section transfer
variable {Z : Type} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]

/-- From the wall Palm law to the first observation of the double law. -/
theorem outer_aem (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {g : AuxiliaryField × S10.Wall → Z}
    (h : AEMeasurable (fun x : PalmSample => g (x.1.1, x.2)) (wallCampbell (preliminaryLaw p))) :
    AEMeasurable (fun x : DoubleSample => g (x.1, x.2.1)) (doubleLaw p q B) := by
  have hp := hb p
  have hq := hl q B hB
  let : IsSFiniteKernel (loopIntensity p) := hp.2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := hq.2.2.2.1.1
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := hp.1.2.2.2.2.2.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.palm_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  have h1 : AEMeasurable g (auxiliaryLaw.compProd (loopIntensity p)) := by
    rw [hp.2.2.2.1.2]
    exact aem_descend (measurable_fst.fst.prodMk measurable_snd) h
  refine ⟨fun x => h1.mk g (x.1, x.2.1),
    h1.measurable_mk.comp (measurable_fst.prodMk measurable_snd.fst), ?_⟩
  exact P206.ae_conditional_product_left (η := markedArcIntensity q B) h1.ae_eq_mk

/-- From the arc Palm law to the second observation of the double law. -/
theorem inner_aem (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {g : AuxiliaryField × (S10.Wall × ArcData) → Z}
    (h : AEMeasurable (fun x : ArcSample => g (x.1.1.1, (x.1.2, x.2))) (arcCampbell q B)) :
    AEMeasurable (fun x : DoubleSample => g (x.1, x.2.2)) (doubleLaw p q B) := by
  have hp := hb p
  have hq := hl q B hB
  let : IsSFiniteKernel (loopIntensity p) := hp.2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := hq.2.2.2.1.1
  let : SigmaFinite (arcCampbell q B) := hq.2.2.2.2.2.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.arc_standardBorel
  let := P206.arcSample_standardBorel
  let : Nonempty ArcSample :=
    ⟨(((reduceField commonPeriod 0, fun _ => none), defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  have h1 : AEMeasurable g (auxiliaryLaw.compProd (markedArcIntensity q B)) := by
    rw [hq.2.2.2.1.2]
    exact aem_descend
      (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) h
  refine ⟨fun x => h1.mk g (x.1, x.2.2),
    h1.measurable_mk.comp (measurable_fst.prodMk measurable_snd.snd), ?_⟩
  exact P206.ae_conditional_product_right (κ := loopIntensity p) h1.ae_eq_mk

end transfer

/-- Properties of the wall Palm law pass to the first observation. -/
theorem outer_ae (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {P : AuxiliaryField × S10.Wall → Prop}
    (h : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), P (x.1.1, x.2)) :
    ∀ᵐ x ∂doubleLaw p q B, P (x.1, x.2.1) := by
  have hp := hb p
  have hq := hl q B hB
  let : IsSFiniteKernel (loopIntensity p) := hp.2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := hq.2.2.2.1.1
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := hp.1.2.2.2.2.2.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.palm_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  refine P206.ae_conditional_product_left (η := markedArcIntensity q B) ?_
  rw [hp.2.2.2.1.2]
  exact N22_1.ae_map_pred_source_sigmaFinite (measurable_fst.fst.prodMk measurable_snd) h

/-- Properties of the wall pass to the wall of the second observation. -/
theorem inner_ae (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {P : AuxiliaryField × S10.Wall → Prop}
    (h : ∀ᵐ x ∂wallCampbell (preliminaryLaw q), P (x.1.1, x.2)) :
    ∀ᵐ x ∂doubleLaw p q B, P (x.1, x.2.2.1) := by
  have hp := hb p
  have hq := hl q B hB
  let : IsSFiniteKernel (loopIntensity p) := hp.2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := hq.2.2.2.1.1
  let : SigmaFinite (wallCampbell (preliminaryLaw q)) := (hb q).1.2.2.2.2.2.1
  let : SigmaFinite (arcCampbell q B) := hq.2.2.2.2.2.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.arc_standardBorel
  let := P206.palm_standardBorel
  let := P206.arcSample_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : Nonempty ArcSample := ⟨(Classical.ofNonempty, ⟨Curve.const (pt 0), 0⟩)⟩
  refine P206.ae_conditional_product_right (κ := loopIntensity p)
    (P := fun y : AuxiliaryField × (S10.Wall × ArcData) => P (y.1, y.2.1)) ?_
  rw [hq.2.2.2.1.2]
  refine N22_1.ae_map_pred_source_sigmaFinite
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) ?_
  unfold arcCampbell
  refine Measure.ae_sum_iff.2 fun n => ?_
  exact N22_1.ae_map_pred_source_sigmaFinite
    (measurable_id.prodMk ((P206.measurable_arcAt hq.1 n).comp measurable_snd))
    (ae_restrict_of_ae h)

end CriticalFK.P205
