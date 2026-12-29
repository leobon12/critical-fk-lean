import CriticalFK.P204PrefixMeasure
import CriticalFK.P205Lift
import IGBlueprint.Lib.N10_9MsFin

/-! The actual stopped tail and the retained record are random elements.
No conditional-law identity is used to establish their measurability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

/-- The epsilon tail has a Borel version on prefix pairs, including constant
prefixes. No assertion about its values off that relation is needed. -/
theorem after_aemeasurable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {c a : X → Curve} (hc : AEMeasurable c μ) (ha : AEMeasurable a μ)
    (hp : ∀ᵐ x ∂μ, (a x).Prefix (c x)) :
    AEMeasurable (fun x => (c x).after (a x)) μ := by
  refine (Lib.N10_9Fin.measurable_aft.comp_aemeasurable (hc.prodMk ha)).congr ?_
  filter_upwards [hp] with x hx
  exact (Lib.N10_9Fin.after_eq hx).symm

theorem stoppedTail_aemeasurable {μ : Measure ArcSample}
    (h : AEMeasurable arcRemainder μ) {S : PrefixStop} (hS : S.Valid) :
    AEMeasurable (fun x => (arcRemainder x).after (S.cut (arcRemainder x)))
      (μ.restrict {x | arcRemainder x ∈ S.live}) := by
  apply after_aemeasurable _ h.restrict (hS.2.1.comp_aemeasurable h).restrict
  filter_upwards [ae_restrict_mem₀ (nullMeasurableSet_arc_live h hS)] with x hx
  exact (hS.2.2 _ hx.1).1

/-- The joint initial record is measurable already from the two-side Palm
input and a verified enumerator. -/
theorem initialJoint_aemeasurable_of (h : U6_1b) (p : Bool) (B : Window)
    (henum : ArcEnumerator B (arcEnumeration B)) :
    AEMeasurable (fun x : ArcSample =>
      (x.2, arcRemainder x, liftAtWall x.1.1.1 x.1.2)) (arcCampbell p B) :=
  measurable_snd.aemeasurable.prodMk
    ((arcRemainder_aemeasurable_of h p B henum).prodMk (P205.arc_lift_aem h p B))

/-- The future is a separate random element; it is not a coordinate of the
retained stopped observation. -/
theorem stoppedJoint_aemeasurable_of (h : U6_1b) (p : Bool) (B : Window)
    (henum : ArcEnumerator B (arcEnumeration B)) {S : PrefixStop} (hS : S.Valid) :
    AEMeasurable (fun x : ArcSample =>
      (arcPrefixRecord x S,
        (arcRemainder x).after (S.cut (arcRemainder x)), liftAtWall x.1.1.1 x.1.2))
      ((arcCampbell p B).restrict {x | arcRemainder x ∈ S.live}) := by
  have ha := arcRemainder_aemeasurable_of h p B henum
  exact (arcPrefixRecord_aemeasurable ha hS).restrict.prodMk
    ((stoppedTail_aemeasurable ha hS).prodMk (P205.arc_lift_aem h p B).restrict)

/-- Disintegration is also available for an almost-everywhere measurable
observation; changing to a Borel version does not change either joint law. -/
theorem exists_disintegration_ae
    {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] (μ : Measure X)
    {R : X → Y} (hR : AEMeasurable R μ) {F : X → Z} (hF : AEMeasurable F μ)
    [SigmaFinite (μ.map R)] :
    ∃ K : Kernel Y Z, IsMarkovKernel K ∧
      μ.map (fun x => (R x, F x)) = (μ.map R).compProd K := by
  have he : μ.map (hR.mk R) = μ.map R := Measure.map_congr hR.ae_eq_mk.symm
  let : SigmaFinite (μ.map (hR.mk R)) := he ▸ inferInstance
  obtain ⟨K, hK, hG⟩ := Lib.N22_1.exists_sigmaFinite_given
    (P := μ) hR.measurable_mk hF.measurable_mk
  refine ⟨K, hK, ?_⟩
  rw [← he, ← Lib.N22_1.given_sigmaFinite_pair hR.measurable_mk hF.measurable_mk hG]
  exact Measure.map_congr (hR.ae_eq_mk.prodMk hF.ae_eq_mk)

/-- The stopped sample admits disintegration over exactly the prescribed
initial-and-extended-arc record. Identifying its law remains separate. -/
theorem stoppedObservation_disintegration_of
    (h1 : U6_1b) (h2 : ArcMarginalSigmaFinite) (p : Bool) (B : Window)
    (hB : CoordinateBall B)
    (henum : ArcEnumerator B (arcEnumeration B)) {S : PrefixStop} (hS : S.Valid) :
    let M := (arcCampbell p B).restrict {x | arcRemainder x ∈ S.live}
    let R := fun x => arcPrefixRecord x S
    ∃ K : Kernel (ArcData × ArcData) ArcSample, IsMarkovKernel K ∧
      M.map (fun x => (R x, x)) = (M.map R).compProd K := by
  let := P206.arcSample_standardBorel
  let : Nonempty ArcData := ⟨⟨Curve.const (pt 0), 0⟩⟩
  let : Nonempty ArcSample := inferInstance
  let := stoppedArcMarginal_sigmaFinite_ae_of h1 h2 p B hB henum hS
  exact exists_disintegration_ae _
    (arcPrefixRecord_aemeasurable (arcRemainder_aemeasurable_of h1 p B henum) hS).restrict
    measurable_id.aemeasurable

end CriticalFK.P204
