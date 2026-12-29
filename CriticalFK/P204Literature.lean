import CriticalFK.P204Interface

/-!
Remaining P204 obligations for Lemma 6.2, pp. 88--89, under ROUTE4.
Component enumeration is HF9. The two slit-field prescriptions are HF7
(level-line coupling at kappa = 4 and trace removal); locality is HF8
(Gaussian Markov property and Bayes). The part-F arm-law and arc-marginal
interfaces are in P204Interface. No loop-measure or content input is used.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P204
open S10

/-- A single measurable enumeration must exist before its epsilon selector
can be used. This is required even on valid walls outside the Palm support. -/
def ComponentEnumeration : Prop :=
  ∀ B : Window, CoordinateBall B → ∃ F, ArcEnumerator B F

/-- HF7: the required joint-measure identification using the level-line coupling and the
two-side Palm prescription. It includes the distribution on the cut trace,
whose removal is the separate `U6_1c` input on paper pp. 87--88. -/
def InitialSlitField : Prop :=
  ∀ p : Bool, ∀ B : Window, CoordinateBall B →
    ∀ E : Set ArcData, MeasurableSet E →
      arcCampbell p B (Prod.snd ⁻¹' E) < ∞ → ∀ φ : PlaneTest,
      (∀ a ∈ E, tsupport φ ⊆ points (slitWindow a.arc)) →
        (∫ x in Prod.snd ⁻¹' E, cis (liftAtWall x.1.1.1 x.1.2 φ) ∂arcCampbell p B) =
          ∫ x in Prod.snd ⁻¹' E,
            charGaussian (∫ z, slitMean x.2 z * φ z)
              (greenCov (points (slitWindow x.2.arc)) φ φ) ∂arcCampbell p B

/-- The additional Gaussian extension and Bayes argument, paper pp. 88--89.
This is locality of intensities and retains the actual wall/arc marks. -/
def CollarLocalization : Prop :=
  ∀ p : Bool, ∀ B : Window, CoordinateBall B →
    (∀ V : Window, ∃ K : Kernel (LocalAuxiliaryField V) ArcData,
      ∀ᵐ J ∂auxiliaryLaw,
        (arcIntensity p B J).restrict {a | a.arc.trace ⊆ onSphere V} = K (localField V J)) ∧
    ∀ V : Window, ∃ K : Kernel (LocalAuxiliaryField V) S10.Wall,
      ∀ᵐ J ∂auxiliaryLaw,
        (loopIntensity p J).restrict {W | W.loop.trace ⊆ onSphere V} = K (localField V J)

/-- The stopped joint Gaussian formula required from WW Theorem 1.1.1,
after the same counted-arc transport and trace-removal argument. -/
def StoppedSlitField : Prop :=
  ∀ p : Bool, ∀ B : Window, CoordinateBall B →
    ∀ S : PrefixStop, S.Valid →
    let M := (arcCampbell p B).restrict {x | arcRemainder x ∈ S.live}
    let R := fun x => arcPrefixRecord x S
    ∀ E : Set (ArcData × ArcData), MeasurableSet E → M (R ⁻¹' E) < ∞ →
      ∀ φ : PlaneTest, (∀ a ∈ E, tsupport φ ⊆ points (slitWindow a.2.arc)) →
        (∫ x in R ⁻¹' E, cis (liftAtWall x.1.1.1 x.1.2 φ) ∂M) =
          ∫ x in R ⁻¹' E, charGaussian (∫ z, slitMean (extendedArcData x S) z * φ z)
            (greenCov (points (slitWindow (extendedArcData x S).arc)) φ φ) ∂M

end CriticalFK.P204
