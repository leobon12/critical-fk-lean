import CriticalFK.S10DefsDouble
import CriticalFK.S10DefsRegularity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- L6.2, pp. 88–89. Counted proper directed arcs have chordal complementary
arms and their slit-field prescription. Their intensity, and the contained
whole-loop intensity, depend only on a buffered collar. These are intensities,
not conditional probabilities of a specified null loop. Last clause: the marginal on the ARCS is sigma-finite, by windows of the content of the arc
(p. 88: "the arc intensity is sigma-finite"). Sigma-finiteness on the samples does not
give windows `E` of positive finite mass for the clauses above.
from: U6.1b, U6.1c, U6.1d; X-ACSW-Intensity, X-Zhan-Loop, X-WW-Level. -/
def L6_2_initial : Prop :=
  ∀ p : Bool, ∀ B : Window, CoordinateBall B →
    ArcEnumerator B (arcEnumeration B) ∧
    IsArcIntensity p B (arcIntensity p B) ∧ IsSFiniteKernel (arcIntensity p B) ∧
    IsMarkedArcIntensity p B (markedArcIntensity p B) ∧
    IsSFiniteKernel (markedArcIntensity p B) ∧ SigmaFinite (arcCampbell p B) ∧
    (∀ᵐ x ∂wallCampbell (preliminaryLaw p), ArcEnumeration B x.2 (arcEnumeration B x.2)) ∧
    (∀ E : Set ArcData, MeasurableSet E →
      arcCampbell p B (Prod.snd ⁻¹' E) < ∞ →
      ∀ A : Set Curve, MeasurableSet A →
        arcCampbell p B {x | x.2 ∈ E ∧ complementaryArm x.1.2 x.2.arc ∈ A} =
          ∫⁻ x in Prod.snd ⁻¹' E, complementaryArmLaw x.2.arc A ∂arcCampbell p B) ∧
    (∀ E : Set ArcData, MeasurableSet E →
      arcCampbell p B (Prod.snd ⁻¹' E) < ∞ → ∀ φ : PlaneTest,
      (∀ a ∈ E, tsupport φ ⊆ points (slitWindow a.arc)) →
        (∫ x in Prod.snd ⁻¹' E, cis (liftAtWall x.1.1.1 x.1.2 φ) ∂arcCampbell p B) =
          ∫ x in Prod.snd ⁻¹' E,
            charGaussian (∫ z, slitMean x.2 z * φ z)
              (greenCov (points (slitWindow x.2.arc)) φ φ) ∂arcCampbell p B) ∧
    (∀ V : Window, ∃ K : Kernel (LocalAuxiliaryField V) ArcData,
      ∀ᵐ J ∂auxiliaryLaw,
        (arcIntensity p B J).restrict {a | a.arc.trace ⊆ onSphere V} = K (localField V J)) ∧
    (∀ V : Window, ∃ K : Kernel (LocalAuxiliaryField V) Wall,
      ∀ᵐ J ∂auxiliaryLaw,
        (loopIntensity p J).restrict {W | W.loop.trace ⊆ onSphere V} = K (localField V J)) ∧
    SigmaFinite ((arcCampbell p B).map Prod.snd)

/-- L6.2 stopped-prefix clause: retain the initial observation AND the
nonterminal stopped extension. The future arm is never retained in the
conditioning record. from: U6.1b, U6.1d; X-Zhan-Loop, X-WW-Level. -/
def L6_2_prefix : Prop := ∀ p : Bool, ∀ B : Window, CoordinateBall B →
  ∀ S : PrefixStop, S.Valid →
  let M := (arcCampbell p B).restrict {x | arcRemainder x ∈ S.live}
  let R := fun x => arcPrefixRecord x S
  (∀ E : Set (ArcData × ArcData), MeasurableSet E → M (R ⁻¹' E) < ∞ →
    ∀ A : Set Curve, MeasurableSet A →
      M {x | R x ∈ E ∧ (arcRemainder x).after (S.cut (arcRemainder x)) ∈ A} =
        ∫⁻ x in R ⁻¹' E, complementaryArmLaw (extendedArcData x S).arc A ∂M) ∧
  ∀ E : Set (ArcData × ArcData), MeasurableSet E → M (R ⁻¹' E) < ∞ →
    ∀ φ : PlaneTest, (∀ a ∈ E, tsupport φ ⊆ points (slitWindow a.2.arc)) →
      (∫ x in R ⁻¹' E, cis (liftAtWall x.1.1.1 x.1.2 φ) ∂M) =
        ∫ x in R ⁻¹' E, charGaussian (∫ z, slitMean (extendedArcData x S) z * φ z)
          (greenCov (points (slitWindow (extendedArcData x S).arc)) φ φ) ∂M

/-- L6.2, pp. 88–89. Initial and stopped marked arc-Palm prescriptions.
from: L6_2_initial, L6_2_prefix. -/
def L6_2 : Prop := L6_2_initial ∧ L6_2_prefix

/-- U6.1f version obligations, pp. 89–90. The selected real lifts and
retained records are genuine measurable random elements under their Palm
laws. This prevents a nonmeasurable `Measure.map` default from silently
standing in for a joint law. from: D6.1a, U6.1a, U6.1b, U6.1d. -/
def U6_1f_measurability : Prop :=
  (∀ p : Bool, AEMeasurable (fun x : PalmSample => liftAtWall x.1.1 x.2)
    (wallCampbell (preliminaryLaw p))) ∧
  (∀ p : Bool, ∀ B : Window, CoordinateBall B →
    AEMeasurable (fun x : ArcSample =>
      (x.2, complementaryArm x.1.2 x.2.arc, liftAtWall x.1.1.1 x.1.2)) (arcCampbell p B)) ∧
  ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
    AEMeasurable (fun x : DoubleSample => (initialRecord x, x.lift)) (doubleLaw p q B) ∧
    ∀ S : PrefixStop, S.Valid →
      AEMeasurable (fun x : DoubleSample => (prefixRecord x S, x.lift)) (doubleLaw p q B)

/-- U6.1f, pp. 89–90. The joint Palm traces fix the harmonic remainder with
its actual real lift. Traces are distributional sleeve limits, simultaneously
for all smooth angular tests, rather than selected pointwise approaches.
from: U6.1c, U6.1e, L6.2. -/
def U6_1f : Prop :=
  U6_1f_measurability ∧
  (∀ (n : ℕ) (ψ : ℝ → ℝ), AngularTest ψ →
    ∀ z, sleeveTest n ψ z = sleeveDensity n ψ z) ∧
  (∀ r : PairRecord, ∀ s : Side, ValidPair r s →
    PairHarmonic r s (pairHarmonic r s) ∧
      ∀ u, PairHarmonic r s u →
        EqOn u (pairHarmonic r s) (points (pairDomain (r.1, r.2.1) s))) ∧
  (∀ p q : Bool, ∀ B : Window, CoordinateBall B →
    ∀ᵐ x ∂doubleLaw p q B, ∀ s, ValidPair (initialRecord x) s →
      LiftAtWall x.1 x.outer x.lift ∧ IsActualLevel x.lift x.inner x.level ∧
      NegativeRegularity x.lift)

/-- L6.3, pp. 89–90. The field given both independent conditional observations
is Dirichlet plus the bounded extension on the doubly cut domain. The same
prescription holds at nonterminal stopped prefixes, retaining their history.
Repair: sigma-finiteness of the PRODUCT measure is a conclusion.
from: L6.2, U6.1c, U6.1e, U6.1f; X-WW-Level. -/
def L6_3_prescriptions : Prop := ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
  (∀ s, PairGaussian (doubleLaw p q B) initialRecord s) ∧
  (∀ S : PrefixStop, S.Valid → ∀ s,
    PairGaussian ((doubleLaw p q B).restrict
      {x | x.arm ∈ S.live ∧ ValidPair (prefixRecord x S) s})
      (fun x => prefixRecord x S) s)

/-- L6.3 finite-window clause, p. 89. The actual conditional product
intensity is sigma finite, and so is its marginal on the retained records of disjoint
pairs ("their product shape marginal is sigma-finite"). The second does not follow from
the first, and `PairGaussian`, `U6_1g` speak only of record windows of finite mass. from: L6.2, U6.1e, U6.1f. -/
def L6_3_finite : Prop := ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
  SigmaFinite (doubleLaw p q B) ∧
  AEMeasurable initialRecord (doubleLaw p q B) ∧
  ∀ s : Side,
    SigmaFinite (((doubleLaw p q B).restrict
      {x | ValidPair (initialRecord x) s}).map initialRecord)

/-- L6.3 residual clause, p. 90. The observed arc cannot carry a hidden
distribution after the joint Palm bias. from: U6.1b, U6.1c, L6_2_initial. -/
def L6_3_residual : Prop := ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
  ∀ᵐ x ∂doubleLaw p q B, NegativeRegularity x.lift ∧
    SmallCarpet ⊤ x.observed.arc.finiteTrace

/-- L6.3, pp. 89–90. Joint Gaussian prescription including its finite-window
and no-residual-distribution obligations.
from: L6_3_finite, L6_3_prescriptions, L6_3_residual. -/
def L6_3 : Prop := L6_3_finite ∧ L6_3_prescriptions ∧ L6_3_residual

/-- L6.4, pp. 90–91. A continuing line cannot first hit a repelling flank
before its terminal event, including the equality thresholds d=c±λ.
from: L6.3, U6.1g; X-WW-Level. -/
def L6_4 : Prop := ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
  ∀ᵐ x ∂doubleLaw p q B, ∀ s,
    ValidPair (initialRecord x) s →
    (x.outer.datum s ≥ x.level + heightGap ∨
      x.outer.datum s ≤ x.level - heightGap) → ¬ FirstContact x s

/-- Upper repelling threshold, including equality. from: L6.3, U6.1g. -/
def L6_4_upper : Prop := ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
  ∀ᵐ x ∂doubleLaw p q B, ∀ s, ValidPair (initialRecord x) s →
    x.level + heightGap ≤ x.outer.datum s → ¬ FirstContact x s

/-- Lower repelling threshold, including equality. from: L6.3, U6.1g. -/
def L6_4_lower : Prop := ∀ p q : Bool, ∀ B : Window, CoordinateBall B →
  ∀ᵐ x ∂doubleLaw p q B, ∀ s, ValidPair (initialRecord x) s →
    x.outer.datum s ≤ x.level - heightGap → ¬ FirstContact x s

end CriticalFK.S10
