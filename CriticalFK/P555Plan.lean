import CriticalFK.P555PlanDefs
import CriticalFK.P342Handin

/-! P555: assembly of the independent affine-transport and germ arguments. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P555
open I01

/-- Affine composition on fields, quotient fields, and continuous charts.
Prove the pointwise action identity when the multiplier is nonzero using
N21_2Fin.IsPush.comp and pullAdd_shift, scalar quotient compatibility,
and P10 fractional maps.
The zero multiplier is Gaussian-null; use P555.GaugeMeasurable_of and Fubini. -/
def Gap1 : Prop :=
  ∀ (M : Type) [MeasurableSpace M] (μ : Measure (GermSample M))
    [IsProbabilityMeasure μ] (x : ℂ) (θ : ℝ),
    (gaugedLaw μ).map (regauge (rotationGauge x θ)) =
      (μ.prod (affineGaugeLaw.map (rotateGauge x θ))).map (fun p => regauge p.2 p.1)

/-- The nondegenerate four-dimensional Gaussian gauge is equivalent to its
image under left multiplication by any fixed rotation gauge. Compare both
measures with Lebesgue measure using gaussianReal_absolutelyContinuous,
and its reverse, and the invertible real affine map rotateGauge. -/
def Gap2 : Prop :=
  ∀ (x : ℂ) (θ : ℝ),
    S14.SameFieldClass (affineGaugeLaw.map (rotateGauge x θ)) affineGaugeLaw

/-- Discard maps and charts from each actual companion-kernel experiment.
Use the joint identity in FieldCompanionKernelSpec, the sphereSamplingLaw
area-mark kernel, and the counting-Palm definition of sphereMarkedLaw.
Raw absolute continuity is supplied by IsRawSurfaceExtraction; exact extraction
has the prescribed sphere marginal. Estimated 250--400 lines, purely measure-theoretic. -/
def Gap3 : Prop :=
  I01.FieldCompanionExtension →
    ForActualGerms (fun _ _ μ _ => μ.map Prod.fst ≪ spherePairReference)

/-- Compare the gauged unit-area and free-height sphere references locally
with an ordinary full-height GFF pair. Exhaust by gauges whose marked points
avoid the shrinking ball; retain the area-one normalization through the
outside Gaussian coefficient (P315, L7.27), not conditioning on total area.
Use P342.U8_2_localclass_of (P342Handin), P54SampleLocal/EndChart, and P555 field gauges. -/
def Gap4 : Prop :=
  S15.U8_2_localclass →
    ∀ᵐ x ∂(volume : Measure ℂ),
      LocalDomination (fieldGaugedLaw spherePairReference) ordinaryReference x

/-- Completed germ zero-one for the independent ordinary field pair.
Use MoT.S11ZG.germ_trivial (or N25_1ZeroOnly), translate the center, and
transfer the auxiliary field through its real lift and reduction modulo period.
The extra Gaussian height is an actual height. Pass to completed decreasing
sigma fields using P341.exists_rep and the limsup representative construction. -/
def Gap5 : Prop :=
  IsProbabilityMeasure ordinaryReference ∧
    ∀ x : ℂ, S15.TrivialSigma ordinaryReference (pairGerm ordinaryReference x)

/-- Local comparison implies completed germ triviality, also for an absolutely
continuous probability dominated by a finite reference. Use P341.exists_rep
and its limsup argument to choose one UNCOMPLETED germ representative.
Its R-null or R-conull status transfers to each submeasure on that submeasure's
comparison window, hence to P by exhaustion and Q by absolute continuity. -/
def Gap6 : Prop :=
  ∀ (P Q R : Measure FieldPair) [IsFiniteMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (x : ℂ),
    Q ≪ P → LocalDomination P R x →
    S15.TrivialSigma R (pairGerm R x) → S15.TrivialSigma Q (pairGerm Q x)

/-- Lift a completed field germ to the original sample space. Replace an
event by a local preimage at every scale using P341.exists_rep; its limsup
is a germ event on the field carrier, and pushforward preserves its mass.
This avoids assuming that arbitrary field readers are surjective. -/
def Gap7 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → FieldPair), Measurable F → ∀ x : ℂ,
    S15.TrivialSigma (P.map F) (pairGerm (P.map F) x) →
      S15.TrivialSigma P (fieldGermOn P F x)

/-- A bounded jointly measurable reading of almost surely trivial sigma fields
equals its sample integral. Its one-point image is a zero-one probability,
hence a Dirac mass by IsZeroOneMeasure.exists_eq_dirac. Measurability of the
sample integral and Fubini supply one measurable spatial function. -/
def Gap8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Set ℂ) (G : ℂ → MeasurableSpace Ω),
    MeasurableSet V → Bornology.IsBounded V →
    (∀ᵐ x ∂volume.restrict V, S15.TrivialSigma P (G x)) →
    ∀ m : Ω → ℂ → ℝ, Measurable (Function.uncurry m) →
      (∃ B : ℝ, ∀ ω x, |m ω x| ≤ B) →
      (∀ᵐ x ∂volume.restrict V, @Measurable Ω ℝ (G x) inferInstance (fun ω => m ω x)) →
        S15.DeterministicReading P V m

theorem rotation_from_gaps (h1 : Gap1) (h2 : Gap2)
    {M : Type} [MeasurableSpace M] (μ : Measure (GermSample M))
    [IsProbabilityMeasure μ] (unit : ℕ → ℝ) (Θ : Set ℝ) :
    S15.U8_4_rotation (germDataOf μ unit) Θ := by
  intro _
  letI := probability_gaugedLaw μ
  apply Filter.Eventually.of_forall
  intro x θ _
  have hm : Measurable (regauge (M := M) (rotationGauge x θ)) :=
    (GaugeMeasurable_of M).comp (measurable_id.prodMk measurable_const)
  have hc : S14.SameFieldClass ((gaugedLaw μ).map (regauge (rotationGauge x θ)))
      (gaugedLaw μ) := by
    rw [h1 M μ x θ]
    exact ⟨map_ac ((Measure.AbsolutelyContinuous.refl μ).prod (h2 x θ).1)
      (GaugeMeasurable_of M),
      map_ac ((Measure.AbsolutelyContinuous.refl μ).prod (h2 x θ).2)
        (GaugeMeasurable_of M)⟩
  exact P341.U8_4_rotation_transport_of (GermSample M) (gaugedLaw μ)
    (regauge (rotationGauge x θ)) hm hc

theorem U8_4_rotation_actual_plan (h1 : Gap1) (h2 : Gap2)
    (hL : I01.GermLawsActual) : I01.U8_4_rotation_actual := by
  constructor
  · intro Ω _ x hx unit hu hEL Θ
    letI := (hL.1 Ω x hx unit hu hEL).1
    exact rotation_from_gaps h1 h2 _ unit Θ
  · intro Ω _ x T hx Θ
    letI := (hL.2 Ω x T hx).1
    exact rotation_from_gaps h1 h2 _ (fun _ => 1) Θ

theorem tail_from_gaps (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hlocal : S15.U8_2_localclass)
    {M : Type} [MeasurableSpace M] (μ : Measure (GermSample M))
    [IsProbabilityMeasure μ] (unit : ℕ → ℝ)
    (hμ : μ.map Prod.fst ≪ spherePairReference)
    (V : Set ℂ) (hV : MeasurableSet V) (hb : Bornology.IsBounded V) :
    S15.U8_4_tail (germDataOf μ unit) V := by
  letI := probability_gaugedLaw μ
  letI := h5.1
  have hμ' : (gaugedLaw μ).map Prod.fst ≪ fieldGaugedLaw spherePairReference := by
    rw [gauged_fields]
    exact fieldGauged_ac hμ
  have ht : ∀ᵐ x ∂(volume : Measure ℂ),
      S15.TrivialSigma (gaugedLaw μ) (fieldGermOn (gaugedLaw μ) Prod.fst x) := by
    filter_upwards [h4 hlocal] with x hx
    exact h7 (GermSample M) (gaugedLaw μ) Prod.fst measurable_fst x
      (h6 (fieldGaugedLaw spherePairReference) ((gaugedLaw μ).map Prod.fst)
        ordinaryReference x hμ' hx (h5.2 x))
  have htV : ∀ᵐ x ∂volume.restrict V,
      S15.TrivialSigma (gaugedLaw μ) (fieldGermOn (gaugedLaw μ) Prod.fst x) :=
    ae_restrict_of_ae ht
  exact ⟨htV, h8 (GermSample M) (gaugedLaw μ) V
    (fieldGermOn (gaugedLaw μ) Prod.fst) hV hb htV⟩

theorem U8_4_tail_actual_plan (h3 : Gap3) (h4 : Gap4) (h5 : Gap5)
    (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hF : I01.FieldCompanionExtension) : I01.U8_4_tail_actual := by
  have hL := GermLawsActual_of hF
  have hlocal := P342.U8_2_localclass_of
  constructor
  · intro Ω _ x hx unit hu hEL V hV hb
    letI := (hL.1 Ω x hx unit hu hEL).1
    exact tail_from_gaps h4 h5 h6 h7 h8 hlocal _ unit
      ((h3 hF).1 Ω x hx unit hu hEL) V hV hb
  · intro Ω _ x T hx V hV hb
    letI := (hL.2 Ω x T hx).1
    exact tail_from_gaps h4 h5 h6 h7 h8 hlocal _ (fun _ => 1)
      ((h3 hF).2 Ω x T hx) V hV hb

end CriticalFK.P555

#print axioms CriticalFK.P555.U8_4_rotation_actual_plan
#print axioms CriticalFK.P555.U8_4_tail_actual_plan
