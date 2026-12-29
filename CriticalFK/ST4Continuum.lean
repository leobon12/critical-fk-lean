import CriticalFK.ST4Common
import CriticalFK.ST2Law

/-! Full continuum target, including A01's omitted decoration and certificates
for the inner circle limits and the common local metric version. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST4

/-- The law of nested CLE₄ on the sphere: chosen among the laws with the property
`ST3.IsWholePlaneNestedCLE4`. That there is exactly one is asserted in T1_1. -/
def cleLaw : ProbabilityMeasure ST3.LoopCollection :=
  Classical.epsilon ST3.IsWholePlaneNestedCLE4

/-- The image of a loop collection under a homeomorphism; that it exists for Möbius maps is asserted in T1_1. -/
def imageCollection (f : ST3.Sphere ≃ₜ ST3.Sphere) (Γ : ST3.LoopCollection) :
    ST3.LoopCollection :=
  if h : ∃ Δ, ST3.IsImageCollection f Γ Δ then h.choose else ST3.emptyCollection

def CLESpecification : Prop :=
  ST3.IsWholePlaneNestedCLE4 cleLaw ∧
  (∀ ν : ProbabilityMeasure ST3.LoopCollection,
    ST3.IsWholePlaneNestedCLE4 ν → ν = cleLaw) ∧
  (∀ f : ST3.Sphere ≃ₜ ST3.Sphere, ST2.IsMobius f →
    (∀ Γ, ST3.IsImageCollection f Γ (imageCollection f Γ)) ∧
    Measurable (imageCollection f) ∧
    (cleLaw : Measure ST3.LoopCollection).map (imageCollection f) = cleLaw) ∧
  (∀ᵐ Γ ∂(cleLaw : Measure ST3.LoopCollection), Γ.IsSimpleDisjoint) ∧
  (cleLaw : Measure ST3.LoopCollection) {ST3.emptyCollection} = 0

def CriticalCircleReadings (P : ST2.Law) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ s ∂(P : Measure ST2.State), ∀ᵐ z ∂(volume : Measure ℂ),
    Tendsto (fun n : ℕ => Real.circleAverage
      (fun x => ST2.localField 2 s.1 (LQGMetric.bumpTest n x)) z ε)
      atTop (𝓝 (LQGMetric.circleAvg (ST2.localField 2 s.1) ε z))

def SubcriticalCircleReadings : Prop := ∀ γ : ℝ, ST2.Subcritical γ →
  ∀ ε : ℝ, 0 < ε → ∀ᵐ s ∂ST2.subcriticalSamples γ, ∀ᵐ z ∂(volume : Measure ℂ),
    Tendsto (fun n : ℕ => Real.circleAverage
      (fun x => ST2.hGamma γ s (LQGMetric.bumpTest n x)) z ε)
      atTop (𝓝 (LQGMetric.circleAvg (ST2.hGamma γ s) ε z))

/-- Non-vacuity is explicitly a conclusion in T1_1. -/
def CriticalNormalizationsExist : Prop :=
  ∃ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D

/-- A01: one common measurable local version for all reference samples is an
additional theorem to prove, not an automatic choice from samplewise locality. -/
def CommonLocalVersions : Prop := ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
  ST2.IsCriticalDG ξ D → ∀ U : IGBlueprint.Window,
    ST2.DGLocalRule D U (ST2.dgLocal D U)

def SphereSpecification (P : ST2.Law) : Prop :=
  ST2.CriticalSphereLaw P ∧ CriticalCircleReadings P ∧ SubcriticalCircleReadings

def criticalLaw : ST2.Law := Classical.epsilon SphereSpecification

def criticalArea : ST2.HMinusOne → Measure ST3.Sphere :=
  Classical.epsilon (ST2.AreaRealization criticalLaw)

def criticalMetric (D : ST2.DGMetric) : ST2.HMinusOne → ST2.SphereDistance :=
  Classical.epsilon (ST2.CompletedMetricRealization criticalLaw D)

/-- The full normalized marked surface is the field/area state; its marks are
0,1,infinity and its metric is a measurable function of that same field. -/
abbrev DecoratedSample := ST2.State × ST3.LoopCollection

def decoratedLaw : ProbabilityMeasure DecoratedSample :=
  ⟨(criticalLaw : Measure ST2.State).prod (cleLaw : Measure ST3.LoopCollection),
    inferInstance⟩

def IndependentDecoration : Prop :=
  (decoratedLaw : Measure DecoratedSample).map Prod.fst = criticalLaw ∧
  (decoratedLaw : Measure DecoratedSample).map Prod.snd = cleLaw ∧
  Measurable (Prod.fst : DecoratedSample → ST2.State) ∧
  Measurable (Prod.snd : DecoratedSample → ST3.LoopCollection) ∧
  IndepFun (Prod.fst : DecoratedSample → ST2.State) Prod.snd
    (decoratedLaw : Measure DecoratedSample)

theorem independentDecoration : IndependentDecoration := by
  refine ⟨?_, ?_, measurable_fst, measurable_snd, ?_⟩
  · simp [decoratedLaw]
  · simp [decoratedLaw]
  · exact indepFun_prod (μ := (criticalLaw : Measure ST2.State))
      (ν := (cleLaw : Measure ST3.LoopCollection)) measurable_id measurable_id

def targetValue (M : ST2.HMinusOne → ST2.SphereDistance)
    (s : DecoratedSample) : ST3.JointWithMesh :=
  (ST3.jointState s.1.2 (fullGraph (M s.1.1)) s.2, 0)

def targetRandom (M : ST2.HMinusOne → ST2.SphereDistance) :
    ST3.RandomElement ST3.JointWithMesh :=
  realize (decoratedLaw : Measure DecoratedSample) (targetValue M) defaultJoint

def targetLaw (M : ST2.HMinusOne → ST2.SphereDistance) :
    ProbabilityMeasure ST3.JointWithMesh := (targetRandom M).law

def TargetMeasurable (M : ST2.HMinusOne → ST2.SphereDistance) : Prop :=
  Measurable (targetValue M)

def TargetSpecification (D : ST2.DGMetric) : Prop :=
  ST2.CompletedMetricRealization criticalLaw D (criticalMetric D) ∧
  TargetMeasurable (criticalMetric D) ∧
  (∀ᵐ s ∂(criticalLaw : Measure ST2.State), ∀ x y : ST3.Sphere,
    0 ≤ criticalMetric D s.1 (x, y))

/-- All clauses of page 4, including its final paragraph. No free hypotheses.
The universal DG quantifier is accompanied by its existence conclusion. -/
def T1_1 : Prop :=
  SphereSpecification criticalLaw ∧
  (∀ P : ST2.Law, SphereSpecification P → P = criticalLaw) ∧
  ST2.AreaRealization criticalLaw criticalArea ∧
  CriticalNormalizationsExist ∧ CommonLocalVersions ∧
  (∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    TargetSpecification D) ∧
  CLESpecification ∧ IndependentDecoration ∧ FullGraphExists ∧ FullGraphMeasurable

theorem targetLaw_exact_of (M : ST2.HMinusOne → ST2.SphereDistance)
    (h : TargetMeasurable M) :
    (targetLaw M : Measure ST3.JointWithMesh) =
      (decoratedLaw : Measure DecoratedSample).map (targetValue M) :=
  realize_law _ _ _ ⟨inferInstance, h⟩

theorem targetLaw_probability (M : ST2.HMinusOne → ST2.SphereDistance) :
    IsProbabilityMeasure (targetLaw M : Measure ST3.JointWithMesh) := inferInstance

theorem T1_1_of (h1 : SphereSpecification criticalLaw)
    (h2 : ∀ P : ST2.Law, SphereSpecification P → P = criticalLaw)
    (h3 : ST2.AreaRealization criticalLaw criticalArea)
    (h4 : CriticalNormalizationsExist) (h5 : CommonLocalVersions)
    (h6 : ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
      ST2.IsCriticalDG ξ D → TargetSpecification D)
    (h7 : CLESpecification) (h8 : FullGraphExists) (h9 : FullGraphMeasurable) : T1_1 :=
  ⟨h1, h2, h3, h4, h5, h6, h7, independentDecoration, h8, h9⟩

end CriticalFK.ST4
