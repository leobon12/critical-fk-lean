import CriticalFK.P542Raw
import CriticalFK.I01StatementsActualFields

/-! P542: the bound for the tests as an event of the vector of profile laws, and its transfer by L7.27. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01

/-- Tests in the closed ball of radius R which force some ring of the chart. -/
def Good (R : ℝ) (q : ℕ) : Prop :=
  testSupport q ⊆ Metric.closedBall 0 R ∧ ∃ z s k, Allowed R z s ∧ Forces q k z s

/-- Profiles which violate the bound. -/
def Bad (R c : ℝ) : Set LocalProfiles := {φ | ∃ q, Good R q ∧ (φ q).2.1 < ENNReal.ofReal c}

theorem measurableSet_bad (R c : ℝ) : MeasurableSet (Bad R c) := by
  have : Bad R c = ⋃ (q : ℕ) (_ : Good R q), {φ : LocalProfiles | (φ q).2.1 < ENNReal.ofReal c} := by
    ext φ; simp [Bad]
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (measurable_pi_apply q).snd.fst measurable_const

theorem restrict_bad (R c : ℝ) (v : SurfaceProfiles) :
    restrictProfiles (Metric.closedBall 0 R) v 0 ∈ Bad R c ↔ v 0 ∈ Bad R c := by
  have h : ∀ q, Good R q → restrictProfiles (Metric.closedBall 0 R) v 0 q = v 0 q := fun q hq => by
    rw [restrictProfiles, supportCoordinate_exact _ _ hq.1]
  constructor
  · rintro ⟨q, hq, h1⟩; exact ⟨q, hq, by rwa [h q hq] at h1⟩
  · rintro ⟨q, hq, h1⟩; exact ⟨q, hq, by rwa [h q hq]⟩

section Vector
variable {X L A : Type} {V : A → Type} [MeasurableSpace X] [MeasurableSpace L] [∀ a, MeasurableSpace (V a)]
  [∀ a, StandardBorelSpace (V a)] [∀ a, Nonempty (V a)]

/-- An event of one coordinate is null if and only if almost every conditional law gives it no mass. -/
theorem vector_null (D : S14.ProfileExperiment X L A V) [IsFiniteMeasure D.joint] (a : A) {B : Set (V a)}
    (hB : MeasurableSet B) :
    (∀ᵐ v ∂D.inputLaw, ((D.vector v a : ProbabilityMeasure (V a)) : Measure (V a)) B = 0) ↔
      D.joint {z | z.2 a ∈ B} = 0 := by
  have hm : Measurable fun z : X × ((a : A) → V a) => z.2 a := (measurable_pi_apply a).comp measurable_snd
  have h1 : (D.joint.map Prod.fst) ⊗ₘ condDistrib (fun z => z.2 a) Prod.fst D.joint =
      D.joint.map (fun z => (z.1, z.2 a)) :=
    compProd_map_condDistrib measurable_fst.aemeasurable hm.aemeasurable
  have h2 : D.joint {z | z.2 a ∈ B} =
      ∫⁻ v, condDistrib (fun z => z.2 a) Prod.fst D.joint v B ∂D.inputLaw := by
    have h3 := congrArg (fun μ => μ (univ ×ˢ B)) h1
    rw [Measure.map_apply (measurable_fst.prodMk hm) (MeasurableSet.univ.prod hB),
      Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ] at h3
    refine Eq.trans ?_ h3.symm
    congr 1; ext z; simp
  rw [h2, lintegral_eq_zero_iff (Kernel.measurable_coe _ hB)]
  refine eventually_congr (Eventually.of_forall fun v => ?_)
  change (D.fullKernel a v) B = 0 ↔ _
  rw [D.fullKernel_of_finite]; rfl

end Vector

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

/-- The event for the surface is the event for the joint law of input and profiles. -/
theorem joint_bad (hF : I01.FieldInputMeasurable) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {T : CostUnits} (hT : HasSurfaceLimits x T) (R c : ℝ) (U : Window) :
    IsFiniteMeasure (profileExperiment .sphere x T (Metric.closedBall 0 R) U).joint ∧
    ((profileExperiment .sphere x T (Metric.closedBall 0 R) U).joint {z | z.2 0 ∈ Bad R c} = 0 ↔
      ∀ᵐ ω ∂x.primary.law, surfaceProfiles .sphere x T ω 0 ∉ Bad R c) := by
  obtain ⟨hp, hm, ha, -⟩ := hF κ Ω x hx .sphere (by decide)
  have hres : Measurable (restrictProfiles (Metric.closedBall 0 R)) :=
    Measurable.of_eval fun a => Measurable.of_eval fun q =>
      (measurable_pi_apply (supportCoordinate _ q)).comp (measurable_pi_apply a)
  have hpair : AEMeasurable (fun s : Ω × S10.WallSample => (fieldInput x s,
      restrictProfiles (Metric.closedBall 0 R) (surfaceProfiles .sphere x T s.1))) (surfaceLaw .sphere x) :=
    ha.prodMk (hres.comp ((hT .sphere).2.1.comp measurable_fst)).aemeasurable
  have hB : MeasurableSet {z : FieldInput × (ℕ → LocalProfiles) | z.2 0 ∈ Bad R c} :=
    ((measurable_pi_apply 0).comp measurable_snd) (measurableSet_bad R c)
  have hS : MeasurableSet {ω | surfaceProfiles .sphere x T ω 0 ∈ Bad R c} :=
    ((measurable_pi_apply 0).comp (hT .sphere).2.1) (measurableSet_bad R c)
  refine ⟨?_, ?_⟩
  · change IsFiniteMeasure (Measure.map _ _); infer_instance
  · change Measure.map _ _ _ = 0 ↔ _
    rw [Measure.map_apply_of_aemeasurable hpair hB, ← hm, ae_iff, Measure.map_apply measurable_fst]
    · refine iff_of_eq (congrArg (fun s => surfaceLaw .sphere x s = 0) ?_)
      ext s
      simp only [mem_preimage, mem_ofPred_eq, not_not]
      exact restrict_bad R c _
    · simpa using hS

end Surface
end CriticalFK.P542
