import CriticalFK.P1386Core
import CriticalFK.P542Profiles
import CriticalFK.P1600Round

/-! P1386: "all tests in a ball have the values of the round sphere" as an event of the profile laws in the chart `marks`,
and its passage from random size to n edges by L7.27. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1386
open CriticalFK.S15 CriticalFK.I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The comparison chart, read from the sphere with its marks at 0, 1, ∞. -/
def marksChart (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : ST1.Sphere ≃ₜ ST1.Sphere :=
  (S16.prescribedNormalization (x.sphere ω).1.2).symm.trans (primaryCoordinate x.primary ω j)

theorem marks_value (x : RawSurfaceData Ω) (T : CostUnits) (hT : ∀ j, T.length 0 j = 1) (ω : Ω) (j q k : ℕ) :
    (surfaceValues .marks x T j ω 0 q k).2 = val (marksChart x ω j) q k :=
  P542.placedLength_value _ (marksChart x ω) (fun j z => by
    change stageMap .marks (x.sphere ω).1 _ z = S16.prescribedNormalization _ (_ : ST1.Sphere)
    simp [stageMap, gaugeMap]) _ hT j q k

theorem marks_low (x : RawSurfaceData Ω) (T : CostUnits) (hT : ∀ j, T.length 0 j = 1) (ω : Ω) (q : ℕ) :
    (surfaceProfiles .marks x T ω 0 q).2.1 = low (marksChart x ω) q := by
  change ⨆ k, liminf (fun j => (surfaceValues .marks x T j ω 0 q k).2) atTop = _
  simp only [marks_value x T hT]; rfl

/-- In the chart `marks` lower and upper profile agree. The values at a fixed buffer need not converge (K34). -/
theorem marks_conv {x : RawSurfaceData Ω} {T : CostUnits} (hT : ∀ j, T.length 0 j = 1) (h : HasSurfaceLimits x T) :
    ∀ᵐ ω ∂x.primary.law, P1600.Env (marksChart x ω) := by
  filter_upwards [(h .marks).2.2.2] with ω hω q
  have h1 : ⨆ k, liminf (fun j => (surfaceValues .marks x T j ω 0 q k).2) atTop =
      ⨆ k, limsup (fun j => (surfaceValues .marks x T j ω 0 q k).2) atTop := (hω 0 q).2
  simpa only [marks_value x T hT] using h1

/-- Profiles in which some test in the ball of radius n has not the value of the round sphere. -/
def Bad (n : ℕ) : Set LocalProfiles := {φ | ∃ q, testSupport q ⊆ Metric.closedBall 0 n ∧ (φ q).2.1 ≠ round q}

theorem measurableSet_bad (n : ℕ) : MeasurableSet (Bad n) := by
  have : Bad n = ⋃ (q : ℕ) (_ : testSupport q ⊆ Metric.closedBall 0 n), {φ : LocalProfiles | (φ q).2.1 = round q}ᶜ := by
    ext φ; simp [Bad]
  rw [this]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    ((measurable_pi_apply q).snd.fst (measurableSet_singleton _)).compl

theorem restrict_bad (n : ℕ) (v : SurfaceProfiles) :
    restrictProfiles (Metric.closedBall 0 n) v 0 ∈ Bad n ↔ v 0 ∈ Bad n := by
  have h : ∀ q, testSupport q ⊆ Metric.closedBall 0 (n : ℝ) →
      restrictProfiles (Metric.closedBall 0 n) v 0 q = v 0 q := fun q hq => by
    rw [restrictProfiles, supportCoordinate_exact _ _ hq]
  constructor
  · rintro ⟨q, hq, h1⟩; exact ⟨q, hq, by rwa [h q hq] at h1⟩
  · rintro ⟨q, hq, h1⟩; exact ⟨q, hq, by rwa [h q hq]⟩

theorem round_iff (x : RawSurfaceData Ω) (T : CostUnits) (hT : ∀ j, T.length 0 j = 1) (ω : Ω) :
    IsRound (marksChart x ω) ↔ ∀ n, surfaceProfiles .marks x T ω 0 ∉ Bad n := by
  constructor
  · rintro h n ⟨q, hq, h1⟩
    exact h1 ((marks_low x T hT ω q).trans (h q ⟨n, hq⟩))
  · rintro h q ⟨n, hq⟩
    by_contra h1
    exact h n ⟨q, hq, fun h2 => h1 ((marks_low x T hT ω q).symm.trans h2)⟩

/-- The event for the surface is the event for the joint law of input and profiles. -/
theorem joint_bad (hF : I01.FieldInputMeasurable) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {T : CostUnits} (hT : HasSurfaceLimits x T) (n : ℕ) (U : Window) :
    IsFiniteMeasure (profileExperiment .marks x T (Metric.closedBall 0 n) U).joint ∧
    ((profileExperiment .marks x T (Metric.closedBall 0 n) U).joint {z | z.2 0 ∈ Bad n} = 0 ↔
      ∀ᵐ ω ∂x.primary.law, surfaceProfiles .marks x T ω 0 ∉ Bad n) := by
  obtain ⟨hp, hm, ha, -⟩ := hF κ Ω x hx .marks (by decide)
  have hres : Measurable (restrictProfiles (Metric.closedBall 0 n)) :=
    Measurable.of_eval fun a => Measurable.of_eval fun q =>
      (measurable_pi_apply (supportCoordinate _ q)).comp (measurable_pi_apply a)
  have hpair : AEMeasurable (fun s : Ω × S10.WallSample => (fieldInput x s,
      restrictProfiles (Metric.closedBall 0 n) (surfaceProfiles .marks x T s.1))) (surfaceLaw .marks x) :=
    ha.prodMk (hres.comp ((hT .marks).2.1.comp measurable_fst)).aemeasurable
  have hB : MeasurableSet {z : FieldInput × (ℕ → LocalProfiles) | z.2 0 ∈ Bad n} :=
    ((measurable_pi_apply 0).comp measurable_snd) (measurableSet_bad n)
  have hS : MeasurableSet {ω | surfaceProfiles .marks x T ω 0 ∈ Bad n} :=
    ((measurable_pi_apply 0).comp (hT .marks).2.1) (measurableSet_bad n)
  refine ⟨?_, ?_⟩
  · change IsFiniteMeasure (Measure.map _ _); infer_instance
  · change Measure.map _ _ _ = 0 ↔ _
    rw [Measure.map_apply_of_aemeasurable hpair hB, ← hm, ae_iff, Measure.map_apply measurable_fst]
    · refine iff_of_eq (congrArg (fun s => surfaceLaw .marks x s = 0) ?_)
      ext s
      simp only [mem_preimage, mem_ofPred_eq, not_not]
      exact restrict_bad n _
    · simpa using hS

/-- **L7.27 for the round values.** -/
theorem round_transfer (h27 : I01.L7_27_actual) (hF : I01.FieldInputMeasurable) {Ω' : Type} [MeasurableSpace Ω']
    {n : ℕ → ℕ} {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {T : CostUnits} (hx : IsSurface .free x)
    (hy : IsSurface (.unit n) y) (hTp : T.Positive) (hT : ∀ j, T.length 0 j = 1) (hxT : HasSurfaceLimits x T)
    (hyT : HasSurfaceLimits y T) (hs : x.primary.scale = y.primary.scale)
    (h : ∀ᵐ ω ∂x.primary.law, IsRound (marksChart x ω)) : ∀ᵐ ω ∂y.primary.law, IsRound (marksChart y ω) := by
  have key : ∀ m : ℕ, ∀ᵐ ω ∂y.primary.law, surfaceProfiles .marks y T ω 0 ∉ Bad m := by
    intro m
    let U : Window := ⟨Metric.ball 0 ((m : ℝ) + 1), Metric.isOpen_ball⟩
    have hroom : LeavesRoom U := by
      refine ⟨(Metric.closedBall 0 ((m : ℝ) + 1))ᶜ, Metric.isClosed_closedBall.isOpen_compl, ?_, ?_⟩
      · refine ⟨((m : ℝ) + 2 : ℝ), ?_⟩
        rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity), not_le]
        linarith
      · exact (disjoint_compl_left_iff_subset.2 Metric.ball_subset_closedBall)
    obtain ⟨f1, j1⟩ := joint_bad hF hx hxT m U
    obtain ⟨f2, j2⟩ := joint_bad hF hy hyT m U
    let E : Set (S15.LocalPair U × S14.KernelVector ℕ (fun _ => LocalProfiles)) :=
      {p | ((p.2 0 : ProbabilityMeasure LocalProfiles) : Measure LocalProfiles) (Bad m) = 0}
    have hE : MeasurableSet E := by
      have h1 : Measurable fun p : S15.LocalPair U × S14.KernelVector ℕ (fun _ => LocalProfiles) =>
          ((p.2 0 : ProbabilityMeasure LocalProfiles) : Measure LocalProfiles) (Bad m) :=
        (Measure.measurable_coe (measurableSet_bad m)).comp
          (measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_snd))
      exact h1 (measurableSet_singleton 0)
    have h1 := h27 n Ω Ω' x y T hx hy hTp hxT hyT hs (Metric.closedBall 0 m) U (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball (by linarith)) hroom E hE
      ((P542.vector_null _ 0 (measurableSet_bad m)).2 (j1.2 (h.mono fun ω hω => (round_iff x T hT ω).1 hω m)))
    exact j2.1 ((P542.vector_null _ 0 (measurableSet_bad m)).1 h1)
  filter_upwards [ae_all_iff.2 key] with ω hω
  exact (round_iff y T hT ω).2 hω

end CriticalFK.P1386
