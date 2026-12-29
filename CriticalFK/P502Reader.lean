import CriticalFK.P502Readout

/-! Measurable chart-valued readers, including the unavailable-code fallback. -/
noncomputable section
open MeasureTheory Set Topology
open scoped Classical
namespace CriticalFK.P502
open I01

def chartEmbedding (q : WalkChart) : q.1 → ST1.Sphere := fun z => IGBlueprint.pt z

theorem chartEmbedding_open (q : WalkChart) : IsOpenEmbedding (chartEmbedding q) :=
  OnePoint.isOpenEmbedding_coe.comp q.1.isOpen.isOpenEmbedding_subtypeVal

theorem exists_curve_iff {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {e : Z → Y}
    (he : IsEmbedding e) (f : X → Y) :
    (∃ g : C(X, Z), ∀ t, e (g t) = f t) ↔
      Continuous f ∧ range f ⊆ range e := by
  constructor
  · rintro ⟨g, hg⟩
    have hfun : e ∘ g = f := funext hg
    refine ⟨hfun ▸ he.continuous.comp g.continuous, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨g t, hg t⟩
  · rintro ⟨hf, hr⟩
    have h : ∀ t, ∃ z, e z = f t := fun t => hr (mem_range_self t)
    let g : X → Z := fun t => (h t).choose
    have hg : ∀ t, e (g t) = f t := fun t => (h t).choose_spec
    refine ⟨⟨g, he.continuous_iff.mpr ?_⟩, hg⟩
    have hfg : e ∘ g = f := funext hg
    rw [hfg]
    exact hf

theorem draws_iff {k : ℕ} (x : FiniteSample k) (w : WalkCode) (q : WalkChart) :
    (∃ γ, Draws x w q γ) ↔
      Continuous (fun t : unitInterval => walkPoint x w t) ∧
      range (fun t : unitInterval => walkPoint x w t) ⊆ range (chartEmbedding q) :=
  exists_curve_iff (chartEmbedding_open q).isEmbedding _

theorem walkPoint_continuous_iff {k : ℕ} (x : FiniteSample k) (w : WalkCode) :
    Continuous (fun t : unitInterval => walkPoint x w t) ↔
      Continuous (fun t : unitInterval => liftWalk x.1.1 w t) := by
  obtain ⟨e, he⟩ := uniformization_homeomorph (ST1.representative x.1.1).1 x.1.2
  simp_rw [walkPoint_eq, he]
  exact e.isEmbedding.continuous_iff.symm

theorem draws_marks_open {k : ℕ} (c : ST1.F (ST4.size k))
    (w : WalkCode) (q : WalkChart) (u : Seeds) :
    IsOpen {m : ST1.MarkTriple (ST1.representative c).1.val |
      ∃ γ, Draws (⟨⟨c,m⟩,u⟩ : FiniteSample k) w q γ} := by
  by_cases hc : Continuous (fun t : unitInterval => liftWalk c w t)
  · let F : ST1.MarkTriple (ST1.representative c).1.val → C(unitInterval, ST1.Sphere) :=
      fun m => (ST4.uniformization (ST1.representative c).1 m).comp ⟨_, hc⟩
    have hF : Continuous F :=
      (ContinuousMap.continuous_precomp ⟨_, hc⟩).comp (P266.family_continuous _)
    have he : {m : ST1.MarkTriple (ST1.representative c).1.val |
        ∃ γ, Draws (⟨⟨c,m⟩,u⟩ : FiniteSample k) w q γ} =
        F ⁻¹' {f | range f ⊆ range (chartEmbedding q)} := by
      ext m
      rw [mem_setOf_eq, draws_iff, walkPoint_continuous_iff]
      simp only [hc, true_and, mem_preimage, mem_setOf_eq]
      simp only [F, ContinuousMap.coe_comp, Function.comp_def, ContinuousMap.coe_mk,
        walkPoint_eq]
    rw [he]
    exact (ContinuousMap.isOpen_setOfPred_range_subset
      (chartEmbedding_open q).isOpen_range).preimage hF
  · have he : {m : ST1.MarkTriple (ST1.representative c).1.val |
        ∃ γ, Draws (⟨⟨c,m⟩,u⟩ : FiniteSample k) w q γ} = ∅ := by
      ext m
      simp [draws_iff, walkPoint_continuous_iff, hc]
    rw [he]
    exact isOpen_empty

theorem sigma_measurableSet {n : ℕ+} {s : Set (ST1.Sample n)}
    (hs : ∀ c, MeasurableSet {m : ST1.MarkTriple (ST1.representative c).1.val |
      (⟨c,m⟩ : ST1.Sample n) ∈ s}) : MeasurableSet s := by
  change MeasurableSet[⨅ c, MeasurableSpace.map (Sigma.mk c) inferInstance] s
  exact MeasurableSpace.measurableSet_iInf.mpr hs

theorem draws_measurableSet {k : ℕ} (w : WalkCode) (q : WalkChart) :
    MeasurableSet {x : FiniteSample k | ∃ γ, Draws x w q γ} := by
  have h : MeasurableSet {s : ST1.Sample (ST4.size k) |
      ∃ γ, Draws (s, (fun _ => 0)) w q γ} := by
    apply sigma_measurableSet
    intro c
    exact (draws_marks_open c w q _).measurableSet
  exact h.preimage measurable_fst

theorem walkDraw_embedded {k : ℕ} (x : FiniteSample k) (w : WalkCode)
    (q : WalkChart) (t : unitInterval) :
    chartEmbedding q (walkDraw x w q t) =
      if h : ∃ γ, Draws x w q γ then walkPoint x w t else chartEmbedding q q.2 := by
  unfold walkDraw
  split_ifs with h
  · exact h.choose_spec t
  · rfl

theorem walkDraw_measurable {k : ℕ} (w : WalkCode) (q : WalkChart) (t : unitInterval) :
    Measurable fun x : FiniteSample k => walkDraw x w q t := by
  apply (chartEmbedding_open q).measurableEmbedding.measurable_comp_iff.mp
  change Measurable fun x : FiniteSample k => chartEmbedding q (walkDraw x w q t)
  simp_rw [walkDraw_embedded]
  exact Measurable.ite (draws_measurableSet w q) (walkPoint_measurable w t) measurable_const

theorem walkAvailable_measurableSet {k : ℕ} (w : WalkCode) (q : WalkChart) :
    MeasurableSet {x : FiniteSample k | walkAvailable x w q} :=
  (valid_measurableSet w).inter (draws_measurableSet w q)

theorem measurableReader {Ω : Type} [MeasurableSpace Ω]
    (n : ℕ → ℕ) (x : (j : ℕ) → Ω → FiniteSample (n j))
    (hx : ∀ j, Measurable (x j)) (q : WalkChart) (T : ℕ → ℝ) :
    S17.MeasurableReader (passage n x q T) := by
  refine ⟨fun _ => inferInstance, ?_, ?_, ?_, ?_⟩
  · intro j w
    exact (walkAvailable_measurableSet w q).preimage (hx j)
  · intro j w
    exact measurable_const
  · intro j w t
    exact (walkDraw_measurable w q t).comp (hx j)
  · intro j w a
    exact (walkDraw_measurable w q _).comp (hx j)

#print axioms measurableReader
end CriticalFK.P502
