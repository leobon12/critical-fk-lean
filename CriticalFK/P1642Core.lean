import CriticalFK.P1642Shift

/-! P1642: from the stages N, N+1, ... and sound single stages to the whole extraction. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1642
open I01

variable {Ω : Type} [MeasurableSpace Ω] {N : ℕ}

/-- The extraction without its first N stages. -/
abbrev late (z : RawSurfaceData Ω) (N : ℕ) : RawSurfaceData Ω := z.restrict (· + N)

theorem spatial {z : RawSurfaceData Ω} {ω : Ω} (h : (late z N).SpatialComparison ω)
    (hs : ∀ j, (stageAt z j).Sound ω) : z.SpatialComparison ω := by
  obtain ⟨h1,h2,h3,h4,h5,⟨η,h6,h7⟩,h8,h9⟩ := h
  choose η₀ hη₀ using fun j => (hs j).loops
  obtain ⟨c,hc,hP⟩ := extend (T := fun _ => ST3.ParametrizedLoop) N
    (fun n => η₀ n (markedLoop (z.primary.finite n ω)).loop) η
  refine ⟨fun j => (hs j).positive,fun ε hε => ev N (h2 ε hε),finiteWeakly (N := N) h3 fun j => (hs j).area,
    fullLoop (N := N) h4 fun j => (hs j).loops,fun i => tend N (h5 i),⟨c,
      hP (fun j η => Function.Injective η ∧ range η = z.primary.placement ω j '' ST1.interfaceTrace
        (ST1.representative (z.primary.finite j ω).2.1.1.1).1.val
        (ST1.representative (z.primary.finite j ω).2.1.1.1).2
        (markedLoop (z.primary.finite j ω)).loop) (fun j => hη₀ j _) h6,tend N ?_⟩,
    marked (N := N) h8 fun j => ⟨_,(hs j).positive,(hs j).area,(hs j).loops⟩,tend N h9⟩
  simp only [hc]; exact h7

def stageCell (S : Stage Ω) (ω : Ω) (a : S12.Address) : Set ST1.Sphere :=
  match finiteCaller (S.finite ω) a with
  | none => ∅
  | some c => S.placement ω '' c.disk.cell

theorem cell_stageAt (z : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell z.primary ω j a = stageCell (stageAt z j) ω a := by
  simp only [finitePrimaryCell,stageCell,stageAt]
  cases finiteCaller (z.primary.finite j ω) a <;> rfl

theorem cell_late (z : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (a : S12.Address) :
    finitePrimaryCell (late z N).primary ω j a = finitePrimaryCell z.primary ω (j + N) a :=
  (cell_stageAt (late z N) ω j a).trans (cell_stageAt z ω (j + N) a).symm

theorem read_late (z : RawSurfaceData Ω) (j : ℕ) :
    (primaryExperiment (late z N).primary).finiteRead j = (primaryExperiment z.primary).finiteRead (j + N) :=
  (read_stageAt (late z N) j).trans (read_stageAt z (j + N)).symm

theorem cells {z : RawSurfaceData Ω} (h : PrimaryCellComparison (late z N).primary) :
    PrimaryCellComparison z.primary := by
  refine h.mono fun ω h => ⟨fun a ε hε => ev N ?_,fun ε hε => ev N (h.2 ε hε)⟩
  simp only [← cell_late]
  exact h.1 a ε hε

theorem labels {z : RawSurfaceData Ω} (h : PrimaryLabels (late z N).primary) : PrimaryLabels z.primary :=
  h.mono fun _ h a => ⟨tend N (h a).1,fun i => tend N ((h a).2.1 i),(h a).2.2.1,tend N (h a).2.2.2⟩

theorem mesh {z : RawSurfaceData Ω} (h : ExplorationMesh (late z N).primary) : ExplorationMesh z.primary := by
  refine h.mono fun ω ⟨h1,h2,h3,h4,h5⟩ => ⟨fun a ε hε => ?_,fun a ε hε v hv => ?_,fun ε hε => ⟨?_,fun a => ?_⟩,
    fun a ε hε => ev N (h4 a ε hε),fun ε hε => ⟨ev N (h5 ε hε).1,fun a => ev N ((h5 ε hε).2 a)⟩⟩
  · obtain ⟨s,hs,h⟩ := h1 a ε hε
    exact ⟨s,hs,ev N h⟩
  · obtain ⟨h0,t,ht,ht',h⟩ := h2 a ε hε v hv
    exact ⟨h0,t,ht,ht',ev N h⟩
  · obtain ⟨s,hs,h⟩ := (h3 ε hε).1
    exact ⟨s,hs,ev N h⟩
  · obtain ⟨s,hs,h⟩ := (h3 ε hε).2 a
    exact ⟨s,hs,ev N h⟩

theorem requests {z : RawSurfaceData Ω} (h : PrimaryRequests (late z N).primary) : PrimaryRequests z.primary :=
  h.mono fun ω h a i ha hv => by
    obtain ⟨face,ε,ε',rank,rank',t,η,h1,h2,h3,h4,h5⟩ := h a i ha hv
    exact ⟨face,ε,ε',rank,rank',t,η,h1,h2,h3,h4,ev N h5⟩

theorem cauchy {z : RawSurfaceData Ω} (h : PrimaryObservationCauchy (late z N).primary) :
    PrimaryObservationCauchy z.primary := fun k => (h k).mono fun ω h => h.mono fun m h hv i hi ε hε => by
  obtain ⟨M,hM⟩ := h ((tendsto_add_atTop_nat N).eventually hv) i hi ε hε
  refine ⟨M + N,fun a ha b hb => ?_⟩
  obtain ⟨a,rfl⟩ : ∃ c, a = c + N := ⟨a - N,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ c, b = c + N := ⟨b - N,by omega⟩
  exact hM a (by omega) b (by omega)

theorem mosaics {z : RawSurfaceData Ω} (h : HasMosaicLimits (late z N).primary) : HasMosaicLimits z.primary :=
  fun k => (h k).mono fun ω h => h.mono fun m h hv i hi => by
    obtain ⟨h1,h2,h3,h4⟩ := h ((tendsto_add_atTop_nat N).eventually hv) i hi
    have e : spatialUpperLimit (fun j => retainedCell (late z N).primary j ω k m i) =
        spatialUpperLimit fun j => retainedCell z.primary j ω k m i :=
      upper N fun j => retainedCell z.primary j ω k m i
    have e3 : liminf (fun j => retainedArea (late z N).primary j ω k m i) atTop =
        liminf (fun j => retainedArea z.primary j ω k m i) atTop :=
      liminf_nat_add (fun j => retainedArea z.primary j ω k m i) N
    have e4 : liminf (fun j => retainedPerimeter (late z N).primary j ω k m i) atTop =
        liminf (fun j => retainedPerimeter z.primary j ω k m i) atTop :=
      liminf_nat_add (fun j => retainedPerimeter z.primary j ω k m i) N
    rw [e] at h1 h2
    rw [e3] at h3
    rw [e4] at h4
    exact ⟨fun ε hε => ev N (h1 ε hε),fun ε hε => ev N (h2 ε hε),tend N h3,tend N h4⟩

theorem joint {z : RawSurfaceData Ω} (h : S12.L7_2_joint_repaired (primaryExperiment (late z N).primary))
    (hs : ∀ j, (stageAt z j).Ok z.primary.law) : S12.L7_2_joint_repaired (primaryExperiment z.primary) := by
  obtain ⟨⟨-,h2,-,h4,h5⟩,-,h7,h8,h9⟩ := h
  refine ⟨⟨fun j => (hs j).tree,h2,fun j => (hs j).area,h4,fun k f hf hb => tend N ?_⟩,
    fun j => read_stageAt z j ▸ (hs j).read,h7,h8,h9⟩
  have h := h5 k f hf hb
  simp only [read_late] at h
  exact h

/-- **Only late stages and single stages matter**, apart from the law of all stages together. -/
theorem raw_of_late {z : RawSurfaceData Ω} (h : IsRawChartExtraction (late z N))
    (hs : ∀ j, (stageAt z j).Ok z.primary.law) (hn : IsNeutralEmbedding z) : IsRawChartExtraction z := by
  obtain ⟨⟨⟨⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩,h13⟩,k1,k2,k3,k4,k5⟩,-,-,hX⟩ := h
  refine ⟨⟨⟨⟨tend N h1,fun j => ⟨(hs j).pos,(hs j).finite,(hs j).law⟩,h3,h4,h5,joint h6 hs,cells h7,labels h8,
    mesh h9,h10,requests h11,cauchy h12⟩,mosaics h13⟩,k1,k2,k3,k4,?_⟩,fun j => ⟨(hs j).chart,(hs j).chart_symm⟩,hn,hX⟩
  filter_upwards [k5,ae_all_iff.2 fun j => (hs j).sound] with ω a b
  exact spatial a b

end CriticalFK.P1642
#print axioms CriticalFK.P1642.raw_of_late
