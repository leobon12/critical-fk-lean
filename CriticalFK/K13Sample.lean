import CriticalFK.K13Law
import CriticalFK.K13Borel
import CriticalFK.P192Push

/-! K13: **how a producer gets the clause.** Whoever has input and exploration data as random variables on one standard Borel sample space, with
the four clauses there, has `HasExploration`; the kernel is the conditional law. Nothing has to be measurable but the two variables. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13

/-- The clauses of `IsExploration` for input v and data D on a sample space. -/
structure IsSampled {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (v : Y → Input) (D : Y → Data) : Prop where
  input : Measurable v
  data : Measurable D
  field : μ.map (fun y => ((v y).2.1,(D y).1.1.1)) = (μ.map v).bind fieldPair
  charts : ∀ n, BirthMarginal (μ.map fun y => (alone (D y).1).1) n
  root : AEMeasurable (fun d : Base => rootCaller (withBase d) true) (μ.map fun y => (D y).1.1)
  fresh : μ.map (fun y => ((v y).2.1,D y)) = (μ.map fun y => ((v y).2.1,(D y).1.1)).bind freshPair
  shown : ∀ᵐ y ∂μ, Realizes (v y) (D y)

/-- **A sampled exploration gives the clause.** -/
theorem exploration_of_sample {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {v : Y → Input}
    {D : Y → Data} (h : IsSampled μ v D) : HasExploration (μ.map v) := by
  have hv := h.input
  have hD := h.data
  have hp : Measurable fun y => (v y,D y) := hv.prodMk hD
  have hj : (μ.map v) ⊗ₘ condDistrib D v μ = μ.map fun y => (v y,D y) := compProd_map_condDistrib hv.aemeasurable hD.aemeasurable
  have hs : (μ.map v).bind (condDistrib D v μ) = μ.map D := by
    rw [← Measure.snd_compProd, hj, Measure.snd, Measure.map_map measurable_snd hp]; rfl
  refine ⟨condDistrib D v μ,inferInstance,?_,fun n => ?_,?_,?_,?_⟩
  · rw [hj, Measure.map_map (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst) hp]
    exact h.field
  · rw [hs, Measure.map_map alone_measurable hD]; exact h.charts n
  · rw [hs, Measure.map_map measurable_fst.fst hD]; exact h.root
  · rw [hj, Measure.map_map (measurable_fst.snd.fst.prodMk measurable_snd) hp,
      Measure.map_map (measurable_fst.snd.fst.prodMk measurable_snd.fst.fst) hp]
    exact h.fresh
  · rw [hj]
    exact P192.ae_map_push hp h.shown

/-- **The clause says exactly this**: input and data can be put on one standard Borel space with the four clauses. -/
theorem hasExploration_iff {Λ : Measure Input} [IsFiniteMeasure Λ] : HasExploration Λ ↔
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (μ : Measure Y) (v : Y → Input) (D : Y → Data),
      IsFiniteMeasure μ ∧ μ.map v = Λ ∧ IsSampled μ v D := by
  constructor
  · rintro ⟨q,hq⟩
    have := hq.markov
    have h1 : (Λ ⊗ₘ q).map Prod.fst = Λ := Measure.fst_compProd Λ q
    have h2 : (Λ ⊗ₘ q).map Prod.snd = Λ.bind q := Measure.snd_compProd Λ q
    refine ⟨Input × Data,_,inferInstance,Λ ⊗ₘ q,Prod.fst,Prod.snd,inferInstance,h1,measurable_fst,measurable_snd,?_,fun n => ?_,?_,hq.fresh,hq.shown⟩
    · rw [h1]; exact hq.field
    · have := hq.charts n
      rwa [← h2, Measure.map_map alone_measurable measurable_snd] at this
    · have := hq.root
      rwa [← h2, Measure.map_map measurable_fst.fst measurable_snd] at this
  · rintro ⟨Y,_,_,μ,v,D,_,h1,h2⟩
    exact h1 ▸ exploration_of_sample h2

end CriticalFK.K13
#print axioms CriticalFK.K13.hasExploration_iff
