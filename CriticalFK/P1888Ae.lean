import CriticalFK.P1888Rim
import CriticalFK.P1867
import CriticalFK.P1832Main

/-! P1888: what holds for almost every sample with an exploration of its input. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1888
open I01 K13 P1869 P1867

theorem seen_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {κ : SurfaceKind} (hp : P599.IsMarked κ p) : ∀ᵐ ω ∂p.law, Seen p ω := by
  obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 hp
  filter_upwards [P964.base_ae X, X.conv, P964.keyed_ae h1 h3 X, full_ae h1 h3 X, X.mesh] with ω a3 a4 a5 a6 a7
  exact ⟨⟨a3, a4, a5⟩, a7.2.2.2.2, a7.2.2.1, a6⟩

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem drawn_fst [IsProbabilityMeasure x.primary.law] {q : Kernel Input Data} [IsMarkovKernel q] {E : Ω → Input} (hE : Measurable E)
    {p : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, p ω) : ∀ᵐ w ∂drawn x q hE, p w.1 := by
  refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable ?_
  have e : (drawn x q hE).map Prod.fst = x.primary.law := Measure.fst_compProd _ _
  rw [e]; exact h

theorem drawn_nice [IsProbabilityMeasure x.primary.law] (H : P1860.CutInputs) {q : Kernel Input Data} (hq : IsExploration q (inputLaw x))
    {E : Ω → Input} (hE : Measurable E) (he : surfaceInput x =ᵐ[x.primary.law] E) :
    ∀ᵐ w ∂drawn x q hE, Realizes (E w.1) w.2 ∧ ∀ n, Met w.2.1 n → P1860.NiceFan w.2.1 n := by
  have := hq.markov
  have eL : x.primary.law.map E = inputLaw x := (Measure.map_congr he).symm
  have hpr : IsProbabilityMeasure (inputLaw x) := eL ▸ (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hΨ : Measurable fun w : Ω × Data => (E w.1, w.2) := (hE.comp measurable_fst).prodMk measurable_snd
  have e2 : (drawn x q hE).map (fun w => (E w.1, w.2)) = inputLaw x ⊗ₘ q := by
    rw [← eL]; exact P1832.map_draw x.primary.law hE q
  refine ae_of_ae_map (f := fun w : Ω × Data => (E w.1, w.2)) (p := fun r => Realizes r.1 r.2 ∧ ∀ n, Met r.2.1 n → P1860.NiceFan r.2.1 n)
    hΨ.aemeasurable ?_
  rw [e2]
  exact hq.shown.and (P1860.nice_ae H hq)

end CriticalFK.P1888
#print axioms CriticalFK.P1888.seen_ae
#print axioms CriticalFK.P1888.drawn_nice
