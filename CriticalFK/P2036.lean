import CriticalFK.P2036Law
import CriticalFK.P2036Trunk
import CriticalFK.P1552Plan

/-! P2036: `P1552.Gap1` (births). General forms: `marks_draw` (any finite law with an exploration), `marks_every` (surfaces of every kind, on any sample
space); the goal is the case of random size. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2036
open I01
open K13 (Data IsExploration)
open P1552 (Full Visits Marks)

/-- **Any law.** For almost every input v with its exploration D: every full sample which shows v and D, and every tour of it, has the clauses of `Marks`. -/
theorem marks_draw (H : P1860.CutInputs) {Λ : Measure K13.Input} [IsFiniteMeasure Λ] {q : Kernel K13.Input Data} (hq : IsExploration q Λ)
    (hF : ∀ᵐ v ∂Λ, TreeFacts v) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ (w : Full) (V : Visits), w.1.1 = r.1 → w.2 = r.2 → P1552.Tour w V → Marks w V := by
  have := hq.markov
  have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), TreeFacts r.1 := by
    refine ae_of_ae_map (f := Prod.fst) (p := TreeFacts) measurable_fst.aemeasurable ?_
    rw [← Measure.fst, Measure.fst_compProd]; exact hF
  filter_upwards [h1, P1860.nice_ae H hq] with r a1 a2 w V e1 e2 hT
  exact marks_of (e1 ▸ a1) (e2 ▸ a2) hT

/-- `P1868.inputLaw_fst` for every kind. -/
theorem inputLaw_fst (hF : I01.FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    (fieldInputLaw .marks x).map Prod.fst = I01.inputLaw x := by
  obtain ⟨p1, p2, p3, -⟩ := hF κ Ω x hx .marks (by decide)
  have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  unfold fieldInputLaw I01.inputLaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p3]
  conv_rhs => rw [← p2]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [p2]; exact hs) measurable_fst.aemeasurable]
  rfl

/-- **From the law of input and exploration to the joint law with the added field**, for every kind. -/
theorem joint_of (hF : I01.FieldInputMeasurable) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {q : Kernel K13.Input Data} [IsMarkovKernel q] {P : K13.Input × Data → Prop} (h : ∀ᵐ r ∂(I01.inputLaw x ⊗ₘ q), P r) :
    ∀ᵐ w ∂K13.jointInput x q, P (w.1.1, w.2) := by
  have hin := hF κ Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  rw [← inputLaw_fst hF hx, ← e] at h
  exact ae_of_ae_map (f := fun s : Full => (s.1.1, s.2)) (p := P) (by fun_prop) h

/-- **Every kind of surface**: random size and exact size, on any sample space. -/
theorem marks_every (H : P1860.CutInputs) (hF : I01.FieldInputMeasurable) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) {q : Kernel K13.Input Data}
    (hq : IsExploration q (I01.inputLaw x)) : ∀ᵐ w ∂K13.jointInput x q, ∀ V, P1552.Tour w V → Marks w V := by
  have := hq.markov
  have hp : IsProbabilityMeasure (I01.inputLaw x) :=
    (Measure.isProbabilityMeasure_map_iff (K13.surface_input hx).2).2 (K13.surface_input hx).1
  exact (joint_of hF hx (marks_draw H hq (facts_ae h1 h3 hx))).mono fun w h V => h w V rfl rfl

/-- **The task.** -/
theorem Gap1_of (hF : CriticalFK.I01.FieldInputMeasurable) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1552.Gap1 :=
  fun _ _ _ _ _ _ hx _ hq => marks_every ⟨h53, h53', h57, mixed, dense, clock⟩ hF h1 h3 hx.1 hq

end CriticalFK.P2036
#print axioms CriticalFK.P2036.Gap1_of
#check (CriticalFK.P2036.Gap1_of : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired →
  CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1552.Gap1)
