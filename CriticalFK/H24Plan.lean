import CriticalFK.H24Defs

/-! H24: the plan of Proposition 7.23 (`P1868.P7_23_of`) with the corrected `Knows`, and what the old texts give. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H24
open I01
open K13 (Input Data IsExploration jointInput IsJointPools averaged)
open P598 (Inside)

section Old
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel Input Data} {U : Window} {κ : Kernel (FieldInput × Data) Seeds}

theorem knows_eq : Knows x q U κ = K13.Knows x q U κ := rfl

/-- `K13.KnowsIn` (pools of the shells, `P1868.IsEndpointPool.shows`) stays as it is; its windows are rings. -/
theorem knows_of_knowsIn (h : K13.KnowsIn (jointInput x q) U κ) : Knows x q U κ := by
  intro i a
  filter_upwards [@h i] with l hl
  filter_upwards [hl] with ω hω
  exact fun V O hV hO _ => hω V O hV hO

end Old

/-- So the names of this file and those of K13 and P1868 are the same propositions. -/
theorem Gap6_eq : Gap6 = K13.Gap6 := rfl
theorem Gap7_eq : Gap7 = K13.Gap7 := rfl
theorem Gap8_eq : Gap8 = K13.Gap8 := rfl
theorem patchPools_eq : PatchPools = P1868.PatchPools := rfl

theorem Gap6_old (h : Gap6) : K13.Gap6 := h
theorem Gap7_old (h : Gap7) : K13.Gap7 := h
theorem Gap8_old (h : Gap8) : K13.Gap8 := h

/-- `P1868.choiceFromKnows_of` with the corrected `Knows`. -/
theorem choiceFromKnows_of (h1 : I01.ChartsFromInput) (h2 : I01.FieldInputMeasurable) (g1 : P598.Gap1) (g2 : P598.Gap2) (g3 : P598.Gap3)
    (g6 : Gap6) (g7 : Gap7) (g8 : Gap8) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (hb : IsSurfaceBlocks .free x T F L) (q : Kernel Input Data) (hq : IsExploration q (inputLaw x)) (K : Set ℂ) (U : Window) (hKc : IsCompact K)
    (hKU : K ⊆ (U : Set ℂ)) (hroom : LeavesRoom U) (κ : Kernel (FieldInput × Data) Seeds) (hj : IsJointPools x q seedsLaw κ) (hK : Knows x q U κ) :
    ∃ D : ChartChoice U, IsMarkovKernel D.library ∧ IsMarkovKernel D.choose ∧
      (∀ᵐ w ∂choiceLaw .marks x (averaged q κ) D, ChoiceSucceeds .marks x K w) ∧
      ChoiceNeutral .marks x (averaged q κ) D ∧ ChoiceFinite .marks x L (averaged q κ) D := by
  have hg : ReadChart.marks ≠ ReadChart.finite := by decide
  obtain ⟨p1,p2,p3,p4,p5⟩ := h2 .free Ω x hb.1 .marks hg
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hj.1
  have i5 := (p5 U).1
  obtain ⟨W₀,hW₀,hKW,hWU,hWc⟩ := exists_open_between_and_isCompact_closure hKc U.isOpen hKU
  let W : Window := ⟨W₀,hW₀⟩
  have hin : Inside W U := ⟨hWc,hWU⟩
  obtain ⟨G,f,hr⟩ := P598.reading_exists h1 hb hg hKc (points W)
  obtain ⟨S,hS,hS'⟩ := g3 Ω _ x T F L hb K U W hKc hKW hin G f hr
  refine P598.chart_choice p2 p3 (averaged q κ) (g1 Ω _ x T F L hb) hr
    (P598.kernel_ne_zero p2 p3 hr (g2 Ω _ x T F L hb K W hKc hKW hWc)) ?_
  exact P598.finitelyMany_blocks (averaged q κ) hS hS'
    (g6 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
    (g7 Ω _ x T F L hb q hq U hroom κ hj hK W hin)
    (g8 Ω _ x T F L hb q hq U hroom κ hj hK W hin)

/-- **Proposition 7.23** from the pieces, with the corrected `Knows` in `PatchPools` and `Gap6` to `Gap8`. The frozen conclusion and `P598.Gap1` to `Gap3` are unchanged. -/
theorem P7_23_of (hX : P1868.Installed) (h1 : I01.ChartsFromInput) (h2 : I01.FieldInputMeasurable) (g1 : P598.Gap1) (g2 : P598.Gap2)
    (g3 : P598.Gap3) (g5 : PatchPools) (g6 : Gap6) (g7 : Gap7) (g8 : Gap8) : I01.P7_23_actual := by
  intro Ω _ x T F L hb _ n K U hP
  obtain ⟨p1,p2,p3,-⟩ := h2 .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i0 : IsFiniteMeasure (I01.inputLaw x) := by unfold I01.inputLaw; infer_instance
  obtain ⟨q,hq,ht⟩ := P1868.exists_tidy (hX .free Ω x hb.1)
  have i3 := hq.markov
  obtain ⟨κ,hκ,hK⟩ := g5 Ω _ x T F L hb q hq ht n K U hP
  refine ⟨averaged q κ,K13.averaged_pools q κ hκ,fun i => ?_⟩
  obtain ⟨hKc,hKU,hroom⟩ := hP.1 i
  rw [K13.averaged_patch]
  exact choiceFromKnows_of h1 h2 g1 g2 g3 g6 g7 g8 Ω x T F L hb q hq (K i) (U i) hKc hKU hroom _ (K13.joint_patch q κ hκ i) (hK i)

end CriticalFK.H24
#print axioms CriticalFK.H24.P7_23_of
#print axioms CriticalFK.H24.Gap7_eq
