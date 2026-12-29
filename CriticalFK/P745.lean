import CriticalFK.P495Plan

/-! P745: the conditional coupling of three marks for a supplied selector (Gap4 of P495). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P745
open S48 S09 S08 ST3 P495

/-- The bad set of one fixed pair of placements. -/
def pairBad {x : FiniteMarked} (p : RoundPlacement x false × RoundPlacement x true) (ε : ℝ) :
    Set (CutRecord × (PlanMarks x × PlanTriple)) :=
  {q | ∃ i : Fin 3, 3 * ε ≤ dist (roundColored p.1 p.2 q.1.2.2.1 (q.2.1.val i))
    (coloredTarget (readableClosedSide q.1) (q.2.2 i))}

theorem pairBad_measurable {x : FiniteMarked}
    (p : RoundPlacement x false × RoundPlacement x true) (ε : ℝ) :
    MeasurableSet (pairBad p ε) := by
  simp only [pairBad, ofPred_exists]
  refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
  have hm : Measurable (fun q : CutRecord × (PlanMarks x × PlanTriple) => q.2.1.val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst)
  have hy : Measurable (fun q : CutRecord × (PlanMarks x × PlanTriple) => q.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  exact ((roundColored_measurable p.1 p.2).comp
      (measurable_fst.snd.snd.fst.prodMk hm)).dist
    (recordColoredTarget_measurable.comp (measurable_fst.prodMk hy))

/-- The bad set of one possible value of the selector. -/
def optionBad {x : FiniteMarked} (ε : ℝ) :
    Option (RoundPlacement x false × RoundPlacement x true) →
      Set (CutRecord × (PlanMarks x × PlanTriple))
  | none => ∅
  | some p => pairBad p ε

theorem mem_selectorBad {L ε} (T : RoundSelector L ε) (x : FiniteMarked)
    (q : CutRecord × (PlanMarks x × PlanTriple)) :
    q ∈ selectorBad T x ↔ q ∈ optionBad ε (T.pick x q.1) := by
  unfold selectorBad
  rw [mem_ofPred_eq]
  cases T.pick x q.1 <;> rfl

theorem selectorBad_eq {L ε} (T : RoundSelector L ε) (x : FiniteMarked) :
    selectorBad T x = ⋃ o ∈ range (T.pick x),
      (Prod.fst ⁻¹' {r | T.pick x r = o}) ∩ optionBad ε o := by
  ext q
  rw [mem_selectorBad]
  constructor
  · intro h
    exact mem_biUnion (mem_range_self q.1) ⟨rfl, h⟩
  · intro h
    obtain ⟨o, -, hp, h⟩ := mem_iUnion₂.1 h
    have hp : T.pick x q.1 = o := hp
    rwa [hp]

theorem selectorBad_measurable {L ε} (T : RoundSelector L ε) (x : FiniteMarked) :
    MeasurableSet (selectorBad T x) := by
  rw [selectorBad_eq]
  refine MeasurableSet.biUnion (T.countable x) fun o _ =>
    ((T.fibers x o).preimage measurable_fst).inter ?_
  cases o with
  | none => exact MeasurableSet.empty
  | some p => exact pairBad_measurable p ε

theorem success_measurable {L ε} (T : RoundSelector L ε) (x : FiniteMarked) :
    MeasurableSet {r | (T.pick x r).isSome = true} := by
  have he : {r | (T.pick x r).isSome = true} = {r | T.pick x r = none}ᶜ := by
    ext r
    simp [Option.isSome_iff_ne_none]
  rw [he]
  exact (T.fibers x none).compl

/-- The three area marks of a record, as a kernel. -/
theorem areaMarks_measurable :
    Measurable (fun r : CutRecord => ST2.threeAreaMarks (r.1.1.2 : Measure Sphere)) := by
  let κ : Kernel CutRecord Sphere := ⟨fun r => r.1.1.2,
    P49.state_area_measurable.comp measurable_fst.fst⟩
  have : IsMarkovKernel κ :=
    ⟨fun r => inferInstanceAs (IsProbabilityMeasure (r.1.1.2 : Measure Sphere))⟩
  have h := ((κ ×ₖ (κ ×ₖ κ)).map (fun p => (![p.1, p.2.1, p.2.2] : Fin 3 → Sphere))).measurable
  convert h using 1
  funext r
  rw [Kernel.map_apply _ P11.measurable_triple, Kernel.prod_apply, Kernel.prod_apply]
  rfl

theorem Gap4_of : CriticalFK.P495.Gap4 := by
  intro L ε hε T x
  refine ⟨selectorBad_measurable T x, fun ρ hρ => ?_⟩
  have := P189.record_standard
  have := source_standard x.1
  let m := ST1.markMeasure (ST1.representative x.1.2.1).1.val
  have hprod := markMeasure_product (ST1.representative x.1.2.1).1.val
  have hm : IsProbabilityMeasure m := by
    have : IsProbabilityMeasure (m.map Subtype.val) := by
      rw [hprod]
      unfold ST1.markProduct
      infer_instance
    exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 this
  have : Nonempty (PlanMarks x) := nonempty_of_isProbabilityMeasure m
  have : Nonempty PlanTriple := ⟨fun _ => ST1.sphereZero⟩
  let τ : Kernel CutRecord PlanTriple :=
    ⟨fun r => ST2.threeAreaMarks (r.1.1.2 : Measure Sphere), areaMarks_measurable⟩
  have : IsMarkovKernel τ := ⟨fun r =>
    P49.threeAreaMarks_probability (r.1.1.2 : Measure Sphere)⟩
  let C : Set (CutRecord × ProbabilityMeasure (PlanMarks x × PlanTriple)) :=
    {p | (T.pick x p.1).isSome = true →
      (p.2 : Measure (PlanMarks x × PlanTriple)) {z | (p.1, z) ∈ selectorBad T x} ≤
        ENNReal.ofReal (12 * ε)}
  have hC : MeasurableSet C := ((success_measurable T x).preimage measurable_fst).imp
    (measurableSet_le (probability_section_measurable (selectorBad_measurable T x))
      measurable_const)
  have hpt (r : CutRecord) : ∃ (Q : Measure (PlanMarks x × PlanTriple))
      (hQ : IsProbabilityMeasure Q), Q.map Prod.fst = Kernel.const CutRecord m r ∧
        Q.map Prod.snd = τ r ∧ (r, ⟨Q, hQ⟩) ∈ C := by
    cases hp : T.pick x r with
    | none =>
      refine ⟨m.prod (τ r), inferInstance, by simp, by simp, fun h => ?_⟩
      simp [hp] at h
    | some p =>
      have hd := (T.success x r p hp).1.2.2.2
      obtain ⟨Q, hQ, h₀, h₁, hb⟩ := triple_observations
        (ST1.area (ST1.representative x.1.2.1).1.val) (r.1.1.2 : Measure Sphere) m
        measurable_subtype_coe hprod
        ((roundColored_measurable p.1 p.2).comp measurable_prodMk_left)
        (recordColoredTarget_measurable.comp measurable_prodMk_left) hε hd
      refine ⟨Q, hQ, h₀, h₁.trans (P49.threeAreaMarks_eq_pi _).symm, fun _ => ?_⟩
      refine le_of_eq_of_le (congrArg Q ?_) hb
      ext z
      change (r, z) ∈ selectorBad T x ↔ _
      rw [mem_selectorBad]
      change (r, z) ∈ optionBad ε (T.pick x r) ↔ _
      rw [hp]
      rfl
  obtain ⟨Γ, hΓ, h⟩ := select_coupling_kernel ρ measurable_fst measurable_snd
    (Kernel.const _ m) τ hC (ae_of_all _ hpt)
  exact ⟨Γ, hΓ, h⟩

#print axioms Gap4_of
end CriticalFK.P745
