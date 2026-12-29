import CriticalFK.P368Length

/-! P368. For each coded instruction a failure of the upper comparison is the projection of a
Borel set of pairs (sample, reference curve). No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P368
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- Samples and reference curves which violate the comparison for one coded instruction. -/
def Violation (E : PassageData Ω O W) (D : Ω → P02.Distance O) (C : ℝ≥0) (c : Code O) :
    Set (Ω × C(unitInterval, O)) :=
  {z | (∃ s t, z.2 s ≠ z.2 t) ∧ P02.curveLength (D z.1) z.2 < ∞ ∧
    StrictlyFollows (decode c) z.2 ∧
    (C : ℝ≥0∞) * P02.curveLength (D z.1) z.2 < upperPortBudget E z.1 (decode c)}

theorem isOpen_nonconstant :
    IsOpen {γ : C(unitInterval, O) | ∃ s t, γ s ≠ γ t} := by
  have h : {γ : C(unitInterval, O) | ∃ s t, γ s ≠ γ t} = ⋃ s, ⋃ t, {γ | γ s ≠ γ t} := by
    ext γ
    simp only [mem_iUnion]
    exact Iff.rfl
  rw [h]
  exact isOpen_iUnion fun s => isOpen_iUnion fun t =>
    isOpen_ne_fun (continuous_eval_const s) (continuous_eval_const t)

theorem measurableSet_second [MeasurableSpace Ω] {S : Set C(unitInterval, O)} (hS : IsOpen S) :
    MeasurableSet {z : Ω × C(unitInterval, O) | z.2 ∈ S} :=
  measurable_snd (t := S) hS.measurableSet

theorem measurable_sampleLength [MeasurableSpace Ω] {D : Ω → P02.Distance O}
    (hD : Measurable D) :
    Measurable fun z : Ω × C(unitInterval, O) => P02.curveLength (D z.1) z.2 := by
  have h := @measurable_insert Ω (P02.Distance O) C(unitInterval, O) _ _ _ _
    (length_measurable (O := O)) D hD
  dsimp only at h
  exact h

theorem violation_eq (E : PassageData Ω O W) (D : Ω → P02.Distance O) (C : ℝ≥0) (c : Code O) :
    Violation E D C c =
      {z | z.2 ∈ {γ : C(unitInterval, O) | ∃ s t, γ s ≠ γ t}} ∩
      ({z | P02.curveLength (D z.1) z.2 < ∞} ∩
      ({z | z.2 ∈ {γ : C(unitInterval, O) | StrictlyFollows (decode c) γ}} ∩
      {z | (C : ℝ≥0∞) * P02.curveLength (D z.1) z.2 < upperPortBudget E z.1 (decode c)})) :=
  rfl

theorem measurableSet_violation [MeasurableSpace Ω] {E : PassageData Ω O W}
    (hE : MeasurableReader E) {D : Ω → P02.Distance O} (hD : Measurable D) (C : ℝ≥0)
    (c : Code O) : MeasurableSet (Violation E D C c) := by
  have hlen := measurable_sampleLength hD
  have hb : Measurable fun z : Ω × C(unitInterval, O) => upperPortBudget E z.1 (decode c) :=
    (measurable_portBudget hE c).comp measurable_fst
  rw [violation_eq]
  refine (measurableSet_second isOpen_nonconstant).inter (MeasurableSet.inter ?_
    ((measurableSet_second (isOpen_strictly (decode c))).inter ?_))
  · exact measurableSet_lt hlen measurable_const
  · exact measurableSet_lt (hlen.const_mul _) hb

theorem upperAt_eq (E : PassageData Ω O W) (D : Ω → P02.Distance O) (C : ℝ≥0) :
    {ω | UpperAt E (D ω) C ω} = ⋂ c, (Prod.fst '' Violation E D C c)ᶜ := by
  ext ω
  rw [mem_iInter]
  refine (upperAt_iff_code E (D ω) C ω).trans (forall_congr' fun c => ?_)
  constructor
  · rintro h ⟨⟨ω', γ⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact absurd (h γ h1 h2 h3) (not_le.2 h4)
  · intro h γ h1 h2 h3
    by_contra h4
    exact h ⟨(ω, γ), ⟨h1, h2, h3, not_le.1 h4⟩, rfl⟩

/-- The upper comparison is universally measurable: measurable after completion of the law. -/
theorem nullMeasurableSet_upperAt [MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E : PassageData Ω O W} (hE : MeasurableReader E)
    {D : Ω → P02.Distance O} (hD : Measurable D) (C : ℝ≥0) :
    NullMeasurableSet {ω | UpperAt E (D ω) C ω} μ := by
  rw [upperAt_eq]
  exact NullMeasurableSet.iInter fun c =>
    (null_projection μ (measurableSet_violation hE hD C c)).compl

/-- D9.1, exactly as stated. No hypotheses. -/
theorem D9_1_of : S17.D9_1 := by
  intro Ω _ _ O W μ hμ E D hE hD _ _
  refine ⟨fun C => nullMeasurableSet_upperAt μ hE hD C,
    fun c => (measurableSet_lowerAt hE hD c).nullMeasurableSet, fun ν h1 h2 =>
      ⟨fun C => ⟨fun h => h2.ae_le h, fun h => h1.ae_le h⟩,
        fun c => ⟨fun h => h2.ae_le h, fun h => h1.ae_le h⟩⟩⟩

end CriticalFK.P368
