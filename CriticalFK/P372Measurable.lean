import CriticalFK.S17StatementsRetests
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P372. Winding and traversal are Borel conditions on a drawn walk (separation is a closed
condition: a path which avoids a compact range avoids all nearby ranges), and the budgets are
infima over the countable family of walks. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17

variable {O : Window}

theorem isOpen_avoid (p : C(unitInterval, ℂ)) :
    IsOpen {γ : C(unitInterval, O) | ∀ s t, p s ≠ (γ t).1} := by
  have h : {γ : C(unitInterval, O) | ∀ s t, p s ≠ (γ t).1} =
      {γ : C(unitInterval, O) | MapsTo γ univ (Subtype.val ⁻¹' (range p)ᶜ)} := by
    ext γ
    constructor
    · rintro h t - ⟨s, hs⟩
      exact h s t hs
    · intro h s t hs
      exact h (mem_univ t) ⟨s, hs⟩
  rw [h]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
    ((isCompact_range p.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val)

theorem isClosed_separating (z : ℂ) (r R : ℝ) :
    IsClosed {γ : C(unitInterval, O) | ∀ p : C(unitInterval, ℂ), dist (p 0) z < r →
      R < dist (p 1) z → ∃ s t, p s = (γ t).1} := by
  have h : {γ : C(unitInterval, O) | ∀ p : C(unitInterval, ℂ), dist (p 0) z < r →
      R < dist (p 1) z → ∃ s t, p s = (γ t).1} =
      (⋃ (p : C(unitInterval, ℂ)) (_ : dist (p 0) z < r) (_ : R < dist (p 1) z),
        {γ : C(unitInterval, O) | ∀ s t, p s ≠ (γ t).1})ᶜ := by
    ext γ
    simp only [Set.mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_forall, ne_eq,
      not_not]
  rw [h]
  exact (isOpen_iUnion fun p => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_avoid p).isClosed_compl

theorem measurableSet_winds (g : S15.ShellGeometry) (s : S15.Shell) :
    MeasurableSet {γ : C(unitInterval, O) | Winds g s γ} := by
  unfold Winds Surrounds
  refine MeasurableSet.inter ?_ (MeasurableSet.inter (.const _) (MeasurableSet.inter (.const _)
    (MeasurableSet.inter ?_ (isClosed_separating _ _ _).measurableSet)))
  · exact (isClosed_eq (continuous_eval_const 0)
      (continuous_eval_const 1)).measurableSet
  · have h : IsOpen {γ : C(unitInterval, O) | MapsTo γ univ
        {x : O | g.inner * s.radius < dist x.1 s.center ∧
          dist x.1 s.center < g.outer * s.radius}} := by
      refine ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (IsOpen.inter ?_ ?_)
      · exact isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)
      · exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
    have he : {γ : C(unitInterval, O) | ∀ t, g.inner * s.radius < dist (γ t).1 s.center ∧
        dist (γ t).1 s.center < g.outer * s.radius} = {γ : C(unitInterval, O) | MapsTo γ univ
        {x : O | g.inner * s.radius < dist x.1 s.center ∧
          dist x.1 s.center < g.outer * s.radius}} := by
      ext γ
      exact ⟨fun h t _ => h t, fun h t => h (mem_univ t)⟩
    have hm := h.measurableSet
    rw [← he] at hm
    exact hm

theorem measurableSet_traverses (g : S15.ShellGeometry) (s : S15.Shell) :
    MeasurableSet {γ : C(unitInterval, O) | Traverses g s γ} := by
  have hc : ∀ t : unitInterval, Continuous fun γ : C(unitInterval, O) =>
      dist (γ t).1 s.center := fun t =>
    (continuous_subtype_val.comp (continuous_eval_const t)).dist continuous_const
  unfold Traverses
  refine MeasurableSet.inter (isClosed_le (hc 0) continuous_const).measurableSet
    (MeasurableSet.inter (isClosed_le continuous_const (hc 1)).measurableSet ?_)
  have : IsClosed {γ : C(unitInterval, O) | ∀ t,
      (g.inner - g.clearance) * s.radius ≤ dist (γ t).1 s.center ∧
        dist (γ t).1 s.center ≤ (g.outer + g.clearance) * s.radius} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => (isClosed_le continuous_const (hc t)).inter
      (isClosed_le (hc t) continuous_const)
  exact this.measurableSet

theorem measurable_iInf_prop {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω => ⨅ (_ : p ω), f ω := by
  classical
  have h : (fun ω => ⨅ (_ : p ω), f ω) = fun ω => if p ω then f ω else ∞ := by
    funext ω
    by_cases h : p ω <;> simp [h]
  rw [h]
  exact Measurable.ite hp hf measurable_const

theorem measurable_budget {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Type*}
    {E : PassageData Ω O W} (hE : MeasurableReader E) (j : ℕ) {P : C(unitInterval, O) → Prop}
    (hS : MeasurableSet {γ | P γ}) :
    Measurable fun ω => ⨅ (w : W j) (_ : E.available ω j w) (_ : P (E.draw ω j w)),
      (E.edges ω j w : ℝ≥0∞) := by
  have := hE.1 j
  refine Measurable.iInf fun w => measurable_iInf_prop (hE.2.1 j w) (measurable_iInf_prop ?_ ?_)
  · have : Measurable fun ω => E.draw ω j w :=
      ContinuousMap.measurable_iff_eval.2 (hE.2.2.2.1 j w)
    exact this hS
  · exact (measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞))).comp (hE.2.2.1 j w)

theorem measurable_windingCost {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Type*}
    {E : PassageData Ω O W} (hE : MeasurableReader E) (j : ℕ) (g : S15.ShellGeometry)
    (s : S15.Shell) : Measurable fun ω => windingCost E ω j g s :=
  measurable_budget hE j (measurableSet_winds g s)

theorem measurable_traversalCost {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Type*}
    {E : PassageData Ω O W} (hE : MeasurableReader E) (j : ℕ) (g : S15.ShellGeometry)
    (s : S15.Shell) : Measurable fun ω => traversalCost E ω j g s :=
  measurable_budget hE j (measurableSet_traverses g s)

/-- The budgets are random variables. No hypotheses. -/
theorem passage_budget_measurable_of : S17.passage_budget_measurable := by
  intro Ω _ O W E hE g s j
  exact ⟨measurable_windingCost hE j g s, measurable_traversalCost hE j g s⟩

end CriticalFK.P372
