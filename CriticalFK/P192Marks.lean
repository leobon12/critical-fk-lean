import CriticalFK.P192Intrinsic
import CriticalFK.P192Window
import CriticalFK.P191Probability
import CriticalFK.P192Standard

/-! P192: the marking kernel of the finite maps, and its numbers of marks. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P192
open S09

/-- The marking kernel in the definition of `finiteMarkedLaw`. -/
def finMark (x : FiniteSample) : Measure FiniteMarked :=
  ((∑ i : SourceLoop x, Measure.dirac i).prod S08.fairSide).map (Sigma.mk x)

theorem finiteMarkedLaw_eq (n : ℕ) : finiteMarkedLaw n = (finiteSphereLaw n).bind finMark := rfl

def finCode (x : FiniteMarked) : FiniteSample × ℕ × Bool × Bool × Bool :=
  (x.1, x.2.1.out.1.1.val, x.2.1.out.1.2, x.2.1.out.2, x.2.2)

theorem measurable_finCode : Measurable finCode := comap_measurable _

theorem measurable_toMarked {Z : Type*} [MeasurableSpace Z] {f : Z → FiniteMarked}
    (h : Measurable (fun z => finCode (f z))) : Measurable f := by
  rintro _ ⟨s, hs, rfl⟩
  exact h hs

theorem measurable_mk (x : FiniteSample) :
    Measurable (fun p : SourceLoop x × Bool => (⟨x, p⟩ : FiniteMarked)) :=
  measurable_toMarked (measurable_const.prodMk (measurable_of_countable _))

theorem measurable_base : Measurable (Sigma.fst : FiniteMarked → FiniteSample) :=
  measurable_fst.comp measurable_finCode

theorem measurable_finMark : Measurable finMark := by
  apply P191.measurable_sigma_out
  intro n
  apply P191.measurable_sigma_out
  intro c
  let E := ST1.MarkTriple (ST1.representative c).1.val
  let L := ST1.Interface (ST1.representative c).1.val (ST1.representative c).2
  let ν : Measure (L × Bool) := (∑ i : L, Measure.dirac i).prod S08.fairSide
  let κ : Kernel E (E × (L × Bool)) :=
    (Kernel.deterministic id measurable_id) ×ₖ (Kernel.const E ν)
  let f : E × (L × Bool) → FiniteMarked := fun p => ⟨⟨n, c, p.1⟩, p.2⟩
  have hf : Measurable f := by
    refine measurable_toMarked ?_
    have h1 : Measurable (fun p : E × (L × Bool) => (⟨n, c, p.1⟩ : FiniteSample)) :=
      (P191.measurable_sigma_in n).comp ((P191.measurable_sigma_in c).comp measurable_fst)
    have h2 : Measurable (fun p : L × Bool =>
        (p.1.out.1.1.val, p.1.out.1.2, p.1.out.2, p.2)) := measurable_of_countable _
    exact h1.prodMk (h2.comp measurable_snd)
  convert (κ.map f).measurable using 1
  funext p
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

theorem finMark_fibre (x : FiniteSample) : ∀ᵐ y ∂finMark x, y.1 = x := by
  have hm : MeasurableSet {y : FiniteMarked | y.1 = x} :=
    measurable_base (measurableSet_singleton x)
  exact (ae_map_iff (measurable_mk x).aemeasurable hm).2 (ae_of_all _ fun _ => rfl)

/-- A set of marked maps which depends on the map, the loop and the side only is measurable. -/
theorem measurableSet_discrete {S : Set FiniteMarked}
    (h : ∀ n (c : ST1.F n) (p p' : ST1.MarkTriple (ST1.representative c).1.val)
      (i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) (s : Bool),
      (⟨⟨n, c, p⟩, (i, s)⟩ : FiniteMarked) ∈ S → (⟨⟨n, c, p'⟩, (i, s)⟩ : FiniteMarked) ∈ S) :
    MeasurableSet S := by
  let D := (Σ n : ℕ+, ST1.F n) × ℕ × Bool × Bool × Bool
  let π : FiniteMarked → D := fun y => (⟨y.1.1, y.1.2.1⟩, (finCode y).2)
  have hc : Countable (Σ n : ℕ+, ST1.F n) := inferInstance
  have hπ (d : D) : MeasurableSet (π ⁻¹' {d}) := by
    have h1 : MeasurableSet {x : FiniteSample | (⟨x.1, x.2.1⟩ : Σ n : ℕ+, ST1.F n) = d.1} := by
      refine Measurable.setOf (p := fun x : FiniteSample => (⟨x.1, x.2.1⟩ : Σ n : ℕ+, ST1.F n) = d.1) ?_
      apply P191.measurable_sigma_out
      intro n
      apply P191.measurable_sigma_out
      intro c
      exact measurable_const (a := (⟨n, c⟩ : Σ n : ℕ+, ST1.F n) = d.1)
    have h2 : π ⁻¹' {d} = (Sigma.fst ⁻¹' {x : FiniteSample | (⟨x.1, x.2.1⟩ : Σ n : ℕ+, ST1.F n) = d.1}) ∩
        (fun y => (finCode y).2) ⁻¹' {d.2} := by
      ext y
      exact Prod.ext_iff
    rw [h2]
    exact (measurable_base h1).inter
      ((measurable_snd.comp measurable_finCode) (measurableSet_singleton _))
  have e : S = ⋃ d ∈ π '' S, π ⁻¹' {d} := by
    ext y
    simp only [mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop, exists_eq_right']
    refine ⟨fun hy => ⟨y, hy, rfl⟩, ?_⟩
    rintro ⟨y', hy', he⟩
    obtain ⟨⟨n, c, p⟩, i, s⟩ := y
    obtain ⟨⟨n', c', p'⟩, i', s'⟩ := y'
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only [π, Sigma.mk.injEq] at e1
    obtain ⟨rfl, e1⟩ := e1
    obtain rfl := eq_of_heq e1
    simp only [π, finCode, Prod.mk.injEq] at e2
    obtain ⟨a1, a2, a3, rfl⟩ := e2
    have hi : i' = i := by
      have : i'.out = i.out := Prod.ext (Prod.ext (Fin.ext a1) a2) a3
      rw [← i'.out_eq, ← i.out_eq, this]
    subst hi
    exact h _ _ _ _ _ _ hy'
  rw [e]
  exact MeasurableSet.biUnion (to_countable _) fun d _ => hπ d

/-- Marks with perimeter in the window and both side areas above the cutoff. -/
def finSet (a b δ : ℝ) : Set FiniteMarked :=
  {y | a ≤ colourDegree y.1 y.2.2 y.2.1 / S03.B y.1.1 ∧
    colourDegree y.1 y.2.2 y.2.1 / S03.B y.1.1 ≤ b ∧ BothSides y.1 y.2.1 δ}

def finWindow (a b : ℝ) : Set FiniteMarked :=
  {x | a ≤ markedDegree x / S03.B x.1.1 ∧ markedDegree x / S03.B x.1.1 ≤ b}

theorem measurableSet_finSet (a b δ : ℝ) : MeasurableSet (finSet a b δ) :=
  measurableSet_discrete fun _ _ _ _ _ _ h => h

theorem measurableSet_finWindow (a b : ℝ) : MeasurableSet (finWindow a b) :=
  measurableSet_discrete fun _ _ _ _ _ _ h => h

theorem finSet_subset (a b δ : ℝ) : finSet a b δ ⊆ finWindow a b := fun _ h => ⟨h.1, h.2.1⟩

/-- Half a mark for each colour. -/
theorem finMark_finSet (x : FiniteSample) (a b δ : ℝ) : finMark x (finSet a b δ) =
    2⁻¹ * ((finLoops x a b δ false).ncard : ℝ≥0∞) + 2⁻¹ * ((finLoops x a b δ true).ncard : ℝ≥0∞) := by
  have hS := measurable_mk x (measurableSet_finSet a b δ)
  have hc (T : Set (SourceLoop x)) : (∑ i : SourceLoop x, Measure.dirac i) T = (T.ncard : ℝ≥0∞) := by
    have hT : MeasurableSet T := MeasurableSpace.measurableSet_top
    have e : T = ((Finset.univ.filter (· ∈ T) : Finset (SourceLoop x)) : Set (SourceLoop x)) := by
      ext i; simp
    rw [Measure.finsetSum_apply]
    simp only [Measure.dirac_apply' _ hT, indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
    conv_rhs => rw [e, Set.ncard_coe_finset]
  rw [finMark, Measure.map_apply (measurable_mk x) (measurableSet_finSet a b δ),
    Measure.prod_apply_symm hS, P170.fairSide_lintegral, hc, hc]
  rfl

#print axioms finMark_finSet
end CriticalFK.P192
