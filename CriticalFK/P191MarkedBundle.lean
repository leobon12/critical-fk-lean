import CriticalFK.S09DefsMarked
import CriticalFK.ST1MarkWitness

/-! The counting bundle must retain the measurable structure of the area marks.
The coproduct below ranges only over the countable discrete combinatorics.
It is a reindexing of the original dependent type, not a change of samples. -/
noncomputable section
open Set MeasureTheory
open ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P191

theorem measurable_sigma_in {I : Type*} {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] (i : I) : Measurable (Sigma.mk i : E i → Σ i, E i) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs i

theorem measurable_sigma_out {I : Type*} {E : I → Type*} {F : Type*}
    [∀ i, MeasurableSpace (E i)] [MeasurableSpace F] (f : (Σ i, E i) → F)
    (h : ∀ i, Measurable (fun x => f ⟨i, x⟩)) : Measurable f :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.2 fun i => h i hs

instance loopSpace (n : ℕ+) (c : ST1.F n) :
    MeasurableSpace (ST1.Interface (ST1.representative c).1.val
      (ST1.representative c).2) := ⊤

instance loopSingletons (n : ℕ+) (c : ST1.F n) :
    MeasurableSingletonClass (ST1.Interface (ST1.representative c).1.val
      (ST1.representative c).2) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Countable coproduct of the actual continuous mark spaces with finite loop/side data. -/
abbrev MarkedBundle := Σ n : ℕ+, Σ c : ST1.F n,
  ST1.MarkTriple (ST1.representative c).1.val ×
    ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool

/-- Reindexing only: every original sample, loop and side is retained. -/
def markedEquiv : S09.FiniteMarked ≃ MarkedBundle where
  toFun x := ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The proposed replacement instance, on exactly the original underlying type. -/
@[instance_reducible] def repairedMarkedSpace : MeasurableSpace S09.FiniteMarked :=
  MeasurableSpace.comap markedEquiv inferInstance

def bundleSample (x : MarkedBundle) : S09.FiniteSample := ⟨x.1, x.2.1, x.2.2.1⟩

theorem bundleSample_measurable : Measurable bundleSample := by
  apply measurable_sigma_out
  intro n
  apply measurable_sigma_out
  intro c
  exact (measurable_sigma_in n).comp ((measurable_sigma_in c).comp measurable_fst)

theorem bundleDegree_measurable : Measurable (S09.markedDegree ∘ markedEquiv.symm) := by
  apply measurable_sigma_out
  intro n
  apply measurable_sigma_out
  intro c
  exact (measurable_of_countable (fun p :
    ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool =>
    if p.2 then S03.redPerimeter (ST1.representative c) p.1
    else S03.bluePerimeter (ST1.representative c) p.1)).comp measurable_snd

theorem bundleFillingArea_measurable (side : Bool) :
    Measurable (fun x : MarkedBundle => S09.markedFillingArea (markedEquiv.symm x) side) := by
  apply measurable_sigma_out
  intro n
  apply measurable_sigma_out
  intro c
  exact (measurable_of_countable (fun p :
    ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool =>
    S09.markedFillingArea ⟨⟨n, c, ST1.cornerMarks _⟩, p⟩ side)).comp measurable_snd

def insertLoop (x : S09.FiniteSample) (p : S09.SourceLoop x × Bool) : MarkedBundle :=
  ⟨x.1, x.2.1, x.2.2, p⟩

theorem insertLoop_measurable (x : S09.FiniteSample) : Measurable (insertLoop x) := by
  exact (measurable_sigma_in x.1).comp
    ((measurable_sigma_in x.2.1).comp measurable_prodMk_left)

def bundleKernel (x : S09.FiniteSample) : Measure MarkedBundle :=
  ((∑ i : S09.SourceLoop x, Measure.dirac i).prod S08.fairSide).map (insertLoop x)

instance fairSide_probability : IsProbabilityMeasure S08.fairSide :=
  ⟨by simpa [S08.fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)⟩

/-- The repaired counting operation is a genuinely measurable kernel. -/
theorem bundleKernel_measurable : Measurable bundleKernel := by
  apply measurable_sigma_out
  intro n
  apply measurable_sigma_out
  intro c
  let E := ST1.MarkTriple (ST1.representative c).1.val
  let L := ST1.Interface (ST1.representative c).1.val (ST1.representative c).2
  let ν : Measure (L × Bool) := (∑ i : L, Measure.dirac i).prod S08.fairSide
  let κ : Kernel E (E × (L × Bool)) :=
    (Kernel.deterministic id measurable_id) ×ₖ (Kernel.const E ν)
  let f : E × (L × Bool) → MarkedBundle := fun p => ⟨n, c, p⟩
  have hf : Measurable f := (measurable_sigma_in n).comp (measurable_sigma_in c)
  convert (κ.map f).measurable using 1
  funext p
  rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

/-- The instance of the statement files: it reads a representative slot of the loop. The
reindexing onto it from the countable coproduct is measurable. -/
theorem symm_measurable : Measurable markedEquiv.symm := by
  rw [measurable_iff_comap_le, S09.finiteMarkedMeasurable, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  apply measurable_sigma_out
  intro n
  apply measurable_sigma_out
  intro c
  have h1 : Measurable (fun p : ST1.MarkTriple (ST1.representative c).1.val ×
      ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool =>
      (⟨n, c, p.1⟩ : S09.FiniteSample)) :=
    (measurable_sigma_in n).comp ((measurable_sigma_in c).comp measurable_fst)
  exact h1.prodMk ((measurable_of_countable (fun p :
    ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool =>
      (p.1.out.1.1.val, p.1.out.1.2, p.1.out.2, p.2))).comp measurable_snd)

/-- The discrete part of a marked sample: size, class, slot of the loop, side. -/
def discreteCode (x : S09.FiniteMarked) : (Σ n : ℕ+, ST1.F n) × ℕ × Bool × Bool × Bool :=
  (⟨x.1.1, x.1.2.1⟩, x.2.1.out.1.1.val, x.2.1.out.1.2, x.2.1.out.2, x.2.2)

theorem discreteCode_measurable : Measurable discreteCode := by
  have h0 : Measurable (fun x : S09.FiniteMarked =>
      (x.1, x.2.1.out.1.1.val, x.2.1.out.1.2, x.2.1.out.2, x.2.2)) := comap_measurable _
  have h1 : Measurable (fun x : S09.FiniteSample => (⟨x.1, x.2.1⟩ : Σ n : ℕ+, ST1.F n)) := by
    apply measurable_sigma_out
    intro n
    apply measurable_sigma_out
    intro c
    exact (measurable_const : Measurable
      fun _ : ST1.MarkTriple (ST1.representative c).1.val => (⟨n, c⟩ : Σ n : ℕ+, ST1.F n))
  exact (h1.comp (measurable_fst.comp h0)).prodMk (measurable_snd.comp h0)

instance classes_singletons : MeasurableSingletonClass (Σ n : ℕ+, ST1.F n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_iInf.2 fun _ => MeasurableSpace.measurableSet_top⟩

/-- A readout which only uses the discrete part is measurable. -/
theorem measurable_of_code {Z : Type*} [MeasurableSpace Z] [Nonempty Z] (f : S09.FiniteMarked → Z)
    (h : ∀ (n : ℕ+) (c : ST1.F n) (m m' : ST1.MarkTriple (ST1.representative c).1.val)
      (i : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2) (b : Bool),
      f ⟨⟨n, c, m⟩, i, b⟩ = f ⟨⟨n, c, m'⟩, i, b⟩) : Measurable f := by
  have hf : Function.FactorsThrough f discreteCode := by
    rintro ⟨⟨n, c, m⟩, i, b⟩ ⟨⟨n', c', m'⟩, i', b'⟩ e
    simp only [discreteCode, Prod.mk.injEq, Sigma.mk.injEq] at e
    obtain ⟨⟨rfl, hc⟩, e1, e2, e3, rfl⟩ := e
    obtain rfl := eq_of_heq hc
    have hi : i = i' := by
      rw [← i.out_eq, ← i'.out_eq]
      exact congrArg _ (Prod.ext (Prod.ext (Fin.ext e1) e2) e3)
    subst hi
    exact h _ _ _ _ _ _
  rw [← hf.extend_comp (fun _ => Classical.arbitrary Z)]
  exact (measurable_of_countable _).comp discreteCode_measurable

theorem markedDegree_measurable : Measurable S09.markedDegree :=
  measurable_of_code _ fun _ _ _ _ _ _ => rfl

theorem markedFillingArea_measurable (side : Bool) :
    Measurable (fun x => S09.markedFillingArea x side) :=
  measurable_of_code _ fun _ _ _ _ _ _ => rfl

/-- The kernel in the definition of `finiteMarkedLaw`. -/
theorem countingKernel_measurable : Measurable (fun x : S09.FiniteSample =>
    ((∑ i : S09.SourceLoop x, Measure.dirac i).prod S08.fairSide).map (Sigma.mk x)) := by
  have h : (fun x : S09.FiniteSample =>
      ((∑ i : S09.SourceLoop x, Measure.dirac i).prod S08.fairSide).map (Sigma.mk x)) =
      fun x => (bundleKernel x).map markedEquiv.symm := by
    funext x
    rw [bundleKernel, Measure.map_map symm_measurable (insertLoop_measurable x)]
    rfl
  rw [h]
  exact (Measure.measurable_map _ symm_measurable).comp bundleKernel_measurable

#print axioms markedDegree_measurable
#print axioms markedFillingArea_measurable
#print axioms countingKernel_measurable
end CriticalFK.P191
