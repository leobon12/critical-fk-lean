import CriticalFK.P891Plan
import CriticalFK.P140Loops
import CriticalFK.P38BoundaryMeas
import CriticalFK.P940Count

/-! Reduction to universal measurability of the loop tests and a countable
occurrence transfer. Neither obligation involves presentation geometry. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P993
open S49 ST3

def loopTest (P : PField → Loop → Prop) (n : ℕ) (a : ℝ) : Set (Core × Loop) :=
  {q | q.2.IsSimple ∧ q.2.trace ⊆ pt '' points pWin ∧ S08.surroundsZero q.2 ∧
    depth q.1.2 q.2 ≤ n ∧ ENNReal.ofReal a ≤ P719.loopArea q.1 q.2 ∧ ¬ P q.1.1 q.2}

/-- First assemble the tests for one specified loop; no occurrence is selected. -/
def LoopRegular : Prop := ∀ P : PField → Loop → Prop,
  (∀ ν : Measure (PField × Loop), SFinite ν →
    NullMeasurableSet {q | P q.1 q.2} ν) →
  ∀ (n : ℕ) (a : ℝ) (μ : Measure (Core × Loop)), SFinite μ →
    NullMeasurableSet (loopTest P n a) μ

/-- Then transfer any universally measurable loop test along the Borel enumerator. -/
def OccurrenceTransfer : Prop := ∀ A : Set (Core × Loop),
  (∀ ν : Measure (Core × Loop), SFinite ν → NullMeasurableSet A ν) →
  ∀ μ : Measure Core, SFinite μ →
    NullMeasurableSet {y | ∃ i : Occurrence y.2, (y, occurrenceLoop i) ∈ A} μ

theorem Gap3_outline (hloop : LoopRegular) (hocc : OccurrenceTransfer) : P891.Gap3 := by
  intro P hP n a b _ _ μ hμ
  have hm : MeasurableSet {y : Core | mass 2 y.1 ≤ ENNReal.ofReal b} :=
    measurableSet_le (P601.measurable_mass.comp measurable_fst) measurable_const
  have ho := hocc (loopTest P n a) (hloop P hP n a) μ hμ
  convert hm.nullMeasurableSet.inter ho using 1
  ext y
  simp only [P719.failure, loopTest, P719.Eligible, mem_inter_iff, mem_ofPred_eq]
  tauto
end CriticalFK.P993

/-! Universal completion measurability of the individual truncated loop tests. -/
namespace CriticalFK.P993
open S49 ST3

local instance : MeasurableSpace ParametrizedLoop := borel ParametrizedLoop
local instance : BorelSpace ParametrizedLoop := ⟨rfl⟩

/-- Simplicity is an analytic condition on the unparametrized loop. -/
theorem simple_null (μ : Measure Loop) [SFinite μ] :
    NullMeasurableSet {L : Loop | L.IsSimple} μ := by
  let : PolishSpace Loop := loop_polish
  have hm : MeasurableSet {q : Loop × ParametrizedLoop |
      loopOf q.2 = q.1 ∧ Function.Injective q.2} :=
    (measurableSet_eq_fun (loopOf_continuous.measurable.comp measurable_snd)
      measurable_fst).inter
        (P38.measurableSet_injective_parametrization.preimage measurable_snd)
  exact S26TR11.null_bad (Q := μ) (f := id) aemeasurable_id hm

/-- A trace lying in the field window is an open condition. -/
theorem measurable_trace_subset :
    MeasurableSet {L : Loop | L.trace ⊆ pt '' points pWin} := by
  have ho : IsOpen (pt '' points pWin) :=
    OnePoint.isOpenMap_coe _ pWin.isOpen
  convert (P170.isOpen_miss ho.isClosed_compl.isCompact).measurableSet using 1
  ext L
  exact disjoint_compl_right_iff_subset.symm

/-- The area kernel is s-finite even on fields outside the support of any law. -/
theorem measurable_loopArea : Measurable fun q : Core × Loop =>
    P719.loopArea q.1 q.2 := by
  have hm : MeasurableSet {q : (Core × Loop) × ℂ | q.2 ∈ inside q.1.2} :=
    (P170.measurableSet_inner.preimage
      (measurable_fst.snd.prodMk (OnePoint.continuous_coe.measurable.comp measurable_snd))).diff
        (measurable_snd (measurableSet_singleton 0))
  exact Kernel.measurable_kernel_prodMk_left
    (κ := (P940.areaKernel pWin).comap (fun q : Core × Loop => q.1.1)
      measurable_fst.fst) hm

theorem loopRegular_of : LoopRegular := by
  intro P hP n a μ hμ
  let : SFinite μ := hμ
  have hs : NullMeasurableSet {q : Core × Loop | q.2.IsSimple} μ :=
    (simple_null (μ.map Prod.snd)).preimage (measurable_snd.quasiMeasurePreserving μ)
  have ht := measurable_trace_subset.preimage (measurable_snd : Measurable (Prod.snd : Core × Loop → Loop))
  have hz := P170.measurableSet_surrounds.preimage
    (measurable_snd : Measurable (Prod.snd : Core × Loop → Loop))
  have hd : MeasurableSet {q : Core × Loop | depth q.1.2 q.2 ≤ n} := by
    have hm : MeasurableSet {q : Core × Loop |
        (depth q.1.2 q.2 : ℝ≥0∞) ≤ (n : ℝ≥0∞)} := measurableSet_le
      (P613.measurable_depth.comp (measurable_fst.snd.prodMk measurable_snd))
      (measurable_const (a := (n : ℝ≥0∞)))
    convert hm using 1
    ext q
    exact (ENat.toENNReal_strictMono.le_iff_le (a := depth q.1.2 q.2)
      (b := (n : ℕ∞))).symm
  have ha := measurableSet_le (measurable_const (a := ENNReal.ofReal a)) measurable_loopArea
  have mr : Measurable (fun q : Core × Loop => (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hp := (hP (μ.map (fun q : Core × Loop => (q.1.1, q.2))) inferInstance).preimage
    (mr.quasiMeasurePreserving μ)
  exact hs.inter (ht.nullMeasurableSet.inter (hz.nullMeasurableSet.inter
    (hd.nullMeasurableSet.inter (ha.nullMeasurableSet.inter hp.compl))))

end CriticalFK.P993
#print axioms CriticalFK.P993.loopRegular_of
/-! Pulling back universally measurable tests along each occupied Borel slot. -/
namespace CriticalFK.P993
open S49 ST3

def optionLoop : Option (NonconstantLoop × ℕ) → Loop
  | none => loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))
  | some p => p.1.val

theorem measurable_optionLoop : Measurable optionLoop := by
  intro B hB
  have hs : MeasurableSet (some '' {p : NonconstantLoop × ℕ | p.1.val ∈ B}) :=
    MeasurableSpace.measurableSet_generateFrom
      (Or.inr ⟨_, hB.preimage (measurable_subtype_coe.comp measurable_fst), rfl⟩)
  have hn : MeasurableSet ({none} : Set (Option (NonconstantLoop × ℕ))) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have he : optionLoop ⁻¹' B = (some '' {p : NonconstantLoop × ℕ | p.1.val ∈ B}) ∪
      ({none} ∩ {o | optionLoop none ∈ B}) := by
    ext o
    cases o <;> simp [optionLoop]
  rw [he]
  exact hs.union (hn.inter (MeasurableSet.const _))

def slotRead (k : ℕ) (y : Core) : Core × Loop :=
  (y, optionLoop (P140.enumerator y.2 k))

theorem measurable_slotRead (k : ℕ) : Measurable (slotRead k) :=
  measurable_id.prodMk (measurable_optionLoop.comp
    (((measurable_pi_apply k).comp P140.enumerator_spec.1).comp measurable_snd))

theorem measurable_slotOccupied (k : ℕ) :
    MeasurableSet {y : Core | P140.enumerator y.2 k ≠ none} := by
  have hn : MeasurableSet ({none} : Set (Option (NonconstantLoop × ℕ))) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  exact (hn.preimage
    (((measurable_pi_apply k).comp P140.enumerator_spec.1).comp measurable_snd)).compl

/-- The occupied guard removes the default reader on empty slots. -/
theorem occurrence_iff (A : Set (Core × Loop)) (y : Core) :
    (∃ i : Occurrence y.2, (y, occurrenceLoop i) ∈ A) ↔
    ∃ k : ℕ, P140.enumerator y.2 k ≠ none ∧ slotRead k y ∈ A := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := (P140.enumerator_spec.2 y.2).1 i.val |>.1 i.property
    refine ⟨k, by rw [hk]; simp, ?_⟩
    simpa only [slotRead, hk, optionLoop, occurrenceLoop] using hi
  · rintro ⟨k, hk, hA⟩
    cases he : P140.enumerator y.2 k with
    | none => exact (hk he).elim
    | some p =>
      have hp := ((P140.enumerator_spec.2 y.2).1 p).2 ⟨k, he⟩
      refine ⟨⟨p, hp⟩, ?_⟩
      simpa only [slotRead, he, optionLoop, occurrenceLoop] using hA

theorem occurrenceTransfer_of : OccurrenceTransfer := by
  intro A hA μ hμ
  let : SFinite μ := hμ
  have hm (k : ℕ) : NullMeasurableSet
      {y : Core | P140.enumerator y.2 k ≠ none ∧ slotRead k y ∈ A} μ :=
    (measurable_slotOccupied k).nullMeasurableSet.inter
      ((hA (μ.map (slotRead k)) inferInstance).preimage
        ((measurable_slotRead k).quasiMeasurePreserving μ))
  convert NullMeasurableSet.iUnion hm using 1
  ext y
  simp only [mem_iUnion, mem_ofPred_eq]
  exact occurrence_iff A y

theorem Gap3_of : CriticalFK.P891.Gap3 :=
  Gap3_outline loopRegular_of occurrenceTransfer_of

end CriticalFK.P993
#print axioms CriticalFK.P993.Gap3_of
