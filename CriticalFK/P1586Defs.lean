import CriticalFK.P1586Content
import CriticalFK.P589Profiles

/-! P1586: the law of the contents of isolated disks over given fields, and three statements about it. The content of a
disk is read from the point where the route of the parent touched the rim: source and labels of a fresh caller are
fractions counted from there (`I01.callerNode`, `EmbeddedDisk.boundary`). `turned` forgets this point. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1586
open I01 P701 P1432

/-- Null sets of a composed measure. -/
theorem compProd_null_iff {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} [SFinite μ]
    {κ : Kernel A B} [IsSFiniteKernel κ] {S : Set (A × B)} (hS : MeasurableSet S) :
    (μ ⊗ₘ κ) S = 0 ↔ ∀ᵐ a ∂μ, κ a (Prod.mk a ⁻¹' S) = 0 := by
  rw [Measure.compProd_apply hS, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)]
  rfl

variable {Ω : Type} [MeasurableSpace Ω]

/-- Law of both fields and the content of an isolated disk around K in U: the sum over all such disks of the input. -/
def contentLaw (x : RawSurfaceData Ω) (K : Set ℂ) (U : Window) : Measure (Fields × Content) :=
  Measure.sum fun a : S12.Address => ((fieldInputLaw .marks x).restrict {v | DiskAround K U v.1 a}).map
    fun v => (inputFields .marks v,content v.1 a)

/-- A whole wall around K in U. -/
def HasWall (K : Set ℂ) (U : Window) (F : Fields) : Prop := ∃ wall side, S16.WholeWallAround F K U wall side

/-- The content of an isolated disk can be drawn from the fields on U alone: every law κ(fields on U) is dominated by the
law of the contents of the isolated disks of the inputs over these fields, and it is not zero if there is a wall. -/
def LocalContents : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∃ κ : Kernel (S15.LocalPair U) Content, IsFiniteKernel κ ∧
      (∀ᵐ F ∂fieldsLaw x, HasWall K U F → κ (S16.localFields U F) ≠ 0) ∧
      fieldsLaw x ⊗ₘ κ.comap (S16.localFields U) (P589.localFields_measurable U) ≪ contentLaw x K U

/-- The first node, with its labels counted from the source; the order of the labels is dropped. -/
def turnNode (p : S12.PrimaryNode) : S12.PrimaryNode :=
  (p.1,p.2.1,p.2.2.1,0,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1,
    fun i => (p.2.2.2.2.2.2.2.1 i).map id fun y => if 0 ≤ y ∧ y < 1 then Int.fract (y - P598.sourceOf p) else y,
    fun _ => .inl ())

/-- The content of a disk without the point where the route of the parent touched the rim. -/
def turned (c : Content) : Content := (Function.update c.1 [] ((c.1 []).map id turnNode),c.2)

theorem turnNode_measurable : Measurable turnNode := by
  have h (i : ℕ) : Measurable fun p : S12.PrimaryNode => ((p.2.2.2.2.2.2.2.1 i).map id fun y =>
      if 0 ≤ y ∧ y < 1 then Int.fract (y - P598.sourceOf p) else y : Unit ⊕ ℝ) := by
    have hg : Measurable fun q : ℝ × (Unit ⊕ ℝ) => (q.2.map id fun y =>
        if 0 ≤ y ∧ y < 1 then Int.fract (y - q.1) else y : Unit ⊕ ℝ) := by
      rw [← (MeasurableEquiv.prodSumDistrib ℝ Unit ℝ).symm.measurable_comp_iff]
      have hl : Measurable fun _ : ℝ × Unit => (Sum.inl () : Unit ⊕ ℝ) := measurable_const
      refine measurable_fun_sum hl (measurable_inr.comp ?_)
      exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const)) (measurable_fract.comp (measurable_snd.sub measurable_fst)) measurable_snd
    exact hg.comp ((by fun_prop : Measurable fun p : S12.PrimaryNode => p.2.2.2.1).prodMk (by fun_prop))
  unfold turnNode
  have h' := measurable_pi_iff.2 h
  fun_prop

theorem turned_measurable : Measurable turned := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun a => ?_) measurable_snd
  by_cases ha : a = []
  · subst ha
    simp only [Function.update_self]
    exact (Measurable.sumMap measurable_id turnNode_measurable).comp (by fun_prop)
  · simp only [Function.update_of_ne ha]
    fun_prop

/-- The turned content can be drawn from the fields on U alone. -/
def InteriorContents : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∃ ι : Kernel (S15.LocalPair U) Content, IsFiniteKernel ι ∧
      (∀ᵐ F ∂fieldsLaw x, HasWall K U F → ι (S16.localFields U F) ≠ 0) ∧
      fieldsLaw x ⊗ₘ ι.comap (S16.localFields U) (P589.localFields_measurable U) ≪
        (contentLaw x K U).map fun r => (r.1,turned r.2)

/-- What the fields on U and the turned content show. -/
def nearRead (U : Window) (r : Fields × Content) : S15.LocalPair U × Content := (S16.localFields U r.1,r.2)

theorem nearRead_measurable (U : Window) : Measurable (nearRead U) :=
  ((P589.localFields_measurable U).comp measurable_fst).prodMk measurable_snd

/-- The point where the route of the parent touched the rim can be drawn, with positive mass, from the fields on U and
the turned content alone. -/
def LocalTouch : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∃ β : Kernel (S15.LocalPair U × Content) Content, IsFiniteKernel β ∧
      (∀ᵐ r ∂(contentLaw x K U).map fun r => (r.1,turned r.2), β (nearRead U r) ≠ 0) ∧
      ((contentLaw x K U).map fun r => (r.1,turned r.2)) ⊗ₘ β.comap (nearRead U) (nearRead_measurable U) ≪
        (contentLaw x K U).map fun r => ((r.1,turned r.2),r.2)

end CriticalFK.P1586
