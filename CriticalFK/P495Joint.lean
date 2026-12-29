import CriticalFK.P495Cut
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! P495: retain the finite marked sample together with its actual cut code. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S09 S48

def cutKernel : Kernel FiniteMarked P191.CutCode where
  toFun x := P191.cutLaw x.1.2.1 x.2.1
  measurable' := P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl

theorem cutKernel_markov (hRing : CriticalFK.S03.U3_ring) : IsMarkovKernel cutKernel :=
  ⟨fun x => cutLaw_probability hRing x.1.2.1 x.2.1⟩

def cutJoint (m : ℕ) : Measure (FiniteMarked × P191.CutCode) :=
  finiteMarkedLaw m ⊗ₘ cutKernel

theorem cutJoint_fst (hRing : CriticalFK.S03.U3_ring) (m : ℕ) :
    (cutJoint m).map Prod.fst = finiteMarkedLaw m := by
  have := cutKernel_markov hRing
  exact Measure.fst_compProd (finiteMarkedLaw m) cutKernel

def cutRead (x : FiniteMarked × P191.CutCode) : P191.CutCode × Bool := (x.2, x.1.2.2)

theorem measurable_cutRead : Measurable cutRead := by
  have hb : Measurable (fun x : FiniteMarked => x.2.2) :=
    P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl
  exact measurable_snd.prodMk (hb.comp measurable_fst)

theorem measurableSet_finiteCut :
    MeasurableSet {x : FiniteMarked × P191.CutCode | FiniteCut x.1 x.2} := by
  have hm : Measurable (fun x : FiniteMarked × P191.CutCode => decide (FiniteCut x.1 x.2)) := by
    apply measurable_from_prod_countable_left
    intro c
    exact P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl
  convert hm (measurableSet_singleton true) using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, decide_eq_true_eq]

theorem cutJoint_actual (hRing : CriticalFK.S03.U3_ring) (m : ℕ) :
    ∀ᵐ x ∂cutJoint m, FiniteCut x.1 x.2 := by
  have := cutKernel_markov hRing
  exact Measure.ae_compProd_of_ae_ae measurableSet_finiteCut
    (ae_of_all _ cutLaw_actual)

/-- The full joint law of the code and the fair side, retaining the original marked sample
on the source of the map. This is the measure form needed for conditional lifting. -/
theorem cutJoint_read (hRing : CriticalFK.S03.U3_ring) (m : ℕ) :
    (cutJoint m).map cutRead = (P191.fillingIntensity (m + 1)).prod S08.fairSide := by
  have := cutKernel_markov hRing
  ext S hS
  rw [Measure.map_apply measurable_cutRead hS]
  change (finiteMarkedLaw m ⊗ₘ cutKernel) (cutRead ⁻¹' S) = _
  rw [Measure.compProd_apply (measurable_cutRead hS), Measure.prod_apply hS]
  let G : P191.CutCode → Bool → ℝ≥0∞ := fun c b => S.indicator 1 (c, b)
  have hleft (x : FiniteMarked) :
      cutKernel x (Prod.mk x ⁻¹' (cutRead ⁻¹' S)) = ∫⁻ c, G c x.2.2 ∂P191.cutLaw x.1.2.1 x.2.1 := by
    symm
    exact lintegral_indicator_one (by exact Measurable.of_discrete hS)
  have hright (c : P191.CutCode) :
      (∫⁻ b, G c b ∂S08.fairSide) = S08.fairSide (Prod.mk c ⁻¹' S) := by
    exact lintegral_indicator_one (measurable_prodMk_left hS)
  simp_rw [hleft]
  rw [P191.marked_cut_law hRing m G]
  exact lintegral_congr hright

#print axioms cutJoint_fst
#print axioms cutJoint_read
#print axioms cutJoint_actual
end CriticalFK.P495
