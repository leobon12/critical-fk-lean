import CriticalFK.P612CountKernel
import CriticalFK.P613Count
import CriticalFK.P53Selector
import CriticalFK.P602Base
import MoT.S12NA

/-! P793, part 3: Fubini through `CutLaw.base`. The set of the triples (field, loops, loop)
is measurable, so the two null quantifiers may be exchanged. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P793
open ST3 S49

/-- Pairs (field, loop) for which the loop passes through ∞ or has area 0. -/
def Quiet (W : Window) : Set (Fld W × Loop) :=
  {p | S01.criticalChaos p.1 (flat p.2.trace) = 0 ∨ pole ∈ p.2.trace}

theorem measurableSet_quiet (W : Window) : MeasurableSet (Quiet W) := by
  have hT : MeasurableSet {p : ℂ × Loop | pt p.1 ∈ p.2.trace} :=
    P170.measurableSet_trace.preimage
      (measurable_snd.prodMk (OnePoint.continuous_coe.measurable.comp measurable_fst))
  have h1 := MoT.S12N.measurableSet_null W.isOpen (P53.measurable_criticalChaos W)
    (fun h => P53.criticalChaos_localMeasure h) hT
  exact h1.union (P170.measurableSet_trace.preimage (measurable_snd.prodMk measurable_const))

theorem measurable_base {W : Window} {N : Set (LoopCollection × Loop)}
    (hN : Measurable (S49.counting N)) :
    Measurable fun x : Fld W × LoopCollection => (S49.counting N x.2).map (Prod.mk x) := by
  let κ : Kernel (Fld W × LoopCollection) Loop :=
    (P612.countKernel hN).comap Prod.snd measurable_snd
  let η : Kernel (Fld W × LoopCollection) ((Fld W × LoopCollection) × Loop) :=
    (Kernel.deterministic id measurable_id) ×ₖ κ
  have he : (fun x : Fld W × LoopCollection => (S49.counting N x.2).map (Prod.mk x)) = η := by
    funext x
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod, Kernel.comap_apply]
    rfl
  rw [he]
  exact η.measurable

/-- An independent counted loop with a Lebesgue-null trace has area 0. -/
theorem seam_null {J : Measure (Rec deletedPlane)} (H : SphereCut J)
    (hf : ∀ N : Set ℂ, MeasurableSet N → volume N = 0 →
      ∀ᵐ h ∂twoEnded, S41.area 2 h N = 0)
    (hw : ∀ᵐ Γ ∂S49.whole, ∀ i : Occurrence Γ, pole ∉ (occurrenceLoop i).trace →
      volume (flat (occurrenceLoop i).trace) = 0) :
    ∀ᵐ r ∂J, S41.area 2 r.1.1.1 (flat r.1.2.trace) = 0 := by
  let Q : Set ((CField × LoopCollection) × Loop) := {p | (p.1.1, p.2) ∈ Quiet deletedPlane}
  have hQ : MeasurableSet Q :=
    (measurableSet_quiet deletedPlane).preimage (measurable_fst.fst.prodMk measurable_snd)
  have hk := measurable_base (W := deletedPlane) H.count
  have hx : ∀ x : CField × LoopCollection,
      (∀ i : Occurrence x.2, (x.1, occurrenceLoop i) ∈ Quiet deletedPlane) →
      ((S49.counting around x.2).map (Prod.mk x)) Qᶜ = 0 := by
    intro x h
    have hm : MeasurableSet (Prod.mk x ⁻¹' Qᶜ) := measurable_prodMk_left hQ.compl
    rw [Measure.map_apply measurable_prodMk_left hQ.compl]
    refine Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_
    rw [S08.loopCounting, Measure.sum_apply _ hm, ENNReal.tsum_eq_zero]
    intro i
    rw [Measure.dirac_apply' _ hm, indicator_of_notMem]
    exact fun hi => hi (h i)
  have hB : MeasurableSet {x : CField × LoopCollection |
      ((S49.counting around x.2).map (Prod.mk x)) Qᶜ = 0} :=
    ((Measure.measurable_coe hQ.compl).comp hk) (measurableSet_singleton 0)
  have hp : ∀ᵐ x ∂twoEnded.prod S49.whole,
      ((S49.counting around x.2).map (Prod.mk x)) Qᶜ = 0 := by
    refine (Measure.ae_prod_iff_ae_ae hB).2 ((Measure.ae_ae_comm hB).2 ?_)
    filter_upwards [hw] with Γ hΓ
    have : Countable (Occurrence Γ) := occurrence_countable Γ
    have hi : ∀ i : Occurrence Γ, ∀ᵐ h ∂twoEnded,
        (h, occurrenceLoop i) ∈ Quiet deletedPlane := by
      intro i
      by_cases hi : pole ∈ (occurrenceLoop i).trace
      · exact ae_of_all _ fun _ => Or.inr hi
      · have hc : IsClosed (flat (occurrenceLoop i).trace) :=
          (P170.trace_isClosed _).preimage OnePoint.continuous_coe
        filter_upwards [hf _ hc.measurableSet (hΓ i hi)] with h hh
        simp only [S41.area, ite_true] at hh
        exact Or.inl hh
    filter_upwards [ae_all_iff.2 hi] with h hh
    exact hx (h, Γ) hh
  have hb : ∀ᵐ y ∂J.map Prod.fst, y ∈ Q := by
    rw [ae_iff, H.base]
    change (Measure.bind _ _) Qᶜ = 0
    rw [Measure.bind_apply hQ.compl hk.aemeasurable]
    exact (lintegral_congr_ae hp).trans lintegral_zero
  filter_upwards [ae_of_ae_map H.meas.1 hb, H.valid] with r hr hv
  have hpole : pole ∉ r.1.2.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := hv.sub hp
    exact OnePoint.coe_ne_infty z he
  simp only [S41.area, ite_true]
  exact hr.resolve_right hpole

/-- The field of a cut has every almost sure property of the field law. -/
theorem field_ae {J : Measure (Rec deletedPlane)} (H : SphereCut J) {p : CField → Prop}
    (hm : MeasurableSet {h | p h}) (hp : ∀ᵐ h ∂twoEnded, p h) : ∀ᵐ r ∂J, p r.1.1.1 := by
  have hk := measurable_base (W := deletedPlane) H.count
  have hS : MeasurableSet {y : (CField × LoopCollection) × Loop | ¬ p y.1.1} :=
    (hm.preimage measurable_fst.fst).compl
  have hb : ∀ᵐ y ∂J.map Prod.fst, p y.1.1 := by
    rw [ae_iff, H.base, Measure.bind_apply hS hk.aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with x hx
    rw [Measure.map_apply measurable_prodMk_left hS]
    simp [hx]
  exact ae_of_ae_map H.meas.1 hb

#print axioms seam_null
#print axioms field_ae
end CriticalFK.P793
