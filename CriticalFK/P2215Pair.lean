import CriticalFK.P189Length
import CriticalFK.P639Almost
import CriticalFK.P223GoodDisk
import CriticalFK.P1860Nice
import CriticalFK.P192Limit
import CriticalFK.P624Measure

/-! P2215, laws: for almost every critical sphere every loop has a cut pair with two good disks (`paired_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2215
open S08 S09

/-- What holds along g holds for the image law; no measurability of P is needed. -/
theorem push_ae {Z X : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace X] [StandardBorelSpace X] (J : Measure Z) [SFinite J] {g : Z → X}
    (hg : Measurable g) {P : X → Prop} (h : ∀ᵐ z ∂J, P (g z)) : ∀ᵐ x ∂J.map g, P x := by
  obtain ⟨L, -, hL⟩ := P189.borel_version J hg (m := fun _ => (1 : ℝ)) measurable_const (F := fun x => if P x then 1 else 0)
    (h.mono fun z hz => ⟨ite_eq_left hz, one_pos⟩)
  refine hL.mono fun x hx => ?_
  by_contra hc
  have := hx.2
  rw [ite_eq_right hc] at this
  exact lt_irrefl _ this

/-- The loop of x is cut into two good disks. -/
def Paired (x : ST2.State × ST3.Loop) : Prop := ∃ (p : QuantumPair) (b : Bool) (e : Bool → SphereClosureMap), ActualPair 2 (x.1, x.2, b) p e ∧
  P223.GoodDisk p.2.1.1 ∧ P223.GoodDisk p.2.1.2

theorem limit : S04.L4_4_limit := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt

/-- **Every loop is cut into two good disks**, from the first clause of P5.9. -/
theorem paired_ae (h9 : S08.P5_9) : ∀ᵐ z ∂sphereMarkedLaw, ∀ i : ST3.Occurrence z.1.1.2, Paired (z.1.1.1, ST3.occurrenceLoop i) := by
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := h9.1
  have sq := P624.quantumPair_sigmaFinite criticalPalmConstant
  have : IsProbabilityMeasure (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) := inferInstance
  have j2' : J.map (fun r => (r.2.1, r.2.2.2)) = (quantumPairLaw 2 criticalPalmConstant).prod
      (Measure.pi fun _ : Bool => (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) := j2
  have sJ : SigmaFinite J := SigmaFinite.of_map _ j5 (by rw [j2']; infer_instance)
  have good : ∀ᵐ r ∂J, P223.GoodDisk r.2.1.2.1.1 ∧ P223.GoodDisk r.2.1.2.1.2 := by
    refine ae_of_ae_map (p := fun q : QuantumPair × (Bool → ST3.LoopCollection) => P223.GoodDisk q.1.2.1.1 ∧ P223.GoodDisk q.1.2.1.2) j5 ?_
    rw [j2']
    have k : ∀ᵐ p ∂quantumPairLaw 2 criticalPalmConstant, P223.GoodDisk p.2.1.1 ∧ P223.GoodDisk p.2.1.2 :=
      (P639.pair_ae P223.measurable_goodSet fun s _ => P223.goodSet_ae P149.local_chaos limit s).mono
        fun p hp => ⟨P223.goodSet_good hp.1, P223.goodSet_good hp.2⟩
    exact Measure.quasiMeasurePreserving_fst.ae k
  have := P189.record_standard
  have := P189.state_standard
  have : PolishSpace ST3.Loop := ST3.loop_polish
  have h1 : ∀ᵐ x ∂J.map (fun r : CutRecord => P189.forget r.1), Paired x :=
    push_ae J (P189.measurable_forget.comp measurable_fst) ((j3.and good).mono fun r hr => ⟨_, _, _, hr.1.1, hr.2⟩)
  have e : J.map (fun r : CutRecord => P189.forget r.1) = criticalDecoratedPalm.map P189.forget := by
    rw [show criticalDecoratedPalm = J.map Prod.fst from j1.symm, Measure.map_map P189.measurable_forget measurable_fst]; rfl
  rw [e] at h1
  exact P192.marked_of_sample (P := fun y => ∀ i : ST3.Occurrence y.1.2, Paired (y.1.1, ST3.occurrenceLoop i))
    (P189.all_loops (G := Paired) (ae_of_ae_map P189.measurable_forget.aemeasurable h1))

end CriticalFK.P2215
#print axioms CriticalFK.P2215.paired_ae
