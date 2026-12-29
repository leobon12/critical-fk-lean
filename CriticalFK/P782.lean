import CriticalFK.P782Measurable
import CriticalFK.P782Valid
import CriticalFK.P782Null

/-! P782: three fresh area marks carry a measure on valid cut records to a measure on valid
cut records, with the refreshed first marginal and the same pair of disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P782
open ST3 S08

def recordMarks : Kernel CutRecord Marks := palmMarks.comap Prod.fst measurable_fst

instance recordMarks_markov : IsMarkovKernel recordMarks := by
  unfold recordMarks; infer_instance

theorem Gap3_of (hW : CriticalFK.S43.WholePlane) : CriticalFK.P623.Gap3 := by
  intro hr hN hM J hJ hfst hval
  have := P189.record_standard
  have : PolishSpace LoopCollection := collection_polish
  have : PolishSpace Loop := loop_polish
  let Q : Measure (CutRecord × Marks) := J ⊗ₘ recordMarks
  have hQ : Q.map Prod.fst = J := Measure.fst_compProd J recordMarks
  have hsf : SFinite Q := inferInstanceAs (SFinite (J ⊗ₘ recordMarks))
  have lift {p : CutRecord → Prop} (h : ∀ᵐ r ∂J, p r) : ∀ᵐ x ∂Q, p x.1 := by
    rw [← hQ] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hgood : ∀ᵐ x ∂Q, x.1.1.2.2.1.IsSimple ∧
      (ST2.DistinctMarks x.2 ∧ x.2 2 ∉ x.1.1.2.2.1.trace) := by
    have h0 := based_good hW hr hN hM
    rw [← hfst] at h0
    have h := ae_of_ae_map measurable_fst.aemeasurable h0
    refine (lift (p := fun r => r.1.2.2.1.IsSimple) (h.mono fun _ hx => hx.1)).and ?_
    have hm : MeasurableSet {x : CutRecord × Marks |
        ST2.DistinctMarks x.2 ∧ x.2 2 ∉ x.1.1.2.2.1.trace} := by
      have ht : Measurable (fun x : CutRecord × Marks => (x.1.1.2.2.1, x.2 2)) :=
        measurable_fst.fst.snd.snd.fst.prodMk ((measurable_pi_apply 2).comp measurable_snd)
      exact (measurable_snd P49.measurableSet_distinct).inter (ht P170.measurableSet_trace).compl
    exact (Measure.ae_compProd_iff hm).2 (h.mono fun _ hx => hx.2)
  have hvalid : ∀ᵐ x ∂Q, x.1.Valid 2 := lift hval
  refine ⟨Q.map moveRecord, ?_, ?_, ?_⟩
  · refine Measure.ext fun A hA => ?_
    have hA' : MeasurableSet {x : CutRecord × Marks | P623.movedPalm x.1.1 x.2 ∈ A} :=
      (measurable_movedPalm.comp (measurable_fst.fst.prodMk measurable_snd)) hA
    have hk : Measurable (fun x => P623.palmRefresh x A) :=
      (Measure.measurable_coe hA).comp measurable_palmRefresh
    rw [Measure.map_map measurable_fst measurable_moveRecord,
      Measure.map_apply (measurable_fst.comp measurable_moveRecord) hA,
      Measure.bind_apply hA measurable_palmRefresh.aemeasurable, ← hfst,
      lintegral_map hk measurable_fst]
    refine (Measure.compProd_apply hA').trans (lintegral_congr fun r => ?_)
    exact (palmRefresh_apply r.1 hA).symm
  · rw [Measure.map_map P623.measurable_pairRead measurable_moveRecord]
    conv_rhs => rw [← hQ, Measure.map_map P623.measurable_pairRead measurable_fst]
    rfl
  · rcases isEmpty_or_nonempty (CutRecord × Marks) with h0 | h0
    · have h1 : Q = 0 := Measure.eq_zero_of_isEmpty _
      simp [h1]
    · refine MoT.S15O3.ae_map_law measurable_moveRecord.aemeasurable ?_
      filter_upwards [hgood, hvalid] with x hx hv
      exact moved_valid hv hx.1 hx.2.1 hx.2.2

#print axioms Gap3_of
end CriticalFK.P782
