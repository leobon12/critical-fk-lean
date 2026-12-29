import CriticalFK.K13Tests
import CriticalFK.K13Law
import CriticalFK.P705Target
import CriticalFK.P1827Good

/-! P1853. **The signed field J' given what the chart `marks` shows** is drawn by one kernel (`seenKernel`), the same for all surfaces; and J' is a typical
auxiliary field (`P209.Nice`): its walls have different loops. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13 P705
open I01 (MarkedTarget markedTarget fieldCompanionKernel gaugeTarget gaugeMap)
open S10 (AuxiliaryField WallSample auxiliaryLaw preliminaryLaw)

theorem sfin {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ] : SFinite μ := inferInstance

/-- The signed field, given state, loops, central loop with its colour, height. -/
def seenKernel : Kernel MarkedTarget AuxiliaryField := targetKernel.map Prod.fst

theorem seen_target (v : Input) : seen v = markedTarget v.2.1.1 v.2.1.2 := P1602.viewOf_marks v

theorem sphere_distinct {Λ : Measure Input} (h : OnSphere Λ) : ∀ᵐ v ∂Λ, ST2.DistinctMarks v.2.1.1.1.2 :=
  ae_of_ae_map (f := fun v : Input => v.2.1.1) (by fun_prop) (h.ae_le (P192.marked_of_sample distinct_sample))

variable {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data}

/-- **J' given the seen sphere.** -/
theorem field_seen [IsMarkovKernel fieldCompanionKernel] (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    (Λ ⊗ₘ q).map (fun r => (seen r.1,r.2.1.1.1)) = Λ.map seen ⊗ₘ seenKernel := by
  have := hq.markov
  have : IsMarkovKernel seenKernel := Kernel.IsMarkovKernel.map _ measurable_fst
  have : IsFiniteMeasure (Λ.map seen) := Measure.isFiniteMeasure_map Λ seen
  have : SFinite (Λ.map seen) := sfin _
  have mt : Measurable fun p : Sphered × AuxiliaryField => (markedTarget p.1.1 p.1.2,p.2) :=
    (markedTarget_measurable.comp measurable_fst).prodMk measurable_snd
  have mf : Measurable fun r : Input × Data => (r.1.2.1,r.2.1.1.1) := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst
  have e1 : (Λ ⊗ₘ q).map (fun r => (seen r.1,r.2.1.1.1)) = (Λ.bind fieldPair).map fun p => (markedTarget p.1.1 p.1.2,p.2) := by
    have h := hq.field
    change _ = Λ.bind fieldPair at h
    rw [← h, Measure.map_map mt mf]
    exact congrArg (fun f => (Λ ⊗ₘ q).map f) (funext fun r => by rw [seen_target]; rfl)
  rw [e1]
  ext s hs
  rw [Measure.map_apply mt hs, Measure.bind_apply (mt hs) fieldPair_measurable.aemeasurable, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) seen_measurable]
  refine lintegral_congr_ae ((sphere_distinct hΛ).mono fun v hv => ?_)
  have mp : Measurable fun w => K13.paintSample (frame v.2.1.1.1) v.2.1.1 w :=
    (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := v.2.1.1))
  have mw : Measurable fun w => ((v.2.1,(K13.paintSample (frame v.2.1.1.1) v.2.1.1 w).1) : Sphered × AuxiliaryField) := measurable_const.prodMk mp.fst
  dsimp only
  rw [seenKernel, seen_target, Kernel.map_apply' _ measurable_fst _ (measurable_prodMk_left hs), targetKernel_eq hv, paintedKernel_apply]
  unfold fieldPair
  rw [Measure.map_apply mw (mt hs)]
  exact (Measure.map_apply (μ := fieldCompanionKernel (framed v.2.1.1.1)) mp
    (measurable_fst (measurable_prodMk_left (x := markedTarget v.2.1.1 v.2.1.2) hs))).symm

/-- What holds for almost every auxiliary field holds for almost every painted field. -/
theorem painted_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {R : AuxiliaryField → Prop} (hR : ∀ᵐ J ∂auxiliaryLaw, R J) : ∃ N : Set AuxiliaryField, {J | ¬R J} ⊆ N ∧ MeasurableSet N ∧
    ∀ᵐ s ∂S09.sphereMarkedLaw, ∀ᵐ w ∂paintedKernel .marks s, w.1 ∉ N := by
  have hb := (h6.1 false).1
  have hf := P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := hb.1
  have hup := P644.Fair.Sym.image P644.Fair.up hC hb
  have hF := P644.Fair.up.measurable_F
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null
    (ae_iff.1 hR)
  have h1 : ∀ᵐ J ∂auxiliaryLaw, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have a1 : ∀ᵐ w ∂preliminaryLaw false, w.1 ∉ N := by
    rw [← hb.2.1] at h1; exact ae_of_ae_map measurable_fst.aemeasurable h1
  have a2 : ∀ᵐ w ∂preliminaryLaw false, (P644.Fair.up.F w).1 ∉ N := by
    rw [← hup.2.1] at h1
    exact ae_of_ae_map hF.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h1)
  refine ⟨N,hN,hNm,?_⟩
  filter_upwards [P1827.gauge_ae hC .marks (P705.companion_ae hf h6.1 (a1.and a2))] with s hs
  have hp : Measurable (I01.paintSample (gaugeMap .marks s.1) s) :=
    (P589.Colours.paintSample_measurable .marks).comp (f := fun w : WallSample => (s,w)) measurable_prodMk_left
  have h3 : ∀ᵐ w ∂paintedKernel .marks s, w.1 ∉ N := by
    rw [P705.paintedKernel_apply]
    refine (ae_map_iff hp.aemeasurable (measurable_fst hNm.compl)).2 ?_
    filter_upwards [hs] with w ⟨_,b,c⟩
    rw [← P1761.flip_eq] at c
    unfold I01.paintSample
    split_ifs
    exacts [b,c]
  exact h3

theorem field_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) {R : AuxiliaryField → Prop} (hR : ∀ᵐ J ∂auxiliaryLaw, R J) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), R r.2.1.1.1 := by
  have := hq.markov
  have hf := P513.FieldCompanionExtension_of hC h6.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have mf : Measurable fun r : Input × Data => (r.1.2.1,r.2.1.1.1) := measurable_fst.snd.fst.prodMk measurable_snd.fst.fst.fst
  obtain ⟨N,hN,hNm,h⟩ := painted_ae hC h6 hR
  have h1 : ∀ᵐ v ∂Λ, ∀ᵐ w ∂paintedKernel .marks v.2.1.1, w.1 ∉ N := ae_of_ae_map (f := fun v : Input => v.2.1.1) (by fun_prop) (hΛ.ae_le h)
  have mN : MeasurableSet {p : Sphered × AuxiliaryField | p.2 ∈ N} := measurable_snd hNm
  have h2 : (Λ ⊗ₘ q).map (fun r => (r.1.2.1,r.2.1.1.1)) {p : Sphered × AuxiliaryField | p.2 ∈ N} = 0 := by
    have h := hq.field
    change _ = Λ.bind fieldPair at h
    rw [h, Measure.bind_apply mN fieldPair_measurable.aemeasurable, 
      lintegral_eq_zero_iff (f := fun v => fieldPair v {p | p.2 ∈ N}) ((Measure.measurable_coe mN).comp fieldPair_measurable)]
    filter_upwards [h1] with v hv
    have mp : Measurable fun w => K13.paintSample (frame v.2.1.1.1) v.2.1.1 w :=
      (P589.Colours.paintSample_measurable .marks).comp (measurable_prodMk_left (x := v.2.1.1))
    have mw : Measurable fun w => ((v.2.1,(K13.paintSample (frame v.2.1.1.1) v.2.1.1 w).1) : Sphered × AuxiliaryField) := measurable_const.prodMk mp.fst
    rw [paintedKernel_apply] at hv
    have h4 := ae_of_ae_map mp.aemeasurable hv
    change fieldPair v _ = 0
    unfold fieldPair
    rw [Measure.map_apply mw mN]
    exact measure_eq_zero_iff_ae_notMem.2 h4
  have h5 := measure_eq_zero_iff_ae_notMem.1 h2
  exact (ae_of_ae_map mf.aemeasurable h5).mono fun r hr => by by_contra hc; exact hr (hN hc)

theorem field_nice (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), P209.Nice r.2.1.1.1 :=
  field_ae hC h6 (P209.ae_nice P201.U6_1a_new h6.1 h6.2.1 h6.2.2.2.1) hΛ hq

end CriticalFK.P1853
#print axioms CriticalFK.P1853.field_seen
#print axioms CriticalFK.P1853.field_nice
