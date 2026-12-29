import CriticalFK.P1548Defs
import CriticalFK.P598Reduce
import CriticalFK.P1552Copies

/-! P1548: the chart choice of Proposition 7.23 from a reading of SOME good charts of positive mass. This is `P598.chart_choice` with `PartReading` in the place of
`P598.IsReading`; the proof uses only that the charts of G are good. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1548
open I01 P598

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

theorem chart_choice {x : RawSurfaceData Ω} {L : BlockLimits Ω} {U : Window}
    {K W : Set ℂ} [IsProbabilityMeasure (surfaceLaw .marks x)] [IsProbabilityMeasure x.primary.law]
    (h1 : (surfaceLaw .marks x).map Prod.fst = x.primary.law)
    (hφ : AEMeasurable (fieldInput x) (surfaceLaw .marks x)) (κ : Kernel FieldInput Seeds) [IsMarkovKernel κ]
    [IsProbabilityMeasure (fieldInputLaw .marks x)] (hB : NumbersBounded x) {G : Set Marked}
    {f : Marked → BlockData} (hr : PartReading x L K W G f)
    (h0 : ∀ᵐ v ∂fieldInputLaw .marks x, fieldChartKernel G f v ≠ 0)
    (hf : FinitelyMany (fieldInputLaw .marks x ⊗ₘ κ) (localOf .marks U) (below (fieldChartKernel G f).fst)) :
    ∃ D : ChartChoice U, IsMarkovKernel D.library ∧ IsMarkovKernel D.choose ∧
      (∀ᵐ w ∂choiceLaw .marks x κ D, ChoiceSucceeds .marks x K w) ∧ ChoiceNeutral .marks x κ D ∧
      ChoiceFinite .marks x L κ D := by
  have hmk := P599.marks_sfinite
  let J := fieldChartKernel G f
  have hJ : ∀ v B, MeasurableSet B →
      J v B = chartWeight {e | (v.1,e) ∈ G ∧ (f (v.1,e),e) ∈ B} := fun v B hB' =>
    chartKernel_apply hr.1 hr.2.1 v.1 hB'
  have : Nonempty (LocalChartType × MosaicMarks) := by
    obtain ⟨v,hv⟩ := h0.exists
    by_contra hn
    have : IsEmpty (LocalChartType × MosaicMarks) := not_nonempty_iff.1 hn
    refine hv (Measure.measure_univ_eq_zero.1 ?_)
    rw [hJ v _ .univ, eq_empty_of_isEmpty {e | _}, measure_empty]
  let Λ := fieldInputLaw .marks x ⊗ₘ κ
  let D : ChartChoice U := ⟨Library FieldInput BlockData,library (exterior Λ (localOf .marks U)) J.fst,
    choose J⟩
  have i1 : IsMarkovKernel D.library := by change IsMarkovKernel (library _ _); infer_instance
  have i2 : IsMarkovKernel D.choose := by
    change IsMarkovKernel (choose (P := Seeds) J); infer_instance
  have key := choice Λ (localOf_measurable .marks U) J (P599.ae_fst_compProd _ κ h0) hf
  have key' := ae_of_ae_map hφ (Measure.ae_ae_of_ae_compProd key)
  -- neutrality
  have hN : ChoiceNeutral .marks x κ D := by
    refine Measure.AbsolutelyContinuous.mk fun B hB h2 => ?_
    have hm : Measurable fun w : ChoiceSample Ω D.Lib => (w.1.1.1,w.2) := by fun_prop
    rw [Measure.map_apply hm hB]
    have h3 : ∀ᵐ ω ∂x.primary.law, ((Measure.count : Measure LocalChartType).prod mosaicMarkLaw)
        (Prod.mk ω ⁻¹' B) = 0 := by
      rw [Measure.prod_apply hB, lintegral_eq_zero_iff (measurable_measure_prodMk_left hB)] at h2
      exact h2
    have h4 : ∀ᵐ s ∂surfaceLaw .marks x, chartWeight (Prod.mk s.1 ⁻¹' B) = 0 := by
      rw [← h1] at h3
      exact (ae_of_ae_map measurable_fst.aemeasurable h3).mono fun s hs => weight_ac hs
    have h5 := choice_ae κ D hφ (hm hB).compl (by
      filter_upwards [key',h4] with s k1 k2
      filter_upwards [k1] with p k3
      have hB' : MeasurableSet {t : BlockData × (LocalChartType × MosaicMarks) | (s.1,t.2) ∈ B} :=
        (by fun_prop : Measurable fun t : BlockData × (LocalChartType × MosaicMarks) => (s.1,t.2)) hB
      refine k3.1 _ hB' ?_
      rw [hJ _ _ hB']
      exact measure_mono_null (fun e he => he.2) k2)
    exact measure_eq_zero_iff_ae_notMem.2 h5
  -- the realized chart is good and has the sampled block data
  have hφw : ∀ᵐ w ∂choiceLaw .marks x κ D, fieldInput x w.1.1 = hφ.mk _ w.1.1 := by
    obtain ⟨t,ht,hm,h2⟩ := exists_measurable_superset_of_null (ae_iff.1 hφ.ae_eq_mk)
    have := choice_ae κ D hφ (A := {w | w.1.1 ∉ t}) ((by fun_prop : Measurable
      fun w : ChoiceSample Ω D.Lib => w.1.1) hm).compl (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with s hs
      exact ae_of_all _ fun p => ae_of_all _ fun l => ae_of_all _ fun e => hs)
    exact this.mono fun w hw => by_contra fun hn => hw (ht hn)
  let tg : (FieldInput × Seeds) × Library FieldInput BlockData → BlockData := target J.fst
  have htg : Measurable tg := target_measurable J.fst
  let ψ : Ω × S10.WallSample → FieldInput := hφ.mk _
  have hψ : Measurable ψ := hφ.measurable_mk
  let A : Set (ChoiceSample Ω D.Lib) := {w | ((ψ w.1.1).1,w.2) ∈ G ∧
    f ((ψ w.1.1).1,w.2) = tg ((ψ w.1.1,w.1.2.1),w.1.2.2) ∧
    pick J.fst (ψ w.1.1) w.1.2.2.1 < bound J.fst w.1.2.2.1}
  have e1 : Measurable fun w : ChoiceSample Ω D.Lib => ((ψ w.1.1).1,w.2) := by fun_prop
  have e2 : Measurable fun w : ChoiceSample Ω D.Lib => ((ψ w.1.1,w.1.2.1),w.1.2.2) := by fun_prop
  have hcode : ∀ᵐ w ∂choiceLaw .marks x κ D, w ∈ A := by
    have hA : MeasurableSet A := (e1 hr.1).inter ((measurableSet_eq_fun (hr.2.1.comp e1)
      (htg.comp e2)).inter (measurableSet_lt
        ((pick_measurable J.fst).comp ((hψ.comp measurable_fst.fst).prodMk measurable_fst.snd.snd.fst))
        ((bound_measurable J.fst).comp measurable_fst.snd.snd.fst)))
    refine choice_ae κ D hφ hA ?_
    filter_upwards [key',hφ.ae_eq_mk] with s k1 k2
    filter_upwards [k1] with p k3
    let B : Set (BlockData × (LocalChartType × MosaicMarks)) :=
      {t | ((ψ s).1,t.2) ∈ G ∧ f ((ψ s).1,t.2) = t.1}ᶜ
    have m1 : Measurable fun t : BlockData × (LocalChartType × MosaicMarks) => ((ψ s).1,t.2) := by
      fun_prop
    have hBm : MeasurableSet B :=
      ((m1 hr.1).inter (measurableSet_eq_fun (hr.2.1.comp m1) measurable_fst)).compl
    have hB0 : J (fieldInput x s) B = 0 := by
      rw [hJ _ _ hBm]
      refine measure_mono_null (t := ∅) (fun e he => he.2 ?_) measure_empty
      change ((ψ s).1,e) ∈ G ∧ f ((ψ s).1,e) = f ((fieldInput x s).1,e)
      rw [show ψ s = fieldInput x s from k2.symm]
      exact ⟨he.1,rfl⟩
    filter_upwards [k3.1 B hBm hB0,k3.2] with l l1 l2
    filter_upwards [l1] with e e3
    have e4 := not_not.1 e3
    have k2' : ψ s = fieldInput x s := k2.symm
    refine ⟨e4.1,?_,?_⟩
    · rw [e4.2]; change _ = target J.fst ((ψ s,p),l); rw [k2']
    · change pick J.fst (ψ s) l.1 < _
      rw [k2']; exact l2
  have hread := P599.neutral_ae hN (fun q z =>
    ((surfaceInput x z.1,(q,z.2)) ∈ G → Good .marks x K W q z ∧ f (surfaceInput x z.1,(q,z.2)) = blockData .marks x L q z) ∧
    ((∃ bound, z ∈ stableChartEvent x.primary q.1 bound) →
      (x.primary.law.prod mosaicMarkLaw) (⋃ bound, stableChartEvent x.primary q.1 bound) ≠ 0))
    fun q => (hr.2.2 q).and (by
      by_cases hz : (x.primary.law.prod mosaicMarkLaw)
          (⋃ bound, stableChartEvent x.primary q.1 bound) = 0
      · exact (measure_eq_zero_iff_ae_notMem.1 hz).mono fun z hz' h => absurd (mem_iUnion.2 h) hz'
      · exact ae_of_all _ fun _ _ => hz)
  have hall : ∀ᵐ w ∂choiceLaw .marks x κ D, Good .marks x K W w.2.1 (w.1.1.1,w.2.2) ∧
      blockData .marks x L w.2.1 (w.1.1.1,w.2.2) = tg ((fieldInput x w.1.1,w.1.2.1),w.1.2.2) ∧
      pick J.fst (fieldInput x w.1.1) w.1.2.2.1 < bound J.fst w.1.2.2.1 ∧
      (x.primary.law.prod mosaicMarkLaw) (⋃ bound, stableChartEvent x.primary w.2.1.1 bound) ≠ 0 := by
    filter_upwards [hcode,hφw,hread] with w w1 w2 w3
    obtain ⟨a1,a2,a3⟩ := w1
    have w2' : ψ w.1.1 = fieldInput x w.1.1 := w2.symm
    rw [w2'] at a1 a2 a3
    obtain ⟨hg,hd⟩ := w3.1 a1
    exact ⟨hg,hd.symm.trans a2,a3,w3.2 hg.1.2.1⟩
  refine ⟨D,i1,i2,?_,hN,?_⟩
  · exact hall.mono fun w hw => ⟨hw.1.1.1,hw.1.2.1,hw.1.1.2.1,hw.1.1.2.2⟩
  · choose B hB using hB
    refine ⟨fun l => listBound B (bound J.fst l.2.1) l.2.2,
      fun l i => (i.unpair.2,(l.2.2 i.unpair.1).2),?_,fun i => ?_,?_⟩
    · exact (listBound_measurable B).comp
        (((bound_measurable J.fst).comp measurable_snd.fst).prodMk measurable_snd.snd)
    · exact measurable_const.prodMk (((measurable_pi_apply _).comp measurable_snd.snd).snd)
    · refine hall.mono fun w hw => ?_
      obtain ⟨w1,w2,w3,w4⟩ := hw
      let k := pick J.fst (fieldInput x w.1.1) w.1.2.2.1
      have hs : blockData .marks x L w.2.1 (w.1.1.1,w.2.2) = w.1.2.2.2 k := w2
      refine ⟨Nat.pair k (localNumber w.2.1),lt_listBound B _ w3 ?_,?_⟩
      · refine hB _ w.2.1 w1.1.1 w4 ?_
        exact congrArg Prod.fst hs
      · simp only [Nat.unpair_pair]
        have h5 : (blockData .marks x L w.2.1 (w.1.1.1,w.2.2)).2 = (w.1.2.2.2 k).2 := by rw [hs]
        exact Prod.ext rfl h5

end Surface

end CriticalFK.P1548
#print axioms CriticalFK.P1548.chart_choice
