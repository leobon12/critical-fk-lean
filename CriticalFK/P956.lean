import CriticalFK.P956Global
import CriticalFK.P842Plan
import CriticalFK.P480Mass
import CriticalFK.F14Measurable

/-! P956: the law of the child inputs of the explicit construction (gap 2 of P842). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956
open I01 S48 P657 P842

theorem tag_measurable {Y : Type*} [MeasurableSpace Y] (F : Word → Measure Y)
    [∀ q, IsProbabilityMeasure (F q)] :
    Measurable fun q : Record => (F (q.1,q.2.1)).map (Prod.mk q) := by
  let κ : ProbabilityTheory.Kernel Record Y :=
    ⟨fun q => F (q.1,q.2.1), (measurable_of_countable F).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))⟩
  have : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun q => (inferInstance : IsProbabilityMeasure (F (q.1,q.2.1)))⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have h : (fun q : Record => (F (q.1,q.2.1)).map (Prod.mk q) S) = fun q => κ q (Prod.mk q ⁻¹' S) := by
    funext q; exact Measure.map_apply measurable_prodMk_left hS
  rw [h]
  exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS

/-- Attach fresh tapes to fillings which are independent given the record. -/
theorem attach (μ : Measure Record) :
    ((μ.bind fun q => (Measure.infinitePi fun i => P480.crit (perimeterAt q i)).map
        (Prod.mk q)).prod tapesLaw).map (fun p => (p.1.1, zipInputs (p.1.2,p.2))) =
      μ.bind fun q => (Measure.infinitePi fun i => fanLaw (perimeterAt q i)).map (Prod.mk q) := by
  have hm1 := tag_measurable (fun W : Word =>
    Measure.infinitePi fun i => P480.crit (perimeterAt (W.1,W.2,0,fun _ => 0) i))
  have hm2 := tag_measurable (fun W : Word =>
    Measure.infinitePi fun i => fanLaw (perimeterAt (W.1,W.2,0,fun _ => 0) i))
  have hm1' : Measurable fun q : Record =>
    (Measure.infinitePi fun i => P480.crit (perimeterAt q i)).map (Prod.mk q) := hm1
  have hm2' : Measurable fun q : Record =>
    (Measure.infinitePi fun i => fanLaw (perimeterAt q i)).map (Prod.mk q) := hm2
  have hΦ : Measurable fun p : (Record × (ℕ → S08.Filling)) × Tapes =>
      (p.1.1, zipInputs (p.1.2,p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk (zipInputs_measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  ext S hS
  have hg := measurable_measure_prodMk_left (ν := tapesLaw) (hΦ hS)
  rw [Measure.map_apply hΦ hS, Measure.prod_apply (hΦ hS),
    Measure.lintegral_bind hm1'.aemeasurable hg.aemeasurable,
    Measure.bind_apply hS hm2'.aemeasurable]
  refine lintegral_congr fun q => ?_
  have hq : MeasurableSet (Prod.mk q ⁻¹' S : Set (ℕ → FanInput)) := measurable_prodMk_left hS
  rw [lintegral_map hg measurable_prodMk_left, Measure.map_apply measurable_prodMk_left hS,
    ← zipInputs_law q, Measure.map_apply zipInputs_measurable hq,
    Measure.prod_apply (zipInputs_measurable hq)]
  rfl

theorem Gap2_of : CriticalFK.P842.Gap2 := by
  intro hgood hl _ win _ k hk w _ hr _ hf hR
  obtain ⟨hfm, hflaw⟩ := hf
  obtain ⟨he, hraw, -⟩ := id hR
  have hct : Measurable fun v : FanInput × Tapes => childTapes w v.1 (rawTapes w v) :=
    (childTapes_measurable w he).comp (measurable_fst.prodMk hraw)
  have hrf := recFill_measurable w hr hfm
  have hj : Measurable fun v : FanInput × Tapes =>
      (recFill w v.1, childTapes w v.1 (rawTapes w v)) := (hrf.comp measurable_fst).prodMk hct
  have hjoint := joint_law w hl (by omega) hR hr hfm
  have : IsProbabilityMeasure ((fanLaw k).map (recFill w)) :=
    (Measure.isProbabilityMeasure_map_iff hrf.aemeasurable).2 inferInstance
  refine ⟨?_, ?_, ?_⟩
  · exact measurable_fst.prodMk (zipInputs_measurable.comp ((hfm.comp measurable_fst).prodMk hct))
  · have hΦ : Measurable fun p : (Record × (ℕ → S08.Filling)) × Tapes =>
        (p.1.1, zipInputs (p.1.2,p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk (zipInputs_measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h1 := congrArg (Measure.map fun p : (Record × (ℕ → S08.Filling)) × Tapes =>
      (p.1.1, zipInputs (p.1.2,p.2))) hjoint
    rw [Measure.map_map hΦ hj] at h1
    refine Eq.trans h1 ?_
    have h2 : (fanLaw k).map (recFill w) = _ := hflaw
    rw [h2]
    exact attach _
  · have h1 := congrArg (Measure.map Prod.snd) hjoint
    rw [Measure.map_map measurable_snd hj, Measure.map_snd_prod, measure_univ, one_smul] at h1
    have h2 := tapes_good hgood
    rw [← h1] at h2
    filter_upwards [ae_of_ae_map (measurable_snd.comp hj).aemeasurable h2] with v hv i
    exact (hv i).1

end CriticalFK.P956

#print axioms CriticalFK.P956.Gap2_of
