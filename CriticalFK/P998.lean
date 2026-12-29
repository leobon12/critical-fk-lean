import CriticalFK.P998Mix
import CriticalFK.P998Law

/-! P998: conditional replacement of the actual cut disks by independent disks, for a universally
measurable root-invariant probability kernel (`P932.Gap3`). One measurable version of the kernel
serves both sides; the marks of the mixture are the canonical roots of the disks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P998
open S07

theorem finite_bind {V E : Type} [MeasurableSpace V] [MeasurableSpace E] {Q : Measure V} [IsFiniteMeasure Q]
    {M : V → Measure E} (hM : Measurable M) [∀ v, IsProbabilityMeasure (M v)] : IsFiniteMeasure (Q.bind M) := by
  constructor
  rw [Measure.bind_apply .univ hM.aemeasurable]
  simp only [measure_univ, lintegral_one]
  exact measure_lt_top _ _

/-- One measurable probability kernel which agrees almost everywhere for finitely many finite laws. -/
theorem version {ι W E : Type} [Fintype ι] [MeasurableSpace W] [MeasurableSpace E] (x : E)
    {K : W → Measure E} (hK : ∀ μ : Measure W, IsFiniteMeasure μ → AEMeasurable K μ)
    (hp : ∀ w, IsProbabilityMeasure (K w)) (ν : ι → Measure W) [∀ i, IsFiniteMeasure (ν i)] :
    ∃ L : W → Measure E, Measurable L ∧ (∀ w, IsProbabilityMeasure (L w)) ∧ ∀ i, ∀ᵐ w ∂ν i, K w = L w := by
  have hf : IsFiniteMeasure (∑ i, ν i) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun i _ => measure_lt_top _ _
  have h := hK _ hf
  refine ⟨fun w => fix x (h.mk K w), (measurable_fix x).comp h.measurable_mk, fun w => fix_prob _ _, fun i => ?_⟩
  have hi : ν i ≤ ∑ i, ν i := Finset.single_le_sum (f := ν) (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
  filter_upwards [(Measure.absolutelyContinuous_of_le hi).ae_le h.ae_eq_mk] with w hw
  have := hp w
  rw [← hw, fix_eq]

theorem Gap3_of : P932.Gap3 := by
  intro ht h m K hK hKp hKi z hz c ι _ pick lab hp hl hi hu A hA hneg
  have hJ : ∀ v ∈ A, ∀ i, IsJump v (pick v i) := fun v hv i => (hneg v hv i).1
  have := P474.signed_prob hz c
  have fμ : IsFiniteMeasure (P474.forkInput z c A) := by unfold P474.forkInput; infer_instance
  have fQ : IsFiniteMeasure ((cornerLaw z).restrict A) := by
    rw [← fork_path ht h hz c hA]; infer_instance
  let κ : CornerPath → ι → Measure S05.D := fun v i => fix ((0, 0, 0), 0) (rootLaw pick v i)
  have pκ : ∀ v i, IsProbabilityMeasure (κ v i) := fun v i => fix_prob _ _
  have mκ : ∀ i, Measurable fun v => κ v i := fun i => (measurable_fix _).comp (measurable_rootLaw hp i)
  have pK : ∀ v ∈ A, ∀ i, 0 < |sideJump v (pick v i).2 (pick v i).1| := fun v hv i =>
    abs_pos.2 (hneg v hv i).2.ne
  have eκ : ∀ v ∈ A, ∀ i, κ v i = rootLaw pick v i := fun v hv i => by
    have := P474.disk_prob (pK v hv i)
    have : IsProbabilityMeasure (rootLaw pick v i) := by unfold rootLaw; infer_instance
    exact fix_eq _ _
  have mp : AEMeasurable (P474.inputPath c) (P474.forkInput z c A) := (aem_path ht h hz c).restrict
  have mR : AEMeasurable (cutRoot c pick) (P474.forkInput z c A) := (aem_root ht h hz c hp).restrict
  have hj := joint_law (Q := (cornerLaw z).restrict A) (κ := κ) mp mR mκ fun B hB S hS => by
    rw [rect ht h hz c hp hi hA hJ B hB S hS]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_restrict_mem hA] with v hv
    exact Finset.prod_congr rfl fun i _ => by rw [eκ v hv i]
  -- one measurable version of the kernel
  have mli : ∀ i, Measurable fun v => lab v i := fun i => (measurable_pi_apply i).comp hl
  have mM : ∀ i, Measurable fun v => (κ v i).map (Prod.mk (lab v i)) := fun i => measurable_pair (mli i) (mκ i)
  have pM : ∀ i v, IsProbabilityMeasure ((κ v i).map (Prod.mk (lab v i))) := fun i v =>
    inferInstance
  have fB : ∀ i, IsFiniteMeasure (((cornerLaw z).restrict A).bind fun v => (κ v i).map (Prod.mk (lab v i))) :=
    fun i => finite_bind (mM i)
  obtain ⟨L, mL, pL, hL⟩ := version (fun _ => (0, S05.constantLengths 0)) hK hKp fun i =>
    (P474.forkInput z c A).map (fun w => (lab (P474.inputPath c w) i, cutRoot c pick w i)) +
      ((cornerLaw z).restrict A).bind fun v => (κ v i).map (Prod.mk (lab v i))
  have h1 : ∀ i, ∀ᵐ w ∂P474.forkInput z c A, K (lab (P474.inputPath c w) i, cutRoot c pick w i) =
      L (lab (P474.inputPath c w) i, cutRoot c pick w i) := fun i =>
    ae_of_ae_map (((mli i).comp_aemeasurable mp).prodMk (aemeasurable_pi_iff.1 mR i))
      (ae_add_measure_iff.1 (hL i)).1
  have h2 : ∀ i, ∀ᵐ v ∂(cornerLaw z).restrict A, ∀ᵐ d ∂κ v i, K (lab v i, d) = L (lab v i, d) := fun i =>
    (Measure.ae_ae_of_ae_bind (mM i).aemeasurable (ae_add_measure_iff.1 (hL i)).2).mono fun v hv =>
      ae_of_ae_map measurable_prodMk_left.aemeasurable hv
  calc P932.cutMixture K z c pick lab A
      = (P474.forkInput z c A).bind fun w => (Measure.pi fun i =>
          L (lab (P474.inputPath c w) i, cutRoot c pick w i)).map (Prod.mk (P474.inputPath c w)) := by
        refine Measure.bind_congr_right ?_
        filter_upwards [ae_cut ht h hz c hA hJ, ae_all_iff.2 h1] with w hw hw1
        congr 2
        funext i
        obtain ⟨ch, hc, ho⟩ := hw.2 i
        rw [← hw1 i, cutRoot_some hc]
        have e := P107.root_equiv ho (hKi (lab (P474.inputPath c w) i) (hu _ i))
        rw [e]
        unfold P932.cutKernel
        rw [show jumpComponent (S44.branchInField w.1 c w.2) _ _ = some ch from hc]
    _ = ((cornerLaw z).restrict A).bind fun v => (Measure.pi fun i =>
          (κ v i).bind fun d => L (lab v i, d)).map (Prod.mk v) := mix_eq hj mp mR mκ hl mL
    _ = P932.diskMixture K z pick lab A := by
        refine Measure.bind_congr_right ?_
        filter_upwards [ae_restrict_mem hA, ae_all_iff.2 h2] with v hv hv2
        congr 2
        funext i
        have h3 := hv2 i
        rw [eκ v hv i] at h3 ⊢
        refine (bind_map_ae (g := fun d => L (lab v i, d)) (P107.measurable_root 2).aemeasurable
          (mL.comp measurable_prodMk_left)).trans (Measure.bind_congr_right ?_)
        filter_upwards [ae_of_ae_map (P107.measurable_root 2).aemeasurable h3,
          P157.ok_ae P474.disk_limit (pK v hv i)] with d hd ho
        exact hd.symm.trans (P107.root_equiv ho (hKi (lab v i) (hu _ i)))

end CriticalFK.P998
#print axioms CriticalFK.P998.Gap3_of
