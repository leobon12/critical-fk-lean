import CriticalFK.P91Length

/-! P91: marks sampled from the boundary length, for any law of disks whose length measure is a `CircleLength`:
the split is uniform and independent (`split_eq`), prescribed splits, the auxiliary mark, and Tonelli. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace CriticalFK.P91
open CriticalFK.S04

variable {s : ℝ}

/-! ## The set of circle lengths is measurable -/

theorem measurable_atom : Measurable fun p : FiniteMeasure ℂ × ℂ => (p.1 : Measure ℂ) {p.2} := by
  have e : (fun p : FiniteMeasure ℂ × ℂ => (p.1 : Measure ℂ) {p.2}) = fun p => (p.1 : Measure ℂ) univ * lenKer p.1 {p.2} :=
    funext fun p => len_smul _ _
  rw [e]
  refine (measurable_mass.comp measurable_fst).mul ?_
  have hs : MeasurableSet {p : (FiniteMeasure ℂ × ℂ) × ℂ | p.2 = p.1.2} := measurableSet_eq_fun measurable_snd measurable_fst.snd
  exact Kernel.measurable_kernel_prodMk_left (κ := lenKer.comap (Prod.fst : FiniteMeasure ℂ × ℂ → FiniteMeasure ℂ) measurable_fst) hs

theorem noAtom_iff (ν : FiniteMeasure ℂ) : (∀ z, (ν : Measure ℂ) {z} = 0) ↔ ∫⁻ z, (ν : Measure ℂ) {z} ∂lenKer ν = 0 := by
  refine ⟨fun h => by simp [h], fun h z => ?_⟩
  by_contra h0
  have h1 : (ν : Measure ℂ) {z} * lenKer ν {z} ≤ ∫⁻ z, (ν : Measure ℂ) {z} ∂lenKer ν := by
    rw [← lintegral_singleton (fun z => (ν : Measure ℂ) {z}) z]
    exact setLIntegral_le_lintegral _ _
  rw [h, nonpos_iff_eq_zero, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact h0 h1
  · exact h0 (by rw [len_smul, h1, mul_zero])

theorem measurableSet_circleLength (s : ℝ) : MeasurableSet {ν : FiniteMeasure ℂ | CircleLength ν s} := by
  have hb := TopologicalSpace.isBasis_countableBasis ℂ
  have hm : ∀ B : Set ℂ, MeasurableSet B → Measurable fun ν : FiniteMeasure ℂ => (ν : Measure ℂ) B := fun B hB =>
    (Measure.measurable_coe hB).comp measurable_subtype_coe
  have e : {ν : FiniteMeasure ℂ | CircleLength ν s} = {ν : FiniteMeasure ℂ | (ν : Measure ℂ) boundaryCircleᶜ = 0} ∩
      ({ν : FiniteMeasure ℂ | (ν : Measure ℂ) univ = ENNReal.ofReal s} ∩ ({ν : FiniteMeasure ℂ | ∫⁻ z, (ν : Measure ℂ) {z} ∂lenKer ν = 0} ∩
        ⋂ b ∈ {b ∈ TopologicalSpace.countableBasis ℂ | (b ∩ boundaryCircle).Nonempty}, {ν : FiniteMeasure ℂ | 0 < (ν : Measure ℂ) b})) := by
    ext ν
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, CircleLength, noAtom_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h b hbb => h b (hb.isOpen hbb.1) hbb.2, fun h O hO ⟨z, hz, hzc⟩ => ?_⟩
    obtain ⟨b, hbb, hzb, hbO⟩ := hb.exists_subset_of_mem_open hz hO
    exact (h b ⟨hbb, z, hzb, hzc⟩).trans_le (measure_mono hbO)
  rw [e]
  refine (measurableSet_eq_fun (hm _ measurableSet_circle.compl) measurable_const).inter
    ((measurableSet_eq_fun measurable_mass measurable_const).inter
      ((measurableSet_eq_fun (Measurable.lintegral_kernel_prod_right' measurable_atom) measurable_const).inter
        (MeasurableSet.biInter ((TopologicalSpace.countable_countableBasis ℂ).mono fun b hb => hb.1) fun b hb' =>
          measurableSet_lt measurable_const (hm _ (hb.isOpen hb'.1).measurableSet))))

/-! ## Sampling -/

section Sample
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}

theorem bind_congr {f g : α → Measure β} (h : f =ᵐ[μ] g) : μ.bind f = μ.bind g := by
  unfold Measure.bind; rw [Measure.map_congr h]

theorem measurable_graph (κ : Kernel α β) [IsSFiniteKernel κ] : Measurable fun a => (κ a).map (Prod.mk a) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : (fun a => (κ a).map (Prod.mk a) B) = fun a => κ a (Prod.mk a ⁻¹' B) :=
    funext fun a => Measure.map_apply measurable_prodMk_left hB
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left hB

theorem graph_apply (κ : Kernel α β) [IsSFiniteKernel κ] {B : Set (α × β)} (hB : MeasurableSet B) :
    (μ.bind fun a => (κ a).map (Prod.mk a)) B = ∫⁻ a, κ a (Prod.mk a ⁻¹' B) ∂μ := by
  rw [Measure.bind_apply hB (measurable_graph κ).aemeasurable]
  exact lintegral_congr fun a => Measure.map_apply measurable_prodMk_left hB

theorem graph_prob [IsProbabilityMeasure μ] (κ : Kernel α β) [IsSFiniteKernel κ] (h : ∀ᵐ a ∂μ, κ a univ = 1) :
    IsProbabilityMeasure (μ.bind fun a => (κ a).map (Prod.mk a)) := ⟨by
  rw [graph_apply κ MeasurableSet.univ, lintegral_congr_ae (g := fun _ => 1) (h.mono fun a ha => by simpa using ha)]
  simp⟩

theorem graph_fst (κ : Kernel α β) [IsSFiniteKernel κ] (h : ∀ᵐ a ∂μ, κ a univ = 1) :
    (μ.bind fun a => (κ a).map (Prod.mk a)).map Prod.fst = μ := by
  ext B hB
  rw [Measure.map_apply measurable_fst hB, graph_apply κ (measurable_fst hB), ← lintegral_indicator_one hB]
  refine lintegral_congr_ae (h.mono fun a ha => ?_)
  by_cases haB : a ∈ B
  · have : Prod.mk a ⁻¹' (Prod.fst ⁻¹' B : Set (α × β)) = univ := eq_univ_of_forall fun _ => haB
    simp only [this, ha, indicator_of_mem haB, Pi.one_apply]
  · have : Prod.mk a ⁻¹' (Prod.fst ⁻¹' B : Set (α × β)) = ∅ := eq_empty_of_forall_notMem fun _ => haB
    simp only [this, measure_empty, indicator_of_notMem haB]

theorem ae_graph (κ : Kernel α β) [IsSFiniteKernel κ] {p : α × β → Prop} (hp : MeasurableSet {q | p q})
    (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, p (a, b)) : ∀ᵐ q ∂(μ.bind fun a => (κ a).map (Prod.mk a)), p q := by
  rw [ae_iff]
  show (μ.bind fun a => (κ a).map (Prod.mk a)) {q | p q}ᶜ = 0
  rw [graph_apply κ hp.compl, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hp.compl)]
  exact h

end Sample

/-! ## The marks of a disk -/

/-- The normalized boundary length of a state, along a measurable map to disks. -/
def lenOf {α : Type*} [MeasurableSpace α] (f : α → DiskState) (hf : Measurable f) : Kernel α ℂ :=
  lenKer.comap (fun a => (f a).2.2) hf.snd.snd

instance {α : Type*} [MeasurableSpace α] (f : α → DiskState) (hf : Measurable f) : IsFiniteKernel (lenOf f hf) := by
  unfold lenOf; infer_instance

theorem lenOf_apply {α : Type*} [MeasurableSpace α] (f : α → DiskState) (hf : Measurable f) (a : α) :
    lenOf f hf a = lengthProbability (f a).2.2 := rfl

variable {γ : ℝ}

theorem sampled_eq : sampledRootLaw γ s = (diskLaw γ s).bind fun d => (lenOf id measurable_id d).map (Prod.mk d) := rfl

theorem lenOf_one {α : Type*} [MeasurableSpace α] (hs : 0 < s) (f : α → DiskState) (hf : Measurable f) {a : α}
    (H : CircleLength (f a).2.2 s) : lenOf f hf a univ = 1 := (lengthProbability_prob hs H).measure_univ

theorem sampled_good (_ : 0 < s) (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) :
    ∀ᵐ p ∂sampledRootLaw γ s, CircleLength p.1.2.2 s ∧ p.2 ∈ boundaryCircle := by
  rw [sampled_eq]
  refine ae_graph _ (((measurableSet_circleLength s).preimage measurable_fst.snd.snd).inter
    (measurableSet_circle.preimage measurable_snd)) (H.mono fun d hd => ?_)
  filter_upwards [lengthProbability_circle hd] with z hz
  exact ⟨hd, hz⟩

theorem sampled_prob [hL : IsProbabilityMeasure (diskLaw γ s)] (hs : 0 < s) (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) : IsProbabilityMeasure (sampledRootLaw γ s) := by
  rw [sampled_eq]
  exact graph_prob _ (H.mono fun d hd => lenOf_one hs id measurable_id hd)

/-- **The relative length of the first arc is uniform and independent of the once marked disk.** -/
theorem split_eq (hs : 0 < s) (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) :
    splitLaw γ s = (sampledRootLaw γ s).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [Measure.prod_def]
  refine bind_congr ((sampled_good hs H).mono fun p hp => ?_)
  show (lengthProbability p.1.2.2).map (fun y => (p, lengthTurn p.1.2.2 p.2 y)) = (volume.restrict (Ioo (0 : ℝ) 1)).map (Prod.mk p)
  have hm : Measurable (lengthTurn (p.1.2.2 : Measure ℂ) p.2) := by
    have e : lengthTurn (p.1.2.2 : Measure ℂ) p.2 = cdf p.1.2.2 s p.2 ∘ turn p.2 := funext fun y => coord_eq hs hp.1 p.2 y
    rw [e]; exact (cdf_cont hs hp.1 hp.2).measurable.comp (measurable_turn_right _)
  rw [← map_coord hs hp.1 hp.2, Measure.map_map measurable_prodMk_left hm]
  rfl

theorem measurable_mark (t : ℝ) : Measurable fun p : RootedState => (p, boundaryLabel p.1.2.2 p.2 t) :=
  measurable_id.prodMk (measurable_label.comp (measurable_fst.snd.snd.prodMk (measurable_snd.prodMk measurable_const)))

theorem prescribed_fst (t : ℝ) : (prescribedTargetLaw γ s t).map Prod.fst = sampledRootLaw γ s := by
  rw [prescribedTargetLaw, Measure.map_map measurable_fst (measurable_mark t)]
  exact Measure.map_id

theorem auxiliary_fst (hs : 0 < s) (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) (t : ℝ) :
    (auxiliaryMarkLaw γ s t).map Prod.fst = prescribedTargetLaw γ s t := by
  refine graph_fst (lenOf (fun p : RootedState × ℂ => p.1.1) measurable_fst.fst) ?_
  have hm := (measurableSet_circleLength s).preimage (measurable_fst.fst.snd.snd : Measurable fun p : RootedState × ℂ => p.1.1.2.2)
  have h1 : ∀ᵐ p ∂prescribedTargetLaw γ s t, CircleLength p.1.1.2.2 s :=
    (ae_map_iff (measurable_mark t).aemeasurable hm).2 ((sampled_good hs H).mono fun p hp => hp.1)
  exact h1.mono fun p hp => lenOf_one hs _ _ hp

/-- **Prescribed splits**: the twice marked law is the mixture over the relative length. -/
theorem tonelli [hL : IsProbabilityMeasure (diskLaw γ s)] (hs : 0 < s) (H : ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s) :
    (sampledRootLaw γ s).bind (fun p => (lengthProbability p.1.2.2).map (fun y => (p, y))) =
      (volume.restrict (Ioo (0 : ℝ) 1)).bind (prescribedTargetLaw γ s) := by
  have hp := sampled_prob hs H
  have mF : Measurable fun q : ℝ × RootedState => (q.2, boundaryLabel q.2.1.2.2 q.2.2 q.1) :=
    measurable_snd.prodMk (measurable_label.comp (measurable_snd.fst.snd.snd.prodMk (measurable_snd.snd.prodMk measurable_fst)))
  ext B hB
  have e1 := graph_apply (μ := sampledRootLaw γ s) (lenOf (fun p : RootedState => p.1) measurable_fst) hB
  refine e1.trans ?_
  have e2 : ∀ t, prescribedTargetLaw γ s t B = sampledRootLaw γ s (Prod.mk t ⁻¹' ((fun q : ℝ × RootedState =>
      (q.2, boundaryLabel q.2.1.2.2 q.2.2 q.1)) ⁻¹' B)) := fun t => Measure.map_apply (measurable_mark t) hB
  have mP : Measurable (prescribedTargetLaw γ s) := by
    refine Measure.measurable_of_measurable_coe _ fun C hC => ?_
    have e : (fun t => prescribedTargetLaw γ s t C) = fun t => sampledRootLaw γ s (Prod.mk t ⁻¹' ((fun q : ℝ × RootedState =>
      (q.2, boundaryLabel q.2.1.2.2 q.2.2 q.1)) ⁻¹' C)) := funext fun t => Measure.map_apply (measurable_mark t) hC
    rw [e]
    exact measurable_measure_prodMk_left (mF hC)
  rw [Measure.bind_apply hB mP.aemeasurable]
  simp only [e2]
  rw [← Measure.prod_apply (mF hB), Measure.prod_apply_symm (mF hB)]
  refine lintegral_congr_ae ((sampled_good hs H).mono fun p hp => ?_)
  show lengthProbability p.1.2.2 (Prod.mk p ⁻¹' B) = _
  rw [← map_label hs hp.1 hp.2, Measure.map_apply (label_cont hs hp.1 hp.2).measurable (measurable_prodMk_left hB)]
  rfl

end CriticalFK.P91
