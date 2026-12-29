import CriticalFK.P227PoolKernel
import CriticalFK.P227Measurable
import CriticalFK.P227Density
import CriticalFK.S11DefsExperiment

/-! One caller of one copy: null events of the pair (base, ends of the caller),
and the density of the sampled targets in each set which is read from the base. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

/-- The boundary measure of a normalized disk. -/
def rim (q : QuantumChart) : Measure ℂ := q.disk.2.2

theorem measurable_disk : Measurable QuantumChart.disk :=
  (comap_measurable (fun q : QuantumChart => (q.disk, q.chart))).fst

theorem measurable_rim : Measurable rim :=
  measurable_subtype_coe.comp measurable_disk.snd.snd

theorem callerEndpointLaw_eq (b : ComparisonBase) (s n : ℕ) :
    callerEndpointLaw b s n = endpointLaw 0 (rim (b.quantum s n)) := rfl

/-- **Null events of one caller.** -/
theorem ae_caller {P : Measure ComparisonBase} {Q : Measure ComparisonSample}
    (hQ : FreshEndpointCoupling P Q) (s n : ℕ) {N : Set (ComparisonBase × CallerEndpoints)}
    (hN : MeasurableSet N)
    (h : ∀ᵐ b ∂P, ∀ᵐ e ∂endpointLaw 0 (rim (b.quantum s n)), (b, e) ∉ N) :
    ∀ᵐ w ∂Q, (w.1, w.2 s n) ∉ N := by
  let κ : ComparisonBase → Measure (ℕ → CallerEndpoints) := fun b =>
    Measure.infinitePi (callerEndpointLaw b s)
  have hκ : Measurable κ := by
    refine measurable_infinitePi (ν := fun k b => callerEndpointLaw b s k) (fun k => ?_)
      fun k b => endpointLaw_prob 0 _
    exact measurable_endpointLaw 0 (measurable_rim.comp (measurable_quantum s k))
  have hκp : ∀ b, IsProbabilityMeasure (κ b) := fun b => by
    have : ∀ k, IsProbabilityMeasure (callerEndpointLaw b s k) := fun k => endpointLaw_prob 0 _
    show IsProbabilityMeasure (Measure.infinitePi _); infer_instance
  let K : Kernel ComparisonBase (ℕ → CallerEndpoints) := ⟨κ, hκ⟩
  have : IsMarkovKernel K := ⟨hκp⟩
  have hg : Measurable fun b => (κ b).map (fun e => (b, e)) := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun b => (κ b).map (fun e => (b, e)) B) = fun b => K b (Prod.mk b ⁻¹' B) :=
      funext fun b => Measure.map_apply measurable_prodMk_left hB
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left hB
  let N' : Set (ComparisonBase × (ℕ → CallerEndpoints)) := {p | (p.1, p.2 n) ∈ N}
  have hN' : MeasurableSet N' :=
    (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)) hN
  have hm : Measurable fun w : ComparisonSample => (w.1, w.2 s) :=
    measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd)
  have h0 : Q.map (fun w => (w.1, w.2 s)) N' = 0 := by
    rw [hQ.2 s, Measure.bind_apply hN' hg.aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h] with b hb
    rw [Measure.map_apply measurable_prodMk_left hN']
    have hev : (κ b).map (fun e => e n) = endpointLaw 0 (rim (b.quantum s n)) := by
      have : ∀ k, IsProbabilityMeasure (callerEndpointLaw b s k) := fun k => endpointLaw_prob 0 _
      exact Measure.infinitePi_map_eval _ n
    rw [← hev] at hb
    exact measure_eq_zero_iff_ae_notMem.2
      (ae_of_ae_map (measurable_pi_apply n).aemeasurable hb)
  rw [Measure.map_apply hm hN'] at h0
  exact measure_eq_zero_iff_ae_notMem.1 h0

theorem ae_base {P : Measure ComparisonBase} {Q : Measure ComparisonSample}
    (hQ : FreshEndpointCoupling P Q) {p : ComparisonBase → Prop} (h : ∀ᵐ b ∂P, p b) :
    ∀ᵐ w ∂Q, p w.1 := by
  rw [← hQ.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- Mass which the seed law of the caller gives to O ∩ D, D read from its disk. -/
def seedMass (s n : ℕ) (D : Set (QuantumChart × ℂ)) (O : Set ℂ) (b : ComparisonBase) : ℝ≥0∞ :=
  seedLaw 0 (rim (b.quantum s n)) (O ∩ {z | (b.quantum s n, z) ∈ D})

/-- **The targets of one list are in O ∩ D exactly if the base gives it mass.** Two
lists over one base therefore meet the same basic open parts of D. -/
theorem ae_targets {P : Measure ComparisonBase} {Q : Measure ComparisonSample}
    (hQ : FreshEndpointCoupling P Q) (s n : ℕ) {D : Set (QuantumChart × ℂ)}
    (hD : MeasurableSet D) :
    ∀ᵐ w ∂Q, ∀ O ∈ TopologicalSpace.countableBasis ℂ,
      ((∃ k, (w.2 s n).2 k ∈ O ∧ (w.1.quantum s n, (w.2 s n).2 k) ∈ D) ↔
        seedMass s n D O w.1 ≠ 0) := by
  refine (ae_ball_iff (TopologicalSpace.countable_countableBasis ℂ)).2 fun O hO => ?_
  have hOm : MeasurableSet O :=
    ((TopologicalSpace.isBasis_countableBasis ℂ).isOpen hO).measurableSet
  have hq := measurable_quantum s n
  have hDb : ∀ b : ComparisonBase, MeasurableSet (O ∩ {z | (b.quantum s n, z) ∈ D}) := fun b =>
    hOm.inter (measurable_prodMk_left hD)
  have hr : Measurable (seedMass s n D O) := by
    let K : Kernel ComparisonBase ℂ := ⟨fun b => seedLaw 0 (rim (b.quantum s n)),
      measurable_seedLaw 0 (measurable_rim.comp hq)⟩
    have : IsMarkovKernel K := ⟨fun b => seed_prob 0 _⟩
    exact Kernel.measurable_kernel_prodMk_left (κ := K)
      (t := {p : ComparisonBase × ℂ | p.2 ∈ O ∧ (p.1.quantum s n, p.2) ∈ D})
      ((measurable_snd hOm).inter (((hq.comp measurable_fst).prodMk measurable_snd) hD))
  let H : Set (ComparisonBase × CallerEndpoints) :=
    {p | ∃ k, p.2.2 k ∈ O ∧ (p.1.quantum s n, p.2.2 k) ∈ D}
  have hH : MeasurableSet H := by
    simp only [H, ofPred_exists]
    refine MeasurableSet.iUnion fun k => ?_
    have hk : Measurable fun p : ComparisonBase × CallerEndpoints => p.2.2 k :=
      (measurable_pi_apply k).comp measurable_snd.snd
    exact (hk hOm).inter (((hq.comp measurable_fst).prodMk hk) hD)
  let Z : Set (ComparisonBase × CallerEndpoints) := {p | seedMass s n D O p.1 = 0}
  have hZ : MeasurableSet Z := (hr.comp measurable_fst) (measurableSet_singleton 0)
  have pool : ∀ (b : ComparisonBase) {p : (ℕ → ℂ) → Prop},
      (∀ᵐ y ∂densePoolLaw 0 (rim (b.quantum s n)), p y) →
        ∀ᵐ e ∂endpointLaw 0 (rim (b.quantum s n)), p e.2 := fun b p hp => by
    have : IsProbabilityMeasure (densePoolLaw 0 (rim (b.quantum s n))) := by
      unfold densePoolLaw; infer_instance
    exact Measure.quasiMeasurePreserving_snd.ae hp
  have h1 := ae_caller hQ s n (hZ.inter hH) (ae_of_all _ fun b => by
    by_cases hb : seedMass s n D O b = 0
    · refine (pool b (p := fun y => ∀ k, ¬ (y k ∈ O ∧ (b.quantum s n, y k) ∈ D))
        (ae_all_iff.2 fun k => ?_)).mono fun e he hh => ?_
      · have hev : (densePoolLaw 0 (rim (b.quantum s n))).map (fun y => y k) =
            seedLaw 0 (rim (b.quantum s n)) := Measure.infinitePi_map_eval _ k
        have h2 : ∀ᵐ z ∂seedLaw 0 (rim (b.quantum s n)),
            z ∉ O ∩ {z | (b.quantum s n, z) ∈ D} := measure_eq_zero_iff_ae_notMem.1 hb
        rw [← hev] at h2
        exact ae_of_ae_map (measurable_pi_apply k).aemeasurable h2
      · obtain ⟨k, hk⟩ := hh.2
        exact he k hk
    · exact ae_of_all _ fun e hh => hb hh.1)
  have h2 := ae_caller hQ s n (hZ.compl.inter hH.compl) (ae_of_all _ fun b => by
    by_cases hb : seedMass s n D O b = 0
    · exact ae_of_all _ fun e hh => hh.1 hb
    · exact (pool b (p := fun y => ∃ k, y k ∈ O ∩ {z | (b.quantum s n, z) ∈ D})
        (pool_meets _ (hDb b) hb)).mono fun e he hh => hh.2 he)
  filter_upwards [h1, h2] with w a1 a2
  constructor
  · exact fun hh h0 => a1 ⟨h0, hh⟩
  · exact fun h0 => by_contra fun hh => a2 ⟨h0, hh⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.ae_targets
