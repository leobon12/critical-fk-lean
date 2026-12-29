import CriticalFK.P51Mixture

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01

theorem measurable_restrict_measure {E : Type} [MeasurableSpace E]
    {K : Set E} (hK : MeasurableSet K) : Measurable (fun μ : Measure E => μ.restrict K) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hK)

theorem measurable_markedAt {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace E] {f : X → Y} (hf : Measurable f)
    {M : X → Measure E} (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1) :
    Measurable (fun x => (M x).map (Prod.mk (f x))) :=
  (measurable_markedKernel hm h1).comp (hf.prodMk measurable_id)

theorem map_bind_reader {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace E] (P : Measure X)
    {f : X → Y} (hf : Measurable f) {M : Y → Measure E} (hm : Measurable M) :
    (P.map f).bind M = P.bind (fun x => M (f x)) := by
  have hmf : Measurable (fun x => M (f x)) := hm.comp hf
  ext A hA
  rw [Measure.bind_apply hA hm.aemeasurable,
    Measure.bind_apply hA hmf.aemeasurable]
  exact lintegral_map (show Measurable (fun y => M y A) from (Measure.measurable_coe hA).comp hm) hf

theorem restricted_sample_law {X Y E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace E] (P : Measure X)
    {f : X → Y} (hf : Measurable f) {M : X → Measure E}
    (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1) (k : ℕ)
    (K : Fin k → Set E) (hK : ∀ i, MeasurableSet (K i)) :
    (((P.bind (sampleKernel k M)).map (fun x => (f x.1, x.2))).restrict
      {x | ∀ i, x.2 i ∈ K i}) =
    P.bind (fun x => (Measure.pi (fun i => (M x).restrict (K i))).map (Prod.mk (f x))) := by
  letI : ∀ x, IsFiniteMeasure (M x) := fun x => ⟨(h1 x).trans_lt ENNReal.one_lt_top⟩
  have hmR : Measurable (fun x => Measure.pi (fun i => (M x).restrict (K i))) :=
    measurable_piMeasures (fun i => (measurable_restrict_measure (hK i)).comp hm)
  have hR1 (x) : Measure.pi (fun i => (M x).restrict (K i)) univ ≤ 1 := by
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun i _ => (by simpa using (measure_mono (subset_univ (K i))).trans (h1 x))
  have hE : MeasurableSet {x : Y × (Fin k → E) | ∀ i, x.2 i ∈ K i} := by
    convert MeasurableSet.iInter (fun i => (hK i).preimage
      ((measurable_pi_apply i).comp measurable_snd)) using 1
    ext x
    simp
  have hmap : Measurable (fun x : X × (Fin k → E) => (f x.1, x.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  ext B hB
  rw [Measure.restrict_apply hB,
    Measure.map_apply hmap (hB.inter hE),
    Measure.bind_apply (hmap (hB.inter hE))
      (measurable_sampleKernel hm h1 k).aemeasurable,
    Measure.bind_apply hB (measurable_markedAt hf hmR hR1).aemeasurable]
  apply lintegral_congr
  intro x
  rw [sampleKernel, Measure.map_apply measurable_prodMk_left
    (hmap (hB.inter hE)),
    ← Measure.restrict_pi_pi, Measure.map_apply measurable_prodMk_left hB,
    Measure.restrict_apply (measurable_prodMk_left hB)]
  congr 1
  ext z
  simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, Set.mem_pi, mem_univ, forall_true_left]

theorem restricted_sample_ac {X Y Z E : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace E]
    (P : Measure X) {f : X → Y} (hf : Measurable f)
    {g : X → Z} (hg : Measurable g) {M : X → Measure E}
    (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1) (k : ℕ)
    (K : Fin k → Set E) (hK : ∀ i, MeasurableSet (K i))
    (N : Fin k → Z → Measure E) (hN : ∀ i, Measurable (N i))
    (hN1 : ∀ i z, N i z univ ≤ 1)
    (hac : ∀ᵐ x ∂P, ∀ i, (M x).restrict (K i) ≪ N i (g x)) :
    (((P.bind (sampleKernel k M)).map (fun x => (f x.1, x.2))).restrict
      {x | ∀ i, x.2 i ∈ K i}) ≪
      (P.map (fun x => (f x, g x))).bind
        (markedKernel (fun z => Measure.pi (fun i => N i z))) := by
  letI : ∀ x, IsFiniteMeasure (M x) := fun x => ⟨(h1 x).trans_lt ENNReal.one_lt_top⟩
  letI : ∀ i z, IsFiniteMeasure (N i z) := fun i z =>
    ⟨(hN1 i z).trans_lt ENNReal.one_lt_top⟩
  have hmR : Measurable (fun x => Measure.pi (fun i => (M x).restrict (K i))) :=
    measurable_piMeasures (fun i => (measurable_restrict_measure (hK i)).comp hm)
  have hR1 (x) : Measure.pi (fun i => (M x).restrict (K i)) univ ≤ 1 := by
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun i _ => (by simpa using (measure_mono (subset_univ (K i))).trans (h1 x))
  have hn := measurable_piMeasures hN
  have hn1 (z) : Measure.pi (fun i => N i z) univ ≤ 1 := by
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun i _ => hN1 i z
  rw [restricted_sample_law P hf hm h1 k K hK,
    map_bind_reader P (hf.prodMk hg) (measurable_markedKernel hn hn1)]
  apply bind_absolutelyContinuous Measure.AbsolutelyContinuous.rfl
    (measurable_markedAt hf hmR hR1)
    ((measurable_markedKernel hn hn1).comp (hf.prodMk hg))
  filter_upwards [hac] with x hx
  exact (MoT.Pf.S01_E2.pi_absolutelyContinuous _ _ hx).map measurable_prodMk_left

end CriticalFK.P51
