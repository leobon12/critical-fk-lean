import CriticalFK.P46FiniteProducts

/-! Attaching iid locations commutes with measurable changes of coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P46
open S01

theorem sampleLaw_functor_subprob {X Y E F : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure X) (A : X → Measure E) (B : Y → Measure F)
    (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ x, A x Set.univ ≤ 1) (hb : ∀ y, B y Set.univ ≤ 1)
    (f : X → Y) (hf : Measurable f) (g : X → E → F)
    (hg : Measurable (fun xe : X × E => g xe.1 xe.2))
    (he : ∀ x, B (f x) = (A x).map (g x)) (k : ℕ) :
    (P.bind (sampleKernel k A)).map (fun xp => (f xp.1, fun i => g xp.1 (xp.2 i))) =
      (P.map f).bind (sampleKernel k B) := by
  letI (x : X) : IsFiniteMeasure (A x) := ⟨(ha x).trans_lt ENNReal.one_lt_top⟩
  letI (y : Y) : IsFiniteMeasure (B y) := ⟨(hb y).trans_lt ENNReal.one_lt_top⟩
  have hKA := P51.measurable_sampleKernel hA ha k
  have hKB := P51.measurable_sampleKernel hB hb k
  have hm : Measurable (fun xp : X × (Fin k → E) =>
      (f xp.1, fun i => g xp.1 (xp.2 i))) :=
    (hf.comp measurable_fst).prodMk (Measurable.of_eval fun i =>
      hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  rw [map_bind_measurable P _ hKA.aemeasurable _ hm,
    bind_map_measurable P f hf.aemeasurable _ hKB]
  congr 1
  funext x
  unfold sampleKernel
  rw [Measure.map_map hm measurable_prodMk_left, he x,
    ← iidSamples_map (A x) (g x) (hg.comp measurable_prodMk_left) k]
  exact (Measure.map_map (g := fun q : Fin k → F => (f x, q))
    measurable_prodMk_left
    (Measurable.of_eval fun i => (hg.comp measurable_prodMk_left).comp
      (measurable_pi_apply i))).symm

theorem sampleLaw_functor {X Y E F : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure X) (A : X → Measure E) (B : Y → Measure F)
    (hA : Measurable A) (hB : Measurable B)
    (ha : ∀ x, IsProbabilityMeasure (A x)) (hb : ∀ y, IsProbabilityMeasure (B y))
    (f : X → Y) (hf : Measurable f) (g : X → E → F)
    (hg : Measurable (fun xe : X × E => g xe.1 xe.2))
    (he : ∀ x, B (f x) = (A x).map (g x)) (k : ℕ) :
    (P.bind (sampleKernel k A)).map (fun xp => (f xp.1, fun i => g xp.1 (xp.2 i))) =
      (P.map f).bind (sampleKernel k B) := by
  letI : ∀ x, IsProbabilityMeasure (A x) := ha
  letI : ∀ y, IsProbabilityMeasure (B y) := hb
  exact sampleLaw_functor_subprob P A B hA hB
    (fun x => (measure_univ (μ := A x)).le) (fun y => (measure_univ (μ := B y)).le)
    f hf g hg he k

theorem sampleLaw_split {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    (P : Measure X) (A : X → Measure E) (hA : Measurable A)
    (ha : ∀ x, IsProbabilityMeasure (A x)) (k l : ℕ) :
    (P.bind (sampleKernel (k + l) A)).map (fun xp =>
      ((xp.1, fun i : Fin k => xp.2 (Fin.castAdd l i)),
        fun i : Fin l => xp.2 (Fin.natAdd k i))) =
      (P.bind (sampleKernel k A)).bind (sampleKernel l (fun xp => A xp.1)) := by
  letI : ∀ x, IsProbabilityMeasure (A x) := ha
  have hK (n : ℕ) := P51.measurable_sampleKernel hA
    (fun x => (measure_univ (μ := A x)).le) n
  have hL : Measurable (sampleKernel l (fun xp : X × (Fin k → E) => A xp.1)) :=
    P51.measurable_sampleKernel (hA.comp measurable_fst)
      (fun xp => (measure_univ (μ := A xp.1)).le) l
  have hm : Measurable (fun xp : X × (Fin (k + l) → E) =>
      ((xp.1, fun i : Fin k => xp.2 (Fin.castAdd l i)),
        fun i : Fin l => xp.2 (Fin.natAdd k i))) :=
    (measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply _).comp measurable_snd)).prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)
  rw [map_bind_measurable P _ (hK _).aemeasurable _ hm,
    Measure.bind_bind (hK k).aemeasurable hL.aemeasurable]
  congr 1
  funext x
  simp only [sampleKernel]
  rw [Measure.map_map hm measurable_prodMk_left,
    bind_map_measurable _ (fun p : Fin k → E => (x, p))
      measurable_prodMk_left.aemeasurable _ hL]
  let j : (Fin k → E) × (Fin l → E) → (X × (Fin k → E)) × (Fin l → E) :=
    fun pq => ((x, pq.1), pq.2)
  have hj : Measurable j :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  calc
    _ = ((iidSamples k (A x)).prod (iidSamples l (A x))).map j := by
      rw [← iidSamples_split (A x) k l,
        Measure.map_map hj ((Measurable.of_eval fun i => measurable_pi_apply _).prodMk
          (Measurable.of_eval fun i => measurable_pi_apply _))]
      rfl
    _ = _ := by
      rw [Measure.prod, map_bind_measurable _ _ Measurable.map_prodMk_left.aemeasurable _ hj]
      congr 1
      funext p
      rw [Measure.map_map hj measurable_prodMk_left]
      rfl

end CriticalFK.P46
