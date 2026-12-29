import CriticalFK.P594Topology
import CriticalFK.P594Defs
import CriticalFK.I01TopActual7

/-! P594: the product kernel reads only the cut of the blocks; two forms of the product rule. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P594
open I01

variable {c : FiniteChartCode}

/-- Integral form of a disintegration. -/
theorem rule_integral {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U] {μ : Measure (Y × U)}
    [IsFiniteMeasure μ] {K : Kernel Y U} [IsMarkovKernel K] (h : μ = μ.fst ⊗ₘ K) {g : Y → ℝ≥0∞}
    (hg : Measurable g) {V : Set U} (hV : MeasurableSet V) :
    ∫⁻ q, g q.1 * V.indicator 1 q.2 ∂μ = ∫⁻ q, g q.1 * K q.1 V ∂μ := by
  have h1 : Measurable fun q : Y × U => g q.1 * V.indicator 1 q.2 :=
    (hg.comp measurable_fst).mul ((measurable_one.indicator hV).comp measurable_snd)
  have hk : Measurable fun y => g y * K y V := hg.mul (K.measurable_coe hV)
  conv_lhs => rw [h, Measure.lintegral_compProd h1]
  rw [Measure.fst, lintegral_map (Measurable.lintegral_kernel_prod_right' h1) measurable_fst]
  refine lintegral_congr fun q => ?_
  exact (lintegral_const_mul (g q.1) (measurable_one.indicator hV)).trans
    (congrArg _ (lintegral_indicator_one hV))

/-- Converse, tested on cylinders of the first coordinate. -/
theorem rule_of_cylinders {I : Type} {X : I → Type} {Z U : Type} [∀ i, MeasurableSpace (X i)]
    [MeasurableSpace Z] [MeasurableSpace U] {μ : Measure (((i : I) → X i) × Z × U)}
    [IsFiniteMeasure μ] {K : Kernel (((i : I) → X i) × Z) U} [IsMarkovKernel K]
    (h : ∀ (E : Finset I) (S : Set ((i : E) → X i)) (D : Set Z) (V : Set U), MeasurableSet S →
      MeasurableSet D → MeasurableSet V →
      ∫⁻ q, S.indicator 1 (fun i : E => q.1 i) * D.indicator 1 q.2.1 * V.indicator 1 q.2.2 ∂μ =
        ∫⁻ q, S.indicator 1 (fun i : E => q.1 i) * D.indicator 1 q.2.1 * K (q.1,q.2.1) V ∂μ) :
    μ.map (fun q => ((q.1,q.2.1),q.2.2)) =
      (μ.map (fun q => ((q.1,q.2.1),q.2.2))).fst ⊗ₘ K := by
  have hm : Measurable fun q : ((i : I) → X i) × Z × U => ((q.1,q.2.1),q.2.2) := by fun_prop
  have hm1 : Measurable fun q : ((i : I) → X i) × Z × U => (q.1,q.2.1) := by fun_prop
  have hfin : IsFiniteMeasure (μ.map (fun q => ((q.1,q.2.1),q.2.2))) :=
    Measure.isFiniteMeasure_map _ _
  have hfst : (μ.map (fun q => ((q.1,q.2.1),q.2.2))).fst = μ.map (fun q => (q.1,q.2.1)) := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]; rfl
  refine Measure.ext_prod fun {A V} hA hV => ?_
  rw [Measure.compProd_apply_prod hA hV, hfst, setLIntegral_map hA (K.measurable_coe hV) hm1,
    Measure.map_apply hm (hA.prod hV)]
  let m1 : Measure (((i : I) → X i) × Z) := (μ.restrict {q | q.2.2 ∈ V}).map fun q => (q.1,q.2.1)
  let m2 : Measure (((i : I) → X i) × Z) :=
    (μ.withDensity fun q => K (q.1,q.2.1) V).map fun q => (q.1,q.2.1)
  have hV' : MeasurableSet {q : ((i : I) → X i) × Z × U | q.2.2 ∈ V} := measurable_snd.snd hV
  have hk : Measurable fun q : ((i : I) → X i) × Z × U => K (q.1,q.2.1) V :=
    (K.measurable_coe hV).comp hm1
  have hd : IsFiniteMeasure (μ.withDensity fun q => K (q.1,q.2.1) V) := by
    refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top μ univ) ?_)
    rw [← lintegral_one]
    exact lintegral_mono fun q => prob_le_one
  have hm12 : m1 = m2 := by
    have : IsFiniteMeasure m1 := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure m2 := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {A D} hA hD => ?_
    have e : ∀ ν : Measure (((i : I) → X i) × Z), IsFiniteMeasure ν →
        ν (A ×ˢ D) = ((ν.restrict (univ ×ˢ D)).map Prod.fst) A := fun ν _ => by
      rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
      congr 1
      ext q
      simp [mem_prod]
    rw [e m1 inferInstance, e m2 inferInstance]
    congr 1
    refine IsProjectiveLimit.unique (P := fun E : Finset I =>
      ((m2.restrict (univ ×ˢ D)).map Prod.fst).map E.restrict) (fun E => ?_) fun E => rfl
    ext S hS
    have hR : Measurable (E.restrict (π := X)) := Finset.measurable_restrict E
    have hS' : MeasurableSet {q : ((i : I) → X i) × Z | E.restrict q.1 ∈ S ∧ q.2 ∈ D} :=
      ((hR.comp measurable_fst) hS).inter (measurable_snd hD)
    have e2 : ∀ ν : Measure (((i : I) → X i) × Z), ((ν.restrict (univ ×ˢ D)).map Prod.fst).map
        E.restrict S = ν {q | E.restrict q.1 ∈ S ∧ q.2 ∈ D} := fun ν => by
      rw [Measure.map_apply hR hS, Measure.map_apply measurable_fst (hR hS),
        Measure.restrict_apply (measurable_fst (hR hS))]
      congr 1
      ext q
      simp [mem_prod]
    rw [e2 m1, e2 m2, Measure.map_apply hm1 hS', Measure.map_apply hm1 hS',
      Measure.restrict_apply (hm1 hS'), withDensity_apply _ (hm1 hS')]
    have k := h E S D V hS hD hV
    have k1 : ∀ q : ((i : I) → X i) × Z × U, S.indicator (1 : ((i : E) → X i) → ℝ≥0∞) (fun i : E => q.1 i) *
        D.indicator 1 q.2.1 * V.indicator 1 q.2.2 =
        ((fun q => (q.1,q.2.1)) ⁻¹' {q : ((i : I) → X i) × Z | E.restrict q.1 ∈ S ∧ q.2 ∈ D} ∩
          {q | q.2.2 ∈ V}).indicator 1 q := fun q => by
      have : E.restrict q.1 = fun i : E => q.1 i := rfl
      by_cases a1 : (fun i : E => q.1 i) ∈ S <;> by_cases a2 : q.2.1 ∈ D <;>
        by_cases a3 : q.2.2 ∈ V <;> simp [indicator, a1, a2, a3, this]
    have k2 : ∀ q : ((i : I) → X i) × Z × U, S.indicator (1 : ((i : E) → X i) → ℝ≥0∞) (fun i : E => q.1 i) *
        D.indicator 1 q.2.1 * K (q.1,q.2.1) V =
        ((fun q => (q.1,q.2.1)) ⁻¹' {q : ((i : I) → X i) × Z | E.restrict q.1 ∈ S ∧ q.2 ∈ D}).indicator
          (fun q => K (q.1,q.2.1) V) q := fun q => by
      have : E.restrict q.1 = fun i : E => q.1 i := rfl
      by_cases a1 : (fun i : E => q.1 i) ∈ S <;> by_cases a2 : q.2.1 ∈ D <;>
        simp [indicator, a1, a2, this]
    simp only [k1, k2] at k
    rwa [lintegral_indicator_one ((hm1 hS').inter hV'), lintegral_indicator (hm1 hS')] at k
  have h1 : m1 A = μ ((fun q => ((q.1,q.2.1),q.2.2)) ⁻¹' A ×ˢ V) := by
    rw [Measure.map_apply hm1 hA, Measure.restrict_apply (hm1 hA)]; rfl
  have h2 : m2 A = ∫⁻ q in (fun q => (q.1,q.2.1)) ⁻¹' A, K (q.1,q.2.1) V ∂μ := by
    rw [Measure.map_apply hm1 hA, withDensity_apply _ (hm1 hA)]
  rw [← h1, hm12, h2]

/-! The kernel. -/

/-- Outside data with the axes and block modes of a local cut and an empty nuisance part. -/
def completeCut (c : FiniteChartCode) (q : LocalCut c) :
    OutsideData × (Fin c.blocks → TreeArray) :=
  ((q.1,(fun b => if h : b < c.blocks then q.2.1 ⟨b,h⟩ else fun _ => freshMode),
    (fun _ => freshMode),fun _ => S12.emptyPrimary),q.2.2)

theorem measurable_completeCut (c : FiniteChartCode) : Measurable (completeCut c) := by
  refine (measurable_fst.prodMk ((measurable_pi_iff.2 fun b => ?_).prodMk
    (measurable_const.prodMk measurable_const))).prodMk measurable_snd.snd
  by_cases h : b < c.blocks
  · simp only [h, dite_true]
    exact (measurable_pi_apply _).comp measurable_snd.fst
  · simp only [h, dite_false]
    exact measurable_const

section Kernel
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {L : BlockLimits Ω} {R : ChartReaders}
  {bound : ℕ}

/-- The product kernel as a kernel of the local cut. -/
def cutKernel (D : S13.ChartExperiment c.blocks OutsideData ChartInput BlockParameter BlockPayload
    (ℕ → EntryMode) TreeArray) (h : D.BorelData) : Kernel (LocalCut c) (Fin c.blocks → BlockPayload) :=
  letI := h.1
  (F08.posteriorKernel D.reference D.project h.2.2.2.1 D.parameter h.2.1 D.entry h.2.2.1).comap
    (completeCut c) (measurable_completeCut c)

theorem kernel_eq (h : (chartExperiment p L R c bound).BorelData) {v : ChartInput} {s : ChartCut c}
    (hv : R.read c v = (outsideOf c s,fun b => s.2.2 (some b))) :
    (chartExperiment p L R c bound).productKernel v =
      cutKernel (chartExperiment p L R c bound) h (localCut c s) := by
  rw [S13.ChartExperiment.productKernel_of_borel _ h]
  have := h.1
  have e : ∀ z z' : OutsideData × (Fin c.blocks → TreeArray), z.1.1 = z'.1.1 →
      (∀ b : Fin c.blocks, z.1.2.1 b = z'.1.2.1 b) → z.2 = z'.2 →
      F08.posteriorKernel (chartExperiment p L R c bound).reference
        (chartExperiment p L R c bound).project h.2.2.2.1
        (chartExperiment p L R c bound).parameter h.2.1
        (chartExperiment p L R c bound).entry h.2.2.1 z =
      F08.posteriorKernel (chartExperiment p L R c bound).reference
        (chartExperiment p L R c bound).project h.2.2.2.1
        (chartExperiment p L R c bound).parameter h.2.1
        (chartExperiment p L R c bound).entry h.2.2.1 z' := by
    intro z z' h1 h2 h3
    have h4 : (fun b : Fin c.blocks => (scaleParameter c b z.1.1,z.1.2.1 b)) =
        fun b : Fin c.blocks => (scaleParameter c b z'.1.1,z'.1.2.1 b) := by
      funext b; rw [h1, h2 b]
    have k : ∀ z : OutsideData × (Fin c.blocks → TreeArray),
        F08.posteriorKernel (chartExperiment p L R c bound).reference
        (chartExperiment p L R c bound).project h.2.2.2.1
        (chartExperiment p L R c bound).parameter h.2.1
        (chartExperiment p L R c bound).entry h.2.2.1 z =
        Measure.pi fun b => F08.blockPosterior (chartExperiment p L R c bound).reference
          (chartExperiment p L R c bound).project h.2.2.2.1 b
            ((fun b : Fin c.blocks => (scaleParameter c b z.1.1,z.1.2.1 b)) b,z.2 b) := fun z => rfl
    rw [k, k, h4, h3]
  change _ = F08.posteriorKernel (chartExperiment p L R c bound).reference
        (chartExperiment p L R c bound).project h.2.2.2.1
        (chartExperiment p L R c bound).parameter h.2.1
        (chartExperiment p L R c bound).entry h.2.2.1 (completeCut c (localCut c s))
  rw [Kernel.comap_apply]
  refine e _ _ ?_ (fun b => ?_) ?_
  · change (R.read c v).1.1 = _
    rw [hv]; rfl
  · change (R.read c v).1.2.1 b = _
    rw [hv]; rfl
  · change (R.read c v).2 = _
    rw [hv]; rfl

end Kernel
end CriticalFK.P594
