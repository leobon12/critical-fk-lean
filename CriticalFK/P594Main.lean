import CriticalFK.P594Final

/-! P594: Proposition 7.19 for the maps with exactly n edges, repaired, from the facts on
holes, Theorem 7.17 and the local limit theorem of the reservoir. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P594
open I01

variable {c : FiniteChartCode}

/-- The tilted form follows for every finite measure. -/
theorem P7_19_of_finite {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U] {P : Measure (Y × U)}
    [IsFiniteMeasure P] {K : Kernel Y U} [IsMarkovKernel K] (h : P = P.fst ⊗ₘ K) : S13.P7_19 P K := by
  refine ⟨h, fun w hw h0 h1 => ?_⟩
  have hq : F08.tilt P (fun z => w z.1) = F08.tilt P.fst w ⊗ₘ K := by
    conv_lhs => rw [h]
    exact F08.tilt_compProd P.fst K w hw h1
  have : IsFiniteMeasure (F08.tilt P.fst w) := by
    have := F08.tilt_probability P.fst w h0 h1
    infer_instance
  dsimp only
  rw [hq, Measure.fst_compProd]

section Two
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders}
  {N : BlockLimits Ω} {n : ℕ → ℕ} {bound : ℕ}

/-- In the map with n edges some hole is found when the cutoffs are removed. -/
theorem holes_found (he : HoleExists) (hy : IsSurfaceBlocks (.unit n) y T F N) (hc : c.Separable)
    (hno : NoOverlap c) (hres : HasReservoir c) {A : ℕ → Set PrimaryReading} {B : ℕ → Set ChartInput}
    (hA : Holes y.primary N c A B) (E : Finset S12.Address) :
    ∀ᵐ z ∂limitChartMeasure y.primary c bound, ∀ᶠ m : ℕ in atTop,
      ∑ k ∈ Finset.range m, firstWeight (limCut E m A (primaryReading y.primary z)) k = 1 := by
  filter_upwards [(ae_allCharts _ c _).1 hA.2.2 bound,
    (ae_allCharts _ c _).1 (he n Ω y T F N hy c hc hno hres) bound] with z h1 h2
  obtain ⟨l, l1, l2, l3⟩ := h2 E
  obtain ⟨i, rfl⟩ : ∃ i, addr i = l := ⟨Encodable.encode l, Denumerable.ofNat_encode l⟩
  have ha : Active E (addr i) := l1
  rw [perimeter_eq] at l2
  have hin : primaryReading y.primary z ∈ A i := by
    obtain ⟨j, j1, j2⟩ := (((h1 i).2 l2).1.and l3).exists
    exact j1.1 j2
  filter_upwards [cutoff_eventually l2, eventually_gt_atTop i] with m m1 m2
  refine sum_firstWeight_one (i := i) ?_ m2
  rw [limCut, ite_eq_left ⟨ha, hin⟩]
  exact m1

end Two

theorem P7_19_repaired_core (hb : HoleBorel) (hf : FreshHole) (hl : HoleLimits) (he : HoleExists)
    (hz : SizeLimits) (hR : S13.U7_4_reservoir) (ht : T7_17_repaired) : P7_19_repaired := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy hs R hRx hRy c hc hno hres bound
  have fx := facts_of hx
  have fy := facts_of hy
  have hbx := extraction_of hx
  have hD := data_of hbx hRx hc bound
  have hfin := (fy.blocks.2.2 c bound).2.1
  have hfx := (fx.blocks.2.2 c bound).2.1
  have hT : treeChartLaw x.primary L c bound = (treeChartLaw x.primary L c bound).fst ⊗ₘ
      (chartExperiment x.primary L R c bound).productKernel := by
    have h1 := (ht Ω x.primary F L hbx R hRx c hc bound hno).2
    have h2 := ChartExperimentActual_of Ω x.primary F L hbx R hRx c hc bound
    rwa [h2] at h1
  let K := (chartExperiment x.primary L R c bound).productKernel
  let Kc := cutKernel (chartExperiment x.primary L R c bound) hD.1
  have kx : ∀ᵐ z ∂limitChartMeasure x.primary c bound,
      K (inputOf x.primary L c z) = Kc (localCut c (L.cut c z)) := by
    filter_upwards [(hRx c hc).2.2.2.2 bound] with z h
    exact kernel_eq hD.1 h.2.2.2
  have ky : ∀ᵐ z ∂limitChartMeasure y.primary c bound,
      K (inputOf y.primary N c z) = Kc (localCut c (N.cut c z)) := by
    filter_upwards [(hRy c hc hres).2.2.2.2 bound] with z h
    exact kernel_eq hD.1 h.2.2.2
  obtain ⟨A, B, hA⟩ := holes_of hl hx hc hno
  obtain ⟨A', B', hA'⟩ := holes_of hl hy hc hno
  have ry := fy.reading.restrict (s := stableChartEvent y.primary c bound)
  have tree : AEMeasurable (fun z : Ω' × MosaicMarks => (y.primary.limit z.1).tree)
      (limitChartMeasure y.primary c bound) := measurable_fst.fst.comp_aemeasurable ry
  have axes : Measurable fun z => (N.cut c z).1 := (fy.blocks.2.1 c).fst
  have pay : Measurable fun z b => (N.actual c b z).2 :=
    measurable_pi_iff.2 fun b => (fy.blocks.1 c b).snd
  have hinput : AEMeasurable (inputOf y.primary N c) (limitChartMeasure y.primary c bound) :=
    tree.prodMk axes.aemeasurable
  -- the rule on cylinders
  have key : ∀ (E : Finset S12.Address) (S : Set (E → Node)) (D : Set ChartScales)
      (V : Set (Fin c.blocks → BlockPayload)), MeasurableSet S → MeasurableSet D → MeasurableSet V →
      ∫⁻ z, S.indicator 1 (limNodes E (y.primary.limit z.1).tree) * D.indicator 1 (N.cut c z).1 *
          V.indicator 1 (fun b => (N.actual c b z).2) ∂limitChartMeasure y.primary c bound =
        ∫⁻ z, S.indicator 1 (limNodes E (y.primary.limit z.1).tree) * D.indicator 1 (N.cut c z).1 *
          K (inputOf y.primary N c z) V ∂limitChartMeasure y.primary c bound := by
    intro E S D V hS hD' hV
    have i1 : ∀ {α : Type} (s : Set α) (a : α), s.indicator (1 : α → ℝ≥0∞) a ≤ 1 := fun s a =>
      indicator_le_self' (fun _ _ => bot_le) a
    have hw : ∀ m k, AEMeasurable (fun z =>
        firstWeight (limCut E m A' (primaryReading y.primary z)) k)
        (limitChartMeasure y.primary c bound) := fun m k =>
      (measurable_limWeight E m hA'.1 k).comp_aemeasurable ry
    have h0 : AEMeasurable (fun z => (S.indicator 1 (limNodes E (y.primary.limit z.1).tree) *
        D.indicator 1 (N.cut c z).1 : ℝ≥0∞)) (limitChartMeasure y.primary c bound) :=
      ((measurable_one.indicator hS).comp_aemeasurable
        ((measurable_limNodes E).comp_aemeasurable tree)).mul
        ((measurable_one.indicator hD').comp axes).aemeasurable
    have t1 : AEMeasurable (fun z => (S.indicator 1 (limNodes E (y.primary.limit z.1).tree) *
        D.indicator 1 (N.cut c z).1 * V.indicator 1 (fun b => (N.actual c b z).2) : ℝ≥0∞))
        (limitChartMeasure y.primary c bound) :=
      h0.mul ((measurable_one.indicator hV).comp pay).aemeasurable
    have t2 : AEMeasurable (fun z => (S.indicator 1 (limNodes E (y.primary.limit z.1).tree) *
        D.indicator 1 (N.cut c z).1 * K (inputOf y.primary N c z) V : ℝ≥0∞))
        (limitChartMeasure y.primary c bound) :=
      h0.mul ((K.measurable_coe hV).comp_aemeasurable hinput)
    have hsum : ∀ (m : ℕ) {θ : Ω' × MosaicMarks → ℝ≥0∞},
        AEMeasurable θ (limitChartMeasure y.primary c bound) →
        ∫⁻ z, ENNReal.ofReal (∑ k ∈ Finset.range m,
          firstWeight (limCut E m A' (primaryReading y.primary z)) k) * θ z
            ∂limitChartMeasure y.primary c bound =
        ∑ k ∈ Finset.range m, ∫⁻ z, ENNReal.ofReal
          (firstWeight (limCut E m A' (primaryReading y.primary z)) k) * θ z
            ∂limitChartMeasure y.primary c bound := by
      intro m θ hθ
      refine Eq.trans ?_ (lintegral_finsetSum' (Finset.range m) (f := fun k z => ENNReal.ofReal
          (firstWeight (limCut E m A' (primaryReading y.primary z)) k) * θ z)
          fun k _ => (hw m k).ennreal_ofReal.mul hθ)
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ =>
        firstWeight_nonneg (limCut_nonneg E m A' _) (limCut_le E m A' _) k, Finset.sum_mul]
    have rem := fun (θ : Ω' × MosaicMarks → ℝ≥0∞)
        (hθ : AEMeasurable θ (limitChartMeasure y.primary c bound)) (h1 : ∀ z, θ z ≤ 1) =>
      remove_weight (s := fun m z => ∑ k ∈ Finset.range m,
        firstWeight (limCut E m A' (primaryReading y.primary z)) k)
        (fun m => Finset.aemeasurable_fun_sum _ fun k _ => hw m k)
        (fun m z => sum_firstWeight_le (limCut_nonneg E m A' _) (limCut_le E m A' _) m)
        (holes_found he hy hc hno hres hA' E) hθ h1
    refine tendsto_nhds_unique_of_eventuallyEq
      (rem _ t1 fun z => mul_le_one' (mul_le_one' (i1 _ _) (i1 _ _)) (i1 _ _))
      (rem _ t2 fun z => mul_le_one' (mul_le_one' (i1 _ _) (i1 _ _)) prob_le_one) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [hsum m t1, hsum m t2]
    exact Finset.sum_congr rfl fun k _ =>
      hole_rule hb hf hz hR hx hy hs hA hA' hT kx ky hm E k hS hD' hV
  -- all of the tree
  have hq : AEMeasurable (fun z => ((y.primary.limit z.1).tree,(N.cut c z).1,
      fun b => (N.actual c b z).2)) (limitChartMeasure y.primary c bound) :=
    tree.prodMk (axes.prodMk pay).aemeasurable
  let μ : Measure (S12.PrimaryInput × ChartScales × (Fin c.blocks → BlockPayload)) :=
    (limitChartMeasure y.primary c bound).map fun z => ((y.primary.limit z.1).tree,(N.cut c z).1,
      fun b => (N.actual c b z).2)
  have hμ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hmap : treeChartLaw y.primary N c bound = μ.map (fun q => ((q.1,q.2.1),q.2.2)) := by
    have hm : Measurable fun q : S12.PrimaryInput × ChartScales × (Fin c.blocks → BlockPayload) =>
        ((q.1,q.2.1),q.2.2) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
    exact (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hq).symm
  have hrule := rule_of_cylinders (X := fun _ : S12.Address => Node) (μ := μ) (K := K)
    (fun E S D V hS hD' hV => by
      have h0 : Measurable fun q : S12.PrimaryInput × ChartScales × (Fin c.blocks → BlockPayload) =>
          (S.indicator 1 (limNodes E q.1) * D.indicator 1 q.2.1 : ℝ≥0∞) :=
        ((measurable_one.indicator hS).comp ((measurable_limNodes E).comp measurable_fst)).mul
          ((measurable_one.indicator hD').comp measurable_snd.fst)
      have h1 := h0.mul ((measurable_one.indicator hV).comp measurable_snd.snd)
      have h2 := h0.mul ((K.measurable_coe hV).comp (measurable_fst.prodMk measurable_snd.fst))
      exact (lintegral_map' h1.aemeasurable hq).trans ((key E S D V hS hD' hV).trans
        (lintegral_map' h2.aemeasurable hq).symm))
  have : IsFiniteMeasure (treeChartLaw y.primary N c bound) := Measure.isFiniteMeasure_map _ _
  refine P7_19_of_finite ?_
  rw [hmap]
  exact hrule

end CriticalFK.P594
