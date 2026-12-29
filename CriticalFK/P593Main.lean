import CriticalFK.P593Limit

/-! P593: `I01.E7_2_embedded_actual` from the rule for (tree, axes), the neutrality in the limit, and the reading of the used
marks from tree and axes. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 P594

/-- The used marks of a chart are a Borel function of the tree and the axes. -/
def MarksRead : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
    IsSurfaceBlocks κ x T F L → ∀ c : FiniteChartCode, c.Separable →
      ∃ ψ : ChartInput → MosaicMarks, Measurable ψ ∧ ∀ᵐ z ∂allChartMeasure x.primary c, usedMarks c z.2 = ψ (inputOf x.primary L c z)

section
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders}
  {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}

theorem neutral_of (h : IsSurface κ x) : IsNeutralEmbedding x := by
  cases κ with
  | free => exact h.2.2.1
  | unit n => exact h.2.2.2.2.2.2.2.2.2.1

/-- Neutrality with weights which read the tree and the axes. -/
theorem weighted_neutral (hB : Blind) (hx : IsSurfaceBlocks κ x T F L)
    {q : Kernel S12.PrimaryInput EmbeddedPart} [IsMarkovKernel q]
    (hq : x.primary.law.map (fun ω => (neutralPast x ω,embeddedPart x ω)) =
      (x.primary.law.map (neutralPast x)) ⊗ₘ q.comap Prod.fst measurable_fst)
    {B : Set (SurfaceInput × MosaicMarks)} (hBm : MeasurableSet B) {k : ChartInput → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ z, B.indicator 1 (markedInput x z) * k (inputOf x.primary L c z) ∂limitChartMeasure x.primary c bound =
      ∫⁻ z, weight x c q B z * k (inputOf x.primary L c z) ∂limitChartMeasure x.primary c bound := by
  have fx := facts_of hx
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have hfin : IsFiniteMeasure (limitChartMeasure x.primary c bound) := (fx.blocks.2.2 c bound).2.1
  have := fx.prob
  have hS' := limitRead_measurable fx.blocks c
  have hW : AEMeasurable (markedInput x) (limitChartMeasure x.primary c bound) :=
    ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable :
      AEMeasurable (markedInput x) (x.primary.law.prod mosaicMarkLaw)).restrict
  have hD : AEMeasurable (fun z : Ω × MosaicMarks => ((x.primary.limit z.1).tree,usedMarks c z.2)) (limitChartMeasure x.primary c bound) :=
    ((measurable_fst.fst.prodMk ((usedMarks_measurable c).comp measurable_snd)).comp_aemeasurable fx.reading).restrict
  have a1 := hS'.aemeasurable.prodMk hW
  have a2 := hS'.aemeasurable.prodMk hD
  let Q : Kernel (Joint c × (S12.PrimaryInput × MosaicMarks)) (SurfaceInput × MosaicMarks) := (resample c q).comap Prod.snd measurable_snd
  have hp : Measurable fun v : (Joint c × (S12.PrimaryInput × MosaicMarks)) × (SurfaceInput × MosaicMarks) => (v.1.1,v.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have key : (limitChartMeasure x.primary c bound).map (fun z => (limitRead L c z,markedInput x z)) =
      (((limitChartMeasure x.primary c bound).map
        (fun z => (limitRead L c z,((x.primary.limit z.1).tree,usedMarks c z.2)))) ⊗ₘ Q).map fun v => (v.1.1,v.2) := by
    refine Measure.ext_prod fun {A C} hA hC => ?_
    have h := congrArg (fun μ : Measure (Joint c) => μ A) (limit_neutral (c := c) (bound := bound) hB hx hq hC)
    simp only [Measure.map_apply hS' hA] at h
    rw [Measure.restrict_apply (hS' hA), withDensity_apply _ (hS' hA)] at h
    rw [Measure.map_apply_of_aemeasurable a1 (hA.prod hC), Measure.map_apply hp (hA.prod hC)]
    have e : (fun v : (Joint c × (S12.PrimaryInput × MosaicMarks)) × (SurfaceInput × MosaicMarks) => (v.1.1,v.2)) ⁻¹' A ×ˢ C =
        (Prod.fst ⁻¹' A) ×ˢ C := rfl
    rw [e, Measure.compProd_apply_prod (measurable_fst hA) hC]
    refine h.trans ?_
    rw [← lintegral_indicator (hS' hA), ← lintegral_indicator (measurable_fst hA),
      lintegral_map' ((Q.measurable_coe hC).indicator (measurable_fst hA)).aemeasurable a2]
    rfl
  have hF : Measurable fun v : Joint c × (SurfaceInput × MosaicMarks) => B.indicator 1 v.2 * k (v.2.1.1,v.1.1) :=
    ((measurable_one.indicator hBm).comp measurable_snd).mul (hk.comp (measurable_snd.fst.fst.prodMk measurable_fst.fst))
  have e1 := lintegral_map' (f := fun v : Joint c × (SurfaceInput × MosaicMarks) => B.indicator 1 v.2 * k (v.2.1.1,v.1.1))
    hF.aemeasurable a1
  refine e1.symm.trans ?_
  rw [key, lintegral_map hF hp]
  refine (Measure.lintegral_compProd (hF.comp hp)).trans ?_
  refine (lintegral_map' (hF.comp hp).lintegral_kernel_prod_right'.aemeasurable a2).trans ?_
  refine lintegral_congr fun z => ?_
  change ∫⁻ w, B.indicator 1 w * k (w.1.1,(L.cut c z).1) ∂resample c q ((x.primary.limit z.1).tree,usedMarks c z.2) = _
  refine (resample_lintegral c q _ (hF.comp (measurable_const (a := limitRead L c z) |>.prodMk measurable_id))).trans ?_
  have h1 : Measurable (B.indicator (1 : SurfaceInput × MosaicMarks → ℝ≥0∞)) := measurable_one.indicator hBm
  have h2 : Measurable fun v : EmbeddedPart × Seeds => B.indicator (1 : SurfaceInput × MosaicMarks → ℝ≥0∞)
      (assemble c (((x.primary.limit z.1).tree,usedMarks c z.2),v)) := h1.comp ((assemble_measurable c).comp (measurable_const.prodMk measurable_id))
  unfold weight
  rw [← lintegral_indicator_one hBm, resample_lintegral c q _ h1, ← lintegral_mul_const _ h2.lintegral_prod_right']
  refine lintegral_congr fun e => ?_
  have h3 : Measurable fun s : Seeds => B.indicator (1 : SurfaceInput × MosaicMarks → ℝ≥0∞)
      (assemble c (((x.primary.limit z.1).tree,usedMarks c z.2),(e,s))) := h2.comp (measurable_const.prodMk measurable_id)
  exact lintegral_mul_const (k (inputOf x.primary L c z)) h3

/-- The product rule for one surface, from the rule for tree and axes. -/
theorem embedded_rule (hB : Blind) (hC : ChartsFromInput) (hM : MarksRead) (hx : IsSurfaceBlocks κ x T F L)
    (hc : c.Separable) {h : ℕ → Sight → TreeArray} (hr : Rule h x.primary L c bound)
    {A : Set ((SurfaceInput × MosaicMarks) × ChartCut c)} (hA : MeasurableSet A)
    {V : Fin c.blocks → Set BlockPayload} (hV : ∀ b, MeasurableSet (V b)) :
    limitChartMeasure x.primary c bound {z | (markedInput x z,L.cut c z) ∈ A ∧ ∀ b, (L.actual c b z).2 ∈ V b} =
      ∫⁻ z in {z | (markedInput x z,L.cut c z) ∈ A}, ∏ b, kernels h L.reference c b (entryData c b (L.cut c z)) (V b)
        ∂limitChartMeasure x.primary c bound := by
  obtain ⟨-, ⟨C, mC, eC⟩, -⟩ := hC κ Ω x T F L hx c hc
  obtain ⟨ψ, mψ, eψ⟩ := hM κ Ω x T F L hx c hc
  obtain ⟨q, mq, hq⟩ := neutral_of hx.1
  obtain ⟨K, mK, e1, e2⟩ := hr
  replace eC := (ae_allCharts _ c _).1 eC bound
  replace eψ := (ae_allCharts _ c _).1 eψ bound
  have fx := facts_of hx
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have := fx.prob
  have hS' := limitRead_measurable fx.blocks c
  have hW : AEMeasurable (markedInput x) (limitChartMeasure x.primary c bound) :=
    ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable :
      AEMeasurable (markedInput x) (x.primary.law.prod mosaicMarkLaw)).restrict
  let B : Set (SurfaceInput × MosaicMarks) := {w | (w,C w) ∈ A}
  have hBm : MeasurableSet B := (measurable_id.prodMk mC) hA
  have hBn : NullMeasurableSet (markedInput x ⁻¹' B) (limitChartMeasure x.primary c bound) := hW.nullMeasurableSet_preimage hBm
  have eB : {z | (markedInput x z,L.cut c z) ∈ A} =ᵐ[limitChartMeasure x.primary c bound] markedInput x ⁻¹' B := by
    filter_upwards [eC] with z hz
    exact propext (by change (markedInput x z,L.cut c z) ∈ A ↔ (markedInput x z,C (markedInput x z)) ∈ A; rw [hz])
  have hU : MeasurableSet (univ.pi V) := .univ_pi hV
  let U : Set (Joint c) := {v | v.2 ∈ univ.pi V}
  have hUm : MeasurableSet U := measurable_snd hU
  have hk : Measurable fun v => K v (univ.pi V) := K.measurable_coe hU
  have hg : Measurable fun v : ChartInput => resample c q (v.1,ψ v) B :=
    ((resample c q).measurable_coe hBm).comp (measurable_fst.prodMk mψ)
  have eg : ∀ᵐ z ∂limitChartMeasure x.primary c bound, weight x c q B z = resample c q ((inputOf x.primary L c z).1,ψ (inputOf x.primary L c z)) B := by
    filter_upwards [eψ] with z hz
    rw [← hz]; rfl
  -- the left side
  have l1 : limitChartMeasure x.primary c bound {z | (markedInput x z,L.cut c z) ∈ A ∧ ∀ b, (L.actual c b z).2 ∈ V b} =
      ∫⁻ z, weight x c q B z * K (inputOf x.primary L c z) (univ.pi V) ∂limitChartMeasure x.primary c bound := by
    have s1 : limitChartMeasure x.primary c bound {z | (markedInput x z,L.cut c z) ∈ A ∧ ∀ b, (L.actual c b z).2 ∈ V b} =
        limitChartMeasure x.primary c bound (limitRead L c ⁻¹' U ∩ markedInput x ⁻¹' B) := by
      refine measure_congr ?_
      filter_upwards [eC] with z hz
      refine propext ?_
      change ((markedInput x z,L.cut c z) ∈ A ∧ ∀ b, (L.actual c b z).2 ∈ V b) ↔
        ((fun b => (L.actual c b z).2) ∈ univ.pi V ∧ (markedInput x z,C (markedInput x z)) ∈ A)
      rw [hz, mem_univ_pi, and_comm]
    have s2 := congrArg (fun μ : Measure (Joint c) => μ U) (limit_neutral (c := c) (bound := bound) hB hx hq hBm)
    simp only [Measure.map_apply hS' hUm] at s2
    rw [Measure.restrict_apply (hS' hUm), withDensity_apply _ (hS' hUm)] at s2
    rw [s1, s2, ← lintegral_indicator (hS' hUm)]
    have s3 := free_rule (V := univ.pi V) fx e1 hg hU
    refine Eq.trans (lintegral_congr_ae ?_) (s3.trans (lintegral_congr_ae ?_))
    · filter_upwards [eg] with z hz
      rw [← hz]
      by_cases hu : (fun b => (L.actual c b z).2) ∈ univ.pi V
      · rw [indicator_of_mem (show z ∈ limitRead L c ⁻¹' U from hu), indicator_of_mem hu]; simp
      · rw [indicator_of_notMem (show z ∉ limitRead L c ⁻¹' U from hu), indicator_of_notMem hu]; simp
    · filter_upwards [eg] with z hz
      rw [← hz]
  rw [l1, ← weighted_neutral hB hx hq hBm hk, Measure.restrict_congr_set eB, ← lintegral_indicator₀ hBn]
  refine lintegral_congr_ae ?_
  filter_upwards [e2] with z hz
  have e3 : K (inputOf x.primary L c z) (univ.pi V) = ∏ b, kernels h L.reference c b (entryData c b (L.cut c z)) (V b) := by
    rw [hz]; exact Measure.pi_pi _ _
  by_cases hu : markedInput x z ∈ B
  · rw [indicator_of_mem hu, indicator_of_mem (show z ∈ markedInput x ⁻¹' B from hu), ← e3]; simp
  · rw [indicator_of_notMem hu, indicator_of_notMem (show z ∉ markedInput x ⁻¹' B from hu)]; simp

end
end CriticalFK.P593
