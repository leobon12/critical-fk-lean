import CriticalFK.P594Pair
import CriticalFK.P594Rule

/-! P594: Proposition 7.19 for the maps with exactly n edges (repaired) from Theorem 7.17
for the maps of random size and the facts on holes in `P594Gaps`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P594
open I01

variable {c : FiniteChartCode}

theorem cutoff_nonpos (m : ℕ) {t : ℝ} (ht : t ≤ 0) : cutoff m t = 0 := by
  unfold cutoff
  refine max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
  have : (m : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg ht
  linarith

theorem lintegral_law {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z] {μ : Measure S}
    {W : S → ℝ} (hW : AEMeasurable W μ) {q : S → Z} (hq : AEMeasurable q μ) {θ : Z → ℝ≥0∞}
    (hθ : Measurable θ) :
    ∫⁻ p, θ p ∂(μ.withDensity fun s => ENNReal.ofReal (W s)).map q =
      ∫⁻ s, ENNReal.ofReal (W s) * θ (q s) ∂μ := by
  rw [lintegral_map' hθ.aemeasurable (hq.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hW.ennreal_ofReal (hθ.comp_aemeasurable hq)

/-- Weights which become one do not change an integral in the limit. -/
theorem remove_weight {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {s : ℕ → S → ℝ} (hs : ∀ m, AEMeasurable (s m) μ) (h1 : ∀ m z, s m z ≤ 1)
    (he : ∀ᵐ z ∂μ, ∀ᶠ m in atTop, s m z = 1) {θ : S → ℝ≥0∞} (hθ : AEMeasurable θ μ)
    (hθ1 : ∀ z, θ z ≤ 1) :
    Tendsto (fun m => ∫⁻ z, ENNReal.ofReal (s m z) * θ z ∂μ) atTop (𝓝 (∫⁻ z, θ z ∂μ)) := by
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
    (fun m => (hs m).ennreal_ofReal.mul hθ) (fun m => .of_forall fun z => ?_) (by simp) ?_
  · exact mul_le_one' (ENNReal.ofReal_le_one.2 (h1 m z)) (hθ1 z)
  · filter_upwards [he] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with m hm
    rw [hm, ENNReal.ofReal_one, one_mul]

/-- The cutoffs as functions of (T, axes). -/
def inputCut (E : Finset S12.Address) (m : ℕ) (B : ℕ → Set ChartInput)
    (v : ChartInput) (i : ℕ) : ℝ :=
  if Active E (addr i) ∧ v ∈ B i then cutoff m (perimOf (v.1 (addr i))) else 0

theorem measurable_inputWeight (E : Finset S12.Address) (m : ℕ) {B : ℕ → Set ChartInput}
    (hB : ∀ i, MeasurableSet (B i)) (k : ℕ) :
    Measurable fun v => firstWeight (inputCut E m B v) k := by
  have h : ∀ i, Measurable fun v => inputCut E m B v i := fun i => by
    unfold inputCut
    have hn : Measurable fun v : ChartInput => cutoff m (perimOf (v.1 (addr i))) :=
      (cutoff_continuous m).measurable.comp (measurable_perimOf.comp
        ((measurable_pi_apply (addr i)).comp measurable_fst))
    by_cases ha : Active E (addr i)
    · simp only [ha, true_and]
      exact Measurable.ite (hB i) hn measurable_const
    · simp only [ha, false_and, ite_false]
      exact measurable_const
  exact (h k).mul (Finset.measurable_fun_prod _ fun i _ => measurable_const.sub (h i))

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
  {N : BlockLimits Ω'} {n : ℕ → ℕ} {R : ChartReaders} {bound : ℕ}

def inputOf (p : PrimaryData Ω) (L : BlockLimits Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) :
    ChartInput := ((p.limit z.1).tree,(L.cut c z).1)

theorem inputCut_eq {p : PrimaryData Ω} {A : ℕ → Set PrimaryReading} {B : ℕ → Set ChartInput}
    (h : Holes p L c A B) (E : Finset S12.Address) (m : ℕ) :
    ∀ᵐ z ∂limitChartMeasure p c bound,
      limCut E m A (primaryReading p z) = inputCut E m B (inputOf p L c z) := by
  filter_upwards [(ae_allCharts _ c _).1 h.2.2 bound] with z hz
  funext i
  unfold limCut inputCut
  change (if Active E (addr i) ∧ primaryReading p z ∈ A i then
      cutoff m (perimOf ((p.limit z.1).tree (addr i))) else 0) =
    if Active E (addr i) ∧ inputOf p L c z ∈ B i then
      cutoff m (perimOf ((p.limit z.1).tree (addr i))) else 0
  by_cases ha : Active E (addr i)
  · rcases le_or_gt (perimOf ((p.limit z.1).tree (addr i))) 0 with hp | hp
    · rw [cutoff_nonpos m hp, ite_self, ite_self]
    · have := ((hz i).2 hp).2
      simp only [ha, true_and]
      exact if_congr this rfl rfl
  · simp [ha]

theorem extraction_of (hx : IsSurfaceBlocks .free x T F L) : IsBlockExtraction x.primary F L :=
  ⟨hx.1.1.1,⟨hx.2.2.2.1,hx.1.2.1⟩,hx.2.2.2.2.1,hx.2.2.2.2.2.1⟩

theorem aemeasurable_input (fx : Facts x F L) :
    AEMeasurable (inputOf x.primary L c) (limitChartMeasure x.primary c bound) :=
  (measurable_fst.fst.comp_aemeasurable fx.reading.restrict).prodMk
    ((fx.blocks.2.1 c).fst).aemeasurable

/-- For the map of random size, any weight read from (T, axes) keeps the kernel. -/
theorem free_rule (fx : Facts x F L)
    {K : Kernel ChartInput (Fin c.blocks → BlockPayload)} [IsMarkovKernel K]
    (hT : treeChartLaw x.primary L c bound = (treeChartLaw x.primary L c bound).fst ⊗ₘ K)
    {g : ChartInput → ℝ≥0∞} (hg : Measurable g) {V : Set (Fin c.blocks → BlockPayload)}
    (hV : MeasurableSet V) :
    ∫⁻ z, g (inputOf x.primary L c z) * V.indicator 1 (fun b => (L.actual c b z).2)
        ∂limitChartMeasure x.primary c bound =
      ∫⁻ z, g (inputOf x.primary L c z) * K (inputOf x.primary L c z) V
        ∂limitChartMeasure x.primary c bound := by
  have := (fx.blocks.2.2 c bound).2.1
  have hm : AEMeasurable (fun z => (inputOf x.primary L c z,fun b => (L.actual c b z).2))
      (limitChartMeasure x.primary c bound) := (aemeasurable_input fx).prodMk
    (measurable_pi_iff.2 fun b => (fx.blocks.1 c b).snd).aemeasurable
  have hfin : IsFiniteMeasure (treeChartLaw x.primary L c bound) := Measure.isFiniteMeasure_map _ _
  have h := rule_integral hT hg hV
  have h1 : Measurable fun q : ChartInput × (Fin c.blocks → BlockPayload) =>
      g q.1 * V.indicator 1 q.2 :=
    (hg.comp measurable_fst).mul ((measurable_one.indicator hV).comp measurable_snd)
  have h2 : Measurable fun q : ChartInput × (Fin c.blocks → BlockPayload) => g q.1 * K q.1 V :=
    (hg.mul (K.measurable_coe hV)).comp measurable_fst
  have e1 := lintegral_map' h1.aemeasurable hm
  have e2 := lintegral_map' h2.aemeasurable hm
  exact e1.symm.trans (h.trans e2)

/-- The product rule of the map with n edges with the weight of one hole. -/
theorem hole_rule (hb : HoleBorel) (hf : FreshHole) (hz : SizeLimits) (hR : S13.U7_4_reservoir)
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks (.unit n) y T' F N)
    (hs : x.primary.scale = y.primary.scale) {A A' : ℕ → Set PrimaryReading}
    {B B' : ℕ → Set ChartInput} (hA : Holes x.primary L c A B) (hA' : Holes y.primary N c A' B')
    {K : Kernel ChartInput (Fin c.blocks → BlockPayload)} [IsMarkovKernel K]
    {Kc : Kernel (LocalCut c) (Fin c.blocks → BlockPayload)}
    (hT : treeChartLaw x.primary L c bound = (treeChartLaw x.primary L c bound).fst ⊗ₘ K)
    (kx : ∀ᵐ z ∂limitChartMeasure x.primary c bound,
      K (inputOf x.primary L c z) = Kc (localCut c (L.cut c z)))
    (ky : ∀ᵐ z ∂limitChartMeasure y.primary c bound,
      K (inputOf y.primary N c z) = Kc (localCut c (N.cut c z)))
    {m : ℕ} (hm : 0 < m) (E : Finset S12.Address) (k : ℕ) {S : Set (E → Node)}
    (hS : MeasurableSet S) {D : Set ChartScales} (hD : MeasurableSet D)
    {V : Set (Fin c.blocks → BlockPayload)} (hV : MeasurableSet V) :
    ∫⁻ z, ENNReal.ofReal (firstWeight (limCut E m A' (primaryReading y.primary z)) k) *
        (S.indicator 1 (limNodes E (y.primary.limit z.1).tree) * D.indicator 1 (N.cut c z).1 *
          V.indicator 1 (fun b => (N.actual c b z).2)) ∂limitChartMeasure y.primary c bound =
      ∫⁻ z, ENNReal.ofReal (firstWeight (limCut E m A' (primaryReading y.primary z)) k) *
        (S.indicator 1 (limNodes E (y.primary.limit z.1).tree) * D.indicator 1 (N.cut c z).1 *
          K (inputOf y.primary N c z) V) ∂limitChartMeasure y.primary c bound := by
  by_cases hk : Active E (addr k)
  swap
  · have : ∀ v, firstWeight (limCut E m A' v) k = 0 := fun v => by
      rw [firstWeight, limCut, ite_eq_right fun h => hk h.1, zero_mul]
    simp only [this, ENNReal.ofReal_zero, zero_mul]
  have fx := facts_of hx
  have fy := facts_of hy
  obtain ⟨b, K', hb0, hK', hall⟩ := one_hole hb hf hz hR hx hy hs hA hA' bound hm
  have he := hall E k hk
  have rx := fx.reading.restrict (s := stableChartEvent x.primary c bound)
  have ry := fy.reading.restrict (s := stableChartEvent y.primary c bound)
  let θ₁ : (E → Node) × LocalPart c → ℝ≥0∞ := fun p =>
    S.indicator 1 p.1 * D.indicator 1 p.2.1.1 * V.indicator 1 p.2.2
  let θ₂ : (E → Node) × LocalPart c → ℝ≥0∞ := fun p =>
    S.indicator 1 p.1 * D.indicator 1 p.2.1.1 * Kc p.2.1 V
  have h0 : Measurable fun p : (E → Node) × LocalPart c =>
      (S.indicator 1 p.1 * D.indicator 1 p.2.1.1 : ℝ≥0∞) :=
    ((measurable_one.indicator hS).comp measurable_fst).mul
      ((measurable_one.indicator hD).comp measurable_snd.fst.fst)
  have h1 : Measurable θ₁ := h0.mul ((measurable_one.indicator hV).comp measurable_snd.snd)
  have h2 : Measurable θ₂ := h0.mul ((Kc.measurable_coe hV).comp measurable_snd.fst)
  have hwx : AEMeasurable (fun z => firstWeight (limCut E m A (primaryReading x.primary z)) k *
      limMass K' (addr k) (x.primary.limit z.1).tree) (limitChartMeasure x.primary c bound) :=
    ((measurable_limWeight E m hA.1 k).comp_aemeasurable rx).mul
      ((measurable_limMass K' (addr k)).comp_aemeasurable (measurable_fst.fst.comp_aemeasurable rx))
  have hqx : AEMeasurable (fun z => (limFilled E (addr k) (x.primary.limit z.1).tree,limLocal L c z))
      (limitChartMeasure x.primary c bound) :=
    ((measurable_limFilled E (addr k)).comp_aemeasurable (measurable_fst.fst.comp_aemeasurable rx)).prodMk
      (measurable_limLocal fx.blocks).aemeasurable
  have hwy : AEMeasurable (fun z => firstWeight (limCut E m A' (primaryReading y.primary z)) k)
      (limitChartMeasure y.primary c bound) := (measurable_limWeight E m hA'.1 k).comp_aemeasurable ry
  have hqy : AEMeasurable (fun z => (limNodes E (y.primary.limit z.1).tree,limLocal N c z))
      (limitChartMeasure y.primary c bound) :=
    ((measurable_limNodes E).comp_aemeasurable (measurable_fst.fst.comp_aemeasurable ry)).prodMk
      (measurable_limLocal fy.blocks).aemeasurable
  let g : ChartInput → ℝ≥0∞ := fun v => ENNReal.ofReal (firstWeight (inputCut E m B v) k *
    limMass K' (addr k) v.1) * (S.indicator 1 (limFilled E (addr k) v.1) * D.indicator 1 v.2)
  have hg : Measurable g :=
    ((measurable_inputWeight E m hA.2.1 k).mul ((measurable_limMass K' (addr k)).comp
      measurable_fst)).ennreal_ofReal.mul (((measurable_one.indicator hS).comp
        ((measurable_limFilled E (addr k)).comp measurable_fst)).mul
          ((measurable_one.indicator hD).comp measurable_snd))
  have free : ∫⁻ p, θ₁ p ∂freeLaw x L c bound A E m k K' = ∫⁻ p, θ₂ p ∂freeLaw x L c bound A E m k K' := by
    rw [freeLaw, lintegral_law hwx hqx h1, lintegral_law hwx hqx h2]
    refine Eq.trans (lintegral_congr_ae ?_) ((free_rule fx hT hg hV).trans (lintegral_congr_ae ?_))
    · filter_upwards [inputCut_eq hA E m] with z hz
      rw [hz]
      exact (mul_assoc _ _ _).symm
    · filter_upwards [inputCut_eq hA E m, kx] with z hz hz'
      rw [hz, hz']
      exact mul_assoc _ _ _
  have unit : ∫⁻ p, θ₁ p ∂unitLaw y N c bound A' E m k = ∫⁻ p, θ₂ p ∂unitLaw y N c bound A' E m k := by
    rw [he, lintegral_smul_measure, lintegral_smul_measure, free]
  rw [unitLaw, lintegral_law hwy hqy h1, lintegral_law hwy hqy h2] at unit
  refine unit.trans (lintegral_congr_ae ?_)
  filter_upwards [ky] with z hz
  rw [hz]
  rfl

end Two
end CriticalFK.P594
