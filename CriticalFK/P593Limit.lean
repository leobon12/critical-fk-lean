import CriticalFK.P593Neutral
import CriticalFK.P594Mixed
import CriticalFK.P1298Weak

/-! P593: neutrality passes to the limit, jointly with the axes and the payloads. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P593
open I01 P594

/-- The finite map with its marks in the corner. -/
def bareOf (u : UnmarkedSample) : PalmSample := ⟨u.1,((⟨u.2.1.1,ST1.cornerMarks _⟩,u.2.1.2),u.2.2)⟩

theorem bareOf_measurable : Measurable bareOf := by
  apply P191.measurable_sigma_out
  intro k
  have hc : Measurable fun M : ST1.F (ST4.size k) => (⟨M,ST1.cornerMarks _⟩ : ST1.Sample (ST4.size k)) := measurable_of_countable _
  exact (P191.measurable_sigma_in k).comp (((hc.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd)

/-- Axes and payloads. -/
abbrev Joint (c : FiniteChartCode) := ChartScales × (Fin c.blocks → BlockPayload)

/-- Axes and payloads of a finite map. -/
def finiteRead (c : FiniteChartCode) (P : ℝ) (r : ∀ b, LocalReading c b) (w : PalmSample × MosaicMarks) : Joint c :=
  (finiteScales c w.1 P w.2,fun b => (actualBlockPair c b w.1 P w.2 (r b)).2)

def limitRead {Ω : Type} (L : BlockLimits Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) : Joint c :=
  ((L.cut c z).1,fun b => (L.actual c b z).2)

/-- Chart events, axes and payloads of the finite maps read neither the area marks nor the unused seeds. -/
def Blind : Prop :=
  ∀ (c : FiniteChartCode) (P : ℝ) (r : ∀ b, LocalReading c b) (z : PalmSample) (m : MosaicMarks),
    (∀ bound, (z,m) ∈ rawChart c bound P ↔ (bareOf (forgetMarks z),usedMarks c m) ∈ rawChart c bound P) ∧
    finiteRead c P r (z,m) = finiteRead c P r (bareOf (forgetMarks z),usedMarks c m)

def jointOf (c : FiniteChartCode) (v : BlockJoint c) : Joint c := (v.2.2.1,fun b => (v.2.1 b).2)

theorem jointOf_continuous (c : FiniteChartCode) : Continuous (jointOf c) :=
  continuous_snd.snd.fst.prodMk (continuous_pi fun b => ((continuous_apply b).comp continuous_snd.fst).snd)

/-- Borel chart events and readings, for every scale. -/
theorem finite_borel (c : FiniteChartCode) (bound : ℕ) (P : ℝ) {r : ∀ b, LocalReading c b} (hr : ∀ b, Measurable (r b)) :
    MeasurableSet (rawChart c bound P) ∧ Measurable fun w : PalmSample × MosaicMarks =>
      ((finitePrimary w.1 P (pairAreaUnit P),fun b => actualBlockPair c b w.1 P w.2 (r b),finiteChartCut c w.1 P w.2) : BlockJoint c) :=
  ⟨measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and (P1115.realized_measurable c P)),
    ((P1157.tree_measurable P).comp measurable_fst).prodMk
      ((measurable_pi_iff.2 fun b => P967.readout_borel.2 c b P (r b) (hr b)).prodMk (P967.cut_borel c P))⟩

section
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders}
  {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}

theorem limitRead_measurable (h : ActualBlockLimits x.primary F L) (c : FiniteChartCode) : Measurable (limitRead L c) :=
  (h.2.1 c).fst.prodMk (measurable_pi_iff.2 fun b => (h.1 c b).snd)

/-- The weight: the conditional probability of B given the tree and the used marks. -/
def weight (x : RawSurfaceData Ω) (c : FiniteChartCode) (q : Kernel S12.PrimaryInput EmbeddedPart)
    (B : Set (SurfaceInput × MosaicMarks)) (z : Ω × MosaicMarks) : ℝ≥0∞ :=
  resample c q ((x.primary.limit z.1).tree,usedMarks c z.2) B

theorem finite_neutral (hB : Blind) (fx : Facts x F L) (hX : AEMeasurable (surfaceInput x) x.primary.law)
    {q : Kernel S12.PrimaryInput EmbeddedPart} [IsMarkovKernel q]
    (hq : x.primary.law.map (fun ω => (neutralPast x ω,embeddedPart x ω)) =
      (x.primary.law.map (neutralPast x)) ⊗ₘ q.comap Prod.fst measurable_fst)
    {B : Set (SurfaceInput × MosaicMarks)} (hBm : MeasurableSet B) (j : ℕ) {A : Set (Joint c)} (hA : MeasurableSet A) :
    ∫⁻ z in finiteChartEvent x.primary c bound j, A.indicator 1 (finiteRead c (x.primary.scale j) (F j c) (x.primary.finite j z.1,z.2)) *
        B.indicator 1 (markedInput x z) ∂x.primary.law.prod mosaicMarkLaw =
      ∫⁻ z in finiteChartEvent x.primary c bound j, A.indicator 1 (finiteRead c (x.primary.scale j) (F j c) (x.primary.finite j z.1,z.2)) *
        weight x c q B z ∂x.primary.law.prod mosaicMarkLaw := by
  have := fx.prob
  obtain ⟨h1, h2⟩ := finite_borel c bound (x.primary.scale j) (fx.borel j c)
  have hr : Measurable (finiteRead c (x.primary.scale j) (F j c)) := (jointOf_continuous c).measurable.comp h2
  have hE : MeasurableSet (finiteChartEvent x.primary c bound j) := h1.preimage ((fx.finite j).prodMap measurable_id)
  let G : UnmarkedSample × MosaicMarks → ℝ≥0∞ := fun u => (rawChart c bound (x.primary.scale j)).indicator
    (fun w => A.indicator 1 (finiteRead c (x.primary.scale j) (F j c) w)) (bareOf u.1,u.2)
  have hG : Measurable G := (((measurable_one.indicator hA).comp hr).indicator h1).comp
    ((bareOf_measurable.comp measurable_fst).prodMk measurable_snd)
  have e : ∀ z : Ω × MosaicMarks, G (forgetMarks (x.primary.finite j z.1),usedMarks c z.2) =
      (finiteChartEvent x.primary c bound j).indicator
        (fun z => A.indicator 1 (finiteRead c (x.primary.scale j) (F j c) (x.primary.finite j z.1,z.2))) z := by
    intro z
    obtain ⟨b1, b2⟩ := hB c (x.primary.scale j) (F j c) (x.primary.finite j z.1) z.2
    have b3 : z ∈ finiteChartEvent x.primary c bound j ↔ _ := b1 bound
    simp only [G]
    by_cases hz : z ∈ finiteChartEvent x.primary c bound j
    · rw [indicator_of_mem hz, indicator_of_mem (b3.1 hz), b2]
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz (b3.2 h)]
  have key := neutral_mean fx.finite hX hq c j hG hBm
  simp only [e] at key
  rw [← lintegral_indicator hE, ← lintegral_indicator hE]
  refine Eq.trans (lintegral_congr fun z => ?_) (key.trans (lintegral_congr fun z => ?_)) <;>
  · by_cases hz : z ∈ finiteChartEvent x.primary c bound j <;> simp [hz, weight]

theorem limit_neutral (hB : Blind) (hx : IsSurfaceBlocks κ x T F L)
    {q : Kernel S12.PrimaryInput EmbeddedPart} [IsMarkovKernel q]
    (hq : x.primary.law.map (fun ω => (neutralPast x ω,embeddedPart x ω)) =
      (x.primary.law.map (neutralPast x)) ⊗ₘ q.comap Prod.fst measurable_fst)
    {B : Set (SurfaceInput × MosaicMarks)} (hBm : MeasurableSet B) :
    ((limitChartMeasure x.primary c bound).restrict (markedInput x ⁻¹' B)).map (limitRead L c) =
      ((limitChartMeasure x.primary c bound).withDensity (weight x c q B)).map (limitRead L c) := by
  have fx := facts_of hx
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have := fx.prob
  have hE : ∀ j, MeasurableSet (finiteChartEvent x.primary c bound j) := fun j =>
    (finite_borel c bound (x.primary.scale j) (fx.borel j c)).1.preimage ((fx.finite j).prodMap measurable_id)
  have hS : ∀ j, Measurable (finiteJointAt x.primary F c j) := fun j =>
    (finite_borel c bound (x.primary.scale j) (fx.borel j c)).2.comp ((fx.finite j).prodMap measurable_id)
  have hJ := (jointOf_continuous c).measurable
  have hSj : ∀ j, Measurable fun z : Ω × MosaicMarks => finiteRead c (x.primary.scale j) (F j c) (x.primary.finite j z.1,z.2) :=
    fun j => hJ.comp (hS j)
  have hS' := limitRead_measurable fx.blocks c
  have hT : AEMeasurable (limitJointAt x.primary L c) (x.primary.law.prod mosaicMarkLaw) := by
    have ht : AEMeasurable (fun z : Ω × MosaicMarks => (x.primary.limit z.1).tree) (x.primary.law.prod mosaicMarkLaw) :=
      measurable_fst.fst.comp_aemeasurable fx.reading
    exact ht.prodMk ((measurable_pi_iff.2 fun b => fx.blocks.1 c b).prodMk (fx.blocks.2.1 c)).aemeasurable
  have hw := fx.blocks.2.2 c bound
  have hfin : IsFiniteMeasure (limitChartMeasure x.primary c bound) := hw.2.1
  -- the weight
  have hg : Measurable fun v : PrimaryReading => resample c q (v.1.1,usedMarks c v.2) B :=
    ((resample c q).measurable_coe hBm).comp (measurable_fst.fst.prodMk ((usedMarks_measurable c).comp measurable_snd))
  have hW : AEMeasurable (weight x c q B) (x.primary.law.prod mosaicMarkLaw) := hg.comp_aemeasurable fx.reading
  have hWl : AEMeasurable (weight x c q B) (limitChartMeasure x.primary c bound) := hW.restrict
  have hWj : ∀ j, AEMeasurable (weight x c q B) (finiteChartMeasure x.primary c bound j) := fun j => hW.restrict
  have hW1 : ∀ z, weight x c q B z ≤ 1 := fun z => prob_le_one
  have hWf : ∀ z, weight x c q B z < ∞ := fun z => (hW1 z).trans_lt ENNReal.one_lt_top
  have hWr : ∀ z, |(weight x c q B z).toReal| ≤ 1 := fun z => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hW1 z)
  -- two limits
  have hM : AEMeasurable (markedInput x) (x.primary.law.prod mosaicMarkLaw) :=
    (hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  have l1 : ∀ f : Joint c →ᵇ ℝ, Tendsto (fun j => ∫ u, f u ∂((finiteChartMeasure x.primary c bound j).restrict (markedInput x ⁻¹' B)).map
      (fun z => finiteRead c (x.primary.scale j) (F j c) (x.primary.finite j z.1,z.2))) atTop
      (𝓝 (∫ u, f u ∂((limitChartMeasure x.primary c bound).restrict (markedInput x ⁻¹' B)).map (limitRead L c))) := by
    intro f
    have h := (hx.2.2.2.2.2.2 c bound {v | v.1 ∈ B} (measurable_fst hBm)).2.2 (f.compContinuous ⟨jointOf c,jointOf_continuous c⟩)
    have hf : Continuous fun v => f (jointOf c v) := f.continuous.comp (jointOf_continuous c)
    have e2 := integral_map (μ := (limitChartMeasure x.primary c bound).restrict (markedInput x ⁻¹' B)) (φ := limitJointAt x.primary L c)
      ((hT.restrict).restrict) hf.measurable.aestronglyMeasurable
    have e1 := fun j => integral_map (μ := (finiteChartMeasure x.primary c bound j).restrict (markedInput x ⁻¹' B))
      (hS j).aemeasurable hf.measurable.aestronglyMeasurable
    rw [integral_map hS'.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    simp only [fun j => integral_map (μ := (finiteChartMeasure x.primary c bound j).restrict (markedInput x ⁻¹' B))
      (hSj j).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact (h.congr e1).trans_eq (congrArg 𝓝 e2)
  have l2 : ∀ f : Joint c →ᵇ ℝ, Tendsto (fun j => ∫ u, f u ∂((finiteChartMeasure x.primary c bound j).withDensity (weight x c q B)).map
      (fun z => finiteRead c (x.primary.scale j) (F j c) (x.primary.finite j z.1,z.2))) atTop
      (𝓝 (∫ u, f u ∂((limitChartMeasure x.primary c bound).withDensity (weight x c q B)).map (limitRead L c))) := by
    intro f
    have key := tendsto_mixed (ν := x.primary.law.prod mosaicMarkLaw) (E := finiteChartEvent x.primary c bound)
      (E' := stableChartEvent x.primary c bound) (S := finiteJointAt x.primary F c) (S' := limitJointAt x.primary L c)
      (r := primaryReading x.primary) (fun j => (hE j).nullMeasurableSet) hw.1 (.of_forall fun z hz => hz)
      (fun j => (hS j).aemeasurable) hT.restrict fx.reading hw.2.2.2.2
      (f.compContinuous ⟨jointOf c,jointOf_continuous c⟩) (H := fun j z => (weight x c q B z).toReal) hg.ennreal_toReal zero_le_one
      (fun j z => hWr z) (fun v => by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
      (fun j => hW.restrict.ennreal_toReal.aestronglyMeasurable) (.of_forall fun z => tendsto_const_nhds)
    have e0 : ∀ (μ : Measure (Ω × MosaicMarks)) (S : Ω × MosaicMarks → Joint c), Measurable S → AEMeasurable (weight x c q B) μ →
        ∫ u, f u ∂(μ.withDensity (weight x c q B)).map S = ∫ z, f (S z) * (weight x c q B z).toReal ∂μ := fun μ S hS hw => by
      rw [integral_map hS.aemeasurable f.continuous.measurable.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ hw (.of_forall hWf)]
      exact integral_congr_ae (.of_forall fun z => mul_comm _ _)
    exact (key.congr fun j => (e0 _ _ (hSj j) (hWj j)).symm).trans_eq (congrArg 𝓝 (e0 _ _ hS' hWl).symm)
  have e : ∀ j, ((finiteChartMeasure x.primary c bound j).restrict (markedInput x ⁻¹' B)).map
      (fun z => finiteRead c (x.primary.scale j) (F j c) (x.primary.finite j z.1,z.2)) =
      ((finiteChartMeasure x.primary c bound j).withDensity (weight x c q B)).map
        (fun z => finiteRead c (x.primary.scale j) (F j c) (x.primary.finite j z.1,z.2)) := by
    intro j
    ext A hA
    have key := finite_neutral (bound := bound) hB fx hX hq hBm j hA
    have hAi : Measurable (A.indicator (1 : Joint c → ℝ≥0∞)) := measurable_one.indicator hA
    have hBn : NullMeasurableSet (markedInput x ⁻¹' B) (finiteChartMeasure x.primary c bound j) :=
      hM.restrict.nullMeasurableSet_preimage hBm
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, lintegral_map hAi (hSj j), lintegral_map hAi (hSj j), ← lintegral_indicator₀ hBn]
    refine Eq.trans (lintegral_congr fun z => ?_) (key.trans (Eq.trans (lintegral_congr fun z => mul_comm _ _)
      (lintegral_withDensity_eq_lintegral_mul₀ (hWj j) (hAi.comp (hSj j)).aemeasurable).symm))
    by_cases hz : markedInput x z ∈ B
    · rw [indicator_of_mem (show z ∈ markedInput x ⁻¹' B from hz), indicator_of_mem hz]; simp
    · rw [indicator_of_notMem (show z ∉ markedInput x ⁻¹' B from hz), indicator_of_notMem hz]; simp
  have f2 : IsFiniteMeasure ((limitChartMeasure x.primary c bound).withDensity (weight x c q B)) :=
    isFiniteMeasure_withDensity ((lintegral_mono hW1).trans_lt (by simp)).ne
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have k := l1 f
  simp only [e] at k
  exact tendsto_nhds_unique k (l2 f)

end
end CriticalFK.P593
