import CriticalFK.P1192Chain
import CriticalFK.P551Marks
import CriticalFK.P562Scales
import CriticalFK.P564Joint
import CriticalFK.P505

/-! P1192: from the finite scales to almost every limit scale. The cuts converge in law only, so a
strict inequality passes to the limit when it holds with a gap from some size on. Conversely a fact which
follows from the key holds with conditional probability tending to 1. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1192
open I01 P564

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode}

/-- The three named Borel statements which `P564` uses. -/
structure BorelReads : Prop where
  block : CriticalFK.I01.BlockReadoutBorel
  cut : CriticalFK.I01.ChartCutBorel
  marks : CriticalFK.I01.ChartMarkingFinite

/-- A bump: 1 where f is not positive, 0 where f is at least δ. -/
def bump (δ t : ℝ) : ℝ := max 0 (min 1 (1 - t / δ))

theorem bump_mem (δ t : ℝ) : 0 ≤ bump δ t ∧ bump δ t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem bump_one {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ 0) : bump δ t = 1 := by
  have : t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hδ.le
  rw [bump, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem bump_zero {δ t : ℝ} (hδ : 0 < δ) (h : δ ≤ t) : bump δ t = 0 := by
  have : 1 ≤ t / δ := (one_le_div hδ).2 h
  rw [bump, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem bump_continuous (δ : ℝ) : Continuous (bump δ) := by unfold bump; fun_prop

/-- The box of the marks of a chart, with finite mass. -/
def box (c : FiniteChartCode) (bound : ℕ) : Set (Ω × MosaicMarks) :=
  univ ×ˢ (univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound)

theorem box_finite [IsProbabilityMeasure p.law] (c : FiniteChartCode) (bound : ℕ) :
    (p.law.prod mosaicMarkLaw) (box c bound) < ∞ := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hbox : (Measure.count : Measure (List ℕ))
      (P551.rankBox (mosaicRequests c.key.requests).length bound) < ∞ :=
    Measure.count_apply_lt_top.mpr (P551.rankBox_finite _ _)
  have hm : mosaicMarkLaw (univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound) < ∞ := by
    simpa [mosaicMarkLaw, Measure.prod_prod] using hbox
  simpa only [box, Measure.prod_prod, measure_univ, one_mul] using hm

theorem event_box {bound j : ℕ} : finiteChartEvent p c bound j ⊆ box c bound := fun _ hz =>
  ⟨mem_univ _,mem_univ _,hz.1.1.1,hz.1.2⟩

theorem key_scales (hc : c.Separable) {j : ℕ} {bound : ℕ} {z : Ω × MosaicMarks}
    (hz : z ∈ finiteChartEvent p c bound j) : keyScales c (p.scale j) (finiteKey p c j z) =
      finiteScales c (p.finite j z.1) (p.scale j) z.2 :=
  P562.KeyScalesExact_of c _ _ _ hc hz.2

/-- **Strict inequalities pass to the limit scales.** -/
theorem positive_limit (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads)
    (bound : ℕ) {f : ChartScales → ℝ} (hf : Continuous f)
    (hω : ∀ᵐ ω ∂p.law, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ m, c.Realized (p.finite j ω) (p.scale j) m →
      δ ≤ f (finiteScales c (p.finite j ω) (p.scale j) m)) :
    ∀ᵐ z ∂limitChartMeasure p c bound, 0 < f (L.cut c z).1 := by
  have hprob : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  let W := (p.law.prod mosaicMarkLaw).restrict (box c bound)
  have hW : IsFiniteMeasure W := ⟨by simpa [W] using box_finite (p := p) c bound⟩
  let E := finiteChartEvent p c bound
  let Q : ℕ → Ω × MosaicMarks → ℝ := fun j z => f (keyScales c (p.scale j) (finiteKey p c j z))
  have hQ : ∀ j, Measurable (Q j) := fun j =>
    (measurable_of_countable fun k => f (keyScales c (p.scale j) k)).comp
      (finiteKey_measurable (h.1.1.2.1 j).2.1)
  have hE : ∀ j, NullMeasurableSet (E j) (p.law.prod mosaicMarkLaw) := fun j => (B.marks Ω p h.1 c bound j).1
  let δ : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
  have hδ : ∀ N, 0 < δ N := fun N => Nat.one_div_pos_of_nat
  let D : ℕ → Set (Ω × MosaicMarks) := fun N => ⋃ j, ⋃ _ : N ≤ j, E j ∩ {z | Q j z < δ N}
  have hD : ∀ N, NullMeasurableSet (D N) W := fun N =>
    .iUnion fun j => .iUnion fun _ => ((hE j).mono_ac Measure.restrict_le_self.absolutelyContinuous).inter
      (measurableSet_lt (hQ j) measurable_const).nullMeasurableSet
  have hanti : Antitone D := fun N M hNM z hz => by
    obtain ⟨j,hj,h1,h2⟩ := mem_iUnion₂.1 hz
    have h3 : δ M ≤ δ N := Nat.one_div_le_one_div hNM
    exact mem_iUnion₂.2 ⟨j,hNM.trans hj,h1,(show Q j z < δ M from h2).trans_le h3⟩
  have hnull : W (⋂ N, D N) = 0 := by
    have h1 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ m,
        c.Realized (p.finite j z.1) (p.scale j) m →
          δ ≤ f (finiteScales c (p.finite j z.1) (p.scale j) m) :=
      Measure.quasiMeasurePreserving_fst.ae hω
    refine measure_mono_null (fun z hz => ?_) (Measure.restrict_le_self.absolutelyContinuous (ae_iff.1 h1))
    rintro ⟨η,hη,hj⟩
    obtain ⟨J,hJ⟩ := eventually_atTop.1 hj
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt hη
    obtain ⟨j,hj,h2,h3⟩ := mem_iUnion₂.1 (mem_iInter.1 hz (max N J))
    have h4 := hJ j ((le_max_right _ _).trans hj) z.2 h2.2
    rw [← key_scales hc h2] at h4
    have h5 : δ (max N J) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div (le_max_left _ _)
    exact absurd h3 (not_lt.2 (h5.trans (hN.le.trans h4)))
  have hlim : Tendsto (fun N => W (D N)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop hD hanti ⟨0,measure_ne_top _ _⟩
  obtain ⟨hactual,hcut,hjoint⟩ := h.2.2.2
  obtain ⟨-,hfinL,hfin,hweak,-⟩ := hjoint c bound
  let ν := limitChartMeasure p c bound
  have hlimM : Measurable fun z : Ω × MosaicMarks => ((p.limit z.1).tree,(fun b => L.actual c b z),L.cut c z) :=
    (h.1.1.2.2.1.2.1.comp measurable_fst).prodMk ((measurable_pi_iff.2 (hactual c)).prodMk (hcut c))
  have hread : Continuous fun e : BlockJoint c => e.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hbad : MeasurableSet {z | f (L.cut c z).1 ≤ 0} :=
    measurableSet_le (hf.measurable.comp (measurable_fst.comp (hcut c))) measurable_const
  have main : ∀ N, ν {z | f (L.cut c z).1 ≤ 0} ≤ W (D N) := by
    intro N
    let φ : BlockJoint c →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun e => bump (δ N) (f e.2.2.1)) ((bump_continuous _).comp (hf.comp hread)) 1 fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bump_mem _ _).1]; exact (bump_mem _ _).2
    have h0 : ∀ e, 0 ≤ φ e := fun e => (bump_mem _ _).1
    have hφ : Measurable φ := (bump_continuous (δ N)).measurable.comp
      (hf.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
    have up : ∀ j ≥ N, ∫ e, φ e ∂finiteChartJoint p F c bound j ≤ (W (D N)).toReal := by
      intro j hj
      have hm : Measurable (finiteJointAt p F c j) :=
        finiteJoint_measurable (h.1.1.2.1 j).2.1 (h.1.1.2.1 j).1 CriticalFK.P505.FiniteFanRealization_of B.block B.cut h.2.1.1
      have h1 : ∫ e, φ e ∂finiteChartJoint p F c bound j =
          ∫ z, φ (finiteJointAt p F c j z) ∂finiteChartMeasure p c bound j :=
        integral_map hm.aemeasurable hφ.aestronglyMeasurable
      have hB : MeasurableSet {z | Q j z < δ N} := measurableSet_lt (hQ j) measurable_const
      have hfj := hfin j
      have h2 : ∫ z, φ (finiteJointAt p F c j z) ∂finiteChartMeasure p c bound j ≤
          ∫ z, {z | Q j z < δ N}.indicator (fun _ => (1:ℝ)) z ∂finiteChartMeasure p c bound j := by
        refine integral_mono_of_nonneg (.of_forall fun z => h0 _)
          ((integrable_const (1:ℝ)).indicator hB) ?_
        filter_upwards [ae_restrict_mem₀ (hE j)] with z hz
        by_cases hzq : Q j z < δ N
        · rw [indicator_of_mem (by exact hzq)]; exact (bump_mem _ _).2
        · rw [indicator_of_notMem (by exact hzq)]
          refine (bump_zero (hδ N) ?_).le
          have := not_lt.1 hzq
          dsimp only [Q] at this
          rwa [key_scales hc hz] at this
      rw [h1]
      refine h2.trans ?_
      rw [integral_indicator_const _ hB, smul_eq_mul, mul_one]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      rw [finiteChartMeasure, Measure.restrict_apply hB, Measure.restrict_apply₀' ?_]
      · refine measure_mono fun z hz => ⟨mem_iUnion₂.2 ⟨j,hj,hz.2,hz.1⟩,event_box hz.2⟩
      · exact ((MeasurableSet.univ.prod (MeasurableSet.univ.prod
          (P551.rankBox_finite _ _).measurableSet))).nullMeasurableSet
    have lim := le_of_tendsto (hweak.2.2 φ) (eventually_atTop.2 ⟨N,up⟩)
    have low : (ν {z | f (L.cut c z).1 ≤ 0}).toReal ≤ ∫ e, φ e ∂limitChartJoint p L c bound := by
      rw [show ∫ e, φ e ∂limitChartJoint p L c bound = ∫ z, bump (δ N) (f (L.cut c z).1) ∂ν from
        integral_map hlimM.aemeasurable hφ.aestronglyMeasurable]
      rw [← mul_one (ν _).toReal, ← smul_eq_mul, ← Measure.real, ← integral_indicator_const _ hbad]
      refine integral_mono_of_nonneg (.of_forall fun z => indicator_nonneg (fun _ _ => zero_le_one) _) ?_
        (.of_forall fun z => ?_)
      · refine Integrable.of_bound (C := 1) ?_ (.of_forall fun z => ?_)
        · exact ((bump_continuous _).measurable.comp
            (hf.measurable.comp (measurable_fst.comp (hcut c)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (bump_mem _ _).1]; exact (bump_mem _ _).2
      · dsimp only
        by_cases hz : f (L.cut c z).1 ≤ 0
        · rw [indicator_of_mem (by exact hz), bump_one (hδ N) hz]
        · rw [indicator_of_notMem (by exact hz)]; exact (bump_mem _ _).1
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (low.trans lim)
  rw [ae_iff]
  simp only [not_lt]
  exact le_antisymm (ge_of_tendsto' hlim main) zero_le

/-- **What follows from the key, up to null sets, holds surely.** -/
theorem surely_of_key (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads)
    {bound : ℕ} {s : ChartScales} {T : ℕ → Ω → Prop} (hT : ∀ j, ∀ᵐ ω ∂p.law, T j ω)
    {A : ℕ → Ω × MosaicMarks → Prop}
    (hA : ∀ σ : ℕ → ChartScales, Tendsto σ atTop (𝓝 s) → ∀ᶠ j in atTop, ∀ z, T j z.1 →
      c.Realized (p.finite j z.1) (p.scale j) z.2 →
        finiteScales c (p.finite j z.1) (p.scale j) z.2 = σ j → A j z) :
    Surely p c bound s A := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  intro κ hκ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hA _ hκ.2] with j hj
  have hk : MeasurableSet {z | finiteKey p c j z = κ j} :=
    finiteKey_measurable (h.1.1.2.1 j).2.1 (measurableSet_singleton _)
  have h1 : ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j :=
    ae_restrict_mem₀ (B.marks Ω p h.1 c bound j).1
  have h2 : ∀ᵐ z ∂finiteChartMeasure p c bound j, T j z.1 :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (hT j))
  suffices hall : ∀ᵐ z ∂givenKey p c bound j (κ j), A j z from (ae_iff.1 hall).symm
  have hac : givenKey p c bound j (κ j) ≪ finiteChartMeasure p c bound j :=
    ProbabilityTheory.cond_absolutelyContinuous
  have h3 : ∀ᵐ z ∂givenKey p c bound j (κ j), finiteKey p c j z = κ j :=
    ProbabilityTheory.ae_cond_mem hk
  filter_upwards [hac.ae_le h1, hac.ae_le h2, h3] with z z1 z2 z3
  exact hj z z2 z1.2 (by rw [← key_scales hc z1, z3])

end CriticalFK.P1192
