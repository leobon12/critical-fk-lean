import CriticalFK.P1341Support

/-! P1341: `P1289.Gap3` from the one remaining input, that a limit continuation which is not fresh
stays away from its target before its lifetime. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open I01 P559 P1289 P1291

/-- Every limit continuation stays away from its target before its lifetime. -/
def Positive : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω),
    IsBlockExtraction p F L → ∀ c, c.Separable → ∀ (b : Fin c.blocks) bound i,
      ∀ᵐ x ∂limitChartJoint p L c bound, Away c b i x

theorem normalized_null {X : Type} [MeasurableSpace X] (x₀ : X) {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (h : μ s = 0) (h0 : x₀ ∉ s) : normalized x₀ μ s = 0 := by
  unfold normalized
  split_ifs
  · rw [Measure.dirac_apply' _ hs, indicator_of_notMem h0]
  · rw [Measure.smul_apply, h, smul_zero]

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- Graph points of the used records of the stages from N on. -/
def Tail (p : PrimaryData Ω) (F : LocalReaders) (c : FiniteChartCode) (B : BlockJoint c → Bool)
    (ι : ℕ → ℕ) (N : ℕ) : Set (BlockJoint c × Bool) :=
  {v | ∃ j ≥ N, Used p F c (ι j) v.1 ∧ v.2 = B v.1}

theorem used_ae {p : PrimaryData Ω} {F : LocalReaders} (hp : IsMarkedPrimaryExtraction p)
    {c : FiniteChartCode} (hm : ∀ j, Measurable (finiteJointAt p F c j)) (bound j : ℕ)
    {s : Set (BlockJoint c)} (hs : MeasurableSet s) (h : ∀ y, Used p F c j y → y ∉ s) :
    normalized (emptyJoint c) (finiteChartJoint p F c bound j) s = 0 := by
  refine normalized_null _ hs ?_ (h _ (.inl rfl))
  change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) s = 0
  rw [Measure.map_apply (hm j) hs, finiteChartMeasure, Measure.restrict_apply (hm j hs)]
  have hbit : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
    have h := P1311.start_bit (p.scale j)
    rw [← (hp.1.2.1 j).2.2] at h
    exact ae_of_ae_map (hp.1.2.1 j).2.1.aemeasurable h
  have : SFinite mosaicMarkLaw := by
    have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
    unfold mosaicMarkLaw; infer_instance
  have hbit' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, (p.finite j z.1).2.2.2 = false :=
    Measure.quasiMeasurePreserving_fst.ae hbit
  refine measure_mono_null ?_ (ae_iff.1 hbit')
  rintro z ⟨hz, he⟩ hb
  exact h _ (.inr ⟨z, rfl, hb, he.2⟩) hz

/-- Almost every point of a marked limit is a limit of graph points of used records. -/
theorem marked_support {p : PrimaryData Ω} {F : LocalReaders} (hp : IsMarkedPrimaryExtraction p)
    {c : FiniteChartCode} (hm : ∀ j, Measurable (finiteJointAt p F c j)) {bound : ℕ}
    {B : BlockJoint c → Bool} (hB : Measurable B) {ν : Measure (BlockJoint c)} {ι : ℕ → ℕ}
    {η : Measure (BlockJoint c × Bool)}
    (hη : MarkedLimit (emptyJoint c) B (finiteChartJoint p F c bound) ν ι η) :
    ∀ᵐ v ∂η, ∀ N, v ∈ closure (Tail p F c B ι N) := by
  have hnb : P1290.Nice Bool := ⟨inferInstance, inferInstance, inferInstance⟩
  have hn := (P1290.nice_joint c).prod hnb
  have := hn.pm
  have := hn.bo
  refine ae_all_iff.2 fun N => ?_
  have hw : S03.WeakLimit (fun j => markedLaw (emptyJoint c) B (finiteChartJoint p F c bound (ι (j + N)))) η :=
    ⟨fun j => hη.2.2.1 (j + N), hη.2.2.2.1,
      fun f => (hη.2.2.2.2 f).comp (tendsto_add_atTop_nat N)⟩
  refine ae_iff.2 (P1290.closed_support _ _ _ hw isClosed_closure fun j => ?_)
  have hg : Measurable fun x : BlockJoint c => (x, B x) := measurable_id.prodMk hB
  have hC : MeasurableSet (closure (Tail p F c B ι N))ᶜ :=
    (@IsClosed.measurableSet _ _ _ _ hn.bo.opensMeasurable isClosed_closure).compl
  unfold markedLaw
  rw [Measure.map_apply hg hC]
  exact used_ae hp hm bound _ (hg hC) fun y hy h => h (subset_closure ⟨j + N, by omega, hy, rfl⟩)

theorem marked_agrees {p : PrimaryData Ω} {F : LocalReaders} (hp : IsMarkedPrimaryExtraction p)
    {c : FiniteChartCode} {b : Fin c.blocks} {n : ℕ} {ι : ℕ → ℕ} (hι : StrictMono ι)
    {v : BlockJoint c × Bool} (hv : ∀ N, v ∈ closure (Tail p F c (jointPrefix c b n) ι N))
    (ha : Away c b (prefixTest n).1 v.1) (hs : jointStrict c b n v.1)
    (hc : activeCompatible c b n v.1) : v.2 = true := by
  by_contra hf
  have hf : v.2 = false := by simpa using hf
  have hnb : P1290.Nice Bool := ⟨inferInstance, inferInstance, inferInstance⟩
  have := ((P1290.nice_joint c).prod hnb).pm
  let : PseudoMetricSpace (BlockJoint c × Bool) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  have h : ∀ k : ℕ, ∃ u ∈ Tail p F c (jointPrefix c b n) ι k, dist v u < 1 / (k + 1 : ℝ) :=
    fun k => Metric.mem_closure_iff.1 (hv k) _ (by positivity)
  choose u hu hd using h
  choose J hJ hused hmark using hu
  have hlim : Tendsto u atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]; exact (hd k).le
  have hJ' : Tendsto (fun k => ι (J k)) atTop atTop :=
    hι.tendsto_atTop.comp (tendsto_atTop_mono hJ tendsto_id)
  refine limit_agrees F hp.1.1 hJ' hused ((continuous_fst.tendsto v).comp hlim) hs hc ha ?_
  have h2 := ((continuous_snd.tendsto v).comp hlim).eventually
    ((isOpen_discrete {w : Bool | w = false}).mem_nhds hf)
  filter_upwards [h2] with k hk
  exact (hmark k).symm.trans hk
end

/-- **The target from positivity.** -/
theorem Gap3_of_positive (h : Positive) : P1289.Gap3 := by
  intro _ _ hf hread hcut Ω _ p F L hp c hsep b bound n ι hι _ η hη
  have hm := FiniteReaders_of hread hcut hf Ω p F L hp c hsep
  have haway : ∀ᵐ v ∂η, Away c b (prefixTest n).1 v.1 := by
    have h1 := h Ω p F L hp c hsep b bound (prefixTest n).1
    have h2 : normalized (emptyJoint c) (limitChartJoint p L c bound)
        {x | Away c b (prefixTest n).1 x}ᶜ = 0 :=
      normalized_null _ (measurableSet_away c b _).compl (ae_iff.1 h1)
        (fun h => h fun hm => by simp [emptyJoint, freshMode] at hm)
    rw [← hη.2.1] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable (ae_iff.2 h2)
  filter_upwards [marked_support hp.1 hm (TestReaders_of c b n).2 hη, haway] with v hv ha hs hc
  exact marked_agrees hp.1 hι hv ha hs hc

#print axioms Gap3_of_positive
end CriticalFK.P1341
