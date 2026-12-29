import CriticalFK.P571Occ
import CriticalFK.P500Chart
import CriticalFK.P30Small
import CriticalFK.I01StatementsActualRecords

/-! P571: the flows of the actual maps, along the small measurements of one sample, satisfy `FlowData`. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem measurement_eq (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) :
    (rawPrototype x).measurement j ω = S15.extremalLength S15.roundArea (rawAnnulus x j ω).through := by
  classical
  have h : S15.firstCandidate ((rawPrototype x).comparison j ω) = some 0 := by
    have hex : ∃ k, (rawPrototype x).comparison j ω k := ⟨0, rfl⟩
    rw [S15.firstCandidate, dite_eq_left hex]
    exact congrArg some (Nat.find_spec hex)
  rw [S15.Prototype.measurement, S15.prototypeMeasurement, h]; rfl

section small
variable {x : RawSurfaceData Ω} {ε : ℝ} {ω : Ω}

theorem small_iff : ω ∈ S15.smallMeasurements (rawPrototype x) ε ↔
    ∀ n, ∃ j, n ≤ j ∧ smallMeasurement x ε ω j := by
  simp only [S15.smallMeasurements, S15.infinitelyOften, mem_iInter, mem_iUnion, exists_prop, ge_iff_le]
  rfl

theorem firstSmall_spec (h : ω ∈ S15.smallMeasurements (rawPrototype x) ε) (n : ℕ) :
    n ≤ firstSmallAfter x ε ω n ∧ smallMeasurement x ε ω (firstSmallAfter x ε ω n) := by
  classical
  have h1 := small_iff.1 h n
  rw [firstSmallAfter, dite_eq_left h1]
  exact Nat.find_spec h1

theorem smallIndex_small (h : ω ∈ S15.smallMeasurements (rawPrototype x) ε) (n : ℕ) :
    smallMeasurement x ε ω (smallIndex x ε ω n) := by
  cases n with
  | zero => exact (firstSmall_spec h 0).2
  | succ n => exact (firstSmall_spec h _).2

theorem smallIndex_strictMono (h : ω ∈ S15.smallMeasurements (rawPrototype x) ε) :
    StrictMono (smallIndex x ε ω) :=
  strictMono_nat_of_lt_succ fun n => (firstSmall_spec h (smallIndex x ε ω n + 1)).1

end small

/-- The conditions on the paths of the annulus, as a closed set. -/
theorem through_facts (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) (P : Measure (S15.Curve ST1.Sphere))
    [IsProbabilityMeasure P] (hP : P (rawAnnulus x j ω).through = 1) :
    ∀ᵐ γ : S15.Curve ST1.Sphere ∂P, range γ ⊆ (rawChartReaders x 32).chartDomain j ω ∧
      range (((rawChartReaders x 32).project j ω).comp γ) ⊆ Metric.closedBall 10 3 ∧
      1 ≤ dist ((rawChartReaders x 32).project j ω (γ ⟨0, by norm_num⟩))
        ((rawChartReaders x 32).project j ω (γ ⟨1, by norm_num⟩)) := by
  have hcomp := P30.isCompact_closedRing
  set R := rawAnnulus x j ω
  have hnorm : Continuous fun z : S15.ClosedRing => ‖z.val‖ :=
    continuous_norm.comp continuous_subtype_val
  have hbd : ∀ o, IsClosed (R.boundary o) := fun o =>
    ((isClosed_eq hnorm continuous_const).isCompact.image R.map.continuous).isClosed
  have hrg : IsClosed (range R.map) := (isCompact_range R.map.continuous).isClosed
  let G : Set (S15.Curve ST1.Sphere) := {γ | γ ⟨0, by norm_num⟩ ∈ R.boundary false} ∩
    ({γ | γ ⟨1, by norm_num⟩ ∈ R.boundary true} ∩ {γ | ∀ t, γ t ∈ range R.map})
  have hG : IsClosed G := by
    refine ((hbd _).preimage (ContinuousEvalConst.continuous_eval_const _)).inter
      (((hbd _).preimage (ContinuousEvalConst.continuous_eval_const _)).inter ?_)
    rw [ofPred_forall]
    exact isClosed_iInter fun t => hrg.preimage (ContinuousEvalConst.continuous_eval_const t)
  have hsub : R.through ⊆ G := by
    rintro γ ⟨h0, h1, hm⟩
    refine ⟨h0, h1, fun t => ?_⟩
    rcases eq_or_lt_of_le t.2.1 with h | h
    · have e : t = ⟨0, by norm_num⟩ := Subtype.ext h.symm
      rw [e]; exact image_subset_range _ _ h0
    rcases eq_or_lt_of_le t.2.2 with h' | h'
    · have e : t = ⟨1, by norm_num⟩ := Subtype.ext h'
      rw [e]; exact image_subset_range _ _ h1
    · exact image_subset_range _ _ (hm t h h')
  have hae : ∀ᵐ γ ∂P, γ ∈ G := (mem_ae_iff_prob_eq_one hG.measurableSet).2
    (le_antisymm prob_le_one (hP ▸ measure_mono hsub))
  -- the chart on the annulus
  have hn : ∀ z : S15.ClosedRing, ‖(10 : ℂ) + z.val‖ < 32 := fun z =>
    (norm_add_le _ _).trans_lt (by have := z.2.2; norm_num; linarith)
  have hproj : ∀ z, (rawChartReaders x 32).project j ω (R.map z) = 10 + z.val := by
    intro z
    change planeExtension 32 ((primaryCoordinate x.primary ω j).symm
      (primaryCoordinate x.primary ω j (pt (10 + z.val)))) = _
    rw [Homeomorph.symm_apply_apply]
    exact P500.PlaneExtensionExists_of 32 _ (hn z).le
  filter_upwards [hae] with γ hγ
  obtain ⟨⟨z0, hz0, e0⟩, ⟨z1, hz1, e1⟩, hr⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨z, hz⟩ := hr t
    rw [← hz]
    exact ⟨pt (10 + z.val), ⟨_, by simpa using hn z, rfl⟩, rfl⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨z, hz⟩ := hr t
    change (rawChartReaders x 32).project j ω (γ t) ∈ _
    rw [← hz, hproj, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    linarith [z.2.2]
  · rw [← e0, ← e1, hproj, hproj, dist_eq_norm, add_sub_add_left_eq_sub, norm_sub_rev]
    have h2 : ‖z0.val‖ = 1 := by simpa using hz0
    have h3 : ‖z1.val‖ = 2 := by simpa using hz1
    have := norm_sub_norm_le z1.val z0.val
    linarith

/-- **The flows of one good sample.** -/
theorem flowData {x : RawSurfaceData Ω} {ε : ℝ} (hx : ∀ j, 0 < (rawPrototype x).quantile ε j)
    (hr : RawFlowSpec x (finiteRawFlow x)) {ω : Ω}
    (hω : ω ∈ S15.smallMeasurements (rawPrototype x) ε) {c C a : ℝ} (hc : 0 < c) (hC : 0 < C)
    (ha : 0 < a) (hb : ∀ U : Set ℂ, chartOrdinaryTest 32 U →
      S15.DensityBudgetOn (fun j => (rawChartReaders x 32).area j ω)
        (fun j => (rawChartReaders x 32).project j ω)
        (fun j => (rawChartReaders x 32).chartDomain j ω) ((rawPrototype x).quantile ε) U c C a) :
    FlowData S15.roundArea (fun n => (rawChartReaders x 32).project (smallIndex x ε ω n) ω)
      (fun n => (rawChartReaders x 32).chartDomain (smallIndex x ε ω n) ω)
      (fun n => (rawPrototype x).quantile ε (smallIndex x ε ω n))
      (fun n => finiteRawFlow x (smallIndex x ε ω n) ω) c C a where
  b_pos n := hx _
  c_pos := hc
  C_pos := hC
  a_pos := ha
  prob n := (hr.2 _ ω).1
  paths n := by
    have := (hr.2 (smallIndex x ε ω n) ω).1
    exact through_facts x _ ω _ (hr.2 _ ω).2.1
  flow n := by
    obtain ⟨σ, hσ, hE⟩ := (hr.2 (smallIndex x ε ω n) ω).2.2
    refine ⟨σ, hσ, hE.trans ?_⟩
    have h1 := smallIndex_small hω n
    rw [smallMeasurement, measurement_eq] at h1
    refine (mul_le_mul_right h1 2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  budget U hU hUc := by
    have hsub : closure U ⊆ Metric.closedBall 10 5 := hUc.trans Metric.ball_subset_closedBall
    have hout : ∀ z : ℂ, 5 ≤ dist z 10 → z ∉ closure U := fun z hz h =>
      absurd (Metric.mem_ball.1 (hUc h)) (not_lt.2 hz)
    have h1 : chartOrdinaryTest 32 U := by
      refine ⟨hU, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hsub,
        hUc.trans (Metric.ball_subset_ball' ?_), hout 0 ?_, hout 1 ?_⟩
      · rw [dist_zero_right]; norm_num
      · rw [dist_comm, dist_zero_right]; norm_num
      · rw [dist_eq_norm]; norm_num
    filter_upwards [hb U h1] with N ⟨g, hg⟩
    exact ⟨fun n => g (smallIndex x ε ω n), (smallIndex_strictMono hω).tendsto_atTop.eventually hg⟩

theorem smallFlows_eq (x : RawSurfaceData Ω) (ε : ℝ) (ω : Ω) : smallRawFlows x ε ω = fun n =>
    (finiteRawFlow x (smallIndex x ε ω n) ω).map
      (fun γ => ((rawChartReaders x 32).project (smallIndex x ε ω n) ω).comp γ) := rfl

theorem clockedFlows_eq (x : RawSurfaceData Ω) (ε : ℝ) (ω : Ω) : clockedRawFlows x ε ω =
    clocked (fun n => (rawChartReaders x 32).project (smallIndex x ε ω n) ω)
      (fun n => finiteRawFlow x (smallIndex x ε ω n) ω) := rfl

/-- The law of the prototype does not charge null sets of the experiment. -/
theorem law_ac (x : RawSurfaceData Ω) : (rawPrototype x).law ≪ x.primary.law :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

theorem small_measurable {x : RawSurfaceData Ω} (h : ∀ j, Measurable ((rawPrototype x).measurement j))
    (ε : ℝ) : MeasurableSet (S15.smallMeasurements (rawPrototype x) ε) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_le (h j) measurable_const

/-- The threshold of U8.5-advance for one array of records. -/
def threshold (h : I01.U8_5_advance_actual) {y : ℕ → ℕ → RawSurfaceData Ω} {level : ℕ → ℝ}
    (hy : IsRecordArray y level) : ℝ := min (h Ω y level _ hy.1).choose (1/8)

theorem threshold_pos (h : I01.U8_5_advance_actual) {y : ℕ → ℕ → RawSurfaceData Ω} {level : ℕ → ℝ}
    (hy : IsRecordArray y level) : 0 < threshold h hy :=
  lt_min (h Ω y level _ hy.1).choose_spec.1 (by norm_num)

theorem threshold_lt (h : I01.U8_5_advance_actual) {y : ℕ → ℕ → RawSurfaceData Ω} {level : ℕ → ℝ}
    (hy : IsRecordArray y level) : threshold h hy < 1/4 := (min_le_right _ _).trans_lt (by norm_num)

/-- The flows of almost every sample with infinitely many small measurements satisfy `FlowData`. -/
def GoodFlows (x : RawSurfaceData Ω) (ε : ℝ) : Prop :=
  ∃ c C a : ℝ, ∀ᵐ ω ∂(rawPrototype x).law.restrict (S15.smallMeasurements (rawPrototype x) ε),
    ω ∈ S15.smallMeasurements (rawPrototype x) ε ∧
    FlowData S15.roundArea (fun n => (rawChartReaders x 32).project (smallIndex x ε ω n) ω)
      (fun n => (rawChartReaders x 32).chartDomain (smallIndex x ε ω n) ω)
      (fun n => (rawPrototype x).quantile ε (smallIndex x ε ω n))
      (fun n => finiteRawFlow x (smallIndex x ε ω n) ω) c C a

/-- For almost every sample with infinitely many small measurements the flows satisfy `FlowData`. -/
theorem ae_flowData (h1 : I01.U8_5_advance_actual) (h2 : I01.D8_3_prototype_realized)
    (h3 : I01.RawFlowRealization) {y : ℕ → ℕ → RawSurfaceData Ω} {level : ℕ → ℝ} (hy : IsRecordArray y level)
    {n : ℕ} (hn : level n < threshold h1 hy) : GoodFlows (y n 0) (level n) := by
  obtain ⟨hchart, hpos, -, -, -⟩ := hy.row n
  obtain ⟨c, C, a, hc, hC, ha, hb⟩ := (h1 Ω y level _ hy.1).choose_spec.2 n (hn.trans_le (min_le_left _ _)) 32
    (by norm_num)
  have hm := small_measurable (fun j => ((h2 Ω (y n 0) hchart).2.1 j).1) (level n)
  refine ⟨c, C, a, ?_⟩
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae ((law_ac (y n 0)).ae_le hb)] with ω hω hbω
  exact ⟨hω, flowData hpos (h3 Ω (y n 0) hchart) hω hc hC ha hbω⟩

theorem tight_of {x : RawSurfaceData Ω} {ε : ℝ} (h : GoodFlows x ε) :
    ∀ᵐ ω ∂(rawPrototype x).law.restrict (S15.smallMeasurements (rawPrototype x) ε),
      S15.U8_5_tight (smallRawFlows x ε ω) prototypeCompact 1 ∧
      RawFlowCluster x ε ω (limitingRawFlow x ε ω) ∧
      S15.FlowIn (limitingRawFlow x ε ω) prototypeCompact 1 := by
  obtain ⟨c, C, a, h⟩ := h
  filter_upwards [h] with ω ⟨_, hω⟩
  have hcl : ∃ Q, RawFlowCluster x ε ω Q := by
    obtain ⟨r, Q, hr, hQ⟩ := cluster hω; exact ⟨Q, r, hr, hQ⟩
  have hlim : RawFlowCluster x ε ω (limitingRawFlow x ε ω) := by
    rw [limitingRawFlow, dite_eq_left hcl]; exact hcl.choose_spec
  refine ⟨tight hω, hlim, ?_⟩
  obtain ⟨r, _, hQ⟩ := hlim
  exact flowIn_limit (fun j => flowIn_clocked hω (r j)) hQ

/-- **U8.5-tight, p.146, at record scales.** -/
theorem U8_5_tight_repaired_of (h1 : CriticalFK.I01.U8_5_advance_actual)
    (h2 : CriticalFK.I01.D8_3_prototype_realized) (h3 : CriticalFK.I01.RawFlowRealization) :
    CriticalFK.I01.U8_5_tight_repaired := fun _ _ _ _ hy =>
  ⟨threshold h1 hy, threshold_pos h1 hy, threshold_lt h1 hy, fun _ hn => tight_of (ae_flowData h1 h2 h3 hy hn)⟩

theorem occupation_of {x : RawSurfaceData Ω} {ε : ℝ} (h : GoodFlows x ε) :
    ∀ᵐ ω ∂(rawPrototype x).law.restrict (S15.smallMeasurements (rawPrototype x) ε),
      S15.U8_5_occupation (limitingRawFlow x ε ω) := by
  obtain ⟨c, C, a, h⟩ := h
  filter_upwards [h] with ω ⟨_, hω⟩
  have hcl : ∃ Q, RawFlowCluster x ε ω Q := by
    obtain ⟨r, Q, hr, hQ⟩ := cluster hω; exact ⟨Q, r, hr, hQ⟩
  have hlim : RawFlowCluster x ε ω (limitingRawFlow x ε ω) := by
    rw [limitingRawFlow, dite_eq_left hcl]; exact hcl.choose_spec
  obtain ⟨r, hr, hQ⟩ := hlim
  exact occupation hω hr hQ

/-- **U8.5-occupation, pp.146--147, at record scales.** -/
theorem U8_5_occupation_repaired_of (h1 : CriticalFK.I01.U8_5_advance_actual)
    (h2 : CriticalFK.I01.D8_3_prototype_realized) (h3 : CriticalFK.I01.RawFlowRealization) :
    CriticalFK.I01.U8_5_occupation_repaired := fun _ _ _ _ hy =>
  ⟨threshold h1 hy, threshold_pos h1 hy, threshold_lt h1 hy, fun _ hn => occupation_of (ae_flowData h1 h2 h3 hy hn)⟩

end CriticalFK.P571

#print axioms CriticalFK.P571.U8_5_tight_repaired_of
#print axioms CriticalFK.P571.U8_5_occupation_repaired_of
#print axioms CriticalFK.P571.through_facts
