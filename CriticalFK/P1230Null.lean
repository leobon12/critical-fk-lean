import CriticalFK.P1230Path

/-! P1230: almost every height is passed by a jump of the corner path, and so almost every entry of the root list which was not read. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open S48 S07 P660 P908

/-- A height is separated from the raw path up to `H`. -/
def RawSep (H : ℝ≥0) (w : RawPath) (a : Side) (h : ℝ) : Prop :=
  ∃ n : ℕ, ∀ t ≤ H, 1 / ((n : ℝ) + 1) ≤ |sidePath (0, w) a t - h|

theorem rawSep_null (H : ℝ≥0) (a : Side) (h : ℝ) (μ : Measure RawPath) [SFinite μ] : NullMeasurableSet {w | RawSep H w a h} μ := by
  have hp : Measurable fun p : RawPath × ℝ≥0 => (((0 : ℝ≥0∞), p.1), p.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have key : ∀ n : ℕ, NullMeasurableSet {w : RawPath | ∀ t ≤ H, 1 / ((n : ℝ) + 1) ≤ |sidePath (0, w) a t - h|} μ := fun n => by
    have hq := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (Y := ℝ≥0)
      (E := {p | p.2 ≤ H ∧ |sidePath (0, p.1) a p.2 - h| < 1 / ((n : ℝ) + 1)})
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt (((P142.measurable_side_joint a).comp hp).sub measurable_const).abs measurable_const))
    convert hq.compl using 1
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_lt]
  have e : {w | RawSep H w a h} = ⋃ n : ℕ, {w : RawPath | ∀ t ≤ H, 1 / ((n : ℝ) + 1) ≤ |sidePath (0, w) a t - h|} := by
    ext w; simp [RawSep]
  rw [e]
  exact .iUnion key

theorem raw_sep {P : Measure RawPath} (hP : IsRawCauchyLaw P) (a : Side) {h : ℝ} (hh : h ≠ 0) (H : ℝ≥0) : ∀ᵐ w ∂P, RawSep H w a h := by
  filter_upwards [P164.raw_avoids hP a hh] with w hw
  obtain ⟨ε, hε, h1⟩ := hw H
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, fun t ht => hn.le.trans (h1 t ht)⟩

theorem corner_sep {P : Measure RawPath} (hP : IsRawCauchyLaw P) {Q : Measure CornerPath} {z : ℝ × ℝ}
    (hQ : S07.IsCornerTransform P z Q) (a : Side) {h : ℝ} (hh : h ≠ coordinate a z) : ∀ᵐ v ∂Q, Sep v a h := by
  have hD (H : ℝ≥0) : ∀ᵐ v ∂Q, (H : ℝ≥0∞) < v.1 → RawSep H (P145.stopPath H v.2) a h := by
    have h1 := P149.corner_prefix_avoids hQ H (B := {w | RawSep H w a h}ᶜ)
      (fun μ _ => (rawSep_null H a h μ).compl)
      ((raw_sep hP a (sub_ne_zero.2 hh) H).mono fun w hw => not_not.mpr (by
        obtain ⟨n, hn⟩ := hw
        refine ⟨n, fun t ht => (hn t ht).trans_eq (congrArg abs ?_)⟩
        cases a <;> simp [sidePath, coordinate, P145.stopPath, P145.shiftPath, F04.stoppedPrefix, F04.translatedPath, min_eq_left ht] <;> ring))
    simpa only [Set.mem_compl_iff, mem_ofPred_eq, not_not] using h1
  let D := TopologicalSpace.denseSeq ℝ≥0
  filter_upwards [ae_all_iff.2 (fun n : ℕ => hD (D n)), hQ.2.2.1] with v hvD hv H hH
  have ht' : H < v.1.toNNReal := ENNReal.coe_lt_coe.1 (by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using hH)
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 ht')
  have hnT : (D n : ℝ≥0∞) < v.1 := by simpa only [ENNReal.coe_toNNReal hv.2.2.1.ne] using ENNReal.coe_lt_coe.2 hn.2
  obtain ⟨m, hm⟩ := hvD n hnT
  refine ⟨_, Nat.one_div_pos_of_nat (n := m), fun t ht => (hm t (ht.trans hn.1.le)).trans_eq ?_⟩
  have hl : t ≤ D n := ht.trans hn.1.le
  cases a <;> simp [sidePath, coordinate, P145.stopPath, F04.stoppedPrefix, min_eq_left hl]

theorem read_two {f : CornerPath → ℝ≥0 → ℝ} (hf : Measurable fun p : CornerPath × ℝ≥0 => f p.1 p.2) {g : ℝ × CornerPath → ℝ≥0}
    (hg : Measurable g) : Measurable fun q : ℝ × CornerPath => f q.2 (g q) := hf.comp (measurable_snd.prodMk hg)

theorem measurableSet_swallow (a : Side) : MeasurableSet {q : ℝ × CornerPath | Swallow q.2 a q.1} := by
  have : {q : ℝ × CornerPath | Swallow q.2 a q.1} = ⋃ n : ℕ, ({q | (jumpEnumeration q.2 n).isSome} ∩ ({q | (jumpAt q.2 n).2 = a} ∩
      ({q | sidePath q.2 a (jumpAt q.2 n).1 < q.1} ∩ {q | q.1 < lowM q.2 a (jumpAt q.2 n).1}))) := by
    ext q
    simp only [Swallow, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  rw [this]
  refine .iUnion fun n => ?_
  have hj : Measurable fun q : ℝ × CornerPath => jumpAt q.2 n := (measurable_jumpAt n).comp measurable_snd
  refine (measurable_snd (measurableSet_some n)).inter ((hj.snd (measurableSet_singleton a)).inter ((measurableSet_lt ?_ measurable_fst).inter
    (measurableSet_lt measurable_fst ?_)))
  · exact (P142.measurable_side_joint a).comp (measurable_snd.prodMk hj.fst)
  · exact read_two (f := fun v t => lowM v a t) (measurable_lowM a) hj.fst

/-- The heights below the start which no jump passes. -/
def Lost (a : Side) : Set (ℝ × CornerPath) := {q | 0 < q.1 ∧ q.1 < sidePath q.2 a 0 ∧ ¬ Swallow q.2 a q.1}

theorem measurableSet_lost (a : Side) : MeasurableSet (Lost a) :=
  (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst
    ((P142.measurable_side a 0).comp measurable_snd)).inter (measurableSet_swallow a).compl)

theorem split_lost (a : Side) (h : ℝ) : ∀ᵐ v ∂uniformSplitLaw 1, (h, v) ∉ Lost a := by
  have hm : MeasurableSet {v | (h, v) ∈ Lost a} := measurable_prodMk_left (measurableSet_lost a)
  have h1 : uniformSplitLaw 1 {v | (h, v) ∈ Lost a} = 0 := by
    have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) :=
      (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
    rw [uniformSplitLaw, Measure.bind_apply hm hk.aemeasurable]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_).trans lintegral_zero
    have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := by
      constructor
      · simpa using hu.1
      · simpa using hu.2
    have hC := (P149.L5_1_of.2 _ hz).1
    have h2 : {v | (h, v) ∈ Lost a}ᶜ ∈ ae (cornerLaw (1 * u, 1 * (1 - u))) := by
      by_cases hh : h = coordinate a (1 * u, 1 * (1 - u))
      · filter_upwards [hC.2.2.1] with v h0 hv
        have e0 : sidePath v a 0 = coordinate a (1 * u, 1 * (1 - u)) := by unfold sidePath; rw [h0.1]
        have := hv.2.1
        dsimp only at this
        rw [e0, ← hh] at this
        exact lt_irrefl _ this
      · filter_upwards [corner_sep P149.L5_1_of.1 hC a hh, (P149.L5_1_of.2 _ hz).2.1] with v hv h0 hq
        exact hq.2.2 (swallow_of_sep h0 hq.1 hq.2.1 hv)
    rw [mem_ae_iff, compl_compl] at h2
    exact h2
  exact measure_eq_zero_iff_ae_notMem.1 h1

/-- Almost every path has only a null set of lost heights. -/
theorem lost_null [hp : IsProbabilityMeasure (uniformSplitLaw 1)] (a : Side) : ∀ᵐ v ∂uniformSplitLaw 1, volume {h : ℝ | (h, v) ∈ Lost a} = 0 := by
  have h1 : (volume.prod (uniformSplitLaw 1)) (Lost a) = 0 :=
    (Measure.measure_prod_null (measurableSet_lost a)).2 (.of_forall fun h => measure_eq_zero_iff_ae_notMem.2 (split_lost a h))
  have h2 : ((uniformSplitLaw 1).prod volume) (Prod.swap ⁻¹' Lost a) = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap (measurable_swap (measurableSet_lost a))]
    exact h1
  exact (Measure.measure_prod_null (measurable_swap (measurableSet_lost a))).1 h2

end CriticalFK.P1230
