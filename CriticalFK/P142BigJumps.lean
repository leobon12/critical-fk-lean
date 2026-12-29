import CriticalFK.S07DefsCauchy

/-! Big jumps of a càdlàg function: they do not accumulate, and their presence
in an open interval is read from the values on a countable dense set. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P142

/-- A jump of size larger than `ε`. -/
def Big (f : ℝ≥0 → ℝ) (ε : ℝ) (t : ℝ≥0) : Prop := ε < |f t - Function.leftLim f t|

/-- A fixed dense sequence of times. -/
def D (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

lemma exists_D {a b : ℝ≥0} (h : a < b) : ∃ n, a < D n ∧ D n < b := by
  obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between h
  exact ⟨n, h1, h2⟩

variable {f : ℝ≥0 → ℝ} {ε : ℝ}

lemma small_of_ball (hf : IsCadlag f) {a b s : ℝ≥0} {l : ℝ}
    (h : ∀ r ∈ Ioo a b, |f r - l| ≤ ε / 2) (hs : s ∈ Ioo a b) : ¬ Big f ε s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hs.1⟩
  have h1 : |Function.leftLim f s - l| ≤ ε / 2 := by
    refine le_of_tendsto ((hf.tendsto_nhdsLT_leftLim s).sub_const l).abs ?_
    filter_upwards [Ioo_mem_nhdsLT hs.1] with r hr
    exact h r ⟨hr.1, hr.2.trans hs.2⟩
  have h2 := h s hs
  rw [Big, not_lt]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma right_small (hf : IsCadlag f) (hε : 0 < ε) (t : ℝ≥0) :
    ∃ b > t, ∀ s ∈ Ioo t b, ¬ Big f ε s := by
  have h := (hf.isRightContinuous t).tendsto.eventually (Metric.closedBall_mem_nhds (f t) (half_pos hε))
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨b, hb, fun s hs => small_of_ball hf (l := f t) (fun r hr => hb' hr) hs⟩

lemma left_small (hf : IsCadlag f) (hε : 0 < ε) {t : ℝ≥0} (ht : 0 < t) :
    ∃ a < t, ∀ s ∈ Ioo a t, ¬ Big f ε s := by
  have h := (hf.tendsto_nhdsLT_leftLim t).eventually
    (Metric.closedBall_mem_nhds (Function.leftLim f t) (half_pos hε))
  obtain ⟨a, ha, ha'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1 h
  exact ⟨a, ha, fun s hs => small_of_ball hf (l := Function.leftLim f t) (fun r hr => ha' hr) hs⟩

/-- Where there is no big jump the function varies little. -/
lemma local_osc (hf : IsCadlag f) (hε : 0 ≤ ε) {η : ℝ} (hη : ε < η) {t : ℝ≥0} (ht : ¬ Big f ε t) :
    ∃ U, IsOpen U ∧ t ∈ U ∧ ∀ r ∈ U, ∀ r' ∈ U, r < r' → |f r - f r'| < η := by
  set L := Function.leftLim f t with hL
  have hδ : 0 < (η - ε) / 2 := by linarith
  have h1 : ∀ᶠ s in 𝓝[<] t, |f s - L| < (η - ε) / 2 :=
    (hf.tendsto_nhdsLT_leftLim t).eventually (Metric.ball_mem_nhds _ hδ)
  have h2 : ∀ᶠ s in 𝓝[≥] t, |f s - f t| < (η - ε) / 2 :=
    (continuousWithinAt_Ioi_iff_Ici.mp (hf.isRightContinuous t)).tendsto.eventually
      (Metric.ball_mem_nhds _ hδ)
  have h3 : {s | (s < t → |f s - L| < (η - ε) / 2) ∧ (t ≤ s → |f s - f t| < (η - ε) / 2)} ∈ 𝓝 t := by
    filter_upwards [eventually_nhdsWithin_iff.1 h1, eventually_nhdsWithin_iff.1 h2] with s a b
    exact ⟨a, b⟩
  have ht' : |f t - L| ≤ ε := not_lt.1 ht
  obtain ⟨U, hU, hUo, htU⟩ := mem_nhds_iff.1 h3
  refine ⟨U, hUo, htU, fun r hrU r' hrU' hlt => ?_⟩
  have hr := hU hrU
  have hr' := hU hrU'
  rcases lt_or_ge r t with a | a <;> rcases lt_or_ge r' t with b | b
  · have x := hr.1 a; have y := hr'.1 b
    rw [abs_lt] at *; constructor <;> linarith [x.1, x.2, y.1, y.2]
  · have x := hr.1 a; have y := hr'.2 b
    rw [abs_lt] at *; rw [abs_le] at ht'
    constructor <;> linarith [x.1, x.2, y.1, y.2, ht'.1, ht'.2]
  · exact absurd (hlt.trans b) (not_lt.2 a)
  · have x := hr.2 a; have y := hr'.2 b
    rw [abs_lt] at *; constructor <;> linarith [x.1, x.2, y.1, y.2]

/-- A big jump in an open interval, read on the dense sequence. -/
theorem exists_big_iff (hf : IsCadlag f) (hε : 0 ≤ ε) (p c : ℝ≥0) :
    (∃ t ∈ Ioo p c, Big f ε t) ↔ ∃ k i j : ℕ, p < D i ∧ D j < c ∧ ∀ n : ℕ, ∃ l m : ℕ,
      D i ≤ D l ∧ D l < D m ∧ D m ≤ D j ∧ (D m : ℝ) - D l < 1 / ((n : ℝ) + 1) ∧
      ε + 1 / ((k : ℝ) + 1) < |f (D l) - f (D m)| := by
  constructor
  · rintro ⟨t, ⟨hp, hc⟩, hb⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hb)
    obtain ⟨i, hi, hi'⟩ := exists_D hp
    obtain ⟨j, hj, hj'⟩ := exists_D hc
    refine ⟨k, i, j, hi, hj', fun n => ?_⟩
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    -- a value just after `t`, then one just before
    have h1 : ∀ᶠ r in 𝓝[>] t, ε + 1 / ((k : ℝ) + 1) < |Function.leftLim f t - f r| := by
      refine ((hf.isRightContinuous t).tendsto.const_sub _).abs.eventually_const_lt ?_
      rw [abs_sub_comm]; linarith
    have h1' : ∀ᶠ r : ℝ≥0 in 𝓝[>] t, (r : ℝ) < t + 1 / ((n : ℝ) + 1) / 2 :=
      (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually_lt_const (by linarith)
    obtain ⟨b, hb1, hb2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and h1')
    obtain ⟨m, hm, hm'⟩ := exists_D (lt_min hb1 hj)
    have hmb := hb2 ⟨hm, hm'.trans_le (min_le_left _ _)⟩
    have h2 : ∀ᶠ r in 𝓝[<] t, ε + 1 / ((k : ℝ) + 1) < |f r - f (D m)| :=
      ((hf.tendsto_nhdsLT_leftLim t).sub_const _).abs.eventually_const_lt hmb.1
    have h2' : ∀ᶠ r : ℝ≥0 in 𝓝[<] t, (t : ℝ) - 1 / ((n : ℝ) + 1) / 2 < r :=
      (NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds |>.eventually_const_lt (by linarith)
    obtain ⟨a, ha1, ha2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_le.trans_lt hp)).1 (h2.and h2')
    obtain ⟨l, hl, hl'⟩ := exists_D (max_lt ha1 hi')
    have hla := ha2 ⟨(le_max_left _ _).trans_lt hl, hl'⟩
    refine ⟨l, m, ((le_max_right _ _).trans_lt hl).le, hl'.trans hm,
      (hm'.trans_le (min_le_right _ _)).le, ?_, hla.1⟩
    have x := hmb.2; have y := hla.2
    linarith
  · rintro ⟨k, i, j, hi, hj, h⟩
    by_contra hc
    push Not at hc
    have hη : ε < ε + 1 / ((k : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have key : ∀ t : Icc (D i) (D j), ∃ U, IsOpen U ∧ t.val ∈ U ∧ ∀ r ∈ U, ∀ r' ∈ U, r < r' →
        |f r - f r'| < ε + 1 / ((k : ℝ) + 1) := fun t =>
      local_osc hf hε hη (hc t ⟨hi.trans_le t.2.1, t.2.2.trans_lt hj⟩)
    choose U hUo hUt hU' using key
    obtain ⟨δ, hδ, hδ'⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := D i) (b := D j))
      hUo (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, hUt _⟩)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨l, m, h1, h2, h3, h4, h5⟩ := h n
    obtain ⟨y, hy⟩ := hδ' (D l) ⟨h1, h2.le.trans h3⟩
    have hl : D l ∈ U y := hy (Metric.mem_ball_self hδ)
    have hm : D m ∈ U y := hy (by
      have : (D l : ℝ) < D m := h2
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (by linarith)]; linarith)
    exact absurd (hU' y _ hl _ hm h2) (not_lt.2 h5.le)

/-- The event of a big jump in an open interval is measurable. -/
theorem measurableSet_big {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag fun t => X t ω) (hε : 0 ≤ ε) (p c : ℝ≥0) :
    MeasurableSet {ω | ∃ t ∈ Ioo p c, Big (fun t => X t ω) ε t} := by
  simp only [exists_big_iff (hc _) hε]
  simp only [ofPred_exists, ofPred_and, ofPred_forall]
  refine .iUnion fun k => .iUnion fun i => .iUnion fun j => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (.iInter fun n => .iUnion fun l => .iUnion fun m =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ?_)))))
  exact measurableSet_lt measurable_const ((hm _).sub (hm _)).abs

end CriticalFK.P142
