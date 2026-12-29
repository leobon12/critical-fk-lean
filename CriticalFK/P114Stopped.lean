import CriticalFK.P114Thresholds

/-! P114: the value and the left limit of the lengths at a stopping time of the lengths are
events of the stopped past (elementary; dyadic approximation of the time). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05

theorem meas_Iic {α : Type*} (m : MeasurableSpace α) {f : α → ℝ≥0}
    (h : ∀ s, MeasurableSet[m] (f ⁻¹' Iic s)) : Measurable[m] f := by
  let _ := m; exact measurable_of_Iic h

theorem meas_pair {α β δ : Type*} [MeasurableSpace β] [MeasurableSpace δ] (m : MeasurableSpace α)
    {f : α → β} {g : α → δ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] fun x => (f x, g x) := by
  let _ := m; exact hf.prodMk hg

/-- Events of the lengths up to `t` are in the completed past of the records. -/
theorem past_of_prefix (P : Measure E) {t : ℝ≥0} {A : Set LengthPath}
    (h : MeasurableSet[prefixSigma t] A) :
    MeasurableSet[completedLengthPast P t] {e : E | e.lengths ∈ A} := by
  refine MeasurableSpace.measurableSet_iInf.2 fun u => ?_
  refine (le_sup_left : lengthPast u.val ≤ nullCompletion P (lengthPast u.val)) _ ?_
  obtain ⟨B, hB, he⟩ := h
  have hm : Measurable fun w : ℝ≥0 → Split => fun s => w (min s t) :=
    measurable_pi_iff.2 fun s => measurable_pi_apply _
  refine ⟨(fun w : ℝ≥0 → Split => fun s => w (min s t)) ⁻¹' B, hm hB, ?_⟩
  ext e
  have h1 : (fun s => stoppedPath e.lengths u.val (min s t)) = stoppedPath e.lengths t := by
    funext s
    simp only [stoppedPath]
    rw [min_eq_left ((min_le_right s t).trans u.2.le)]
  have h2 : e.lengths ∈ A ↔ stoppedPath e.lengths t ∈ B := by rw [← he]; rfl
  simp only [mem_preimage, h1]
  exact h2.symm

/-- A stopping time of the lengths alone. -/
def PathStop (T : LengthPath → ℝ≥0) : Prop := ∀ t, MeasurableSet[prefixSigma t] {z | T z ≤ t}

theorem prefixSigma_mono {s t : ℝ≥0} (h : s ≤ t) : prefixSigma s ≤ prefixSigma t := by
  rintro A ⟨B, hB, rfl⟩
  have hm : Measurable fun w : ℝ≥0 → Split => fun r => w (min r s) :=
    measurable_pi_iff.2 fun r => measurable_pi_apply _
  refine ⟨(fun w : ℝ≥0 → Split => fun r => w (min r s)) ⁻¹' B, hm hB, ?_⟩
  ext z
  have : (fun r => stoppedPath z t (min r s)) = stoppedPath z s := by
    funext r
    simp only [stoppedPath]
    rw [min_eq_left ((min_le_right r s).trans h)]
  simp only [mem_preimage, this]

variable {T : LengthPath → ℝ≥0}

theorem PathStop.measurable_min (hT : PathStop T) (t : ℝ≥0) :
    Measurable[prefixSigma t] fun z => min (T z) t := by
  refine meas_Iic (prefixSigma t) fun s => ?_
  rcases le_or_gt t s with h | h
  · have : (fun z => min (T z) t) ⁻¹' Iic s = univ :=
      eq_univ_of_forall fun z => (min_le_right _ _).trans h
    rw [this]; exact @MeasurableSet.univ _ (prefixSigma t)
  · have : (fun z => min (T z) t) ⁻¹' Iic s = {z | T z ≤ s} := by
      ext z; simp [not_le.2 h]
    rw [this]; exact prefixSigma_mono h.le _ (hT s)

/-- Evaluation at a random time with countably many values. -/
theorem measurable_eval_countable {t : ℝ≥0} {r : LengthPath → ℝ≥0} (hr : Measurable[prefixSigma t] r)
    (hle : ∀ z, r z ≤ t) (hc : (range r).Countable) :
    Measurable[prefixSigma t] fun z : LengthPath => z.val (r z) := by
  intro B hB
  have e : (fun z : LengthPath => z.val (r z)) ⁻¹' B =
      ⋃ v ∈ range r, (r ⁻¹' {v} ∩ (fun z : LengthPath => z.val v) ⁻¹' B) := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨r z, ⟨z, rfl⟩, rfl, h⟩, fun ⟨v, _, h1, h2⟩ => h1 ▸ h2⟩
  rw [e]
  refine @MeasurableSet.biUnion _ _ (prefixSigma t) _ _ hc fun v hv => ?_
  obtain ⟨z0, rfl⟩ := hv
  exact @MeasurableSet.inter _ (prefixSigma t) _ _ (hr (measurableSet_singleton _))
    (P101.measurable_val (hle z0) hB)

/-- Dyadic times above and below. -/
def up (n : ℕ) (s : ℝ≥0) : ℝ≥0 := (⌊s * 2 ^ n⌋₊ + 1 : ℕ) / 2 ^ n
def down (n : ℕ) (s : ℝ≥0) : ℝ≥0 := (⌈s * 2 ^ n⌉₊ - 1 : ℕ) / 2 ^ n

theorem lt_up (n : ℕ) (s : ℝ≥0) : s < up n s := by
  unfold up
  rw [lt_div_iff₀ (by positivity)]
  push_cast
  exact Nat.lt_floor_add_one _

theorem up_le (n : ℕ) (s : ℝ≥0) : up n s ≤ s + 1 / 2 ^ n := by
  unfold up
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  push_cast
  exact add_le_add (Nat.floor_le zero_le) le_rfl

theorem down_lt (n : ℕ) {s : ℝ≥0} (hs : 0 < s) : down n s < s := by
  unfold down
  rw [div_lt_iff₀ (by positivity)]
  have h0 : 0 < ⌈s * 2 ^ n⌉₊ := Nat.ceil_pos.2 (by positivity)
  exact Nat.lt_ceil.1 (Nat.sub_lt h0 one_pos)

theorem le_down (n : ℕ) (s : ℝ≥0) : s ≤ down n s + 1 / 2 ^ n := by
  unfold down
  rw [← add_div, le_div_iff₀ (by positivity)]
  refine (Nat.le_ceil _).trans ?_
  have : ⌈s * 2 ^ n⌉₊ ≤ (⌈s * 2 ^ n⌉₊ - 1) + 1 := by omega
  exact_mod_cast this

theorem tendsto_step : Tendsto (fun n : ℕ => (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 0) := by
  simp only [one_div, ← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one zero_le (by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num)

theorem tendsto_up (s : ℝ≥0) : Tendsto (fun n => up n s) atTop (𝓝 s) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_step.const_add s) (fun n => (lt_up n s).le) fun n => up_le n s

theorem tendsto_down {s : ℝ≥0} (hs : 0 < s) : Tendsto (fun n => down n s) atTop (𝓝[<] s) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => down_lt n hs⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => s - 1 / 2 ^ n) ?_
    tendsto_const_nhds (fun n => tsub_le_iff_right.2 (le_down n s)) fun n => (down_lt n hs).le
  simpa using (tendsto_const_nhds (x := s)).sub tendsto_step

theorem measurable_up (n : ℕ) : Measurable (up n) :=
  (measurable_from_top (f := fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n)).comp
    (Nat.measurable_floor.comp (measurable_id.mul_const _))
theorem measurable_down (n : ℕ) : Measurable (down n) :=
  (measurable_from_top (f := fun k : ℕ => ((k - 1 : ℕ) : ℝ≥0) / 2 ^ n)).comp
    (Nat.measurable_ceil.comp (measurable_id.mul_const _))

theorem countable_up (n : ℕ) : (range (up n)).Countable :=
  (countable_range fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n).mono (by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩)
theorem countable_down (n : ℕ) : (range (down n)).Countable :=
  (countable_range fun k : ℕ => ((k - 1 : ℕ) : ℝ≥0) / 2 ^ n).mono (by rintro _ ⟨s, rfl⟩; exact ⟨_, rfl⟩)

/-- The value at the stopping time, capped at `t`. -/
theorem measurable_stopped (hT : PathStop T) (t : ℝ≥0) :
    Measurable[prefixSigma t] fun z : LengthPath => z.val (min (T z) t) := by
  let _ : MeasurableSpace LengthPath := prefixSigma t
  refine measurable_of_tendsto_metrizable
    (f := fun n (z : LengthPath) => z.val (min (up n (min (T z) t)) t)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun z => ?_)
  · refine measurable_eval_countable (((measurable_up n).comp (hT.measurable_min t)).min measurable_const)
      (fun z => min_le_right _ _) (((countable_up n).image fun v => min v t).mono ?_)
    rintro _ ⟨z, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · set s := min (T z) t
    have hst : s ≤ t := min_le_right _ _
    have h1 : ContinuousWithinAt z.val (Ici s) s := by
      have := z.2.isRightContinuous s
      exact continuousWithinAt_Ioi_iff_Ici.1 this
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · have := (tendsto_up s).min (tendsto_const_nhds (x := t))
      rwa [min_eq_left hst] at this
    · exact le_min (lt_up n s).le hst

theorem pre_zero (z : LengthPath) : pre z 0 = z.val 0 := by
  unfold pre
  refine leftLim_eq_of_eq_bot _ ?_
  exact nhdsLT_eq_bot_iff.2 (Or.inl isBot_bot)

theorem measurable_stopped_pre (hT : PathStop T) (t : ℝ≥0) :
    Measurable[prefixSigma t] fun z : LengthPath => pre z (min (T z) t) := by
  let _ : MeasurableSpace LengthPath := prefixSigma t
  refine measurable_of_tendsto_metrizable
    (f := fun n (z : LengthPath) => z.val (min (down n (min (T z) t)) t)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun z => ?_)
  · refine measurable_eval_countable (((measurable_down n).comp (hT.measurable_min t)).min measurable_const)
      (fun z => min_le_right _ _) (((countable_down n).image fun v => min v t).mono ?_)
    rintro _ ⟨z, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · set s := min (T z) t
    have hst : s ≤ t := min_le_right _ _
    rcases eq_or_ne s 0 with h | h
    · rw [h, pre_zero]
      have : ∀ n, down n 0 = 0 := fun n => by simp [down]
      simp only [this, min_eq_left (zero_le : (0 : ℝ≥0) ≤ t)]
      exact tendsto_const_nhds
    · have hs : 0 < s := pos_iff_ne_zero.2 h
      have : ∀ n, min (down n s) t = down n s := fun n => min_eq_left ((down_lt n hs).le.trans hst)
      simp only [this]
      exact (P101.tendsto_pre z s).comp (tendsto_down hs)

/-- An event of the value and the left limit at the stopping time is in the stopped past. -/
theorem stopped_event (P : Measure E) (hT : PathStop T) {B : Set (Split × Split)}
    (hB : MeasurableSet B) :
    MeasurableSet[completedStopPast P fun e => T e.lengths]
      {e : E | (e.lengths.val (T e.lengths), pre e.lengths (T e.lengths)) ∈ B} := by
  refine MeasurableSpace.measurableSet_generateFrom fun t => ?_
  have h1 : Measurable[prefixSigma t] fun z : LengthPath => (z.val (min (T z) t), pre z (min (T z) t)) :=
    meas_pair (prefixSigma t) (measurable_stopped hT t) (measurable_stopped_pre hT t)
  have h2 := past_of_prefix P (@MeasurableSet.inter _ (prefixSigma t) _ _ (h1 hB) (hT t))
  convert h2 using 1
  ext e
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
  refine and_congr_left fun h => ?_
  rw [min_eq_left h]

/-- The stopping time is measurable for its own past. -/
theorem stopped_time (P : Measure E) (hT : PathStop T) :
    Measurable[completedStopPast P fun e => T e.lengths] fun e : E => T e.lengths := by
  refine meas_Iic _ fun s => ?_
  refine MeasurableSpace.measurableSet_generateFrom fun t => ?_
  have h2 := past_of_prefix P (@MeasurableSet.inter _ (prefixSigma t) _ _
    (prefixSigma_mono (min_le_right s t) _ (hT (min s t))) (hT t))
  convert h2 using 1
  ext e
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, le_min_iff]
  tauto

end CriticalFK.P114
