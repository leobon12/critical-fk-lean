import CriticalFK.P264Single

/-! The union bound over all starting times, both sides and all strings, for the raw walk. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P264

lemma inv_sq_tail {x : ℝ} (hx : 0 < x) :
    ∑' d : ℕ, (if x ≤ (d : ℝ) then ENNReal.ofReal (1 / (d : ℝ) ^ 2) else 0) ≤
      ENNReal.ofReal (2 / x) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx
  have e : (Finset.range n).filter (fun d : ℕ => x ≤ (d : ℝ)) = Finset.Ioo (⌈x⌉₊ - 1) n := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo, ← Nat.ceil_le]
    omega
  rw [e]
  have h := sum_Ioo_inv_sq_le (α := ℝ) (⌈x⌉₊ - 1) n
  simp only [one_div]
  refine h.trans ?_
  rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
  gcongr
  exact Nat.le_ceil x

/-- Switches which are longer than `x`. -/
lemma tail_mass {q : ℕ → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (H : ∀ d : ℕ, 1 ≤ d → q d ≤ ENNReal.ofReal (C / ((d : ℝ) ^ 2 * Real.log (d + 1))))
    {x : ℝ} (hx : 0 < x) :
    ∑' d : ℕ, (if x ≤ (d : ℝ) then q d else 0) ≤ ENNReal.ofReal (2 * C / (x * Real.log (1 + x))) := by
  have hl : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  calc _ ≤ ∑' d : ℕ, ENNReal.ofReal (C / Real.log (1 + x)) *
        (if x ≤ (d : ℝ) then ENNReal.ofReal (1 / (d : ℝ) ^ 2) else 0) := by
        refine ENNReal.tsum_le_tsum fun d => ?_
        split_ifs with hd
        · have hd0 : (0 : ℝ) < d := hx.trans_le hd
          have hd1 : 1 ≤ d := by exact_mod_cast hd0
          refine (H d hd1).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Real.log (1 + x) ≤ Real.log (d + 1) :=
            Real.log_le_log (by linarith) (by linarith)
          calc _ ≤ C / ((d : ℝ) ^ 2 * Real.log (1 + x)) := by gcongr
            _ = _ := by field_simp
        · simp
    _ ≤ ENNReal.ofReal (C / Real.log (1 + x)) * ENNReal.ofReal (2 / x) := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl (inv_sq_tail hx)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

/-- All strings from a fixed starting time and side. -/
theorem strings_mass (hr : S03.E3_3) (h : P33.LogTail P33.rawWeight) (h2 : S09.U5_14a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (_ : IsProbabilityMeasure P34.moveLaw) (a : F14.Side) (L : ℝ), 0 < L →
      seqLaw P34.moveLaw (⋃ k : ℕ, longChain (k + 1) (L / ((k + 1 : ℕ) : ℝ)) a) ≤
        ENNReal.ofReal (D / (L * Real.log (1 + L))) := by
  obtain ⟨C, hC, H⟩ := single_mass h hr
  obtain ⟨-, c, hc0, hc1, hsum⟩ := h2
  let r : ℝ := 1 - c
  have hr0 : 0 ≤ r := by simp only [r]; linarith
  have hs : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 3 * r ^ k := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 3 (r := r)
      (by rw [Real.norm_of_nonneg hr0]; simp only [r]; linarith)
    have h0 := summable_geometric_of_lt_one hr0 (by simp only [r]; linarith)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((h1.mul_left 4).add (h0.mul_left 4))
    have hk : (0 : ℝ) ≤ k := by positivity
    have h3 : ((k : ℝ) + 1) ^ 3 ≤ 4 * (k : ℝ) ^ 3 + 4 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k + 1) (sq_nonneg ((k : ℝ) - 1))]
    calc _ ≤ (4 * (k : ℝ) ^ 3 + 4) * r ^ k := by gcongr
      _ = _ := by ring
  refine ⟨2 * C * ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * r ^ k + 1, by
    have : 0 ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ 3 * r ^ k := tsum_nonneg fun k => by positivity
    positivity, fun hP a L hL => ?_⟩
  have hl : 0 < Real.log (1 + L) := Real.log_pos (by linarith)
  have hzero (a) : compMass P34.moveLaw a 0 = 0 := by
    have : compSet a 0 = ∅ := by ext w; simp [compSet]
    rw [compMass, this, measure_empty]
  have hρ (a) : ∑' d, compMass P34.moveLaw a d ≤ ENNReal.ofReal r := by
    rw [tsum_eq_zero_add' ENNReal.summable, hzero, zero_add]
    refine le_trans (le_of_eq (tsum_congr fun d => ?_)) (hsum a)
    change S09.rawCriticalWordLaw (d + 1) _ = S09.rawCriticalWordLaw (d + 1) _
    congr 1
    ext w; simp [compSet]
  have hterm (k : ℕ) : seqLaw P34.moveLaw (longChain (k + 1) (L / ((k + 1 : ℕ) : ℝ)) a) ≤
      ENNReal.ofReal (2 * C / (L * Real.log (1 + L)) * (((k : ℝ) + 1) ^ 3 * r ^ k)) := by
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hx : 0 < L / ((k + 1 : ℕ) : ℝ) := by positivity
    refine (longChain_mass hρ (fun a => tail_mass hC (H a) hx) k a).trans ?_
    have e1 : ((k : ℝ≥0∞) + 1) = ENNReal.ofReal ((k : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [e1, ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := log_div_le (k := k + 1) (by omega) hL.le
    have h6 : 2 * C / (L / ((k + 1 : ℕ) : ℝ) * Real.log (1 + L / ((k + 1 : ℕ) : ℝ))) ≤
        2 * C / (L / ((k + 1 : ℕ) : ℝ) * (Real.log (1 + L) / ((k + 1 : ℕ) : ℝ))) := by gcongr
    calc _ ≤ ((k : ℝ) + 1) * r ^ k *
          (2 * C / (L / ((k + 1 : ℕ) : ℝ) * (Real.log (1 + L) / ((k + 1 : ℕ) : ℝ)))) := by gcongr
      _ = _ := by push_cast; field_simp
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hterm).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hs.mul_left _), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div]
  gcongr
  linarith

/-- The raw walk: strings of completed switches of total duration at least `L`. -/
theorem raw_long (hr : S03.E3_3) (h : P33.LogTail P33.rawWeight) (h2 : S09.U5_14a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (L : ℝ), 0 < L →
      S09.rawCriticalWordLaw n {w | S09.longSwitchString w L} ≤
        ENNReal.ofReal (((n : ℝ) + 1) * (D / (L * Real.log (1 + L)))) := by
  have hP := P161.rawMove_probability hr
  obtain ⟨D, hD, H⟩ := strings_mass hr h h2
  refine ⟨2 * D, by positivity, fun n L hL => ?_⟩
  have hl : 0 < Real.log (1 + L) := Real.log_pos (by linarith)
  let U (a : F14.Side) : Set (ℕ → S08.RawMove) :=
    ⋃ k : ℕ, longChain (k + 1) (L / ((k + 1 : ℕ) : ℝ)) a
  have hUm (a) : MeasurableSet (U a) := .iUnion fun k => measurableSet_longChain _ _ _
  have e1 : S09.rawCriticalWordLaw n {w | S09.longSwitchString w L} =
      seqLaw P34.moveLaw {w | S09.longSwitchString (fun i : Fin n => w i) L} := by
    change (Measure.pi fun _ : Fin n => P34.moveLaw) _ = _
    rw [← word_marginal, Measure.map_apply (measurable_word n) (measurableSet_words _)]
    rfl
  have hsub : {w : ℕ → S08.RawMove | S09.longSwitchString (fun i : Fin n => w i) L} ⊆
      ⋃ s ∈ Finset.range (n + 1), (shift s ⁻¹' U .left ∪ shift s ⁻¹' U .right) := by
    rintro w ⟨k, hk, a, t, hst, hL'⟩
    obtain ⟨l, hl, hc, hsum⟩ := chain_of_switchString w k a t hst
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h0 : t 0 ≤ n := by
      obtain ⟨-, h3, h4, -⟩ := hst.2 0
      exact (h3.trans_le h4).le
    have h5 : L ≤ (l.sum : ℝ) := by rwa [← hsum, Nat.add_sub_cancel_left] at hL'
    have h6 := longChain_of_sum hc (by omega) h5
    rw [hl] at h6
    have h7 : shift (t 0) w ∈ U (a 0) := mem_iUnion.2 ⟨j, h6⟩
    refine mem_iUnion₂.2 ⟨t 0, Finset.mem_range.2 (by omega), ?_⟩
    rcases ha : a 0 with _ | _ <;> rw [ha] at h7
    · exact Or.inl h7
    · exact Or.inr h7
  have hone (s : ℕ) (a) : seqLaw P34.moveLaw (shift s ⁻¹' U a) ≤
      ENNReal.ofReal (D / (L * Real.log (1 + L))) := by
    rw [← Measure.map_apply (measurable_shift s) (hUm a), shift_law]
    exact H hP a L hL
  rw [e1]
  calc _ ≤ ∑ _s ∈ Finset.range (n + 1), (ENNReal.ofReal (D / (L * Real.log (1 + L))) +
        ENNReal.ofReal (D / (L * Real.log (1 + L)))) :=
        (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun s _ => (measure_union_le _ _).trans
            (add_le_add (hone s _) (hone s _))))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_add
          (by positivity) (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

end CriticalFK.P264
