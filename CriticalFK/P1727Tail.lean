import CriticalFK.P488Small
import CriticalFK.P483Tail

/-! P1727: the bounds of P488 for the late part of a word, for every FIXED split (there: for the uniform split). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1727
open F14 hiding Word
open S08
open P488 hiding stopWord_get measurable_stopWord sequence_spec sequences

/-- The word of a peeling with the split `b`. -/
def law (b : SideLengths) : Measure Word := (peelingSequenceLaw b).map fun s => (b, S48.stopWord s)

theorem law_apply (b : SideLengths) (A : Set Word) : law b A = peelingSequenceLaw b {s | (b, S48.stopWord s) ∈ A} := by
  have := P163.countable_step
  have := P163.countable_lengths
  exact Measure.map_apply (measurable_const.prodMk P488.measurable_stopWord) (.of_discrete)

theorem valid (b : SideLengths) : ∀ᵐ q ∂law b, (runLengths q.1 q.2).isSome := by
  refine ae_iff.2 ?_
  rw [law_apply]
  refine measure_mono_null ?_ (ae_iff.1 (P163.valid_cylinders P488.sequences b))
  intro s hs
  simp only [mem_ofPred_eq] at hs ⊢
  intro H
  have h1 := H (S48.stopWord s).length (fun i => (S48.stopWord s)[i.1]) fun i => P488.stopWord_get (by simp)
  rw [List.ofFn_getElem] at h1
  exact hs h1

theorem early_thick {K m : ℕ} {ρ : ℝ≥0∞} (h : Compares K m ρ) (N : ℕ) (b : SideLengths) :
    law b {q | ∃ i < N, ∃ x, q.2[i]? = some x ∧ BadRing K x} ≤ N * ρ := by
  rw [law_apply]
  have h1 : {s : PeelingSequence | (b, S48.stopWord s) ∈ {q : Word | ∃ i < N, ∃ x, q.2[i]? = some x ∧ BadRing K x}} ⊆
      ⋃ i ∈ Finset.range N, {s | s ∈ (univ : Set PeelingSequence) ∧ ∃ x, s i = some x ∧ BadRing K x} := by
    rintro s ⟨i, hi, x, hx, hb⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨mem_univ _, x, P488.stopWord_get hx, hb⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => (step_compare h b i fun _ _ _ _ => mem_univ _).trans
    (mul_le_of_le_one_right zero_le prob_le_one)).trans ?_
  simp

theorem late_thick {K m : ℕ} {ρ : ℝ≥0∞} (h : Compares K m ρ) {M M' : ℝ} (hm : M' ≤ m) (b : SideLengths) :
    law b {q | (runLengths q.1 q.2).isSome ∧ LateThick K M q ∧ ¬ Rebound M M' q} ≤ ρ := by
  rw [law_apply]
  let G : ℕ → Set PeelingSequence := fun i => {s | ∃ i₀, FirstDip b m M i₀ i s}
  let A : ℕ → Set PeelingSequence := fun i => {s | s ∈ G i ∧ ∃ x, s i = some x ∧ LongRing m x}
  have hG : ∀ i, ∀ s s' : PeelingSequence, (∀ j < i, s j = s' j) → s ∈ G i → s' ∈ G i :=
    fun i s s' h ⟨i₀, h1⟩ => ⟨i₀, firstDip_congr h h1⟩
  have hsub : {s : PeelingSequence | (b, S48.stopWord s) ∈
      {q : Word | (runLengths q.1 q.2).isSome ∧ LateThick K M q ∧ ¬ Rebound M M' q}} ⊆
      ⋃ i, {s | s ∈ G i ∧ ∃ x, s i = some x ∧ BadRing K x} := by
    rintro s ⟨hv, ⟨i₁, i, c, x, h1, h2, h3, h4, h5⟩, hR⟩
    set w := S48.stopWord s with hw
    have hi : i < w.length := (List.getElem?_eq_some_iff.1 h4).1
    have hs : ∀ j < w.length, s j = w[j]? := fun j hj => by
      rw [List.getElem?_eq_getElem hj]; exact P488.stopWord_get (List.getElem?_eq_getElem hj)
    have hb : ∀ j ≤ w.length, beforeLengths b s j = runLengths b (w.take j) := fun j hj =>
      before_take b s hj fun l hl => hs l (hl.trans_le hj)
    have hE : ∃ i₀, ∃ c, beforeLengths b s i₀ = some c ∧ (c.perimeter : ℝ) ≤ M :=
      ⟨i₁, c, by rw [hb _ (h1.trans hi.le)]; exact h2, h3⟩
    have hle : Nat.find hE ≤ i := (Nat.find_le ⟨c, by rw [hb _ (h1.trans hi.le)]; exact h2, h3⟩).trans h1
    refine mem_iUnion.2 ⟨i, ⟨Nat.find hE, hle, Nat.find_spec hE, fun j hj d hd => ?_, fun j hj hji y hy hl => ?_⟩,
      x, P488.stopWord_get h4, h5⟩
    · by_contra hc
      exact Nat.find_min hE hj ⟨d, hd, not_lt.1 hc⟩
    · obtain ⟨c₀, h6, h7⟩ := Nat.find_spec hE
      have hj1 : j + 1 ≤ w.length := by omega
      have h8 : (runLengths b (w.take (j + 1))).isSome := by
        simp only at hv
        rw [← List.take_append_drop (j + 1) w, P163.runLengths_append] at hv
        cases hr : runLengths b (w.take (j + 1)) with
        | none => rw [hr] at hv; simp at hv
        | some d => rfl
      obtain ⟨c₂, h9⟩ := Option.isSome_iff_exists.1 h8
      have h10 : beforeLengths b s (j + 1) = some c₂ := by rw [hb _ hj1]; exact h9
      rw [P165.before_succ, Option.bind_eq_some_iff] at h10
      obtain ⟨d, h11, h12⟩ := h10
      rw [hy, Option.bind_some] at h12
      have h13 := long_step h12 hl
      refine hR ⟨Nat.find hE, j + 1, c₀, c₂, by omega, ?_, h9, h7, hm.trans (by exact_mod_cast h13)⟩
      rw [← hb _ (hle.trans hi.le)]; exact h6
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    have key : ∀ i j, i < j → ∀ s, s ∈ A i → s ∈ A j → False := by
      rintro i j hij s ⟨⟨i₀, h1⟩, x, hx, hl⟩ ⟨⟨j₀, h2⟩, -⟩
      have e : i₀ = j₀ := by
        obtain ⟨c, hc, hc'⟩ := h1.2.1
        obtain ⟨d, hd, hd'⟩ := h2.2.1
        rcases lt_trichotomy i₀ j₀ with h | h | h
        · exact absurd hc' (not_le.2 (h2.2.2.1 _ h c hc))
        · exact h
        · exact absurd hd' (not_le.2 (h1.2.2.1 _ h d hd))
      subst e
      exact h2.2.2.2 i h1.1 hij x hx hl
    intro i j hij
    refine Set.disjoint_left.2 fun s hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h s hi hj
    · exact key j i h s hj hi
  have hN : ∀ n (S : Set (Option Step)), MeasurableSet {s : PeelingSequence | s n ∈ S} := fun n S =>
    measurable_pi_apply n (MeasurableSet.of_discrete (s := S))
  have hbm : ∀ i (S : Set (Option SideLengths)), MeasurableSet {s : PeelingSequence | beforeLengths b s i ∈ S} := by
    intro i S
    have := P163.countable_step
    have h1 : Measurable fun s : PeelingSequence => fun j : Fin i => s j :=
      Measurable.of_eval fun j => measurable_pi_apply _
    exact h1 (MeasurableSet.of_discrete (s := {a : Fin i → Option Step |
      (List.ofFn a).foldl (fun c a => c.bind fun d => a.bind (lengthStep d)) (some b) ∈ S}))
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    have e : A i = (⋃ i₀, {_s | i₀ ≤ i} ∩ ({s | beforeLengths b s i₀ ∈ {o | ∃ c, o = some c ∧ (c.perimeter : ℝ) ≤ M}} ∩
        ((⋂ i₁, ⋂ _ : i₁ < i₀, {s | beforeLengths b s i₁ ∈ {o | ∀ c, o = some c → M < c.perimeter}}) ∩
          ⋂ i', ⋂ _ : i₀ ≤ i', ⋂ _ : i' < i, {s | s i' ∈ {o | ∀ x, o = some x → ¬ LongRing m x}}))) ∩
        {s | s i ∈ {o | ∃ x, o = some x ∧ LongRing m x}} := by
      ext s; simp [A, G, FirstDip]
    rw [e]
    exact (MeasurableSet.iUnion fun i₀ => (MeasurableSet.const _).inter ((hbm _ _).inter
      ((MeasurableSet.iInter fun i₁ => .iInter fun _ => hbm _ _).inter
        (.iInter fun i' => .iInter fun _ => .iInter fun _ => hN _ _)))).inter (hN _ _)
  calc _ ≤ ∑' i, peelingSequenceLaw b {s | s ∈ G i ∧ ∃ x, s i = some x ∧ BadRing K x} :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' i, ρ * peelingSequenceLaw b (A i) := ENNReal.tsum_le_tsum fun i => step_compare h b i (hG i)
    _ = ρ * peelingSequenceLaw b (⋃ i, A i) := by rw [ENNReal.tsum_mul_left, measure_iUnion hdis hA]
    _ ≤ ρ := mul_le_of_le_one_right zero_le prob_le_one

theorem thicks_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (b : ℕ → SideLengths) (l : ℕ) :
    Tendsto (fun n => law (b n) {q | Thicks ⌈ep l * k n⌉₊ (k n ^ 2) q}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := bad_le
  have hl := ep_pos l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rate_tendsto hk hl (C * 243 / ep l ^ 2)) (.of_forall fun n => zero_le) ?_
  filter_upwards [large_scale hk hl 65536] with n hn
  set x := ep l * k n
  have hK : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hK' : 65536 ≤ ⌈x⌉₊ := by exact_mod_cast hn.trans hK
  refine (early_thick (m := 2) (h _ 2 hK' le_rfl) (k n ^ 2) (b n)).trans ?_
  have h0 : ((k n ^ 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k n : ℝ) ^ 2) := by
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [h0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : 0 < x := by linarith
  have h1 : (k n : ℝ) ^ 2 = x ^ 2 / ep l ^ 2 := by simp only [x]; field_simp
  have h2 : x ^ 8 ≤ (1 + (⌈x⌉₊ : ℝ)) ^ 8 := by gcongr; linarith
  have h3 : x ^ 3 ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc (k n : ℝ) ^ 2 * (C * (1 + ((2 : ℕ) : ℝ)) ^ 5 / (1 + (⌈x⌉₊ : ℝ)) ^ 8)
      ≤ (x ^ 2 / ep l ^ 2) * (C * 243 / x ^ 3) := by
        rw [h1]
        gcongr
        · norm_num
        · exact h3.trans h2
    _ = _ := by field_simp

theorem lateThick_tendsto {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (b : ℕ → SideLengths) (l : ℕ) (M : ℕ → ℝ) :
    Tendsto (fun n => law (b n) {q | (runLengths q.1 q.2).isSome ∧ LateThick ⌈ep l * k n⌉₊ (M n) q ∧
      ¬ Rebound (M n) (ep l * k n) q}) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := bad_le
  have hl := ep_pos l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rate_tendsto hk hl (C * 243)) (.of_forall fun n => zero_le) ?_
  filter_upwards [large_scale hk hl 65536] with n hn
  set x := ep l * k n
  have hK : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have hK' : 65536 ≤ ⌈x⌉₊ := by exact_mod_cast hn.trans hK
  refine (late_thick (m := ⌈x⌉₊ + 2) (h _ _ hK' (by omega)) (M' := x) (by push_cast; linarith) (b n)).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hx0 : 0 < x := by linarith
  set y : ℝ := (⌈x⌉₊ : ℝ)
  have hy : 0 < y := by linarith
  have h2 : x ≤ (1 + y) ^ 3 := by
    have : 1 + y ≤ (1 + y) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  calc C * (1 + ((⌈x⌉₊ + 2 : ℕ) : ℝ)) ^ 5 / (1 + y) ^ 8 ≤ C * (3 * (1 + y)) ^ 5 / (1 + y) ^ 8 := by
        gcongr; push_cast; linarith
    _ = C * 243 / (1 + y) ^ 3 := by field_simp; norm_num
    _ ≤ _ := by gcongr

/-- **F3 for every split.** -/
theorem rebound : ∃ C : ℝ, 0 < C ∧ ∀ (m M : ℝ), 0 < m → 0 < M → ∀ b, law b {q | Rebound m M q} ≤ ENNReal.ofReal (C * (m / M) ^ 2) := by
  obtain ⟨C, hC, H⟩ := P483.dip_sum
  refine ⟨C, hC, fun m M hm hM b => ?_⟩
  rw [law_apply]
  refine le_trans (measure_mono ?_) ((P483.prefix_le b (P483.dip m M b)).trans (H m M hm hM b))
  rintro s ⟨i, j, c, c', hij, h1, h2, h3, h4⟩
  simp only at h1 h2
  set w := S48.stopWord s
  have hw : w.take j = w.take i ++ (w.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (w.take j), List.take_take, min_eq_left hij]
  rw [hw, P483.append_lengths, h1, Option.bind_some] at h2
  obtain ⟨t, h5, h6⟩ := P483.exists_dip _ _ b c c' h1 h3 h2 h4
  rw [← hw] at h5
  refine ⟨t, h6, fun n a hn => P488.stopWord_get ?_⟩
  obtain ⟨r, hr⟩ := h5.trans (List.take_prefix j w)
  have h7 : w[n]? = some a := by
    rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]; exact hn
  exact h7

end CriticalFK.P1727
