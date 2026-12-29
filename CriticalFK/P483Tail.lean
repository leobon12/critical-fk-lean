import CriticalFK.P483Words
import CriticalFK.P483Split
import CriticalFK.S48StatementsFinite

/-! P483: `S48.TailSmall`, no hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483
open F14 S08

/-- First time at perimeter at least `M`. -/
def hit (M : ℝ) : SideLengths → List Step → Prop
  | c, [] => M ≤ c.perimeter
  | c, a :: w => ¬ M ≤ c.perimeter ∧ ∃ c', lengthStep c a = some c' ∧ hit M c' w

/-- First time at perimeter at most `m`, then first time at least `M`. -/
def dip (m M : ℝ) : SideLengths → List Step → Prop
  | c, [] => (c.perimeter : ℝ) ≤ m ∧ hit M c []
  | c, a :: w => if (c.perimeter : ℝ) ≤ m then hit M c (a :: w)
      else ∃ c', lengthStep c a = some c' ∧ dip m M c' w

lemma dip_low {m M : ℝ} {c : SideLengths} (h : (c.perimeter : ℝ) ≤ m) (w : List Step) : dip m M c w ↔ hit M c w := by
  cases w <;> simp [dip, h]

lemma append_lengths (b : SideLengths) (u v : List Step) :
    runLengths b (u ++ v) = (runLengths b u).bind fun c => runLengths c v := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, runLengths]
    cases lengthStep b a with
    | none => rfl
    | some c => exact ih c

lemma exists_hit {M : ℝ} (v : List Step) (c c' : SideLengths) (h : runLengths c v = some c')
    (hM : M ≤ c'.perimeter) : ∃ u, u <+: v ∧ hit M c u := by
  induction v generalizing c with
  | nil => cases h; exact ⟨[], List.prefix_rfl, hM⟩
  | cons a v ih =>
    by_cases h0 : M ≤ c.perimeter
    · exact ⟨[], List.nil_prefix, h0⟩
    · simp only [runLengths] at h
      obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u, h3, h4⟩ := ih d h2
      exact ⟨a :: u, List.cons_prefix_cons.2 ⟨rfl, h3⟩, h0, d, h1, h4⟩

lemma exists_dip {m M : ℝ} (u v : List Step) (b c c' : SideLengths) (h1 : runLengths b u = some c)
    (hm : (c.perimeter : ℝ) ≤ m) (h2 : runLengths c v = some c') (hM : M ≤ c'.perimeter) :
    ∃ t, t <+: u ++ v ∧ dip m M b t := by
  induction u generalizing b with
  | nil =>
    cases h1
    obtain ⟨t, h3, h4⟩ := exists_hit v _ c' h2 hM
    exact ⟨t, h3, (dip_low hm t).2 h4⟩
  | cons a u ih =>
    by_cases h0 : (b.perimeter : ℝ) ≤ m
    · obtain ⟨t, h3, h4⟩ := exists_hit (a :: u ++ v) b c' (by rw [append_lengths, h1]; exact h2) hM
      exact ⟨t, h3, (dip_low h0 t).2 h4⟩
    · simp only [runLengths] at h1
      obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
      obtain ⟨t, h5, h6⟩ := ih d h4
      refine ⟨a :: t, List.cons_prefix_cons.2 ⟨rfl, h5⟩, ?_⟩
      simp only [dip, h0, ite_false]
      exact ⟨d, h3, h6⟩

/-- The mass of all words which dip below `m` and come back to `M`. -/
theorem dip_sum : ∃ C : ℝ, 0 < C ∧ ∀ (m M : ℝ), 0 < m → 0 < M → ∀ b,
    (∑' w, if dip m M b w then peelWordMass b w else 0) ≤ ENNReal.ofReal (C * (m / M) ^ 2) := by
  obtain ⟨c, C, W, hc, hC, h1, h2, h3⟩ := exists_square
  refine ⟨C / c, by positivity, fun m M hm hM => ?_⟩
  set k := ENNReal.ofReal (1 / (c * M ^ 2)) with hk
  have hhit : ∀ b, (∑' w, if hit M b w then peelWordMass b w else 0) ≤ k * W b := by
    refine words_le (B := fun b => k * W b) fun b => Or.inr ⟨fun h => ⟨?_, fun a w h' => h'.1 h⟩, fun _ => ?_,
      fun a w h => h.2⟩
    · have hM' : M ≤ b.perimeter := h
      refine le_trans ?_ (mul_le_mul_right (h2 b) k)
      rw [hk, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) = 1 / (c * M ^ 2) * (c * M ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    · rw [next_mul]; exact mul_le_mul_right (h1 b) k
  refine words_le (B := fun _ => ENNReal.ofReal (C / c * (m / M) ^ 2)) fun b => ?_
  by_cases hb : (b.perimeter : ℝ) ≤ m
  · left
    simp only [dip_low hb]
    refine (hhit b).trans ((mul_le_mul_right (h3 b) k).trans ?_)
    rw [hk, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 1 / (c * M ^ 2) * (C * (b.perimeter : ℝ) ^ 2) ≤ 1 / (c * M ^ 2) * (C * m ^ 2) := by gcongr
      _ = _ := by field_simp
  · refine Or.inr ⟨fun h => absurd h.1 hb, fun _ => ?_, fun a w h => by simpa [dip, hb] using h⟩
    have h4 := next_mul b (fun _ => 1) (ENNReal.ofReal (C / c * (m / M) ^ 2))
    simp only [mul_one] at h4
    rw [h4]
    exact (mul_le_mul_right (next_one_le b) _).trans (mul_one _).le

/-- **F3, p. 73.** -/
theorem TailSmall_of : CriticalFK.S48.TailSmall := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨C, hC, H⟩ := dip_sum
  refine ⟨C, fun δ ε hδ hδε k hk => ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hε : 0 < ε := hδ.trans hδε
  have e : C * (δ / ε) ^ 2 = C * (δ * k / (ε * k)) ^ 2 := by congr 2; field_simp
  have hs : Measurable fun b : SideLengths => (peelingSequenceLaw b).map fun s => (b, S48.stopWord s) := .of_discrete
  have hsplit : IsProbabilityMeasure ((volume : Measure unitInterval).map (S48.splitOf k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_splitOf k).aemeasurable).2 inferInstance
  rw [S48.wordLaw, Measure.bind_apply (.of_discrete) hs.aemeasurable, e]
  refine (lintegral_mono fun b => (?_ : _ ≤ ENNReal.ofReal (C * (δ * k / (ε * k)) ^ 2))).trans ?_
  · rw [Measure.map_apply (measurable_const.prodMk measurable_stopWord) (.of_discrete)]
    refine le_trans (measure_mono ?_) ((prefix_le b (dip (δ * k) (ε * k) b)).trans
      (H (δ * k) (ε * k) (by positivity) (by positivity) b))
    rintro s ⟨i, j, c, c', hij, h1, h2, h3, h4⟩
    simp only at h1 h2
    set w := S48.stopWord s
    have hw : w.take j = w.take i ++ (w.take j).drop i := by
      conv_lhs => rw [← List.take_append_drop i (w.take j), List.take_take, min_eq_left hij]
    rw [hw, append_lengths, h1, Option.bind_some] at h2
    obtain ⟨t, h5, h6⟩ := exists_dip _ _ b c c' h1 h3 h2 h4
    rw [← hw] at h5
    refine ⟨t, h6, fun n a hn => stopWord_get ?_⟩
    obtain ⟨r, hr⟩ := h5.trans (List.take_prefix j w)
    have h7 : w[n]? = some a := by
      rw [← hr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]; exact hn
    exact h7
  · rw [lintegral_const, measure_univ, mul_one]

end CriticalFK.P483
#print axioms CriticalFK.P483.TailSmall_of
