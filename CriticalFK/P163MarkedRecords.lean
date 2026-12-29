import CriticalFK.P163GoodPrefixes
import CriticalFK.P163MarkArithmetic

/-! Compact-prefix records and countably many ring tests match every jump,
including its child size, sign, side and aperture labels. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma positive_window {J : ℝ} (hJ : 0 < J) :
    ∃ k : ℕ, J ∈ Ioo ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hJ
  obtain ⟨m, hm⟩ := exists_nat_gt J
  refine ⟨n + m, ?_, ?_⟩
  · have hh : ((n + m : ℕ) + 2 : ℝ)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
      rw [← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hh.trans_lt hn
  · push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]

lemma ringBad_mono {r : List ℕ} {k : ℕ} {ε η : ℝ} (h : ε ≤ η)
    (hr : ¬ ringBad ε k r) : ¬ ringBad η k r := by
  rintro (h₁ | h₂)
  · exact hr (Or.inl (h.trans_lt h₁))
  · exact hr (Or.inr (by
      obtain ⟨i, hi, hh⟩ := h₂
      exact ⟨i, hi, h.trans_lt hh⟩))

theorem matched_positive_rings {P : ℕ → ℝ} (hP : ∀ n, 1 < P n)
    {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}
    (hv : S07.CornerRegular v)
    (hc : Tendsto (fun n => peelingRecord (P n) (b n) (w n)) atTop (𝓝 (cornerRecord v)))
    (hg : ∀ τ : MarkTest, ∀ᶠ n in atTop, w n ∉ markBad (P n) (b n) τ)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {J : ℝ} (hJ : 0 < J)
    {i : ℕ → ℕ} {s : ℕ → Step}
    (hl : ∀ᶠ n in atTop, w n (i n) = some (s n))
    (hi : Tendsto (fun n => stepTime (P n) (i n)) atTop (𝓝 (t : ℝ)))
    (hj : Tendsto (fun n => ((s n).increment : ℝ) / P n) atTop (𝓝 J)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ c r, s n = .face c r → ¬ ringBad ε r.length r := by
  obtain ⟨q, hq, qT⟩ := rational_cut_above ht
  obtain ⟨k, hk⟩ := records_surviving_box hP hv hc q qT
  obtain ⟨j, hwin⟩ := positive_window hJ
  have hi' := hi.eventually_lt_const (show (t : ℝ) < Real.toNNReal (q : ℝ) by exact_mod_cast hq)
  have hj' := hj.eventually (Ioo_mem_nhds hwin.1 hwin.2)
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hk, hg (q, k, j, m), hi', hj', hl] with n hn hg hi hj hl c r he
  apply ringBad_mono hm.le
  refine good_prefix_mark (b n) (Real.toNNReal (q : ℝ)) hn.1 hn.2 hg
    (step_index_before (hP n) _ hi) (hl.trans (congrArg some he)) ?_
  simpa only [sizeWindow, mem_Ioo, he, Step.increment, Int.cast_sub,
    Int.cast_natCast, Int.cast_ofNat] using hj

theorem marked_of_records {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) (htop : Tendsto P atTop atTop)
    {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}
    (hv : S07.CornerRegular v)
    (hc : Tendsto (fun n => peelingRecord (P n) (b n) (w n)) atTop (𝓝 (cornerRecord v)))
    (hw : ∀ n i, (w n i).isSome → ∃ c, beforeLengths (b n) (w n) i = some c)
    (hg : ∀ τ : MarkTest, ∀ᶠ n in atTop, w n ∉ markBad (P n) (b n) τ) :
    MarkedPreterminal P b w v := by
  have hpre := preterminal_of_records hv hc
  refine ⟨hpre, fun t a ht => ?_⟩
  obtain ⟨i, s, c, hl, hi, hj, hleft⟩ := length_matching hP hpre hw ht
  have hsign := increment_sign (fun n => zero_lt_one.trans (hP n)) ht.2.2 hj
  have hmarks : Tendsto (fun n => ((s n).child : ℝ) / P n) atTop
      (𝓝 |S07.sideJump v (continuumSide a) t|) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        match s n with | .bridge _ _ => True | .face _ r => ¬ RingDiscrepancy r ε := by
    rcases lt_or_gt_of_ne ht.2.2 with hJ | hJ
    · obtain ⟨hchild, hbridge⟩ := negative_marks (fun n => zero_lt_one.trans (hP n)) htop hJ hj
      refine ⟨hchild, fun ε _ => ?_⟩
      filter_upwards [hbridge] with n ⟨a, j, hj⟩
      simp only [hj]
    · exact positive_marks (fun n => zero_lt_one.trans (hP n)) htop hJ hj
        (matched_positive_rings hP hv hc hg ht.2.1 hJ (hl.mono fun _ h => h.1) hi hj)
  refine ⟨i, s, c, ?_, hi, hj, hmarks.1, hleft, hmarks.2⟩
  filter_upwards [hl, hsign] with n hn hs
  exact ⟨hn.1, hn.2.1, hn.2.2, hs⟩

#print axioms marked_of_records
end CriticalFK.P163
