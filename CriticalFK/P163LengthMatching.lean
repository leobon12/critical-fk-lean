import CriticalFK.P163LengthJumps
import CriticalFK.P166JumpTests

/-! Deterministic selection of the discrete letters corresponding to a
continuum jump. The ring and child marks are added separately. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

theorem length_matching {P : ℕ → ℝ} (hP : ∀ n, 1 < P n)
    {b : ℕ → SideLengths} {w : ℕ → PeelingSequence} {v : S07.CornerPath}
    (hc : PreterminalJ1 (fun n => sequencePath (P n) (b n) (w n)) v)
    (hw : ∀ n i, (w n i).isSome → ∃ c, beforeLengths (b n) (w n) i = some c)
    {t : ℝ≥0} {a : Side} (ht : S07.IsJump v (t, continuumSide a)) :
    ∃ i : ℕ → ℕ, ∃ s : ℕ → Step, ∃ c : ℕ → SideLengths,
      (∀ᶠ n in atTop, w n (i n) = some (s n) ∧
        beforeLengths (b n) (w n) (i n) = some (c n) ∧ (s n).side = a) ∧
      Tendsto (fun n => stepTime (P n) (i n)) atTop (𝓝 (t : ℝ)) ∧
      Tendsto (fun n => ((s n).increment : ℝ) / P n) atTop
        (𝓝 (S07.sideJump v (continuumSide a) t)) ∧
      Tendsto (fun n => ((c n).get a : ℝ) / P n) atTop
        (𝓝 (S07.sideLeft v (continuumSide a) t)) := by
  let J := S07.sideJump v (continuumSide a) t
  let L := S07.sideLeft v (continuumSide a) t
  let R : ℕ → ℕ → (ℕ × Step × SideLengths) → Prop := fun k n x =>
    w n x.1 = some x.2.1 ∧ beforeLengths (b n) (w n) x.1 = some x.2.2 ∧
    x.2.1.side = a ∧ |stepTime (P n) x.1 - t| ≤ 3 / ((k : ℝ) + 1) ∧
    |(x.2.1.increment : ℝ) / P n - J| ≤ 3 / ((k : ℝ) + 1) ∧
    |(x.2.2.get a : ℝ) / P n - L| ≤ 3 / ((k : ℝ) + 1)
  have hJ : 0 < |J| := abs_pos.mpr ht.2.2
  have H : ∀ k, ∀ᶠ n in atTop, ∃ x, R k n x := by
    intro k
    let ε := min (1 / ((k : ℝ) + 1)) (|J| / 4)
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hεJ : 2 * ε < |J| := by
      have := min_le_right (1 / ((k : ℝ) + 1)) (|J| / 4)
      dsimp [ε]; linarith
    have hεk : ε ≤ 1 / ((k : ℝ) + 1) := min_le_left _ _
    filter_upwards [hc t ht.2.1 ε hε] with n ⟨l, hl, hd⟩
    obtain ⟨i, s, c, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      approximate_length_jump (hP n) (b n) (w n) v a ht.1 (hw n) l
        (hl t le_rfl).le (fun u hu => (hd u hu).le) hεJ
    have hthree : 3 / ((k : ℝ) + 1) = 3 * (1 / ((k : ℝ) + 1)) := by ring
    change |stepTime (P n) i - t| ≤ ε at h₄
    change |(s.increment : ℝ) / P n - J| ≤ 2 * ε at h₅
    change |(c.get a : ℝ) / P n - L| ≤ ε at h₆
    refine ⟨(i, s, c), h₁, h₂, h₃, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [hthree] <;> linarith
  have : Nonempty Step := ⟨.face .left []⟩
  have : Nonempty SideLengths := ⟨⟨0, 0⟩⟩
  obtain ⟨x, hx⟩ := P166.exists_witness H
  refine ⟨fun n => (x n).1, fun n => (x n).2.1, fun n => (x n).2.2,
    (hx 0).mono (fun n ⟨k, _, hk⟩ => ⟨hk.1, hk.2.1, hk.2.2.1⟩), ?_, ?_, ?_⟩
  · exact P166.tendsto_of_choice fun k => (hx k).mono fun n ⟨j, hj, hh⟩ => ⟨j, hj, hh.2.2.2.1⟩
  · exact P166.tendsto_of_choice fun k => (hx k).mono fun n ⟨j, hj, hh⟩ => ⟨j, hj, hh.2.2.2.2.1⟩
  · exact P166.tendsto_of_choice fun k => (hx k).mono fun n ⟨j, hj, hh⟩ => ⟨j, hj, hh.2.2.2.2.2⟩

lemma increment_sign {P : ℕ → ℝ} (hP : ∀ n, 0 < P n) {s : ℕ → Step} {J : ℝ}
    (hJ : J ≠ 0) (hc : Tendsto (fun n => ((s n).increment : ℝ) / P n) atTop (𝓝 J)) :
    ∀ᶠ n in atTop, SignType.sign ((s n).increment : ℝ) = SignType.sign J := by
  rcases lt_or_gt_of_ne hJ with hJ | hJ
  · filter_upwards [hc.eventually_lt_const hJ] with n hn
    rw [sign_neg hJ, sign_eq_neg_one_iff]
    simpa only [zero_mul] using (div_lt_iff₀ (hP n)).mp hn
  · filter_upwards [hc.eventually_const_lt hJ] with n hn
    rw [sign_pos hJ, sign_eq_one_iff]
    exact (div_pos_iff_of_pos_right (hP n)).mp hn

#print axioms length_matching
end CriticalFK.P163
