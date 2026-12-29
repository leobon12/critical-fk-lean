import CriticalFK.P163BadMarks
import CriticalFK.P163PathCoupling

/-! A diagonal Borel--Cantelli extraction for countably many measurable
events whose probabilities tend to zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

theorem exists_ae_avoid {Ω T : Type*} [MeasurableSpace Ω] [Countable T] [Nonempty T]
    {μ : Measure Ω} {A : T → ℕ → Set Ω}
    (hA : ∀ t n, MeasurableSet (A t n))
    (h0 : ∀ t, Tendsto (fun n => μ (A t n)) atTop (𝓝 0)) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧ ∀ᵐ ω ∂μ, ∀ t, ∀ᶠ n in atTop, ω ∉ A t (ι n) := by
  obtain ⟨e, he⟩ := exists_surjective_nat T
  let F : ℕ → ℕ → Ω → ℝ≥0∞ := fun k n ω =>
    ∑ j ∈ Finset.range k, (A (e j) n).indicator (fun _ => 1) ω
  have hF : ∀ k n, Measurable (F k n) := fun k n =>
    Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hA _ _)
  have hF0 : ∀ k, Tendsto (fun n => ∫⁻ ω, F k n ω ∂μ) atTop (𝓝 0) := by
    intro k
    have hh : ∀ n, (∫⁻ ω, F k n ω ∂μ) = ∑ j ∈ Finset.range k, μ (A (e j) n) := by
      intro n
      rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hA _ _)]
      apply Finset.sum_congr rfl
      intro j hj
      rw [lintegral_indicator (hA _ _)]
      simp
    simp only [hh]
    simpa using tendsto_finsetSum (Finset.range k) fun j _ => h0 (e j)
  have hsmall : ∀ k, ∀ᶠ n in atTop, (∫⁻ ω, F k n ω ∂μ) < (2 : ℝ≥0∞)⁻¹ ^ k :=
    fun k => (hF0 k).eventually_lt_const (ENNReal.pow_pos (by simp) k)
  obtain ⟨ι, hι, hιF⟩ := extraction_forall_of_eventually hsmall
  have hsum : (∫⁻ ω, ∑' k, F k (ι k) ω ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hF k (ι k)).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hιF k).le)
    rw [ENNReal.tsum_geometric]; simp
  refine ⟨ι, hι, ?_⟩
  filter_upwards [ae_lt_top (Measurable.tsum fun k => hF k (ι k)) hsum] with ω hω t
  obtain ⟨j, rfl⟩ := he t
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  filter_upwards [ht.eventually_lt_const (by simp : (0 : ℝ≥0∞) < 1),
    eventually_gt_atTop j] with n hn hj
  intro hb
  have hle : (A (e j) (ι n)).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ F n (ι n) ω :=
    Finset.single_le_sum (f := fun j => (A (e j) (ι n)).indicator
      (fun _ => (1 : ℝ≥0∞)) ω) (fun _ _ => zero_le) (Finset.mem_range.2 hj)
  rw [indicator_of_mem hb] at hle
  exact (not_le_of_gt hn) hle

abbrev MarkTest := ℚ × ℕ × ℕ × ℕ

def markBad (P : ℝ) (b : SideLengths) (t : MarkTest) : Set PeelingSequence :=
  sequenceBad P ((t.2.1 : ℝ) + 2)⁻¹ ((t.2.1 : ℝ) + 2)
    ((t.2.2.1 : ℝ) + 2)⁻¹ ((t.2.2.1 : ℝ) + 2) (1 / ((t.2.2.2 : ℝ) + 1))
    b (Real.toNNReal (t.1 : ℝ))

lemma measurableSet_markBad (P : ℝ) (b : SideLengths) (t : MarkTest) :
    MeasurableSet (markBad P b t) := measurableSet_sequenceBad _ _ _ _ _ _ _ _

theorem markBad_zero (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S08.L5_10b) (h4 : S08.L5_10d)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z)
    (t : MarkTest) : Tendsto (fun n => peelingSequenceLaw (b n) (markBad (P n) (b n) t))
      atTop (𝓝 0) := by
  apply sequenceBad_zero h1 h2 h3 h4 hs
  · positivity
  · exact recordLower_lt_upper (t.1, t.2.1, none)
  · positivity
  · exact recordLower_lt_upper (t.1, t.2.2.1, none)
  · positivity

#print axioms exists_ae_avoid
#print axioms markBad_zero
end CriticalFK.P163
