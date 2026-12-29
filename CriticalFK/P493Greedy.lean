import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! A measurable fractional matching against countably many columns. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493

variable {X : Type*} [MeasurableSpace X]

def matchingTake (μ : Measure X) (B : Set X) (p : ℝ≥0∞) (r : X → ℝ≥0∞) :
    X → ℝ≥0∞ :=
  if (∫⁻ x in B, r x ∂μ) ≤ p then B.indicator r
  else fun x => (p / (∫⁻ y in B, r y ∂μ)) * B.indicator r x

theorem measurable_matchingTake (μ : Measure X) {B : Set X} (hB : MeasurableSet B)
    (p : ℝ≥0∞) {r : X → ℝ≥0∞} (hr : Measurable r) :
    Measurable (matchingTake μ B p r) := by
  unfold matchingTake
  split_ifs
  · exact hr.indicator hB
  · exact measurable_const.mul (hr.indicator hB)

theorem matchingTake_le (μ : Measure X) (B : Set X) (p : ℝ≥0∞)
    (r : X → ℝ≥0∞) (x : X) : matchingTake μ B p r x ≤ r x := by
  unfold matchingTake
  split_ifs with h
  · exact indicator_le_self' (fun _ _ => bot_le) x
  · have hfrac : p / (∫⁻ y in B, r y ∂μ) ≤ 1 := by
      apply ENNReal.div_le_of_le_mul
      simpa using (le_of_not_ge h)
    calc
      _ ≤ 1 * B.indicator r x := mul_le_mul hfrac le_rfl bot_le bot_le
      _ ≤ r x := by simpa using (indicator_le_self' (fun _ _ => bot_le) x :
        B.indicator r x ≤ r x)

theorem matchingTake_integral (μ : Measure X) {B : Set X} (hB : MeasurableSet B)
    (p : ℝ≥0∞) {r : X → ℝ≥0∞} (hr : Measurable r)
    (hfin : (∫⁻ x in B, r x ∂μ) ≠ ∞) :
    (∫⁻ x, matchingTake μ B p r x ∂μ) = min (∫⁻ x in B, r x ∂μ) p := by
  unfold matchingTake
  split_ifs with h
  · rw [min_eq_left h, lintegral_indicator hB]
  · rw [lintegral_const_mul _ (hr.indicator hB), lintegral_indicator hB,
      ENNReal.div_mul_cancel (ne_of_gt (lt_of_le_of_lt bot_le (lt_of_not_ge h))) hfin,
      min_eq_right (le_of_not_ge h)]

theorem matchingTake_eq_zero_of_notMem (μ : Measure X) (B : Set X) (p : ℝ≥0∞)
    (r : X → ℝ≥0∞) {x : X} (hx : x ∉ B) : matchingTake μ B p r x = 0 := by
  unfold matchingTake
  split_ifs <;> simp [hx]

def matchingResidual (μ : Measure X) (B : ℕ → Set X) (p : ℕ → ℝ≥0∞) :
    ℕ → X → ℝ≥0∞
  | 0 => fun _ => 1
  | n + 1 => fun x => matchingResidual μ B p n x -
      matchingTake μ (B n) (p n) (matchingResidual μ B p n) x

def matchingFlow (μ : Measure X) (B : ℕ → Set X) (p : ℕ → ℝ≥0∞)
    (n : ℕ) : X → ℝ≥0∞ := matchingTake μ (B n) (p n) (matchingResidual μ B p n)

theorem matchingResidual_antitone (μ : Measure X) (B : ℕ → Set X)
    (p : ℕ → ℝ≥0∞) : Antitone (matchingResidual μ B p) := by
  apply antitone_nat_of_succ_le
  intro n x
  exact tsub_le_self

theorem matchingResidual_le_one (μ : Measure X) (B : ℕ → Set X)
    (p : ℕ → ℝ≥0∞) (n : ℕ) (x : X) : matchingResidual μ B p n x ≤ 1 :=
  matchingResidual_antitone μ B p (Nat.zero_le n) x

theorem measurable_matchingResidual (μ : Measure X) {B : ℕ → Set X}
    (hB : ∀ n, MeasurableSet (B n)) (p : ℕ → ℝ≥0∞) (n : ℕ) :
    Measurable (matchingResidual μ B p n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.sub (measurable_matchingTake μ (hB n) (p n) ih)

theorem measurable_matchingFlow (μ : Measure X) {B : ℕ → Set X}
    (hB : ∀ n, MeasurableSet (B n)) (p : ℕ → ℝ≥0∞) (n : ℕ) :
    Measurable (matchingFlow μ B p n) :=
  measurable_matchingTake μ (hB n) (p n) (measurable_matchingResidual μ hB p n)

theorem matchingFlow_sum (μ : Measure X) (B : ℕ → Set X) (p : ℕ → ℝ≥0∞)
    (n : ℕ) (x : X) :
    matchingResidual μ B p n x + ∑ i ∈ Finset.range n, matchingFlow μ B p i x = 1 := by
  induction n with
  | zero => simp [matchingResidual]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, add_right_comm,
      matchingResidual]
    dsimp only [matchingFlow]
    rw [tsub_add_cancel_of_le (matchingTake_le μ (B n) (p n) _ x)]
    exact ih

theorem matchingFlow_tsum_le_one (μ : Measure X) (B : ℕ → Set X)
    (p : ℕ → ℝ≥0∞) (x : X) : ∑' n, matchingFlow μ B p n x ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun n => (le_add_left le_rfl).trans_eq (matchingFlow_sum μ B p n x)

theorem matchingFlow_integral (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n)) (p : ℕ → ℝ≥0∞) (n : ℕ) :
    (∫⁻ x, matchingFlow μ B p n x ∂μ) =
      min (∫⁻ x in B n, matchingResidual μ B p n x ∂μ) (p n) := by
  apply matchingTake_integral μ (hB n) _ (measurable_matchingResidual μ hB p n)
  apply ne_top_of_le_ne_top (by simp : (∫⁻ _ : X in B n, (1 : ℝ≥0∞) ∂μ) ≠ ∞)
  exact lintegral_mono (matchingResidual_le_one μ B p n)

def matchingRows (μ : Measure X) (B : ℕ → Set X) (p : ℕ → ℝ≥0∞) : Set X :=
  {x | ∃ n, matchingResidual μ B p n x = 0}

def matchingColumns (μ : Measure X) (B : ℕ → Set X) (p : ℕ → ℝ≥0∞) : Set ℕ :=
  {n | p n ≤ ∫⁻ x in B n, matchingResidual μ B p n x ∂μ}

theorem matching_cover (μ : Measure X) (B : ℕ → Set X) (p : ℕ → ℝ≥0∞)
    {x : X} {n : ℕ} (hx : x ∈ B n) :
    x ∈ matchingRows μ B p ∨ n ∈ matchingColumns μ B p := by
  by_cases h : n ∈ matchingColumns μ B p
  · exact Or.inr h
  · refine Or.inl ⟨n + 1, ?_⟩
    have hi : (∫⁻ y in B n, matchingResidual μ B p n y ∂μ) ≤ p n :=
      le_of_lt (lt_of_not_ge h)
    simp [matchingResidual, matchingTake, hi, hx]

theorem measurableSet_matchingRows (μ : Measure X) {B : ℕ → Set X}
    (hB : ∀ n, MeasurableSet (B n)) (p : ℕ → ℝ≥0∞) :
    MeasurableSet (matchingRows μ B p) := by
  unfold matchingRows
  simp only [setOf_exists]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_eq_fun (measurable_matchingResidual μ hB p n) measurable_const

theorem matchingRows_bound (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n)) (p : ℕ → ℝ≥0∞) :
    μ (matchingRows μ B p) ≤ ∑' n, ∫⁻ x, matchingFlow μ B p n x ∂μ := by
  rw [← lintegral_tsum (fun n => (measurable_matchingFlow μ hB p n).aemeasurable),
    ← lintegral_indicator_one (measurableSet_matchingRows μ hB p)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ matchingRows μ B p
  · rw [indicator_of_mem hx]
    obtain ⟨n, hn⟩ := hx
    have he := matchingFlow_sum μ B p n x
    rw [hn, zero_add] at he
    change 1 ≤ _
    rw [← he]
    exact ENNReal.sum_le_tsum _
  · simp only [indicator_of_notMem hx]
    exact bot_le

theorem matchingColumns_bound (μ : Measure X) [IsProbabilityMeasure μ]
    {B : ℕ → Set X} (hB : ∀ n, MeasurableSet (B n)) (p : ℕ → ℝ≥0∞) :
    (∑' n, (matchingColumns μ B p).indicator p n) ≤
      ∑' n, ∫⁻ x, matchingFlow μ B p n x ∂μ := by
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : n ∈ matchingColumns μ B p
  · rw [indicator_of_mem hn, matchingFlow_integral μ hB p n, min_eq_right hn]
  · simp only [indicator_of_notMem hn]
    exact bot_le

#print axioms matching_cover
#print axioms matchingFlow_integral
end CriticalFK.P493
