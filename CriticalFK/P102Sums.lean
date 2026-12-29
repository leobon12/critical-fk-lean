import CriticalFK.P102Intensity
import MoT.POIA
import CriticalFK.P102Path

/-! Deterministic facts about the compensated sums of a list of jumps with
finitely many large jumps in finite time. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory CriticalFK.S05
open scoped ENNReal NNReal Classical
namespace CriticalFK.P102

/-- indices of the jumps larger than `ε` up to time `T` -/
def large (j : RawJumps) (T ε : ℝ) : Set ℕ := {k | ∃ a, j k = some a ∧ a.1 ≤ T ∧ ε < |a.2|}
def Good (j : RawJumps) : Prop := ∀ T n : ℕ, (large j T (eps n)).Finite

theorem ae_good {γ : ℝ} (h : Subcritical γ) : ∀ᵐ j ∂stableJumpsLaw γ, Good j := by
  refine ae_all_iff.2 fun T => ae_all_iff.2 fun n => ?_
  have hB : MeasurableSet {a : ℝ × ℝ | a.1 ≤ T ∧ eps n < |a.2|} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const measurable_snd.abs)
  filter_upwards [MoT.POIA.ae_natCast (isPoisson γ) hB
    (intensity_large h T (eps_pos n))] with j hj
  obtain ⟨m, hm⟩ := hj
  rw [MoT.S04J0.pointMeasure_apply _ hB] at hm
  refine (ENNReal.finite_const_le_of_tsum_ne_top (ε := 1)
    (by rw [hm]; exact ENNReal.natCast_ne_top m) one_ne_zero).subset ?_
  rintro k ⟨a, ha, h1, h2⟩
  have : a ∈ {a : ℝ × ℝ | a.1 ≤ T ∧ eps n < |a.2|} := ⟨h1, h2⟩
  simp [ha, indicator_of_mem this]

def term (j : RawJumps) (ε t : ℝ) (k : ℕ) : ℝ :=
  (j k).elim 0 fun a => if a.1 ≤ t ∧ ε < |a.2| then a.2 else 0

theorem compensatedSum_eq (γ : ℝ) (j : RawJumps) (n : ℕ) (t : ℝ≥0) :
    compensatedSum γ j ((1 / 2 : ℝ) ^ n) t = ∑' k, term j (eps n) t k -
      (t : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) /
        (index γ - 1) * eps n ^ (1 - index γ)) := rfl

theorem term_support {j : RawJumps} {T t ε : ℝ} (ht : t ≤ T) {k : ℕ} (hk : k ∉ large j T ε) :
    term j ε t k = 0 := by
  unfold term
  cases hj : j k with
  | none => rfl
  | some a =>
    simp only [Option.elim_some]
    exact ite_eq_right fun h => hk ⟨a, hj, h.1.trans ht, h.2⟩

theorem tsum_term {j : RawJumps} (hj : Good j) (T n : ℕ) {t : ℝ} (ht : t ≤ T) :
    ∑' k, term j (eps n) t k = ∑ k ∈ (hj T n).toFinset, term j (eps n) t k :=
  tsum_eq_sum fun _ hk => term_support ht fun h => hk ((hj T n).mem_toFinset.2 h)

theorem isCadlag_compensatedSum (γ : ℝ) {j : RawJumps} (hj : Good j) (n : ℕ) :
    IsCadlag fun t : ℝ≥0 => compensatedSum γ j ((1 / 2 : ℝ) ^ n) t := by
  simp_rw [compensatedSum_eq]
  have hc : IsCadlag fun t : ℝ≥0 =>
      (t : ℝ) * ((jumpCoefficient γ true - jumpCoefficient γ false) /
        (index γ - 1) * eps n ^ (1 - index γ)) :=
    (NNReal.continuous_coe.mul continuous_const).isCadlag
  refine IsCadlag.fun_sub (isCadlag_of_local fun T =>
    ⟨fun t => ∑ k ∈ (hj T n).toFinset, term j (eps n) t k, ?_, fun t ht => tsum_term hj T n ht⟩) hc
  refine isCadlag_finsetSum _ _ fun k _ => ?_
  unfold term
  cases j k with
  | none => exact IsCadlag.const
  | some a =>
    simp only [Option.elim_some]
    have : (fun t : ℝ≥0 => if a.1 ≤ (t : ℝ) ∧ eps n < |a.2| then a.2 else 0) =
        fun t : ℝ≥0 => if a.1 ≤ (t : ℝ) then (if eps n < |a.2| then a.2 else 0) else 0 := by
      funext t; rw [ite_and]
    rw [this]
    exact isCadlag_step _ _

theorem strip_toReal (n : ℕ) (t : ℝ) (a : ℝ × ℝ) :
    (if a.1 ≤ t ∧ eps (n + 1) < |a.2| then a.2 else 0) -
      (if a.1 ≤ t ∧ eps n < |a.2| then a.2 else 0) =
    (strip true n t a).toReal - (strip false n t a).toReal := by
  have h0 := eps_pos (n + 1)
  have h1 := eps_lt n
  unfold strip ann
  simp only [sg, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul]
  by_cases ht : a.1 ≤ t
  · simp only [ht, true_and, ite_true]
    rcases le_or_gt 0 a.2 with hs | hs
    · have h2 : ¬ (eps (n + 1) < -a.2 ∧ -a.2 ≤ eps n) := fun h => by linarith [h.1]
      rw [abs_of_nonneg hs, ite_eq_right h2]
      by_cases h3 : eps (n + 1) < a.2
      · by_cases h4 : a.2 ≤ eps n
        · simp [h3, h4, not_lt.2 h4, hs]
        · simp [h3, h4, not_le.1 h4]
      · have h4 : ¬ eps n < a.2 := fun h => h3 (h1.trans h)
        simp [h3, h4]
    · have h2 : ¬ (eps (n + 1) < a.2 ∧ a.2 ≤ eps n) := fun h => by linarith [h.1]
      rw [abs_of_neg hs, ite_eq_right h2]
      by_cases h3 : eps (n + 1) < -a.2
      · by_cases h4 : -a.2 ≤ eps n
        · simp [h3, h4, not_lt.2 h4, hs.le]
        · simp [h3, h4, not_le.1 h4]
      · have h4 : ¬ eps n < -a.2 := fun h => h3 (h1.trans h)
        simp [h3, h4]
  · simp [ht]

theorem strip_ne_top (b : Bool) (n : ℕ) (t : ℝ) (a : ℝ × ℝ) : strip b n t a ≠ ⊤ := by
  unfold strip ann
  split_ifs <;> simp

theorem strip_zero {b : Bool} {n : ℕ} {t : ℝ} {a : ℝ × ℝ}
    (h : ¬ (a.1 ≤ t ∧ eps (n + 1) < |a.2|)) : strip b n t a = 0 := by
  unfold strip ann
  split_ifs with h1 h2
  · refine absurd ⟨h1, h2.1.trans_le ?_⟩ h
    cases b
    · simpa [sg] using neg_le_abs a.2
    · simpa [sg] using le_abs_self a.2
  · rfl
  · rfl

theorem mass_eq {j : RawJumps} (hj : Good j) (b : Bool) (T n : ℕ) {t : ℝ} (ht : t ≤ T) :
    (∫⁻ a, strip b n t a ∂MoT.pointMeasure j).toReal =
      ∑ k ∈ (hj T (n + 1)).toFinset, (j k).elim 0 fun a => (strip b n t a).toReal := by
  rw [MoT.S04J0.lintegral_pointMeasure _ (measurable_strip b n t),
    tsum_eq_sum (s := (hj T (n + 1)).toFinset), ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    cases j k <;> simp
  · intro k _
    cases j k with
    | none => simp
    | some a => exact strip_ne_top b n t a
  · intro k hk
    cases hjk : j k with
    | none => rfl
    | some a =>
      exact strip_zero fun h => hk ((hj T (n + 1)).mem_toFinset.2 ⟨a, hjk, h.1.trans ht, h.2⟩)

/-- The increment of the compensated sums is the difference of the two centred strips. -/
theorem compensatedSum_step (γ : ℝ) {j : RawJumps} (hj : Good j) (n : ℕ)
    (t : ℝ≥0) :
    compensatedSum γ j ((1 / 2 : ℝ) ^ (n + 1)) t - compensatedSum γ j ((1 / 2 : ℝ) ^ n) t =
      ((∫⁻ a, strip true n t a ∂MoT.pointMeasure j).toReal - t * rate γ true n) -
      ((∫⁻ a, strip false n t a ∂MoT.pointMeasure j).toReal - t * rate γ false n) := by
  obtain ⟨T, hT⟩ := exists_nat_ge (t : ℝ)
  have hsub : (hj T n).toFinset ⊆ (hj T (n + 1)).toFinset := by
    intro k hk
    obtain ⟨a, h1, h2, h3⟩ := (hj T n).mem_toFinset.1 hk
    exact (hj T (n + 1)).mem_toFinset.2 ⟨a, h1, h2, (eps_lt n).trans h3⟩
  have hs : ∑' k, term j (eps n) t k = ∑ k ∈ (hj T (n + 1)).toFinset, term j (eps n) t k :=
    tsum_eq_sum fun k hk => term_support hT fun h => hk (hsub ((hj T n).mem_toFinset.2 h))
  have hd : ∑ k ∈ (hj T (n + 1)).toFinset, term j (eps (n + 1)) t k -
      ∑ k ∈ (hj T (n + 1)).toFinset, term j (eps n) t k =
      ∑ k ∈ (hj T (n + 1)).toFinset, ((j k).elim 0 fun a => (strip true n t a).toReal) -
      ∑ k ∈ (hj T (n + 1)).toFinset, ((j k).elim 0 fun a => (strip false n t a).toReal) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold term
    cases j k with
    | none => simp
    | some a => exact strip_toReal n t a
  rw [compensatedSum_eq, compensatedSum_eq, tsum_term hj T (n + 1) hT, hs, mass_eq hj _ T n hT,
    mass_eq hj _ T n hT]
  have hr : (jumpCoefficient γ true - jumpCoefficient γ false) / (index γ - 1) *
        eps (n + 1) ^ (1 - index γ) -
      (jumpCoefficient γ true - jumpCoefficient γ false) / (index γ - 1) *
        eps n ^ (1 - index γ) = rate γ true n - rate γ false n := by
    have h2 : (2 : ℝ) ^ (index γ - 1) = ((2 : ℝ) ^ (1 - index γ))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    rw [eps_succ, Real.div_rpow (eps_pos n).le (by norm_num), rate, rate, rateA, rateA, h2]
    ring
  linear_combination hd - (t : ℝ) * hr

end CriticalFK.P102
