import CriticalFK.P488Tail
import CriticalFK.P161RingTail

/-! P909: whatever the current side lengths are, a step which finds a large unbalanced ring has a very small probability. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P909
open F14 S08 P488

/-- A ring with at least `K` bases on one side, whose partial sums are off by more than `ε`. -/
def Odd (K : ℕ) (ε : ℝ) : Step → Prop
  | .bridge _ _ => False
  | .face _ r => (K ≤ r.length ∨ K ≤ r.sum) ∧ RingDiscrepancy r ε

/-- Weight of the unbalanced rings with outer length `m`. -/
def wt (c : ℝ) (m : ℕ) : ℝ := 4 * ((m : ℝ) + 1) * Real.exp (-c * m)

theorem long_mass {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m →
    (∑' r, {r : List ℕ | RingDiscrepancy r ε}.indicator (ringMass S03.f m) r) ≤ ENNReal.ofReal (wt c m) := by
  set t := min (ε / 6) (1 / 8) with ht
  have h0 : 0 < t := lt_min (by positivity) (by norm_num)
  refine ⟨t * ε / 2, by positivity, fun m hm => ?_⟩
  refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) ((P161.bad_mass recursion hm (ε := ε) h0.le (min_le_right _ _)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · exact indicator_le_indicator_of_subset (fun r hr => Or.inr hr) (fun _ => zero_le) r
  · unfold wt
    have h1 : t ≤ ε / 6 := min_le_left _ _
    gcongr
    nlinarith

/-- One step. -/
theorem step_small {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℕ → ℝ≥0∞, Tendsto (fun K : ℕ => (K : ℝ≥0∞) ^ 4 * ρ K) atTop (𝓝 0) ∧
    ∀ K, 65536 ≤ K → ∀ b : SideLengths, (∑' x, if Odd K ε x then peelStepMass b x else 0) ≤ ρ K := by
  obtain ⟨c, hc, hl⟩ := long_mass hε
  obtain ⟨C, hC, ht⟩ := thick_sum
  obtain ⟨C₃, hC₃, hf⟩ := f_compare
  have hfp : ∀ p, 0 < S03.f p := P161.f_pos recursion
  have hcs := P75.cStar_pos
  set A : ℝ := S03.cStar⁻¹ ^ 2 * (C₃ * (1 + ((1 : ℕ) : ℝ)) ^ 2) with hA
  have hA0 : 0 < A := by positivity
  let L : ℕ → ℝ≥0∞ := fun K => ∑' m : ℕ, if K ≤ 2 * m then ENNReal.ofReal (wt c m) else 0
  let R : ℕ → ℝ≥0∞ := fun K => ENNReal.ofReal (C / (1 + (K : ℝ)) ^ 8)
  refine ⟨fun K => 2 * (ENNReal.ofReal A * L K + ENNReal.ofReal (2 * A) * R K), ?_, fun K hK b => ?_⟩
  · -- both tails are summable with every power
    have hL : Tendsto (fun K : ℕ => (K : ℝ≥0∞) ^ 4 * L K) atTop (𝓝 0) := by
      let g : ℕ → ℝ := fun m => (2 * (m : ℝ)) ^ 4 * wt c m
      have hg0 : ∀ m, 0 ≤ g m := fun m => by unfold g wt; positivity
      have hg : Summable g := by
        have h5 := Real.summable_pow_mul_exp_neg_nat_mul 5 hc
        have h4 := Real.summable_pow_mul_exp_neg_nat_mul 4 hc
        refine ((h5.add h4).mul_left 64).congr fun m => ?_
        simp only [g, wt]; ring
      have hs : ∑' m, ENNReal.ofReal (g m) ≠ ⊤ := hg.tsum_ofReal_ne_top
      have h1 := ENNReal.tendsto_tsum_compl_atTop_zero hs
      have h2 : Tendsto (fun K : ℕ => Finset.range (K / 2)) atTop atTop :=
        tendsto_finset_range.comp (Nat.tendsto_div_const_atTop two_ne_zero)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1.comp h2) (fun _ => zero_le) fun K => ?_
      simp only [L, Function.comp_apply]
      rw [← ENNReal.tsum_mul_left]
      refine le_trans ?_ (tsum_subtype {m | m ∉ Finset.range (K / 2)} fun m => ENNReal.ofReal (g m)).ge
      refine ENNReal.tsum_le_tsum fun m => ?_
      by_cases h : K ≤ 2 * m
      · rw [ite_eq_left h, indicator_of_mem (by simp [mem_ofPred_eq]; omega)]
        have e : ((K : ℝ≥0∞)) ^ 4 = ENNReal.ofReal ((K : ℝ) ^ 4) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
        rw [e, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h' : (K : ℝ) ≤ 2 * m := by exact_mod_cast h
        have : 0 ≤ wt c m := by unfold wt; positivity
        unfold g; gcongr
      · rw [ite_eq_right h, mul_zero]; exact zero_le
    have hR : Tendsto (fun K : ℕ => (K : ℝ≥0∞) ^ 4 * R K) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => ENNReal.ofReal (C * (1 / ((K : ℝ) + 1)))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
        rw [mul_zero] at this
        simpa using ENNReal.tendsto_ofReal this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun K => ?_
      have e : ((K : ℝ≥0∞)) ^ 4 = ENNReal.ofReal ((K : ℝ) ^ 4) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      simp only [R]
      rw [e, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      rw [mul_div_assoc', mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (K : ℝ) ^ 4 ≤ (1 + (K : ℝ)) ^ 4 := by gcongr; linarith
      have h2 : (1 + (K : ℝ)) ^ 5 ≤ (1 + (K : ℝ)) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc (K : ℝ) ^ 4 * C * (K + 1) ≤ (1 + (K : ℝ)) ^ 4 * C * (K + 1) := by gcongr
        _ = C * (1 + (K : ℝ)) ^ 5 := by ring
        _ ≤ _ := by gcongr
    have := ENNReal.Tendsto.const_mul (a := 2) ((ENNReal.Tendsto.const_mul (a := ENNReal.ofReal A) hL (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * A)) hR (Or.inr ENNReal.ofReal_ne_top))) (Or.inr (by norm_num))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun K => ?_
    ring
  · -- the bound on each side
    have hr : ∀ (a : Side) (r : List ℕ), 0 < r.length → peelStepMass b (.face a r) ≤
        ENNReal.ofReal A * ENNReal.ofReal ((1 / 2 : ℝ) ^ (r.length + r.sum) * S03.f r.sum) := by
      intro a r h0
      rw [face_mass]
      split_ifs with h
      · rw [← ENNReal.ofReal_mul hA0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := hf (b.perimeter + r.length - 2) b.perimeter 1 (by
          have := P160.get_perimeter b a
          have hb : b.perimeter = b.left + b.right + 2 := rfl
          omega)
        have h4 := hfp b.perimeter
        have h6 := hfp r.sum
        have h7 := hfp (b.perimeter + r.length - 2)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ h4, hA]
        calc _ ≤ S03.cStar⁻¹ ^ 2 * (C₃ * (1 + ((1 : ℕ) : ℝ)) ^ 2 * S03.f b.perimeter) := by gcongr
          _ = _ := by ring
      · exact zero_le
    have hside : ∀ a, (∑' r, if (K ≤ r.length ∨ K ≤ r.sum) ∧ RingDiscrepancy r ε then peelStepMass b (.face a r) else 0) ≤
        ENNReal.ofReal A * L K + ENNReal.ofReal (2 * A) * R K := by
      intro a
      have h1 : (∑' r : List ℕ, if K ≤ 2 * r.length ∧ RingDiscrepancy r ε then
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (r.length + r.sum) * S03.f r.sum) else 0) ≤ L K := by
        rw [← P163.tsum_by_length]
        refine ENNReal.tsum_le_tsum fun m => ?_
        by_cases hm : K ≤ 2 * m
        · rw [ite_eq_left hm]
          refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) (hl m (by omega))
          by_cases h2 : r.length = m
          · by_cases h3 : RingDiscrepancy r ε
            · rw [indicator_of_mem (by exact h3), ringMass]; simp [h2, h3, hm]
            · simp [h3]
          · simp [h2]
        · rw [ite_eq_right hm]
          refine (ENNReal.tsum_eq_zero.2 fun r => ?_).le
          by_cases h2 : r.length = m
          · simp [h2, hm]
          · simp [h2]
      have h2 := ht K hK
      calc _ ≤ ∑' r : List ℕ, (ENNReal.ofReal A * (if K ≤ 2 * r.length ∧ RingDiscrepancy r ε then
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (r.length + r.sum) * S03.f r.sum) else 0) +
            ENNReal.ofReal (2 * A) * (if Thick K r then ENNReal.ofReal ((1 / 2 : ℝ) ^ (r.length + r.sum)) else 0)) := by
            refine ENNReal.tsum_le_tsum fun r => ?_
            by_cases h : (K ≤ r.length ∨ K ≤ r.sum) ∧ RingDiscrepancy r ε
            swap
            · rw [ite_eq_right h]; exact zero_le
            rw [ite_eq_left h]
            have h0 : 0 < r.length := by
              by_contra h0
              obtain rfl : r = [] := List.length_eq_zero_iff.1 (by omega)
              rcases h.1 with h1 | h1 <;> simp at h1 <;> omega
            by_cases h3 : K ≤ 2 * r.length
            · rw [ite_eq_left ⟨h3, h.2⟩]
              exact (hr a r h0).trans le_self_add
            · have h4 : Thick K r := ⟨by omega, by omega⟩
              rw [ite_eq_left h4]
              refine le_trans ((hr a r h0).trans ?_) le_add_self
              rw [← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h5 := P75.actual_f_le_two recursion r.sum
              calc _ ≤ A * ((1 / 2 : ℝ) ^ (r.length + r.sum) * 2) := by gcongr
                _ = _ := by ring
        _ ≤ _ := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
            gcongr
    rw [P160.tsum_step]
    have z : ∀ a, (∑' j, if Odd K ε (.bridge a j) then peelStepMass b (.bridge a j) else 0) = 0 := fun a => by
      simp [Odd]
    rw [z, z, zero_add, zero_add]
    refine le_trans ?_ (two_mul _).ge
    refine add_le_add ((le_of_eq (tsum_congr fun r => ?_)).trans (hside .left)) ((le_of_eq (tsum_congr fun r => ?_)).trans (hside .right)) <;>
      exact if_congr Iff.rfl rfl rfl

/-- One step of the peeling, at the time `i`. -/
theorem at_le {S : Step → Prop} {ρ : ℝ≥0∞} (h : ∀ c, (∑' x, if S x then peelStepMass c x else 0) ≤ ρ) (b : SideLengths) (i : ℕ) :
    peelingSequenceLaw b {s | ∃ x, s i = some x ∧ S x} ≤ ρ := by
  have := P163.countable_step
  have hN : ∀ n (o : Option Step), MeasurableSet {s : PeelingSequence | s n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have h1 : peelingSequenceLaw b {s | ∃ x, s i = some x ∧ S x} ≤
      ∑' a : Fin i → Step, peelingSequenceLaw b {s | (∀ j : Fin i, s j = some (a j)) ∧ ∃ x, s i = some x ∧ S x} := by
    refine (measure_mono_ae ?_).trans (measure_iUnion_le _)
    filter_upwards [(sequence_spec b).2.1] with s hs ⟨x, h2, h3⟩
    have H : ∀ j : Fin i, ∃ a, s j = some a := fun j => Option.ne_none_iff_exists'.1 fun h4 => by
      rw [hs j i j.2.le h4] at h2; cases h2
    choose a ha using H
    exact mem_iUnion.2 ⟨a, ha, x, h2, h3⟩
  have h2 : ∑' a : Fin i → Step, peelWordMass b (List.ofFn a) ≤ 1 := by
    have e : ∀ a : Fin i → Step, peelWordMass b (List.ofFn a) = peelingSequenceLaw b {s | ∀ j : Fin i, s j = some (a j)} :=
      fun a => ((sequence_spec b).2.2 i a).symm
    simp_rw [e]
    rw [← measure_iUnion]
    · exact prob_le_one
    · intro a a' haa
      refine Set.disjoint_left.2 fun s h2 h3 => haa (funext fun j => ?_)
      exact Option.some.inj ((h2 j).symm.trans (h3 j))
    · intro a
      have : {s : PeelingSequence | ∀ j : Fin i, s j = some (a j)} = ⋂ j : Fin i, {s | s j = some (a j)} := by ext; simp
      rw [this]; exact .iInter fun j => hN _ _
  refine h1.trans ((ENNReal.tsum_le_tsum (g := fun a => ρ * peelWordMass b (List.ofFn a)) fun a => ?_).trans ?_)
  · rw [snoc_law]
    cases runLengths b (List.ofFn a) with
    | none => exact zero_le
    | some c => simp only; rw [mul_comm]; exact mul_le_mul_left (h c) _
  · rw [ENNReal.tsum_mul_left]; exact mul_le_of_le_one_right zero_le h2

/-- No unbalanced ring of size `K` within the first `N` steps. -/
theorem early_odd {K : ℕ} {ε : ℝ} {ρ : ℝ≥0∞} (h : ∀ c, (∑' x, if Odd K ε x then peelStepMass c x else 0) ≤ ρ) (b : SideLengths) (N : ℕ) :
    peelingSequenceLaw b {s | ∃ i < N, ∃ x, (S48.stopWord s)[i]? = some x ∧ Odd K ε x} ≤ N * ρ := by
  have h1 : {s : PeelingSequence | ∃ i < N, ∃ x, (S48.stopWord s)[i]? = some x ∧ Odd K ε x} ⊆
      ⋃ i ∈ Finset.range N, {s | ∃ x, s i = some x ∧ Odd K ε x} := by
    rintro s ⟨i, hi, x, hx, hb⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨x, stopWord_get hx, hb⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => at_le h b i).trans ?_
  simp

end CriticalFK.P909
#print axioms CriticalFK.P909.step_small
#print axioms CriticalFK.P909.early_odd
