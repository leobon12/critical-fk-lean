import CriticalFK.P386Domination
import CriticalFK.F14RetainedBump
import CriticalFK.F14LowerClock
import CriticalFK.F14ClockBand
import CriticalFK.P390Paths

/-! P526: a balanced word which is shorter than ρ times its budget has mass at most C ρ, for large
perimeters. No hypotheses. The raw walk leaves the band [p/2,2p] before time t with mass at most
C t log p / p (drift bound of a bump function, F14RetainedBump); the balanced words are dominated
by the raw ones (P386Domination). -/
noncomputable section
open Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P526
open F14

/-- A word shorter than both horizons does not see the horizon. -/
theorem segment_horizon (p : ℕ) : ∀ (t T s : ℕ) (w : Word), t ≤ T → w.length < t →
    (IsSegmentFrom p T s w ↔ IsSegmentFrom p t s w)
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | t+1, 0, _, _, h, _ => absurd h (by omega)
  | t+1, T+1, _, [], _, _ => Iff.rfl
  | t+1, T+1, s, a :: w, hT, hw => by
    simp only [IsSegmentFrom]
    rw [segment_horizon p t T (a.next s) w (by omega) (by simpa using hw)]

/-- Raw mass of the exits from the band before time `t`. -/
def exitMass (p : ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0, _ => 0
  | t+1, s => if InBand p s then ∑' a, retainedCoefficient s a * exitMass p t (a.next s) else 1

theorem exitMass_eq (p t s : ℕ) :
    (∑' w : Word, if IsSegmentFrom p t s w ∧ w.length < t then (w.map S19.rawAtom).prod else 0) =
      exitMass p t s := by
  induction t generalizing s with
  | zero => simp [exitMass]
  | succ t ih =>
    rw [P390.tsum_list, exitMass]
    by_cases hs : InBand p s
    · rw [ite_eq_left hs, ite_eq_right (fun h => h.1 hs), zero_add]
      refine tsum_congr fun a => ?_
      by_cases ha : a.Valid s
      · rw [retainedCoefficient_raw ha, ← ih, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        rw [mul_ite, mul_zero]
        refine if_congr ?_ (by rw [List.map_cons, List.prod_cons, S19.rawAtom, P384.marked_eq]) rfl
        simp only [IsSegmentFrom, hs, ha, true_and, List.length_cons, Nat.add_lt_add_iff_right]
      · have h0 : retainedCoefficient s a = 0 := by rw [retainedCoefficient, ite_eq_right ha]
        rw [h0, zero_mul]
        exact ENNReal.tsum_eq_zero.mpr fun w => ite_eq_right fun h => ha h.1.2.1
    · rw [ite_eq_right hs]
      have h1 : (if IsSegmentFrom p (t+1) s [] ∧ ([] : Word).length < t+1 then
          (([] : Word).map S19.rawAtom).prod else 0) = 1 := by
        rw [ite_eq_left ⟨hs, Nat.succ_pos t⟩]; rfl
      rw [h1, ENNReal.tsum_eq_zero.mpr, add_zero]
      intro a
      exact ENNReal.tsum_eq_zero.mpr fun w => ite_eq_right fun h => hs h.1.1

theorem exitMass_bump {p : ℕ} (hp : 0 < p) {δ : ℝ≥0∞}
    (h : ∀ s, InBand p s → ENNReal.ofReal (perimeterBump p s) ≤
      (∑' a, retainedCoefficient s a * ENNReal.ofReal (perimeterBump p (a.next s))) + δ) (t s : ℕ) :
    exitMass p t s + ENNReal.ofReal (perimeterBump p s) ≤ 1 + t * δ := by
  induction t generalizing s with
  | zero =>
    rw [exitMass, zero_add]
    exact (ENNReal.ofReal_le_one.mpr (perimeterBump_le_one _ _)).trans le_self_add
  | succ t ih =>
    rw [exitMass]
    by_cases hs : InBand p s
    · rw [ite_eq_left hs]
      have hs0 : 0 < s := by have := hs.1; omega
      calc _ ≤ (∑' a, retainedCoefficient s a * exitMass p t (a.next s)) +
            ((∑' a, retainedCoefficient s a * ENNReal.ofReal (perimeterBump p (a.next s))) + δ) := by
              gcongr; exact h s hs
        _ = (∑' a, retainedCoefficient s a * (exitMass p t (a.next s) +
              ENNReal.ofReal (perimeterBump p (a.next s)))) + δ := by
              rw [← add_assoc, ← ENNReal.tsum_add]; simp only [mul_add]
        _ ≤ (∑' a, retainedCoefficient s a * (1 + t * δ)) + δ := by
              refine add_le_add ?_ le_rfl
              exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ih _) _
        _ ≤ 1 * (1 + t * δ) + δ := by
              rw [ENNReal.tsum_mul_right]; gcongr; exact retained_sum_le_one s hs0
        _ = _ := by push_cast; ring
    · rw [ite_eq_right hs, perimeterBump_zero_outside hp hs, ENNReal.ofReal_zero, add_zero]
      exact le_self_add

theorem exitMass_le : ∃ C > 0, ∀ p : ℕ, 32 ≤ p → ∀ t : ℕ,
    exitMass p t p ≤ ENNReal.ofReal (t * (C / logClock p)) := by
  obtain ⟨C, hC, hb⟩ := retained_bump_clock
  refine ⟨C, hC, fun p hp t => ?_⟩
  have hc := logClock_pos (show 2 ≤ p by omega)
  have h1 := exitMass_bump (show 0 < p by omega) (δ := ENNReal.ofReal (C / logClock p)) (fun s hs => by
    have hs0 : 0 < s := by have := hs.1; omega
    have e := coefficient_bounded_test (retainedCoefficient s) (retained_sum_le_one s hs0)
      (fun a => perimeterBump p (a.next s)) (fun a => ⟨perimeterBump_nonneg _ _, perimeterBump_le_one _ _⟩)
    have h2 := hb p hp s hs
    rw [e.2.1] at h2
    refine (ENNReal.ofReal_le_ofReal h2).trans (ENNReal.ofReal_add_le.trans ?_)
    gcongr
    exact ENNReal.ofReal_toReal_le) t p
  rw [perimeterBump_center (show 0 < p by omega), ENNReal.ofReal_one, add_comm] at h1
  have h2 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h1
  rwa [ENNReal.ofReal_mul (Nat.cast_nonneg t), ENNReal.ofReal_natCast]

/-- The mass of the words of length below `ρ` times the budget. -/
theorem short_words : ∃ C > 0, ∀ ρ > 0, ρ ≤ 1 → ∀ᶠ p : ℕ in atTop,
    (∑' w : Word, if (w.length : ℝ) < ρ * segmentBudget p then S19.wordMass p w else 0) ≤
      ENNReal.ofReal (C * ρ) := by
  obtain ⟨C, hC, he⟩ := exitMass_le
  obtain ⟨D, hD, p₀, hd⟩ := P386.StoppedDomination_of
  refine ⟨D * (8 * C), by positivity, fun ρ hρ hρ1 => ?_⟩
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop p₀,
    logClock_eventually_large (1 / ρ) (by positivity)] with p hp hp0 hT
  have hp2 : 2 ≤ p := by omega
  have hc := logClock_pos hp2
  have hb0 : 0 < segmentBudget p := segmentBudget_pos p
  have hb : (0:ℝ) < segmentBudget p := by exact_mod_cast hb0
  set t := ⌈ρ * segmentBudget p⌉₊
  have htb : t ≤ segmentBudget p := Nat.ceil_le.mpr (by nlinarith)
  have h1 : (t:ℝ) < ρ * segmentBudget p + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 := segmentBudget_clock_bound hp2
  have h3 : 1 ≤ ρ * logClock p := by rw [div_le_iff₀ hρ] at hT; linarith
  have hpi : 1 + Real.pi ^ 2 / 2 ≤ 7 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc _ ≤ ∑' w : Word, ENNReal.ofReal D *
        (if IsSegmentFrom p t p w ∧ w.length < t then (w.map S19.rawAtom).prod else 0) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        split_ifs with hw h4 h4
        · refine (hd p hp0 w).trans ?_
          gcongr
          rw [S19.rawStoppedAtom]
          split_ifs
          · exact le_rfl
          · exact zero_le
        · refine (hd p hp0 w).trans ?_
          have hw' : w.length < t := Nat.lt_ceil.mpr hw
          rw [S19.rawStoppedAtom, ite_eq_right fun h => h4 ⟨(segment_horizon p t _ p w htb hw').mp h.2.2, hw'⟩]
        · exact zero_le
        · exact zero_le
    _ = ENNReal.ofReal D * exitMass p t p := by rw [ENNReal.tsum_mul_left, exitMass_eq]
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal (t * (C / logClock p)) := by gcongr; exact he p hp t
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hD.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : (t:ℝ) ≤ 8 * (ρ * logClock p) := by nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le, mul_pos hρ hc]
      have h6 : (t:ℝ) * (C / logClock p) ≤ 8 * C * ρ := by
        rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith
      calc _ ≤ D * (8 * C * ρ) := by gcongr
        _ = _ := by ring

end CriticalFK.P526
