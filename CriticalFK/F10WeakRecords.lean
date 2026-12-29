import CriticalFK.F10Landing

/-! Allowing a record at time zero makes the finite stopping argument recursive. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

def weakRecordIn {n : ℕ} (v : Fin n → ℤ) (x w : ℝ) : Prop :=
  ∃ t : ℕ, t ≤ n ∧ (∀ u : ℕ, u < t → partialSum v t < partialSum v u) ∧
    x - w ≤ -(partialSum v t : ℝ) ∧ -(partialSum v t : ℝ) ≤ x + w

def weakRecordsIn {m n : ℕ} (v : Fin n → ℤ) (x w : Fin m → ℝ) : Prop :=
  ∀ i, weakRecordIn v (x i) (w i)

theorem recordIn_weak {n : ℕ} {v : Fin n → ℤ} {x w : ℝ} (h : recordIn v x w) :
    weakRecordIn v x w := by
  obtain ⟨t, _, ht, hr, hlo, hhi⟩ := h
  exact ⟨t, ht, hr, hlo, hhi⟩

theorem weakRecordIn_iff_recordIn {n : ℕ} (v : Fin n → ℤ) {x w : ℝ} (hxw : w < x) :
    weakRecordIn v x w ↔ recordIn v x w := by
  refine ⟨?_, recordIn_weak⟩
  rintro ⟨t, ht, hr, hlo, hhi⟩
  refine ⟨t, ?_, ht, hr, hlo, hhi⟩
  by_contra h
  have : t = 0 := by omega
  simp [this] at hlo
  linarith

theorem weakRecordIn_depth_nonneg {n : ℕ} {v : Fin n → ℤ} {x w : ℝ}
    (h : weakRecordIn v x w) : 0 ≤ x + w := by
  obtain ⟨t, _, hr, _, hhi⟩ := h
  cases t with
  | zero => simpa using hhi
  | succ t =>
    have h := hr 0 (by omega)
    simp only [partialSum_zero] at h
    have : (partialSum v (t + 1) : ℝ) < 0 := by exact_mod_cast h
    linarith

theorem weakRecordIn_of_le {n : ℕ} (v : Fin n → ℤ) {x w : ℝ} (h : x ≤ w) :
    weakRecordIn v x w ↔ 0 ≤ x + w := by
  refine ⟨weakRecordIn_depth_nonneg, ?_⟩
  intro hx
  exact ⟨0, by omega, by omega, by simp; linarith, by simpa using hx⟩

theorem weakRecordIn_zero (v : Fin 0 → ℤ) (x w : ℝ) :
    weakRecordIn v x w ↔ x ≤ w ∧ 0 ≤ x + w := by
  simp [weakRecordIn, sub_nonpos]

theorem weakRecordIn_cons {n : ℕ} (z : ℤ) (v : Fin n → ℤ) {x w : ℝ} (h : w < x) :
    weakRecordIn (Fin.cons z v) x w ↔ weakRecordIn v (x + z) w := by
  rw [weakRecordIn_iff_recordIn _ h, recordIn_iff_first_descent _ _ _ h]
  constructor
  · rintro ⟨t, ht0, htn, hlo, hhi, hbefore⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    refine ⟨u, by omega, ?_, ?_, ?_⟩
    · intro a ha
      have hh := hbefore (a + 1) (by omega)
      simp only [partialSum_cons_succ, Int.cast_add] at hh hhi
      have : (partialSum v u : ℝ) < (partialSum v a : ℝ) := by linarith
      exact_mod_cast this
    · simp only [partialSum_cons_succ, Int.cast_add] at hhi
      linarith
    · simp only [partialSum_cons_succ, Int.cast_add] at hlo
      linarith
  · intro hv
    by_cases hxz : x + z ≤ w
    · have hz := (weakRecordIn_of_le v hxz).mp hv
      refine ⟨1, by omega, by omega, ?_, ?_, ?_⟩
      · simpa using (show 0 ≤ x + w + z by linarith)
      · simpa using (show x + w + z ≤ 2 * w by linarith)
      · intro a ha
        have : a = 0 := by omega
        simp [this]
        linarith
    · have hxz' : w < x + z := lt_of_not_ge hxz
      rw [weakRecordIn_iff_recordIn v hxz', recordIn_iff_first_descent _ _ _ hxz'] at hv
      obtain ⟨t, ht0, htn, hlo, hhi, hbefore⟩ := hv
      refine ⟨t + 1, by omega, by omega, ?_, ?_, ?_⟩
      · simpa only [partialSum_cons_succ, Int.cast_add] using (show
          0 ≤ x + w + ((z : ℝ) + partialSum v t) by linarith)
      · simpa only [partialSum_cons_succ, Int.cast_add] using (show
          x + w + ((z : ℝ) + partialSum v t) ≤ 2 * w by linarith)
      · intro a ha
        cases a with
        | zero => simp; linarith
        | succ a =>
          have hh := hbefore a (by omega)
          simp only [partialSum_cons_succ, Int.cast_add]
          linarith

theorem weakRecordIn_cons_imp {n : ℕ} (z : ℤ) (v : Fin n → ℤ) {x w : ℝ}
    (h : w < x) : weakRecordIn (Fin.cons z v) x w → weakRecordIn v (x + z) w :=
  (weakRecordIn_cons z v h).mp

/-- A stopped continuation bound, proved by finite-horizon recursion. -/
theorem wordMass_stopped_continuation (q : ℤ → ℝ≥0∞) (hq : (∑' z, q z) = 1)
    (x w : ℝ) (B : ℝ≥0∞)
    (E : (n : ℕ) → ℝ → (Fin n → ℤ) → Prop)
    (hfirst : ∀ n p v, E n p v → weakRecordIn v (x + p) w)
    (hstep : ∀ n p z v, w < x + p → E (n + 1) p (Fin.cons z v) → E n (p + z) v)
    (hboundary : ∀ n p, x + p ≤ w → 0 ≤ x + p + w → wordMass q n (E n p) ≤ B)
    (n : ℕ) (p : ℝ) :
    wordMass q n (E n p) ≤ B * wordMass q n (fun v => weakRecordIn v (x + p) w) := by
  classical
  induction n generalizing p with
  | zero =>
    by_cases h : x + p ≤ w ∧ 0 ≤ x + p + w
    · have he : wordMass q 0 (fun v => weakRecordIn v (x + p) w) = 1 := by
        simp only [wordMass, weakRecordIn_zero, h, ite_true]
        exact wordWeight_sum q hq 0
      rw [he, mul_one]
      exact hboundary 0 p h.1 h.2
    · have he : wordMass q 0 (fun v => weakRecordIn v (x + p) w) = 0 := by
        simp [wordMass, weakRecordIn_zero, h]
      rw [he, mul_zero]
      exact (wordMass_mono q 0 _ _ (hfirst 0 p)).trans he.le
  | succ n ih =>
    by_cases h : x + p ≤ w
    · by_cases hpos : 0 ≤ x + p + w
      · have he : wordMass q (n + 1) (fun v => weakRecordIn v (x + p) w) = 1 := by
          simp only [wordMass, weakRecordIn_of_le _ h, hpos, ite_true]
          exact wordWeight_sum q hq _
        rw [he, mul_one]
        exact hboundary _ p h hpos
      · have he : wordMass q (n + 1) (fun v => weakRecordIn v (x + p) w) = 0 := by
          simp [wordMass, weakRecordIn_of_le _ h, hpos]
        rw [he, mul_zero]
        exact (wordMass_mono q _ _ _ (hfirst _ p)).trans he.le
    · have hp : w < x + p := lt_of_not_ge h
      rw [wordMass_cons, wordMass_cons, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro z
      calc
        _ ≤ q z * wordMass q n (E n (p + z)) :=
          mul_le_mul' le_rfl (wordMass_mono q n _ _ (fun v hv => hstep n p z v hp hv))
        _ ≤ q z * (B * wordMass q n (fun v => weakRecordIn v (x + (p + z)) w)) :=
          mul_le_mul' le_rfl (ih (p + z))
        _ = _ := by simp only [wordMass, weakRecordIn_cons z _ hp, add_assoc, mul_left_comm]

end CriticalFK.F10
