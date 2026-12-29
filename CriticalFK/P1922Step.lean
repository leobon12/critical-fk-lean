import CriticalFK.P1755Step
import CriticalFK.P529

/-! P1922: given the outer side of a ring the inner one differs by more than A with a small probability, uniformly for
outer sides up to N. The normalizer is bounded below by a power (`gTilde` is comparable to `f`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1922
open F14 S08 I01 P1755

theorem f_pos (p : ℕ) : 0 < S03.f p := P161.f_pos P488.recursion p

theorem gTilde_pos (k : ℕ) : 0 < S03.gTilde (k + 1) := by
  have h := P161.gTilde_eq P488.recursion k
  have h1 : 0 < P161.runMass (k + 1) := by
    unfold P161.runMass P161.lenSum
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (List.replicate (k + 1) 0))
    rw [ite_eq_left (by simp)]
    have := f_pos (List.replicate (k + 1) 0).sum
    exact ENNReal.ofReal_pos.2 (by positivity)
  exact ENNReal.ofReal_pos.1 (h ▸ ENNReal.mul_pos two_ne_zero h1.ne')

theorem weight_pos (a : RawMove) : 0 < moveWeight S03.cStar S03.f S03.gTilde a := by
  obtain ⟨s, d⟩ := a
  have hc := P75.cStar_pos
  rcases P161.int_cases d with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · rw [moveWeight, P161.side_bridge]
    have := f_pos j; positivity
  · rw [moveWeight, P161.side_face]
    have := gTilde_pos k; positivity

/-- The normalizer decays at most like a square. -/
theorem gTilde_lower : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c / ((k : ℝ) + 2) ^ 2 ≤ S03.gTilde (k + 1) := by
  obtain ⟨C, P, hC, hP, hs⟩ := (P82.U3_smooth_of P483.endpoint P483.disk_bounds).1
  obtain ⟨-, -, ⟨C₁, C₂, c1, c2, H⟩, -⟩ := P488.disk_bounds
  obtain ⟨M, hM⟩ := exists_nat_ge (max (P : ℝ) (C ^ 2 + 1))
  have big : ∀ k : ℕ, M ≤ k → C₁ / 2 / ((k : ℝ) + 2) ^ 2 ≤ S03.gTilde (k + 1) := by
    intro k hk
    have hk' : (M : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (P : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [(le_max_left _ _).trans hM]
    have h2 : C ^ 2 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [(le_max_right _ _).trans hM]
    have h3 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have h4 : C ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le h2
    have hf := f_pos (k + 1)
    have h5 : C * S03.f (k + 1) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ S03.f (k + 1) := by
      rw [div_le_iff₀ h3, mul_comm]
      exact mul_le_mul_of_nonneg_left h4 hf.le
    have h6 := (abs_le.1 (hs (k + 1) (by exact_mod_cast h1)).2).1
    have h7 := (H (k + 1)).1
    have h8 := P488.half_le_log (k + 1)
    have h9 : C₁ / 2 / ((k : ℝ) + 2) ^ 2 ≤ C₁ * Real.log (((k + 1 : ℕ) : ℝ) + 2) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      have e : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    linarith
  obtain ⟨c, hc, h⟩ : ∃ c : ℝ, 0 < c ∧ ∀ k < M, c ≤ S03.gTilde (k + 1) := by
    clear big hM
    induction M with
    | zero => exact ⟨1, one_pos, by simp⟩
    | succ M ih =>
      obtain ⟨c, hc, h⟩ := ih
      refine ⟨min c (S03.gTilde (M + 1)), lt_min hc (gTilde_pos M), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | rfl
      · exact (min_le_left _ _).trans (h k h1)
      · exact min_le_right _ _
  refine ⟨min c (C₁ / 2), lt_min hc (by positivity), fun k => ?_⟩
  rcases lt_or_ge k M with hk | hk
  · refine le_trans (div_le_self (lt_min hc (by positivity)).le ?_) ((min_le_left _ _).trans (h k hk))
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith
  · exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) (big k hk)

/-- A decoration whose ring has balanced sides. -/
def Fair (A : ℝ) (d : StepDecoration) : Prop :=
  ∀ s runs, d.1 = Step.face s runs → |(runs.sum : ℝ) - runs.length| ≤ A

/-- Mass of the unbalanced decorations of one move. -/
theorem unfair_mass : ∃ B : ℝ, 0 < B ∧ ∀ N A : ℝ, 0 ≤ N → 0 < A → A ≤ 3 / 4 * N → ∀ a : RawMove, (a.2 : ℝ) + 2 ≤ N →
    (∑' d, if Fair A d then 0 else stepDecorationMass a d) ≤
      ENNReal.ofReal (B * (N + 1) ^ 3 * Real.exp (-(A ^ 2 / (12 * N)))) := by
  obtain ⟨c, hc, hg⟩ := gTilde_lower
  refine ⟨8 / c, by positivity, fun N A hN hA hAN a ha => ?_⟩
  obtain ⟨side, d⟩ := a
  have hcs := P75.cStar_pos
  have hw := weight_pos (side, d)
  -- sum over the fillings first
  have h0 : (∑' z, if Fair A z then 0 else stepDecorationMass (side, d) z) =
      ∑' s : Step, if forgetStep s = (side, d) ∧ ∃ t r, s = .face t r ∧ Off A r then
        ENNReal.ofReal (markedWeight s) / ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde (side, d)) else 0 := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun s => ?_
    have hf : ∀ D : Filling, Fair A (s, D) ↔ ¬ ∃ t r, s = .face t r ∧ Off A r := fun D => by
      simp only [Fair, Off, not_exists, not_and, not_lt]
    simp only [hf, stepDecorationMass]
    by_cases h1 : forgetStep s = (side, d) <;> by_cases h2 : ∃ t r, s = .face t r ∧ Off A r
    · simp only [h1, h2, not_true_eq_false, ite_false, ite_true, and_self]
      rw [ENNReal.tsum_mul_left, P529.terminal_mass_sum, mul_one]
    · simp [h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [h0]
  rcases P161.int_cases d with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun s => ?_)) zero_le
    split_ifs with h
    · obtain ⟨h1, t, r, rfl, -⟩ := h
      simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h1
      have : r.length = 0 := by omega
      simp [markedWeight, this]
    · rfl
  · have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by push_cast at ha ⊢; linarith
    have hm := off_mass hA hAN (Nat.succ_pos k) hkN
    set W := moveWeight S03.cStar S03.f S03.gTilde (side, (k : ℤ) - 1) with hW
    set E := 4 * (N + 1) * Real.exp (-(A ^ 2 / (12 * N))) with hE
    have hE0 : 0 ≤ E := by positivity
    have h1 : (∑' s : Step, if forgetStep s = (side, (k : ℤ) - 1) ∧ ∃ t r, s = .face t r ∧ Off A r then
        ENNReal.ofReal (markedWeight s) / ENNReal.ofReal W else 0) ≤
        ENNReal.ofReal (S03.cStar⁻¹ ^ 2) * ENNReal.ofReal E / ENNReal.ofReal W := by
      let H : Side × List ℕ → ℝ≥0∞ := fun q => if q.1 = side then
        ENNReal.ofReal (S03.cStar⁻¹ ^ 2) * {r : List ℕ | Off A r}.indicator (ringMass S03.f (k + 1)) q.2 / ENNReal.ofReal W else 0
      have h2 : (∑' q, H q) ≤ ENNReal.ofReal (S03.cStar⁻¹ ^ 2) * ENNReal.ofReal E / ENNReal.ofReal W := by
        rw [ENNReal.tsum_prod', tsum_eq_single side fun t ht => by simp [H, ht]]
        simp only [H, ite_true, div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        gcongr
      refine le_trans ?_ h2
      rw [P161.tsum_step, ENNReal.tsum_eq_zero.2 fun p => ite_eq_right (by rintro ⟨-, t, r, h, -⟩; cases h), zero_add]
      refine ENNReal.tsum_le_tsum fun q => ?_
      obtain ⟨t, r⟩ := q
      split_ifs with h
      · obtain ⟨h3, t', r', h4, h5⟩ := h
        cases h4
        simp only [forgetStep, Step.side, Step.increment, Prod.mk.injEq] at h3
        have h6 : r.length = k + 1 := by omega
        simp only [H, h3.1, ite_true]
        rw [indicator_of_mem (show r ∈ {r | Off A r} from h5), ringMass, ite_eq_left h6, markedWeight,
          ite_eq_left (by omega), h6, mul_assoc, ENNReal.ofReal_mul (by positivity)]
      · exact zero_le
    refine h1.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hw]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hw, hW, moveWeight, P161.side_face]
    have h3 : c / (N + 1) ^ 2 ≤ S03.gTilde (k + 1) := by
      refine le_trans ?_ (hg k)
      have : (k : ℝ) + 2 ≤ N + 1 := by push_cast at hkN; linarith
      gcongr
    have hx : 0 ≤ Real.exp (-(A ^ 2 / (12 * N))) := (Real.exp_pos _).le
    set x := Real.exp (-(A ^ 2 / (12 * N)))
    calc S03.cStar⁻¹ ^ 2 * E = 8 / c * (N + 1) ^ 3 * x * (S03.cStar⁻¹ ^ 2 * (c / (N + 1) ^ 2) / 2) := by
          rw [hE]; field_simp; ring
      _ ≤ _ := by gcongr

/-- The balanced decorations of one move have mass near 1. -/
theorem fair_mass {A ε : ℝ} (hε : 0 ≤ ε) (a : RawMove)
    (h : (∑' d, if Fair A d then 0 else stepDecorationMass a d) ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (1 - ε) ≤ ∑' d, if Fair A d then stepDecorationMass a d else 0 := by
  have h1 : (∑' d, if Fair A d then stepDecorationMass a d else 0) +
      (∑' d, if Fair A d then 0 else stepDecorationMass a d) = 1 := by
    rw [← ENNReal.tsum_add, ← P529.ReferenceDecorationNormalization_of a (weight_pos a)]
    exact tsum_congr fun d => by split_ifs <;> simp
  rw [ENNReal.ofReal_sub _ hε, ENNReal.ofReal_one, tsub_le_iff_right, ← h1]
  exact add_le_add le_rfl h

end CriticalFK.P1922
