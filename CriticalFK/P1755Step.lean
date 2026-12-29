import CriticalFK.P909Ring
import CriticalFK.P483Step

/-! P1755: the score of one step of the peeling: a ring with `m` outer bases scores `(m/N)^s`, and one point more if its
sides differ by more than `A`. Its mean is small, whatever the current side lengths are. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1755
open F14 S08

/-- Outer rings have a moment of every order below 1. -/
theorem outer_moment {s : ℝ} (h1 : s < 1) : Summable fun m : ℕ => (m : ℝ) ^ s * S03.gTilde m := by
  obtain ⟨C, P, hC, hP, hs⟩ := (P82.U3_smooth_of P483.endpoint P483.disk_bounds).1
  obtain ⟨-, -, ⟨C₁, C₂, c1, c2, H⟩, -⟩ := P488.disk_bounds
  set η := (1 - s) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hsum : Summable fun m : ℕ => ((2 + C) * (C₂ * (3 ^ η / η))) * ((m : ℝ) ^ (1 + η))⁻¹ :=
    (Real.summable_nat_rpow_inv.2 (by linarith)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [eventually_ge_atTop (max P 1)] with m hm
  have hmP : P ≤ m := (le_max_left _ _).trans hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hf : 0 < S03.f m := P161.f_pos P488.recursion m
  have hg : 0 ≤ S03.gTilde m := P483.gTilde_nonneg m
  rw [Real.norm_of_nonneg (by positivity)]
  have k1 : S03.gTilde m ≤ (2 + C) * S03.f m := by
    have h2 := (abs_le.1 (hs m hmP).2).2
    have h3 : C * S03.f m / Real.sqrt m ≤ C * S03.f m :=
      div_le_self (by positivity) (Real.one_le_sqrt.2 hm1)
    linarith
  have k2 : S03.f m ≤ C₂ * (Real.log (m + 2) / ((m : ℝ) + 1) ^ 2) := by
    have := (H m).2; rwa [← mul_div_assoc]
  have k3 : Real.log ((m : ℝ) + 2) ≤ 3 ^ η / η * (m : ℝ) ^ η := by
    have h2 := Real.log_le_rpow_div (x := (m : ℝ) + 2) (by linarith) hη0
    have h3 : ((m : ℝ) + 2) ^ η ≤ (3 * m) ^ η := Real.rpow_le_rpow (by linarith) (by linarith) hη0.le
    rw [Real.mul_rpow (by norm_num) hm0.le] at h3
    calc _ ≤ ((m : ℝ) + 2) ^ η / η := h2
      _ ≤ 3 ^ η * (m : ℝ) ^ η / η := by gcongr
      _ = _ := by ring
  have k4 : Real.log ((m : ℝ) + 2) / ((m : ℝ) + 1) ^ 2 ≤ 3 ^ η / η * (m : ℝ) ^ η / (m : ℝ) ^ 2 := by
    gcongr; linarith
  have e : (m : ℝ) ^ s * ((m : ℝ) ^ η / (m : ℝ) ^ 2) = ((m : ℝ) ^ (1 + η))⁻¹ := by
    rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_sub hm0, ← Real.rpow_add hm0, ← Real.rpow_neg hm0.le]
    congr 1; push_cast; rw [hη]; ring
  calc (m : ℝ) ^ s * S03.gTilde m ≤ (m : ℝ) ^ s * ((2 + C) * (C₂ * (3 ^ η / η * (m : ℝ) ^ η / (m : ℝ) ^ 2))) := by
        gcongr
        exact k1.trans (by gcongr; exact k2.trans (by gcongr))
    _ = (2 + C) * (C₂ * (3 ^ η / η)) * ((m : ℝ) ^ s * ((m : ℝ) ^ η / (m : ℝ) ^ 2)) := by ring
    _ = _ := by rw [e]

/-- Sides which differ by more than `A`. -/
def Off (A : ℝ) (r : List ℕ) : Prop := A < |(r.sum : ℝ) - r.length|

/-- The score of a step. -/
def score (s N A : ℝ) : Step → ℝ≥0∞
  | .bridge _ _ => 0
  | .face _ r => ENNReal.ofReal (((r.length : ℝ) / N) ^ s) + if (r.length : ℝ) ≤ N ∧ Off A r then 1 else 0

theorem off_mass {N A : ℝ} (hA : 0 < A) (hAN : A ≤ 3 / 4 * N) {m : ℕ} (hm : 0 < m) (hmN : (m : ℝ) ≤ N) :
    (∑' r, {r : List ℕ | Off A r}.indicator (ringMass S03.f m) r) ≤
      ENNReal.ofReal (4 * (N + 1) * Real.exp (-(A ^ 2 / (12 * N)))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : 0 < N := hm0.trans_le hmN
  set t := A / (6 * N) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht8 : t ≤ 1 / 8 := by rw [ht, div_le_iff₀ (by positivity)]; linarith
  refine le_trans (ENNReal.tsum_le_tsum fun r => ?_) ((P161.bad_mass P488.recursion hm (ε := A / m) ht0 ht8).trans
    (ENNReal.ofReal_le_ofReal ?_))
  · by_cases h : Off A r
    · by_cases hr : r.length = m
      · rw [indicator_of_mem (show r ∈ {r | Off A r} from h), indicator_of_mem]
        left
        have e : (r.sum : ℝ) / m - 1 = ((r.sum : ℝ) - r.length) / m := by rw [hr]; field_simp
        rw [e, abs_div, abs_of_pos hm0]
        exact div_lt_div_of_pos_right h hm0
      · rw [indicator_of_mem (show r ∈ {r | Off A r} from h), ringMass, ite_eq_right hr]; exact zero_le
    · rw [indicator_of_notMem (show r ∉ {r | Off A r} from h)]; exact zero_le
  · have e : (3 * t ^ 2 - t * (A / m)) * m ≤ -(A ^ 2 / (12 * N)) := by
      have h1 : (3 * t ^ 2 - t * (A / m)) * m = 3 * t ^ 2 * m - t * A := by field_simp
      have h2 : 3 * t ^ 2 * m ≤ 3 * t ^ 2 * N := by gcongr
      have h3 : 3 * t ^ 2 * N - t * A = -(A ^ 2 / (12 * N)) := by rw [ht]; field_simp; ring
      linarith
    gcongr

theorem face_bound : ∃ B : ℝ, 0 < B ∧ ∀ (b : SideLengths) (a : Side) (r : List ℕ), peelStepMass b (.face a r) ≤
    ENNReal.ofReal B * if 0 < r.length then ENNReal.ofReal ((1 / 2 : ℝ) ^ (r.length + r.sum) * S03.f r.sum) else 0 := by
  obtain ⟨C₃, hC₃, hf⟩ := P488.f_compare
  have hfp : ∀ p, 0 < S03.f p := P161.f_pos P488.recursion
  have hcs := P75.cStar_pos
  refine ⟨S03.cStar⁻¹ ^ 2 * (C₃ * (1 + ((1 : ℕ) : ℝ)) ^ 2), by positivity, fun b a r => ?_⟩
  rw [P488.face_mass]
  split_ifs with h h' h'
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hf (b.perimeter + r.length - 2) b.perimeter 1 (by
      have hb : b.perimeter = b.left + b.right + 2 := rfl
      omega)
    have h4 := hfp b.perimeter
    have h6 := hfp r.sum
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ h4]
    calc _ ≤ S03.cStar⁻¹ ^ 2 * (C₃ * (1 + ((1 : ℕ) : ℝ)) ^ 2 * S03.f b.perimeter) := by gcongr
      _ = _ := by ring
  · exact absurd h.1 h'
  · exact zero_le
  · exact zero_le

/-- **The mean score of one step.** -/
theorem step_score {s : ℝ} (h1 : s < 1) : ∃ C : ℝ, 0 < C ∧ ∀ N A : ℝ, 1 ≤ N → 0 < A → A ≤ 3 / 4 * N →
    ∀ b, (∑' x, peelStepMass b x * score s N A x) ≤
      ENNReal.ofReal (C * (N ^ (-s) + (N + 1) ^ 2 * Real.exp (-(A ^ 2 / (12 * N))))) := by
  obtain ⟨B, hB, hb⟩ := face_bound
  have hsum := outer_moment h1
  have hg := P483.gTilde_nonneg
  set M := ∑' m : ℕ, (m : ℝ) ^ s * S03.gTilde m with hM
  have hM0 : 0 ≤ M := tsum_nonneg fun m => mul_nonneg (by positivity) (hg m)
  refine ⟨2 * B * (M + 4), by positivity, fun N A hN hA hAN b => ?_⟩
  have hN0 : 0 < N := by linarith
  set E := 4 * (N + 1) * Real.exp (-(A ^ 2 / (12 * N))) with hE
  have hE0 : 0 ≤ E := by positivity
  let w : List ℕ → ℝ≥0∞ := fun r => if 0 < r.length then ENNReal.ofReal ((1 / 2 : ℝ) ^ (r.length + r.sum) * S03.f r.sum) else 0
  have hp : (∑' r, w r * ENNReal.ofReal (((r.length : ℝ) / N) ^ s)) ≤ ENNReal.ofReal (N ^ (-s) * M) := by
    rw [← P163.tsum_by_length, hM, ← tsum_mul_left,
      ENNReal.ofReal_tsum_of_nonneg (fun m => by have := hg m; positivity) (hsum.mul_left _)]
    refine ENNReal.tsum_le_tsum fun m => ?_
    cases m with
    | zero =>
      refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun r => ?_)) zero_le
      split_ifs with h
      · simp [w, h]
      · rfl
    | succ k =>
      have e : (∑' r : List ℕ, if r.length = k + 1 then w r * ENNReal.ofReal (((r.length : ℝ) / N) ^ s) else 0) =
          P161.runMass (k + 1) * ENNReal.ofReal ((((k + 1 : ℕ) : ℝ) / N) ^ s) := by
        rw [P161.runMass, P161.lenSum, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun r => ?_
        split_ifs with h
        · simp [w, h]
        · simp
      rw [e]
      have h2 : P161.runMass (k + 1) ≤ ENNReal.ofReal (S03.gTilde (k + 1)) := by
        rw [P161.gTilde_eq P488.recursion]
        exact le_mul_of_one_le_left zero_le (by norm_num)
      refine (mul_le_mul_left h2 _).trans ?_
      rw [← ENNReal.ofReal_mul (hg _), Real.div_rpow (by positivity) hN0.le, Real.rpow_neg hN0.le]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hq : (∑' r, w r * (if (r.length : ℝ) ≤ N ∧ Off A r then 1 else 0)) ≤ ENNReal.ofReal ((N + 1) * E) := by
    rw [← P163.tsum_by_length]
    have h2 : ∀ m : ℕ, (∑' r : List ℕ, if r.length = m then w r * (if (r.length : ℝ) ≤ N ∧ Off A r then 1 else 0) else 0) ≤
        if m ∈ Finset.range (⌊N⌋₊ + 1) then ENNReal.ofReal E else 0 := by
      intro m
      by_cases hm : 0 < m ∧ (m : ℝ) ≤ N
      · rw [ite_eq_left (by rw [Finset.mem_range]; have := Nat.le_floor hm.2; omega)]
        refine (ENNReal.tsum_le_tsum fun r => ?_).trans (off_mass hA hAN hm.1 hm.2)
        split_ifs with h3 h4
        · rw [indicator_of_mem (show r ∈ {r | Off A r} from h4.2), ringMass, ite_eq_left h3, mul_one]
          simp [w, h3, hm.1]
        · simp
        · exact zero_le
      · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun r => ?_)) zero_le
        split_ifs with h3 h4
        · have h5 : ¬ 0 < m := fun h => hm ⟨h, h3 ▸ h4.1⟩
          simp [w, h3, h5]
        · simp
        · rfl
    refine (ENNReal.tsum_le_tsum h2).trans ?_
    rw [← tsum_subtype (Finset.range (⌊N⌋₊ + 1) : Set ℕ) (fun _ => ENNReal.ofReal E) |>.trans (tsum_congr fun m => by
      simp [indicator_apply]), Finset.tsum_subtype' (Finset.range (⌊N⌋₊ + 1)) (fun _ => ENNReal.ofReal E), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hE0)
    push_cast; linarith [Nat.floor_le hN0.le]
  have hside : ∀ a, (∑' r, peelStepMass b (.face a r) * score s N A (.face a r)) ≤
      ENNReal.ofReal B * (ENNReal.ofReal (N ^ (-s) * M) + ENNReal.ofReal ((N + 1) * E)) := by
    intro a
    refine le_trans (ENNReal.tsum_le_tsum fun r => mul_le_mul_left (hb b a r) _) ?_
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    refine le_trans (le_of_eq ?_) (add_le_add hp hq)
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun r => mul_add _ _ _
  rw [P160.tsum_step]
  simp only [score, mul_zero, tsum_zero, zero_add]
  refine (add_le_add (hside .left) (hside .right)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN1 : 0 ≤ N ^ (-s) := by positivity
  have hX : 0 ≤ (N + 1) ^ 2 * Real.exp (-(A ^ 2 / (12 * N))) := by positivity
  have e : (N + 1) * E = 4 * ((N + 1) ^ 2 * Real.exp (-(A ^ 2 / (12 * N)))) := by rw [hE]; ring
  rw [e]
  have h5 : 0 ≤ B * M := by positivity
  nlinarith [mul_nonneg h5 hX, mul_nonneg hB.le hN1]

end CriticalFK.P1755
#print axioms CriticalFK.P1755.step_score
