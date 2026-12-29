import CriticalFK.P160StepMass
import CriticalFK.P161RingLaw
import CriticalFK.P163RingWeights
import CriticalFK.P85Concentration
import CriticalFK.P75SpectralIdentification
import CriticalFK.P73Proofs

/-! P488: a ring with a large inside and a much shorter outside has a probability which is small compared
to that of a ring with a long outside, whatever the current side lengths are (no hypotheses). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P488
open F14 S08

theorem recursion : S03.E3_3 := P73.E3_3_of
theorem disk_bounds : S03.U3_criticalDisk := P75.U3_criticalDisk_of recursion

/-! ### Comparison of the partition functions -/

def envelope (p : ℕ) : ℝ := Real.log (p + 2) / ((p : ℝ) + 1) ^ 2

lemma half_le_log (p : ℕ) : (1 / 2 : ℝ) ≤ Real.log (p + 2) := by
  have h1 : Real.log 2 ≤ Real.log ((p : ℝ) + 2) := Real.log_le_log two_pos (by linarith [Nat.cast_nonneg (α := ℝ) p])
  linarith [Real.log_two_gt_d9]

lemma envelope_pos (p : ℕ) : 0 < envelope p := by
  have := half_le_log p
  unfold envelope; positivity

lemma envelope_succ (p : ℕ) : envelope (p + 1) ≤ envelope p := by
  unfold envelope
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 := half_le_log p
  have h2 : Real.log (((p + 1 : ℕ) : ℝ) + 2) ≤ Real.log ((p : ℝ) + 2) + 1 / ((p : ℝ) + 2) := by
    have e : ((p + 1 : ℕ) : ℝ) + 2 = ((p : ℝ) + 2) * (1 + 1 / ((p : ℝ) + 2)) := by push_cast; field_simp; ring
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((p : ℝ) + 2) by positivity)
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 1 / ((p : ℝ) + 2) * ((p : ℝ) + 1) ^ 2 ≤ (p : ℝ) + 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  calc Real.log (((p + 1 : ℕ) : ℝ) + 2) * ((p : ℝ) + 1) ^ 2
      ≤ (Real.log ((p : ℝ) + 2) + 1 / ((p : ℝ) + 2)) * ((p : ℝ) + 1) ^ 2 := by gcongr
    _ ≤ Real.log ((p : ℝ) + 2) * ((p : ℝ) + 1) ^ 2 + ((p : ℝ) + 1) := by rw [add_mul]; linarith
    _ ≤ Real.log ((p : ℝ) + 2) * (((p + 1 : ℕ) : ℝ) + 1) ^ 2 := by push_cast; nlinarith

lemma envelope_anti : Antitone envelope := antitone_nat_of_succ_le envelope_succ

lemma envelope_shift {p q m : ℕ} (h : q ≤ p + m) : envelope p ≤ (1 + (m : ℝ)) ^ 2 * envelope q := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rcases le_total q p with hqp | hpq
  · refine (envelope_anti hqp).trans (le_mul_of_one_le_left (envelope_pos q).le ?_)
    nlinarith
  · have hq : (q : ℝ) ≤ p + m := by exact_mod_cast h
    have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have h1 : Real.log ((p : ℝ) + 2) ≤ Real.log ((q : ℝ) + 2) := Real.log_le_log (by positivity) (by linarith)
    have h2 : (q : ℝ) + 1 ≤ (1 + m) * ((p : ℝ) + 1) := by nlinarith
    have h3 := half_le_log q
    unfold envelope
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.log ((p : ℝ) + 2) * ((q : ℝ) + 1) ^ 2
        ≤ Real.log ((q : ℝ) + 2) * ((1 + m) * ((p : ℝ) + 1)) ^ 2 := by gcongr
      _ = _ := by ring

lemma f_compare : ∃ C : ℝ, 0 < C ∧ ∀ p q m : ℕ, q ≤ p + m → S03.f p ≤ C * (1 + (m : ℝ)) ^ 2 * S03.f q := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, h2, H⟩, -⟩ := disk_bounds
  refine ⟨C₂ / C₁, by positivity, fun p q m h => ?_⟩
  have hp : S03.f p ≤ C₂ * envelope p := by have := (H p).2; unfold envelope; rwa [← mul_div_assoc]
  have hq : C₁ * envelope q ≤ S03.f q := by have := (H q).1; unfold envelope; rwa [← mul_div_assoc]
  calc S03.f p ≤ C₂ * ((1 + (m : ℝ)) ^ 2 * envelope q) := hp.trans (by gcongr; exact envelope_shift h)
    _ = C₂ / C₁ * (1 + (m : ℝ)) ^ 2 * (C₁ * envelope q) := by field_simp
    _ ≤ _ := by gcongr

/-! ### Sums over run vectors -/

lemma exp_poly {j : ℕ} (hj : 1 ≤ j) :
    12 * Real.exp (-(1 / 16) * Real.sqrt j) ≤ 12 * (2 ^ 10 * 16 ^ 20 * (Nat.factorial 20 : ℝ)) / (1 + (j : ℝ)) ^ 10 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set x := Real.sqrt j / 16 with hx
  have hx0 : 0 < x := by have := Real.sqrt_pos.2 (show (0 : ℝ) < j by linarith); positivity
  have h1 := Real.pow_div_factorial_le_exp x hx0.le 20
  have h2 : x ^ 20 = (j : ℝ) ^ 10 / 16 ^ 20 := by
    rw [hx, div_pow, show (Real.sqrt j) ^ 20 = ((Real.sqrt j) ^ 2) ^ 10 by ring, Real.sq_sqrt (by linarith)]
  have h3 : (1 + (j : ℝ)) ^ 10 ≤ 2 ^ 10 * (j : ℝ) ^ 10 := by
    rw [← mul_pow]; gcongr; linarith
  have h4 : Real.exp (-(1 / 16) * Real.sqrt j) = (Real.exp x)⁻¹ := by rw [← Real.exp_neg]; congr 1; rw [hx]; ring
  have hF : (0 : ℝ) < (Nat.factorial 20 : ℝ) := by exact_mod_cast Nat.factorial_pos 20
  rw [h4, mul_div_assoc]
  gcongr
  rw [inv_le_comm₀ (Real.exp_pos x) (by positivity), inv_div]
  refine le_trans ?_ h1
  rw [h2, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 ^ 10 * (j : ℝ) ^ 10 * (16 ^ 20 * (Nat.factorial 20 : ℝ)) := by gcongr
    _ = _ := by ring

lemma tail_poly : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
    (∑' j : ℕ, if K ≤ j then ENNReal.ofReal (12 * Real.exp (-(1 / 16) * Real.sqrt j)) else 0) ≤
      ENNReal.ofReal (C / (1 + (K : ℝ)) ^ 8) := by
  set A : ℝ := 12 * (2 ^ 10 * 16 ^ 20 * (Nat.factorial 20 : ℝ)) with hA
  have hF : (0 : ℝ) < (Nat.factorial 20 : ℝ) := by exact_mod_cast Nat.factorial_pos 20
  have hA0 : 0 < A := by positivity
  have hs : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 2 by norm_num))
    exact this.congr fun j => by push_cast; rfl
  set S := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2
  have hS : 0 < S := hs.tsum_pos (fun j => by positivity) 0 (by positivity)
  refine ⟨A * S, by positivity, fun K hK => ?_⟩
  have h1 : ∀ j : ℕ, (if K ≤ j then ENNReal.ofReal (12 * Real.exp (-(1 / 16) * Real.sqrt j)) else 0) ≤
      ENNReal.ofReal (A / (1 + (K : ℝ)) ^ 8) * ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    split_ifs with h
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((exp_poly (hK.trans h)).trans ?_)
      have hKj : (K : ℝ) ≤ j := by exact_mod_cast h
      rw [← hA, div_mul_div_comm, mul_one]
      gcongr
      calc (1 + (K : ℝ)) ^ 8 * ((j : ℝ) + 1) ^ 2 ≤ (1 + (j : ℝ)) ^ 8 * ((j : ℝ) + 1) ^ 2 := by gcongr
        _ = _ := by ring
    · exact zero_le
  refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- A run vector whose sum is at least `K` and clearly larger than its length. -/
def Thick (K : ℕ) (r : List ℕ) : Prop := K ≤ r.sum ∧ 8 * r.length ≤ 7 * r.sum

lemma thick_sum : ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 65536 ≤ K →
    (∑' r : List ℕ, if Thick K r then ENNReal.ofReal ((1 / 2 : ℝ) ^ (r.length + r.sum)) else 0) ≤
      ENNReal.ofReal (C / (1 + (K : ℝ)) ^ 8) := by
  obtain ⟨C, hC, H⟩ := tail_poly
  refine ⟨C, hC, fun K hK => le_trans ?_ (H K (by omega))⟩
  rw [← P163.tsum_by_length]
  have h1 : ∀ k : ℕ, (∑' r : List ℕ, if r.length = k then
        (if Thick K r then ENNReal.ofReal ((1 / 2 : ℝ) ^ (r.length + r.sum)) else 0) else 0) ≤
      ∑' l : ℕ, if K ≤ l ∧ 8 * k ≤ 7 * l then ENNReal.ofReal (S03.ringKernel l k) else 0 := by
    intro k
    have e := P161.lenSum_sum k fun l =>
      if K ≤ l ∧ 8 * k ≤ 7 * l then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + l)) else 0
    refine le_trans (le_of_eq ?_) (e.le.trans (ENNReal.tsum_le_tsum fun l => ?_))
    · unfold P161.lenSum
      refine tsum_congr fun r => ?_
      by_cases hr : r.length = k
      · simp only [hr, ite_true, Thick]
      · simp only [hr, ite_false]
    · split_ifs with h
      · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [S03.ringKernel, add_comm l k]
        gcongr
        omega
      · simp
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun l => ?_
  by_cases hl : K ≤ l
  · rw [ite_eq_left hl]
    refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) (P85.tail_ennreal l (by omega))
    split_ifs with h h'
    · exfalso
      have hl' : (65536 : ℝ) ≤ l := by exact_mod_cast hK.trans hl
      have h2 := P85.central_ratio (e := 1 / 16) (by norm_num) (by norm_num; exact_mod_cast hK.trans hl) h'
      have h3 : (8 : ℝ) * k ≤ 7 * l := by exact_mod_cast h.2
      have h4 := (abs_le.1 h2).1
      linarith
    · exact le_rfl
    · exact zero_le
    · exact zero_le
  · simp [hl]

lemma binomial_low {m : ℕ} (hm : 1 ≤ m) :
    1 / (4 * (m : ℝ)) ≤ (Nat.choose (m + m - 1) m : ℝ) * (1 / 2 : ℝ) ^ (m + m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom (n + 1) (by omega)
  have h2 : Nat.centralBinom (n + 1) = 2 * Nat.choose (n + 1 + (n + 1) - 1) (n + 1) := by
    rw [Nat.centralBinom, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.choose_succ_succ,
      show n + 1 + (n + 1) - 1 = 2 * n + 1 by omega]
    have := Nat.choose_symm_half n
    simp only [Nat.succ_eq_add_one] at *
    omega
  rw [h2] at h1
  have h3 : (4 : ℝ) ^ (n + 1) ≤ 2 * ((n + 1 : ℕ) : ℝ) * (2 * (Nat.choose (n + 1 + (n + 1) - 1) (n + 1) : ℝ)) := by
    exact_mod_cast h1
  have h4 : (1 / 2 : ℝ) ^ (n + 1 + (n + 1)) = 1 / 4 ^ (n + 1) := by
    rw [← two_mul, pow_mul, ← one_div_pow]; norm_num
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [h4, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith

lemma ringTotal_low : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
    ENNReal.ofReal (c / (1 + (m : ℝ)) ^ 3) ≤ P161.ringTotal S03.f m := by
  obtain ⟨-, -, ⟨C₁, C₂, h1, h2, H⟩, -⟩ := disk_bounds
  refine ⟨C₁ / 8, by positivity, fun m hm => ?_⟩
  rw [P161.ringTotal_eq]
  refine le_trans ?_ (ENNReal.le_tsum m)
  refine ENNReal.ofReal_le_ofReal ?_
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : C₁ * (1 / 2) / ((m : ℝ) + 1) ^ 2 ≤ S03.f m := by
    refine le_trans ?_ (H m).1
    gcongr; exact half_le_log m
  calc C₁ / 8 / (1 + (m : ℝ)) ^ 3 ≤ 1 / (4 * (m : ℝ)) * (C₁ * (1 / 2) / ((m : ℝ) + 1) ^ 2) := by
        rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ C₁ * (1 + (m : ℝ)) ^ 2 := by positivity
        nlinarith
    _ ≤ _ := by gcongr; exact binomial_low hm

/-! ### One step -/

/-- A ring step with a large inside and a much shorter outside. -/
def BadRing (K : ℕ) : Step → Prop
  | .bridge _ _ => False
  | .face _ r => Thick K r

/-- A ring step with exactly `m` outer bases. -/
def LongRing (m : ℕ) : Step → Prop
  | .bridge _ _ => False
  | .face _ r => r.length = m

lemma face_mass (b : SideLengths) (a : Side) (r : List ℕ) :
    peelStepMass b (.face a r) = if 0 < r.length ∧ 2 ≤ b.get a + r.length then
      ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f (b.perimeter + r.length - 2) / S03.f b.perimeter *
        ((1 / 2 : ℝ) ^ (r.length + r.sum) * S03.f r.sum)) else 0 := by
  by_cases h : 0 < r.length ∧ 2 ≤ b.get a + r.length
  · have hp := P160.get_perimeter b a
    have hq : (b.set a (b.get a + r.length - 2)).perimeter = b.perimeter + r.length - 2 := by
      rw [P160.set_perimeter]; omega
    simp only [peelStepMass, lengthStep, h, and_self, ite_true, markedWeight, hq]
    congr 1; ring
  · simp only [peelStepMass, lengthStep, h, ite_false]

theorem bad_le : ∃ C : ℝ, 0 < C ∧ ∀ K m : ℕ, 65536 ≤ K → 2 ≤ m → ∀ b : SideLengths,
    (∑' s, if BadRing K s then peelStepMass b s else 0) ≤
      ENNReal.ofReal (C * (1 + (m : ℝ)) ^ 5 / (1 + (K : ℝ)) ^ 8) *
        ∑' s, if LongRing m s then peelStepMass b s else 0 := by
  obtain ⟨C₃, hC₃, hf⟩ := f_compare
  obtain ⟨C₅, hC₅, ht⟩ := thick_sum
  obtain ⟨c, hc, hl⟩ := ringTotal_low
  refine ⟨2 * C₃ * C₅ / c, by positivity, fun K m hK hm b => ?_⟩
  set q := ENNReal.ofReal (2 * C₃ * C₅ / c * (1 + (m : ℝ)) ^ 5 / (1 + (K : ℝ)) ^ 8)
  have hfp : ∀ p, 0 < S03.f p := P161.f_pos recursion
  have hcs := P75.cStar_pos
  set A : ℝ := S03.cStar⁻¹ ^ 2 * S03.f (b.perimeter + m - 2) / S03.f b.perimeter with hA
  have hA0 : 0 ≤ A := by have := hfp (b.perimeter + m - 2); have := hfp b.perimeter; positivity
  have hside : ∀ a, (∑' r, if Thick K r then peelStepMass b (.face a r) else 0) ≤
      q * ∑' r : List ℕ, if r.length = m then peelStepMass b (.face a r) else 0 := by
    intro a
    have h1 : (∑' r, if Thick K r then peelStepMass b (.face a r) else 0) ≤
        ENNReal.ofReal (2 * C₃ * (1 + (m : ℝ)) ^ 2 * A) * ENNReal.ofReal (C₅ / (1 + (K : ℝ)) ^ 8) := by
      refine le_trans ?_ (mul_le_mul_right (ht K hK) _)
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun r => ?_
      split_ifs with hr
      · rw [face_mass]
        split_ifs with h
        · rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := hf (b.perimeter + r.length - 2) (b.perimeter + m - 2) m (by
            have := P160.get_perimeter b a; omega)
          have h3 := P75.actual_f_le_two recursion r.sum
          have h4 := hfp b.perimeter
          have h5 := hfp (b.perimeter + r.length - 2)
          have h6 := hfp r.sum
          have h7 := hfp (b.perimeter + m - 2)
          calc _ ≤ S03.cStar⁻¹ ^ 2 * (C₃ * (1 + (m : ℝ)) ^ 2 * S03.f (b.perimeter + m - 2)) / S03.f b.perimeter *
                ((1 / 2 : ℝ) ^ (r.length + r.sum) * 2) := by gcongr
            _ = _ := by rw [hA]; ring
        · exact zero_le
      · simp
    have h2 : (∑' r : List ℕ, if r.length = m then peelStepMass b (.face a r) else 0) =
        ENNReal.ofReal A * P161.ringTotal S03.f m := by
      rw [P161.ringTotal, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun r => ?_
      by_cases hr : r.length = m
      · rw [ite_eq_left hr, face_mass, ite_eq_left ⟨by omega, by omega⟩, ringMass, ite_eq_left hr, hr,
          ← ENNReal.ofReal_mul hA0]
      · rw [ite_eq_right hr, ringMass, ite_eq_right hr, mul_zero]
    rw [h2]
    refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul_right (hl m (by omega)) _) _))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have e1 : (∑' s, if BadRing K s then peelStepMass b s else 0) =
      (∑' r, if Thick K r then peelStepMass b (.face .left r) else 0) +
        ∑' r, if Thick K r then peelStepMass b (.face .right r) else 0 := by
    rw [P160.tsum_step]
    have z : ∀ a, (∑' j, if BadRing K (.bridge a j) then peelStepMass b (.bridge a j) else 0) = 0 := fun a => by
      simp [BadRing]
    rw [z, z, zero_add, zero_add]; rfl
  have e2 : (∑' s, if LongRing m s then peelStepMass b s else 0) =
      (∑' r : List ℕ, if r.length = m then peelStepMass b (.face .left r) else 0) +
        ∑' r : List ℕ, if r.length = m then peelStepMass b (.face .right r) else 0 := by
    rw [P160.tsum_step]
    have z : ∀ a, (∑' j, if LongRing m (.bridge a j) then peelStepMass b (.bridge a j) else 0) = 0 := fun a => by
      simp [LongRing]
    rw [z, z, zero_add, zero_add]
    exact congrArg₂ _ (tsum_congr fun r => if_congr Iff.rfl rfl rfl) (tsum_congr fun r => if_congr Iff.rfl rfl rfl)
  rw [e1, e2, mul_add]
  exact add_le_add (hside _) (hside _)

end CriticalFK.P488
#print axioms CriticalFK.P488.bad_le
