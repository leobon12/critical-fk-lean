import CriticalFK.P400Augment

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P400
open S21

lemma augmented_const_mul (p n : ℕ) (K : ℝ≥0∞)
    (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    augmentedIntegral p n (fun w => K * F w) = K * augmentedIntegral p n F := by
  unfold augmentedIntegral rawIntegral
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  refine tsum_congr fun z => ?_
  ring

lemma augmented_const (p n : ℕ) (K : ℝ≥0∞) :
    augmentedIntegral p n (fun _ => K) = K := by
  simpa only [mul_one, augmented_one] using augmented_const_mul p n K (fun _ => 1)

lemma exp_product (a b : ℝ) :
    ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) =
      ENNReal.ofReal (Real.exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

lemma schedule_bound {H : Type*} [MeasurableSpace H] {n : ℕ}
    (e : AuxiliaryExperiment H n) (s : Scales) (d p : ℕ) (Ko Ki : ℕ → ℕ)
    (C c L M A B Q : ℝ) (hmark : ∀ k, IsMarkovKernel (e.advance k))
    (hstep : ∀ k h, (e.request k h).Placed s d p (Ko k) (Ki k) C c L M A →
      augmentedIntegral (e.request k h).perimeter n
        (fun w => if (e.request k h).Tests s C c w then 1 else 0) ≤
          ENNReal.ofReal (Real.exp (B - Q * (Ko k + Ki k)))) :
    ∀ start len h, auxiliaryScheduleMass e s d p Ko Ki C c L M A start len h ≤
      ENNReal.ofReal (Real.exp (B * len -
        Q * ∑ k ∈ Finset.range len, ((Ko (start + k) + Ki (start + k) : ℕ) : ℝ))) := by
  intro start len
  induction len generalizing start with
  | zero => intro h; simp [auxiliaryScheduleMass]
  | succ len ih =>
    intro h
    rw [auxiliaryScheduleMass]
    split_ifs with hp
    · let E := B * len - Q * ∑ k ∈ Finset.range len,
          ((Ko (start + 1 + k) + Ki (start + 1 + k) : ℕ) : ℝ)
      calc
        _ ≤ augmentedIntegral (e.request start h).perimeter n (fun w =>
            ENNReal.ofReal (Real.exp E) * if (e.request start h).Tests s C c w then 1 else 0) := by
          apply augmented_mono
          intro w
          split_ifs with ht
          · rw [mul_one]
            letI := hmark start
            calc _ ≤ ∫⁻ h', ENNReal.ofReal (Real.exp E) ∂e.advance start (h, w) :=
                  lintegral_mono fun h' => ih (start + 1) h'
              _ = _ := by simp
          · simp
        _ = ENNReal.ofReal (Real.exp E) * augmentedIntegral (e.request start h).perimeter n
            (fun w => if (e.request start h).Tests s C c w then 1 else 0) := augmented_const_mul _ _ _ _
        _ ≤ ENNReal.ofReal (Real.exp E) * ENNReal.ofReal (Real.exp
            (B - Q * (Ko start + Ki start))) :=
          mul_le_mul_of_nonneg_left (hstep start h hp) zero_le
        _ = _ := by
          rw [exp_product]
          congr 2
          rw [Finset.sum_range_succ']
          simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one]
          have he : (∑ k ∈ Finset.range len,
              ((Ko (start + (k + 1)) + Ki (start + (k + 1)) : ℕ) : ℝ)) =
              ∑ k ∈ Finset.range len,
                ((Ko (start + 1 + k) + Ki (start + 1 + k) : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [show start + (k + 1) = start + 1 + k by omega]
          dsimp only [E]
          simp only [Nat.cast_add]
          simp only [Nat.cast_add] at he
          rw [he]
          ring
    · exact zero_le

lemma combine_exp {u : ℝ≥0∞} {a b : ℝ}
    (ha : u ≤ ENNReal.ofReal (Real.exp a)) (hb : u ≤ ENNReal.ofReal (Real.exp b)) :
    u ≤ ENNReal.ofReal (Real.exp ((a + b) / 2)) := by
  rcases le_total a b with h | h
  · exact ha.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
  · exact hb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))

end CriticalFK.P400
