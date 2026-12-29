import CriticalFK.P73Proofs
import CriticalFK.P75DiskIdentification
import CriticalFK.P161Peel
import CriticalFK.F10FiniteMass
import CriticalFK.F10Normalization
import CriticalFK.S22StatementsIntegration
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The raw word law and its finite sums; the dyadic range bins. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P419

theorem nu_eq_diskCoeff (p : ℕ) : P161.nu p = F10.diskCoeff p := by
  rw [P161.nu_eq P73.E3_3_of]
  exact (congrFun (P75.finite_fixed_unique (P75.normalizedPartition_fixed P73.E3_3_of)
    (P75.normalizedPartition_ne_top P73.E3_3_of)) p)

lemma two_eighth : (2 : ℝ≥0∞) * (1 / 8) = 1 / 4 := by
  rw [← P161.eighth_ofReal, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num),
    show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem RawWeightCompatibility_of : CriticalFK.S22.RawWeightCompatibility := by
  intro z
  by_cases hz : z ≤ -2
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, z = -(j : ℤ) - 2 := ⟨(-z - 2).toNat, by omega⟩
    rw [P161.side_bridge_E, F10.rawWeight, ite_eq_left (by omega), ← mul_assoc, two_eighth,
      nu_eq_diskCoeff]
    congr 2
    omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k : ℤ) - 1 := ⟨(z + 1).toNat, by omega⟩
    rw [P161.side_face_E P73.E3_3_of, F10.rawWeight, ite_eq_right (by omega), ← mul_assoc, two_eighth,
      P161.runMass_eq P73.E3_3_of]
    congr 1
    refine tsum_congr fun l => ?_
    rw [nu_eq_diskCoeff, F10.coe_nbKernel, show ((k : ℤ) - 1 + 1).toNat = k by omega]

/-- The encoding of one move and of a word, as bijections. -/
def moveCode : S08.RawMove ≃ Fin 2 × ℤ where
  toFun a := ((match a.1 with | .left => 0 | .right => 1), a.2)
  invFun b := ((if b.1 = 0 then .left else .right), b.2)
  left_inv a := by rcases a with ⟨s, z⟩; cases s <;> simp
  right_inv b := by rcases b with ⟨s, z⟩; fin_cases s <;> simp

def wordCode (n : ℕ) : (Fin n → S08.RawMove) ≃ (Fin n → Fin 2 × ℤ) :=
  Equiv.piCongrRight fun _ => moveCode

theorem wordCode_eq {n : ℕ} (x : Fin n → S08.RawMove) : wordCode n x = S22.shellEncoding x := rfl

/-- The weight of one signed move. -/
def stepWeight (a : Fin 2 × ℤ) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) * F10.rawWeight a.2

abbrev moveLaw : Measure S08.RawMove := S08.rawMoveLaw S03.cStar S03.f S03.gTilde

theorem moveLaw_singleton (a : S08.RawMove) : moveLaw {a} = stepWeight (moveCode a) := by
  rw [moveLaw, S08.rawMoveLaw, Measure.sum_apply _ (measurableSet_singleton a),
    tsum_eq_single a (by
      intro b hb
      simp [hb])]
  have h : stepWeight (moveCode a) =
      ENNReal.ofReal (S08.sideWeight S03.cStar S03.f S03.gTilde a.2) := by
    change (1 / 2 : ℝ≥0∞) * F10.rawWeight a.2 = _
    rw [RawWeightCompatibility_of, ← mul_assoc, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [h]
  simp [S08.moveWeight]

theorem stepWeight_sum : (∑' a : Fin 2 × ℤ, stepWeight a) = 1 := by
  rw [ENNReal.tsum_prod']
  simp only [stepWeight, ENNReal.tsum_mul_left, F10.rawWeight_sum, tsum_fintype]
  simpa using ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)

instance moveLaw_probability : IsProbabilityMeasure moveLaw := by
  constructor
  rw [← lintegral_one, lintegral_countable']
  simp only [moveLaw_singleton, one_mul]
  rw [moveCode.tsum_eq stepWeight, stepWeight_sum]

theorem wordLaw_singleton {n : ℕ} (x : Fin n → S08.RawMove) :
    S08.rawWordLaw S03.cStar S03.f S03.gTilde n {x} =
      ∏ i, stepWeight (S22.shellEncoding x i) := by
  rw [S08.rawWordLaw, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ => moveLaw_singleton (x i)

theorem wordLaw_lintegral (n : ℕ) (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    (∫⁻ x, F (S22.shellEncoding x) ∂S08.rawWordLaw S03.cStar S03.f S03.gTilde n) =
      S21.rawIntegral n F := by
  rw [lintegral_countable', S21.rawIntegral, ← (wordCode n).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [wordLaw_singleton, mul_comm]
  rfl

theorem RawIntegralNormalization_of : CriticalFK.S22.RawIntegralNormalization := by
  refine ⟨F10.rawWeight_sum, fun n => ?_, fun ι _ n => ?_, wordLaw_lintegral⟩
  · unfold S08.rawWordLaw
    infer_instance
  · let e := Fintype.equivFin ι
    have h (m : ℕ) : (∑' v : Fin m → Fin 2 × ℤ, ∏ t, stepWeight (v t)) = 1 := by
      rw [F10.tsum_prod_fin]; simp [stepWeight_sum]
    have H := F10.tsum_prod_fin (Fintype.card ι) (fun j => Fin (n (e.symm j)) → Fin 2 × ℤ)
      (fun j v => ∏ t, stepWeight (v t))
    simp only [h, Finset.prod_const_one] at H
    rw [← (Equiv.piCongrLeft' (fun i => Fin (n i) → Fin 2 × ℤ) e).tsum_eq] at H
    refine Eq.trans ?_ H
    unfold S22.shellIntegral
    refine tsum_congr fun w => ?_
    rw [mul_one, ← e.symm.prod_comp]
    rfl

theorem DyadicBinPartition_of : CriticalFK.S22.DyadicBinPartition := by
  intro a r ha hr
  have hex : ∃ k : ℕ, r ≤ (2 : ℝ) ^ k * a := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / a) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, ((div_lt_iff₀ ha).mp hk).le⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · exact .inl h
    · right
      have h1 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      have h2 : (2 : ℝ) ^ Nat.find hex = 2 ^ (Nat.find hex - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      rw [h2]
      push Not at h1
      linarith
  · rintro k ⟨h1, h2⟩
    refine (((Nat.find_eq_iff hex).mpr ⟨h1, fun m hm => ?_⟩)).symm
    rcases h2 with rfl | h2
    · omega
    · have h3 : (2 : ℝ) ^ (m + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hm
      rw [pow_succ] at h3
      have := mul_le_mul_of_nonneg_right h3 ha.le
      push Not
      linarith

end CriticalFK.P419
