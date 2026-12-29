import CriticalFK.P1431Total

/-! The free sum over all nuisance variables with one large first-scale integer. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1495
open I01 P1298 P1431

/-- Half of the Gaussian exponent pays for the tail, the other half keeps the sum finite. -/
theorem gaussian_tail {D : ℕ} (P R : ℝ) (hR : 0 ≤ R) (Y : Fin D → ℤ) (i : Fin D)
    (h : R < |(Y i : ℝ) / P|) :
    S13.gaussianWeight P 1 0 Y ≤ ENNReal.ofReal (Real.exp (-R ^ 2 / 4)) *
      ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / (Real.sqrt 2 * P)) ^ 2 / 2)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : ∀ k, -((Y k : ℝ) / (Real.sqrt 2 * P)) ^ 2 / 2 = -(1 / 4) * ((Y k : ℝ) / P) ^ 2 := by
    intro k
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), div_pow]
    ring
  have h2 : R ^ 2 ≤ ((Y i : ℝ) / P) ^ 2 := by
    rw [← sq_abs ((Y i : ℝ) / P)]
    exact pow_le_pow_left₀ hR h.le 2
  have h3 := Finset.single_le_sum (f := fun k => ((Y k : ℝ) / P) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [h1, ← Finset.mul_sum, Pi.zero_apply, sub_zero, one_pow, mul_one]
  linarith

/-- The words of all sweeps, with the endpoints read from Y. -/
def sweepSum (P : ℝ) (z : ℤ × ℤ) : ℝ≥0∞ :=
  ∑' w : List S08.RawMove, if wordEndpoint w = z then
    S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w else 0

theorem sweepSum_total (P : ℝ) (hP : 1 < P) :
    ∑' z, sweepSum P z ≤ ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) := by
  unfold sweepSum
  rw [ENNReal.tsum_comm]
  refine le_trans (le_of_eq ?_) (count_upper _ (one_lt_peeling hP).le)
  rw [← word_sum]
  refine tsum_congr fun w => ?_
  rw [tsum_ite_eq']

/-- **The free sum with a large first-scale integer.** -/
theorem free_tail (c : FiniteChartCode) (P : ℝ) (hP : 1 < P) (R : ℝ) (hR : 0 ≤ R)
    (i₀ : Fin c.firsts) :
    ∑' n : NuisanceStage c, (if R < |(n.2.1 i₀ : ℝ) / P| then freeMass c P n else 0) ≤
      ENNReal.ofReal (4 * Real.exp 1 * Real.sqrt P) ^ Fintype.card (FreeChunk c) *
        (ENNReal.ofReal (Real.exp (-R ^ 2 / 4)) *
          (ENNReal.ofReal (4 * Real.exp 1 * (Real.sqrt 2 * P)) ^
              (c.firsts - 2 * Fintype.card (FreeSweep c)) *
            ENNReal.ofReal (2 * Real.exp 2 * F05.peelingTime P) ^
              Fintype.card (FreeSweep c))) := by
  obtain ⟨φ, hφ, hv⟩ := sweep_coordinates c
  let ch (e : F07.IntVec c.key.schema.chunks) : ℝ≥0∞ := ∏ j,
        (if c.chunkRetained j then (if e j = 0 then 1 else 0) else
          ENNReal.ofReal (Real.exp (-(e j : ℝ) ^ 2 / (2 * P))))
  let γ : (Y : F07.IntVec c.firsts) → ℝ≥0∞ := fun Y =>
    ∏ k, ENNReal.ofReal (Real.exp (-((Y k : ℝ) / (Real.sqrt 2 * P)) ^ 2 / 2))
  let E := ENNReal.ofReal (Real.exp (-R ^ 2 / 4))
  have e1 : ∀ n : NuisanceStage c, (if R < |(n.2.1 i₀ : ℝ) / P| then freeMass c P n else 0) ≤
      ch n.1 * (E * (γ n.2.1 * ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i))) := by
    intro n
    split_ifs with h
    · calc freeMass c P n = ch n.1 * (S13.gaussianWeight P 1 0 n.2.1 *
            ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) := mul_assoc _ _ _
        _ ≤ ch n.1 * ((E * γ n.2.1) * ∏ i, P1297.sweepWordMass c P n.2.1 i (n.2.2 i)) :=
          mul_le_mul_right (mul_le_mul_left (gaussian_tail P R hR n.2.1 i₀ h) _) _
        _ = _ := by rw [mul_assoc E]
    · exact zero_le
  have e4 : ∀ (Y : F07.IntVec c.firsts), (∑' w : Fin c.key.schema.sweeps → List S08.RawMove,
      ∏ i, P1297.sweepWordMass c P Y i (w i)) ≤
      ∏ i : FreeSweep c, sweepSum P (Y (φ (.inl i)), Y (φ (.inr i))) := by
    intro Y
    rw [P309.tsum_fin_prod _ fun i (w : List S08.RawMove) => P1297.sweepWordMass c P Y i w,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
        ¬ c.sweepRetained i.val)]
    refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun i _ => ?_)).trans
      (Finset.prod_le_prod fun i _ => le_of_eq (tsum_congr fun w => ?_))
    · have h2 := not_not.1 i.2
      simp only [P1297.sweepWordMass, h2, ite_true, tsum_ite_eq, le_refl]
    · rw [P1297.sweepWordMass, ite_eq_right i.2, (hv Y i).1, (hv Y i).2]
  have hs : (1 : ℝ) ≤ Real.sqrt 2 * P := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    nlinarith
  refine (ENNReal.tsum_le_tsum e1).trans ?_
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  refine mul_le_mul' (chunk_free_sum c P hP) (mul_le_mul_right ?_ _)
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun Y => mul_le_mul_right (e4 Y) _).trans ?_
  refine (paired_sum φ hφ _ hs fun _ => sweepSum P).trans (mul_le_mul_right ?_ _)
  refine (Finset.prod_le_prod fun i _ => sweepSum_total P hP).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ]

/-- All powers of P, √P and T cancel. -/
theorem powers_cancel (P T S a a' b K E : ℝ) (hP : 1 ≤ P) (hT : 0 < T) (hS : 0 < S)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hK : 0 ≤ K) (hE : 0 ≤ E) (k s D r R : ℕ)
    (hD : 2 * s ≤ D) (hr : D ≤ r + R) :
    (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s *
        ((a * S) ^ k * (E * ((a' * P) ^ (D - 2 * s) * (b * T) ^ s))) *
        (K * (P ^ R)⁻¹) ≤ a ^ k * a' ^ (D - 2 * s) * b ^ s * K * E := by
  have hP0 : 0 < P := by linarith
  obtain ⟨m, rfl⟩ : ∃ m, D = 2 * s + m := ⟨D - 2 * s, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have e : (P ^ r)⁻¹ * (S ^ k)⁻¹ * (P ^ 2 / T) ^ s *
        ((a * S) ^ k * (E * ((a' * P) ^ m * (b * T) ^ s))) * (K * (P ^ R)⁻¹) =
      a ^ k * a' ^ m * b ^ s * K * E * (P ^ (2 * s + m) / P ^ (r + R)) := by
    simp only [mul_pow, div_pow, pow_add, pow_mul]
    field_simp
  rw [e]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (div_le_one (by positivity)).2 (pow_le_pow_right₀ hP hr)

end CriticalFK.P1495
