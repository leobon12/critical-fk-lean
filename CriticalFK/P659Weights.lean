import CriticalFK.S48StatementsFan
import CriticalFK.P73Proofs
import CriticalFK.P191FiniteNonempty
import CriticalFK.P83Parity
import CriticalFK.S03Witnesses

/-! The unnormalised perimeter mixture and the cancellation of the Palm weight. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P659
open S03

def codeIntensity (P : ℝ) : Measure P191.CutCode :=
  Measure.sum fun p : ℕ × ℕ => if 0 < p.1 ∧ centralWindow p.1 p.2 then
    ENNReal.ofReal (I01.perimeterDensity P p.1 * ringKernel p.1 p.2) •
      (ringFillings p.1 p.2).map (Sigma.mk p) else 0

theorem density_nonneg (P : ℝ) (k : ℕ) : 0 ≤ I01.perimeterDensity P k := by
  unfold I01.perimeterDensity
  split_ifs with h
  · exact (div_pos (Real.exp_pos _) h.1).le
  · exact le_rfl

theorem density_pos {P : ℝ} (hP : 0 < P) {k : ℕ} (hk : 0 < k) :
    0 < I01.perimeterDensity P k := by
  rw [I01.perimeterDensity, ite_eq_left (show 0 < P ∧ 0 < k from ⟨hP, hk⟩)]
  exact div_pos (Real.exp_pos _) hP

theorem density_bound {P : ℝ} (hP : 0 < P) (k : ℕ) :
    I01.perimeterDensity P k ≤ Real.exp (-(k : ℝ) / P) / P := by
  unfold I01.perimeterDensity
  split_ifs with h
  · apply div_le_div_of_nonneg_right _ hP.le
    apply Real.exp_le_exp.mpr
    have : 0 ≤ P / (k : ℝ) := div_nonneg hP.le (Nat.cast_nonneg _)
    rw [neg_div]
    linarith
  · positivity

theorem density_summable {P : ℝ} (hP : 0 < P) :
    Summable (I01.perimeterDensity P) := by
  have h : Summable (fun k : ℕ => Real.exp (-(k : ℝ) / P) / P) := by
    have hr : ‖Real.exp (-1 / P)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) hP
    refine ((summable_geometric_of_norm_lt_one hr).div_const P).congr fun k => ?_
    rw [← Real.exp_nat_mul]
    congr 2
    ring
  exact Summable.of_nonneg_of_le (density_nonneg P) (density_bound hP) h

theorem ring_mass (k : ℕ) : ∑' l, ENNReal.ofReal (ringKernel k l) = 2 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun l => by unfold ringKernel; positivity) (S03.ringKernel_mass_two k).summable,
    (S03.ringKernel_mass_two k).tsum_eq]
  norm_num

theorem codeIntensity_mass (hr : S03.U3_ring) (P : ℝ) :
    codeIntensity P univ = ∑' p : ℕ × ℕ,
      if 0 < p.1 ∧ centralWindow p.1 p.2 then
        ENNReal.ofReal (I01.perimeterDensity P p.1 * ringKernel p.1 p.2) else 0 := by
  rw [codeIntensity, Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro p
  split_ifs
  · haveI : IsProbabilityMeasure (ringFillings p.1 p.2) := (hr.2.2.2 _ _).2.2
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]
  · simp

theorem codeIntensity_finite (hr : S03.U3_ring) {P : ℝ} (hP : 0 < P) :
    codeIntensity P univ < ⊤ := by
  rw [codeIntensity_mass hr]
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun p : ℕ × ℕ =>
    show (if 0 < p.1 ∧ centralWindow p.1 p.2 then
      ENNReal.ofReal (I01.perimeterDensity P p.1 * ringKernel p.1 p.2) else 0) ≤
      ENNReal.ofReal (I01.perimeterDensity P p.1) * ENNReal.ofReal (ringKernel p.1 p.2) from ?_) ?_
  · rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ring_mass]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
      (density_nonneg P) (density_summable hP)]
    finiteness
  · split_ifs
    · rw [ENNReal.ofReal_mul (density_nonneg P _)]
    · exact bot_le

theorem codeIntensity_pos (hr : S03.U3_ring) {P : ℝ} (hP : 0 < P) :
    0 < codeIntensity P univ := by
  rw [codeIntensity_mass hr]
  apply lt_of_lt_of_le (b := ENNReal.ofReal (I01.perimeterDensity P 1 * ringKernel 1 1))
  · apply ENNReal.ofReal_pos.mpr
    exact mul_pos (density_pos hP (by omega)) (by norm_num [ringKernel])
  · have h := ENNReal.le_tsum (f := fun p : ℕ × ℕ =>
      if 0 < p.1 ∧ centralWindow p.1 p.2 then
        ENNReal.ofReal (I01.perimeterDensity P p.1 * ringKernel p.1 p.2) else 0) (1, 1)
    simpa [centralWindow] using h

theorem mixedCode_probability (hr : S03.U3_ring) {P : ℝ} (hP : 0 < P) :
    IsProbabilityMeasure (S48.mixedCode P) := by
  constructor
  change ((codeIntensity P univ)⁻¹ • codeIntensity P) univ = 1
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (codeIntensity_pos hr hP).ne' (codeIntensity_finite hr hP).ne

theorem f_pos (k : ℕ) : 0 < f k :=
  mul_pos (zpow_pos P75.cStar_pos _) (P74.F_pos P73.E3_3_of k)

theorem normalizedZ_pos {n : ℕ} (hn : 0 < n) : 0 < normalizedZ n := by
  have hZ : 0 < Z n := by
    rw [Z, dite_eq_left hn]
    exact_mod_cast P191.partitionFunction_pos ⟨n, hn⟩
  exact mul_pos (pow_pos P75.X_pos _) hZ

/-- The counting of starts supplies `k + l`; there is no residual inverse
perimeter in the mixed code law. -/
theorem prefactor_cancel {n k l : ℕ} (hn : 0 < n) (hk : 0 < k + l) (d : ℝ) :
    (d * normalizedZ n / (4 * n * f k * f l)) *
      ((k + l : ℕ) * ringPrefactor n k l) = d * ringKernel k l := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : ((k + l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hZ := (normalizedZ_pos hn).ne'
  have hF := (f_pos k).ne'
  have hF' := (f_pos l).ne'
  unfold ringPrefactor
  field_simp

/-- Every positive-perimeter code has exactly one positive edge count. -/
theorem unique_volume {k l : ℕ} (hk : 0 < k + l) (D : Disk k) (E : Disk l) :
    ∃! n : ℕ, (D, E) ∈ volumeConstraint (n + 1) k l := by
  obtain ⟨a, ha⟩ := P83.disk_parity D
  obtain ⟨b, hb⟩ := P83.disk_parity E
  let v := diskVolume D + diskVolume E + (k + l)
  have heven : v % 2 = 0 := by dsimp [v]; omega
  have hpos : 0 < v := by dsimp [v]; omega
  refine ⟨v / 2 - 1, ?_, ?_⟩
  · change (diskVolume D : ℤ) + diskVolume E =
      2 * ((v / 2 - 1 + 1 : ℕ) : ℤ) - k - l
    have : v = 2 * (v / 2) := by omega
    dsimp [v] at this
    omega
  · intro n hn
    change (diskVolume D : ℤ) + diskVolume E = 2 * ((n + 1 : ℕ) : ℤ) - k - l at hn
    dsimp [v]
    omega

end CriticalFK.P659

#print axioms CriticalFK.P659.mixedCode_probability
#print axioms CriticalFK.P659.prefactor_cancel
#print axioms CriticalFK.P659.unique_volume
