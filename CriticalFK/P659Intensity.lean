import CriticalFK.P659Weights
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Summing the exact finite-volume cut intensities removes the volume
constraint. The only coefficient left is the perimeter mixing density. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P659
open S03

def cutBias (P : ℝ) (n : ℕ) (c : P191.CutCode) : ℝ≥0∞ :=
  if 0 < c.1.1 ∧ centralWindow c.1.1 c.1.2 then
    ENNReal.ofReal (I01.perimeterDensity P c.1.1 * normalizedZ n /
      (4 * n * f c.1.1 * f c.1.2)) * (c.1.1 + c.1.2 : ℕ) else 0

theorem codeIntensity_atom (P : ℝ) (k l : ℕ)
    (q : RingWord k l × (Disk k × Disk l)) :
    codeIntensity P {⟨(k,l),q⟩} =
      if 0 < k ∧ centralWindow k l then
        ENNReal.ofReal (I01.perimeterDensity P k * ringKernel k l) * ringFillings k l {q}
      else 0 := by
  rw [codeIntensity, Measure.sum_apply _ .of_discrete,
    tsum_eq_single (k,l)]
  · split_ifs
    · rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply .of_discrete .of_discrete]
      have he : Sigma.mk (k,l) ⁻¹' {(⟨(k,l),q⟩ : P191.CutCode)} = {q} := by
        ext r; simp
      rw [he]
    · simp
  · intro p hp
    split_ifs
    · rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete]
      have he : Sigma.mk p ⁻¹' {(⟨(k,l),q⟩ : P191.CutCode)} = ∅ := by
        ext r
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hp (congrArg Sigma.fst h)
      rw [he, measure_empty, smul_zero]
    · simp

theorem fillingIntensity_atom (n k l : ℕ)
    (q : RingWord k l × (Disk k × Disk l)) :
    P191.fillingIntensity n {⟨(k,l),q⟩} =
      if 0 < k+l ∧ q.2 ∈ volumeConstraint n k l then
        ENNReal.ofReal (ringPrefactor n k l) * ringFillings k l {q}
      else 0 := by
  rw [P191.fillingIntensity, Measure.sum_apply _ .of_discrete,
    tsum_eq_single (k,l)]
  · by_cases hp : 0 < k+l
    · rw [if_pos hp, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply .of_discrete .of_discrete]
      have he : Sigma.mk (k,l) ⁻¹' {(⟨(k,l),q⟩ : P191.CutCode)} = {q} := by
        ext r; simp
      rw [he, Measure.restrict_apply .of_discrete]
      by_cases hv : q.2 ∈ volumeConstraint n k l
      · rw [if_pos ⟨hp,hv⟩, inter_eq_left.mpr (by simpa using hv)]
      · rw [if_neg (by simp [hv])]
        have he : {q} ∩ {r | r.2 ∈ volumeConstraint n k l} = ∅ := by
          simp [Set.disjoint_left.mp (Set.disjoint_singleton_left.mpr hv)]
        rw [he, measure_empty, mul_zero]
    · simp [hp]
  · intro p hp
    split_ifs
    · rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete]
      have he : Sigma.mk p ⁻¹' {(⟨(k,l),q⟩ : P191.CutCode)} = ∅ := by
        ext r
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hp (congrArg Sigma.fst h)
      rw [he, measure_empty, smul_zero]
    · simp

theorem bias_prefactor {n k l : ℕ} (hn : 0 < n) (hk : 0 < k+l) (P : ℝ) :
    (ENNReal.ofReal (I01.perimeterDensity P k * normalizedZ n / (4*n*f k*f l)) *
      (k+l : ℕ)) * ENNReal.ofReal (ringPrefactor n k l) =
        ENNReal.ofReal (I01.perimeterDensity P k * ringKernel k l) := by
  have hw : 0 ≤ I01.perimeterDensity P k * normalizedZ n / (4*n*f k*f l) :=
    div_nonneg (mul_nonneg (density_nonneg P k) (normalizedZ_pos hn).le)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (f_pos k).le) (f_pos l).le)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hw,
    ← ENNReal.ofReal_mul (mul_nonneg hw (Nat.cast_nonneg _))]
  congr 1
  simpa only [mul_assoc] using prefactor_cancel hn hk (I01.perimeterDensity P k)

theorem biasedIntensity_atom (P : ℝ) (n k l : ℕ)
    (q : RingWord k l × (Disk k × Disk l)) :
    ((P191.fillingIntensity (n+1)).withDensity (cutBias P (n+1))) {⟨(k,l),q⟩} =
      if 0 < k ∧ centralWindow k l ∧ q.2 ∈ volumeConstraint (n+1) k l then
        ENNReal.ofReal (I01.perimeterDensity P k * ringKernel k l) * ringFillings k l {q}
      else 0 := by
  rw [withDensity_apply _ .of_discrete, lintegral_singleton,
    fillingIntensity_atom]
  unfold cutBias
  dsimp only
  by_cases hk : 0 < k ∧ centralWindow k l
  · have hkl : 0 < k+l := by omega
    rw [if_pos hk]
    by_cases hv : q.2 ∈ volumeConstraint (n+1) k l
    · rw [if_pos ⟨hkl,hv⟩, if_pos ⟨hk.1,hk.2,hv⟩,
        ← mul_assoc, bias_prefactor (Nat.succ_pos _) hkl]
    · simp [hv]
  · simp [hk, show ¬ (0 < k ∧ centralWindow k l ∧
        q.2 ∈ volumeConstraint (n+1) k l) from fun h => hk ⟨h.1,h.2.1⟩]

/-- Unconditioning the number of edges, before normalization. -/
theorem sum_biasedIntensity (P : ℝ) :
    (Measure.sum fun n : ℕ =>
      (P191.fillingIntensity (n+1)).withDensity (cutBias P (n+1))) = codeIntensity P := by
  apply Measure.ext_of_singleton
  rintro ⟨⟨k,l⟩,q⟩
  rw [Measure.sum_apply _ .of_discrete, codeIntensity_atom]
  simp_rw [biasedIntensity_atom]
  by_cases hk : 0 < k ∧ centralWindow k l
  · rw [if_pos hk]
    obtain ⟨n,hn,hunique⟩ := unique_volume (show 0 < k+l by omega) q.2.1 q.2.2
    rw [tsum_eq_single n]
    · exact if_pos ⟨hk.1,hk.2,hn⟩
    · intro j hj
      apply if_neg
      exact fun h => hj (hunique j h.2.2)
  · rw [if_neg hk]
    exact ENNReal.tsum_eq_zero.mpr fun n => if_neg fun h => hk ⟨h.1,h.2.1⟩

end CriticalFK.P659

#print axioms CriticalFK.P659.sum_biasedIntensity
