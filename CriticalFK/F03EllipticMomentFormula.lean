import CriticalFK.F03DiskMomentFormulas
import CriticalFK.F03CubicMoment

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma elliptic_second_moment_algebra {A B c σ P M : ℝ} (hP : P ≠ 0)
    (hA : A = σ * B) (hB : B * P ^ 2 = c ^ 2) :
    c ^ 2 - c ^ 2 * (A + B) / 24 + A * B * (P * M) / 12 =
      c ^ 2 - c ^ 4 * (1 + σ) / (24 * P ^ 2) + c ^ 4 * σ * M / (12 * P ^ 3) := by
  have hb : B = c ^ 2 / P ^ 2 := (eq_div_iff (pow_ne_zero _ hP)).mpr hB
  rw [hA, hb]
  field_simp
  ring

/-- A formula using only the two complete elliptic integrals. -/
theorem disk_second_elliptic_formula {A B c : ℝ} (hA : 0 < A) (hAB : A < B)
    (hmean : moment A B 1 = c) (hnorm : c ^ 2 - A * B * moment A B (-1) ^ 2 = 8) :
    diskMoment A B c 2 = c ^ 2 - c ^ 4 * (1 + A / B) / (24 * Jplus (A / B) ^ 2) +
      c ^ 4 * (A / B) * Jminus (A / B) / (12 * Jplus (A / B) ^ 3) := by
  have hB := hA.trans hAB
  have hx : A / B ∈ Ioo 0 1 := ⟨div_pos hA hB, (div_lt_one hB).mpr hAB⟩
  have hP := (real_elliptic_positivity hx).1
  obtain ⟨hm, hi⟩ := scaled_moments hA hAB
  have hmc : sqrt B * Jplus (A / B) = c := hm.symm.trans hmean
  have hsq : B * Jplus (A / B) ^ 2 = c ^ 2 := by
    rw [← hmc, mul_pow, sq_sqrt hB.le]
  have hcm : c * moment A B (-1) = Jplus (A / B) * Jminus (A / B) := by
    rw [hi, ← hmc]
    field_simp [(sqrt_pos.mpr hB).ne']
  have hf := (disk_moments_closed_form hA hAB hmean hnorm).2
  have h3 := moment_three_recurrence hA hAB
  rw [hmean] at h3
  rw [moment_two hA.le hAB.le] at hf
  calc
    _ = c ^ 2 - c ^ 2 * (A + B) / 24 +
        A * B * (Jplus (A / B) * Jminus (A / B)) / 12 := by
      rw [← hcm]
      linear_combination hf - c * h3 / 12
    _ = _ := elliptic_second_moment_algebra hP.ne'
      (by field_simp : A = (A / B) * B) hsq

/-- Explicit continuation once the singular inverse is constructed. -/
def secondMomentCandidate (σ : ℂ → ℂ) (δ : ℂ) : ℂ :=
  8 / (1 - δ) - (8 / 3) * ((1 + σ δ) * complexJplus (σ δ) -
    2 * σ δ * complexJminus (σ δ)) / ((1 - δ) ^ 2 * complexJplus (σ δ) ^ 3)

end CriticalFK.F03
