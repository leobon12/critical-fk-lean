import CriticalFK.P75EndpointAverage

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75
open F03

/-- Hilbert verification at the critical endpoint `A = 0`, including its
integrable logarithmic corner. -/
theorem critical_inversionDensity_hilbert :
    HilbertEquation 0 1 (2/π) (inversionDensity 0 1) := by
  intro t ht
  let h := fun x : ℝ => x*(1-x)/(2*π)*angleAverage (criticalRationalKernel x)
  let k := fun x : ℝ => angleAverage (criticalDividedKernel t x)/(2*π)
  have hkc : ContinuousOn k (Icc 0 1) :=
    ((criticalDividedKernel_average_continuous ht.1).div_const _).continuousOn
  have hf : ∀ x ∈ Icc 0 1, inversionDensity 0 1 x = arcWeight 0 1 x*h x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · subst x
      simp [inversionDensity, arcWeight, cutRoot]
    rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · subst x
      simp [inversionDensity, arcWeight, cutRoot]
    rw [critical_inversionDensity_rational hx0 hx1]
    have hs : cutRoot 0 1 x ^ 2 = x*(1-x) := by
      simp only [cutRoot, sub_zero]
      exact sq_sqrt (by positivity)
    dsimp [h]
    rw [← hs]
    unfold arcWeight
    field_simp [(cutRoot_pos ⟨hx0, hx1⟩).ne']
  have hk : ∀ x ∈ Icc 0 1, x ≠ t → (h x-h t)/(x-t) = k x := by
    intro x hx hne
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · subst x
      have hav : angleAverage (criticalDividedKernel t 0) =
          (1-t)*angleAverage (criticalRationalKernel t) := by
        rw [← angleAverage_mul]
        exact angleAverage_congr_Ioo (fun φ hφ => critical_rational_divided_zero ht.1 hφ)
      dsimp [h, k]
      rw [hav]
      field_simp [ht.1.ne']
      ring
    have hcx := criticalRationalKernel_continuous hx0
    have hct := criticalRationalKernel_continuous ht.1
    calc
      _ = angleAverage (fun φ =>
          (x*(1-x)*criticalRationalKernel x φ-t*(1-t)*criticalRationalKernel t φ)/(x-t)) /
            (2*π) := by
        rw [angleAverage_div, angleAverage_sub (hcx.const_mul _) (hct.const_mul _),
          angleAverage_mul, angleAverage_mul]
        dsimp [h]
        ring
      _ = k x := by
        congr 1
        exact angleAverage_congr (fun φ _ => critical_rational_divided ht.1 hx0 hne φ)
  have hlim := hilbert_arcsine_divided ht hkc hf hk
  have he : π*angleAverage (fun θ => k (cutParam 0 1 θ)) = (2/π-sqrt t)/2 := by
    dsimp [k]
    rw [angleAverage_div, criticalDividedKernel_average_twice ht.1]
    field_simp
  rwa [he] at hlim

end CriticalFK.P75
