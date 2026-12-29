import CriticalFK.P421ShellSurvival
import CriticalFK.P421Allowance

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421

lemma shellMoment_le_ordinary (n : Fin 2 → ℕ) (bits : Finset (Fin 2 × Fin 2))
    (sign : Fin 2 → ℤ) (θ D P allowance : ℝ) :
    S22.shellMoment n bits sign θ D P allowance ≤
      S22.shellIntegral n (fun w => S22.momentWeight θ (D+S22.shellOscillation n w) P) := by
  simp only [S22.shellMoment, shellIntegral_eq]
  apply lintegral_mono
  intro v
  dsimp only
  split_ifs <;> simp

/-- The shell estimate is uniform over all nonnegative outside contributions.
For each fixed R the finite set of rounded allowances is absorbed into T₀. -/
theorem E11_16_of : S22.E11_16 := by
  intro l θ A c₁ c₂ hl hl1 hlθ hθ1 hA hc₁ hc
  have hθ : 0 < θ := by linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  obtain ⟨Cs,hCs,Hs⟩ := SingularShellBound_of θ c₁ c₂ 1 hθ hθ1 hc₁ hc (by norm_num)
  obtain ⟨Cf,hCf,Hf⟩ := shell_survival_moment hl hl1 hθ hθ1
    (show 0 < A+1 by linarith) hc₁ hc₂
  let C := max Cs (Cf*(A+1)^θ)
  have hC : 0 < C := hCs.trans_le (le_max_left _ _)
  refine ⟨C,hC,64,le_rfl,fun R hR => ?_⟩
  have hr1 : (1:ℝ) < R := by exact_mod_cast (show 1 < R by omega)
  have hr0 : (0:ℝ) < R := by linarith
  obtain ⟨Bs,hBs,HS⟩ := Hs R hR
  have hbins (j : Fin (R+1)) := Hf ((((j:ℕ):ℝ)+A)/(R:ℝ))
    (bin_allowance_range hA R hr1.le j).1 (bin_allowance_range hA R hr1.le j).2
  choose B hB HB using hbins
  obtain ⟨M,hM⟩ := Finite.bddAbove_range B
  refine ⟨max Bs M, hBs.trans (le_max_left _ _), fun T D n bits sign hT hD hn hsign hcard => ?_⟩
  have hTs : Bs ≤ T := (le_max_left _ _).trans hT
  have hTM : M ≤ T := (le_max_right _ _).trans hT
  have hTB j : B j ≤ T := (hM (Set.mem_range_self j)).trans hTM
  have hTR : (R:ℝ)^2 ≤ T := hBs.trans hTs
  have hP : 0 < scale T := scale_pos (by nlinarith)
  obtain ⟨hQ,hQP⟩ := scale_next_bounds hr1 hTR
  have hcard2 : (bits.card : ℝ) ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcard
    rcases hcard with h | h <;> simp [h]
  have he : 0 ≤ l*(bits.card:ℝ) := by positivity
  have heθ : l*(bits.card:ℝ) ≤ θ := by nlinarith
  change S22.shellMoment n bits sign θ D (scale T) (D+A*scale (T/R)) ≤
    ENNReal.ofReal (C*(R:ℝ)^(-l*bits.card))*S22.momentWeight θ D (scale (T/R))
  by_cases hDP : scale T ≤ D
  · have H := HS T D n hTs hn (by simpa [scale, scaleConstant] using hDP)
    change S22.shellIntegral n (fun w => S22.momentWeight θ (D+S22.shellOscillation n w) (scale T)) ≤
      ENNReal.ofReal (Cs*(R:ℝ)^(-θ))*S22.momentWeight θ D (scale (T/R)) at H
    refine (shellMoment_le_ordinary n bits sign θ D (scale T) (D+A*scale (T/R))).trans (H.trans ?_)
    apply mul_le_mul _ le_rfl zero_le zero_le
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul (le_max_left _ _) ?_ (by positivity) hC.le
    exact Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)
  · obtain ⟨j,hja,hjx⟩ := allowance_bin R hr0 hD (le_of_not_ge hDP) hP hQ hQP hA
    have H := HB j T (hTB j) D (D+A*scale (T/R)) n bits sign hD
      (le_of_not_ge hDP) hja hn hsign
    refine H.trans ((bin_power_weight hCf.le hA hr0 (div_nonneg hD hQ.le)
      (by positivity : 0 ≤ (((j:ℕ):ℝ))) hjx he heθ hθ1.le).trans ?_)
    change ENNReal.ofReal ((Cf*(A+1)^θ)*(R:ℝ)^(-(l*bits.card))) *
      S22.momentWeight θ D (scale (T/R)) ≤ _
    apply mul_le_mul _ le_rfl zero_le zero_le
    apply ENNReal.ofReal_le_ofReal
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

#print axioms E11_16_of

end CriticalFK.P421
