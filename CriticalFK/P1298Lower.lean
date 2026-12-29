import CriticalFK.P1298Scaled

/-! Lower bound of the scaled normalizer, by compactness of bounded rows. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1298
open I01

theorem scaled_mass_le (c : FiniteChartCode) (m : ℕ) (P : ℝ) (a : BlockAtoms c) :
    scaledNuisance c m P a univ ≤ completionScale c P * ∑' n, nuisanceMass c P a n := by
  rw [scaledNuisance, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc _ ≤ ∫⁻ _n, 1 ∂((completionScale c P • S13.atomicLaw (nuisanceMass c P a)).map
        (nuisanceRecord c P)) := lintegral_mono fun n => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (recordCut_mem c m n).2
    _ = _ := by
      rw [lintegral_one, Measure.map_apply (nuisanceRecord_measurable c P) MeasurableSet.univ,
        preimage_univ, Measure.smul_apply, smul_eq_mul, P309.atomicLaw_univ]

theorem lower_mass (c : FiniteChartCode) (h : NuisanceLimit c) : LowerMass c := by
  intro B
  by_contra hn
  push Not at hn
  choose P hP hP1 a ha hr hd hm using fun j : ℕ =>
    hn (1 / ((j:ℝ) + 1)) (j:ℝ) (by positivity)
  have hPt : Tendsto P atTop atTop := tendsto_atTop_mono hP tendsto_natCast_atTop_atTop
  let S : Set (RowNumbers c) := Set.pi univ fun _ => Set.pi univ fun _ => Icc (-B) B
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hin : ∀ j, rowsOf c (P j) (a j) ∈ S := fun j b _ i _ => abs_le.1 (hr j b i)
  obtain ⟨y, -, φ, hφ, hy⟩ := hS.tendsto_subseq hin
  obtain ⟨K, hK0, -, hK⟩ := h 0
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hw := hK (fun k => P (φ k)) (fun k => a (φ k)) y (fun k => hP1 _)
    (hPt.comp hφ.tendsto_atTop) (fun k => ha _)
    (squeeze_zero (fun k => discrepancySize_nonneg c _ _) (fun k => hd (φ k))
      (hsmall.comp hφ.tendsto_atTop)) hy
  have := hw.1
  have := hw.2.1
  have h1 : Tendsto (fun k => ∫ _n, (1:ℝ) ∂scaledNuisance c 0 (P (φ k)) (a (φ k))) atTop
      (𝓝 (∫ _n, (1:ℝ) ∂K y)) := hw.2.2 (BoundedContinuousFunction.const _ 1)
  have h2 : ∀ k, ∫ _n, (1:ℝ) ∂scaledNuisance c 0 (P (φ k)) (a (φ k)) ≤ 1 / ((φ k : ℝ) + 1) := by
    intro k
    rw [integral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((scaled_mass_le c 0 _ _).trans (hm (φ k)).le)
  have h3 := le_of_tendsto_of_tendsto' h1 (hsmall.comp hφ.tendsto_atTop) h2
  rw [integral_const, smul_eq_mul, mul_one] at h3
  exact absurd h3 (not_le.2 (ENNReal.toReal_pos (hK0 y) (measure_ne_top _ _)))

end CriticalFK.P1298
