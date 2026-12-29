import CriticalFK.P421CauchyFactor
import CriticalFK.P421WeakMoment

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421
open S08

lemma fin_two_selection_exponent (b : Finset (Fin 2)) (l : ℝ) :
    (if (0 : Fin 2) ∈ b then l else 0) + (if (1 : Fin 2) ∈ b then l else 0) =
      l * b.card := by
  rw [← Fin.sum_univ_two (fun a : Fin 2 => if a ∈ b then l else 0)]
  simp [Finset.sum_ite_mem, mul_comm]

lemma weight_pair_le_product {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1+(a+b+2)^θ ≤ 4*(1+a^θ)*(1+b^θ) := by
  have h1 := Real.rpow_add_le_add_rpow (add_nonneg ha hb) (by norm_num : (0:ℝ) ≤ 2) hθ hθ1
  have h2 := Real.rpow_add_le_add_rpow ha hb hθ hθ1
  have h3 : (2 : ℝ)^θ ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hθ1
  have ha' := Real.rpow_nonneg ha θ
  have hb' := Real.rpow_nonneg hb θ
  nlinarith [mul_nonneg ha' hb']

lemma vectorSurvives_coordinate (x : VectorPath) (b : Finset (Fin 2))
    (σ : ℝ) (s : ℝ≥0) (u : ℝ) :
    vectorSurvives x b σ s u ↔
      ((0 : Fin 2) ∈ b → scalarSurvives (fun r => σ*x r 0) s u) ∧
      ((1 : Fin 2) ∈ b → scalarSurvives (fun r => σ*x r 1) s u) := by
  have hc a : IsCadlag (fun r => σ*x r a) :=
    (coordinate_cadlag x a).continuous_comp (continuous_const.mul continuous_id)
  simp only [scalarSurvives_iff (hc _), S22.pathSurvives]
  constructor
  · intro h
    exact ⟨fun h0 r hr => h 0 h0 r hr.2, fun h1 r hr => h 1 h1 r hr.2⟩
  · rintro ⟨h0,h1⟩ a ha r hr
    fin_cases a
    · exact h0 ha r ⟨zero_le,hr⟩
    · exact h1 ha r ⟨zero_le,hr⟩

lemma survivalWeight_le_factors (x : VectorPath) (b : Finset (Fin 2))
    {σ θ : ℝ} (hσ : |σ| = 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (s t : ℝ≥0) (u : ℝ) :
    survivalWeight b σ s t u θ 2 x ≤ 4 *
      scalarFactor ((0 : Fin 2) ∈ b) s t u θ (fun r => σ*x r 0) *
      scalarFactor ((1 : Fin 2) ∈ b) s t u θ (fun r => σ*x r 1) := by
  by_cases h : vectorSurvives x b σ s u
  · obtain ⟨h0,h1⟩ := (vectorSurvives_coordinate x b σ s u).mp h
    simp only [survivalWeight, scalarFactor, if_pos h, if_pos h0, if_pos h1,
      scalarMax_sign hσ, scalarMax_eq (coordinate_cadlag x _)]
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by
        have := coordinateMaximum_nonneg x 0 t
        change 0 ≤ 4*(1+(coordinateMaximum x 0 t)^θ)
        positivity)]
    exact ENNReal.ofReal_le_ofReal (weight_pair_le_product
      (coordinateMaximum_nonneg x 0 t) (coordinateMaximum_nonneg x 1 t) hθ hθ1)
  · simp only [survivalWeight, if_neg h]
    exact zero_le

end CriticalFK.P421
