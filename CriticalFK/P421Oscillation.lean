import CriticalFK.P421ShellLaw
import CriticalFK.P421Scale
import CriticalFK.F10RangeGeometry
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Classical
namespace CriticalFK.P421

lemma shellCoordinate_sum {n : ℕ} (v : Fin n → S08.RawMove) (a : Fin 2) (t : ℕ) :
    (F10.partialSum (S22.shellCoordinate (wordCode n v) a 1) t : ℝ) =
      if a = 0 then (S08.wordVector v t).1 else (S08.wordVector v t).2 := by
  fin_cases a <;> simp only [Fin.zero_eta, Fin.isValue, ite_true, one_ne_zero, ite_false]
  all_goals
    simp only [F10.partialSum, S08.wordVector, Int.cast_sum, Prod.fst_sum, Prod.snd_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hit : i.val < t
    · rcases hvi : v i with ⟨s, z⟩
      cases s <;> simp [S22.shellCoordinate, wordCode, moveCode, sideCode,
        S08.rawVector, hit, hvi]
    · simp [hit]

lemma shellCoordinate_oscillation_le {n : ℕ} (v : Fin n → S08.RawMove) (a : Fin 2) :
    F10.oscillation (S22.shellCoordinate (wordCode n v) a 1) ≤ 2 * wordMaximum v := by
  apply F10.oscillation_le_of_partialSum_bound _ (wordMaximum_nonneg v)
  intro t ht
  rw [shellCoordinate_sum]
  have hm : ‖S08.wordVector v t‖ ≤ wordMaximum v :=
    Finset.le_sup' (fun j : Fin (n+1) => ‖S08.wordVector v j‖)
      (Finset.mem_univ (⟨t, by omega⟩ : Fin (n+1)))
  rw [Prod.norm_def] at hm
  simp only [Real.norm_eq_abs] at hm
  split_ifs
  · exact (le_max_left _ _).trans hm
  · exact (le_max_right _ _).trans hm

lemma shellOscillation_le (n : Fin 2 → ℕ) (v : (d : Fin 2) → Fin (n d) → S08.RawMove) :
    S22.shellOscillation n (shellCode n v) ≤
      4 * wordMaximum (v 0) + 4 * wordMaximum (v 1) := by
  have h00 := shellCoordinate_oscillation_le (v 0) 0
  have h01 := shellCoordinate_oscillation_le (v 0) 1
  have h10 := shellCoordinate_oscillation_le (v 1) 0
  have h11 := shellCoordinate_oscillation_le (v 1) 1
  change (∑ d, ∑ a : Fin 2, F10.oscillation
    (S22.shellCoordinate (wordCode (n d) (v d)) a 1)) ≤ _
  simp only [Fin.sum_univ_two]
  linarith

lemma shell_weight_le (n : Fin 2 → ℕ) (v : (d : Fin 2) → Fin (n d) → S08.RawMove)
    {θ D P : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hD : 0 ≤ D) (hP : 0 < P) :
    S22.momentWeight θ (D + S22.shellOscillation n (shellCode n v)) P ≤
      ENNReal.ofReal (1+(D/P)^θ) + ENNReal.ofReal ((4:ℝ)^θ) *
        (ENNReal.ofReal (1+(wordMaximum (v 0)/P)^θ) +
          ENNReal.ofReal (1+(wordMaximum (v 1)/P)^θ)) := by
  have h0 := wordMaximum_nonneg (v 0)
  have h1 := wordMaximum_nonneg (v 1)
  have ho := shellOscillation_nonneg n (shellCode n v)
  have hc := shellOscillation_le n v
  have hp0 : 0 ≤ (4:ℝ)^θ := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hp0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have H := Real.rpow_le_rpow (div_nonneg (add_nonneg hD ho) hP.le)
    (div_le_div_of_nonneg_right (add_le_add (le_refl D) hc) hP.le) hθ
  have H1 := Real.rpow_add_le_add_rpow (div_nonneg hD hP.le)
    (show 0 ≤ 4 * (wordMaximum (v 0)/P + wordMaximum (v 1)/P) by positivity) hθ hθ1
  have H2 := Real.rpow_add_le_add_rpow (div_nonneg h0 hP.le) (div_nonneg h1 hP.le) hθ hθ1
  have he : (D + (4 * wordMaximum (v 0) + 4 * wordMaximum (v 1)))/P =
      D/P + 4 * (wordMaximum (v 0)/P + wordMaximum (v 1)/P) := by ring
  rw [he] at H
  rw [Real.mul_rpow (by norm_num) (by positivity)] at H1
  nlinarith [mul_le_mul_of_nonneg_left H2 hp0]

/-- The ordinary shell moment, uniform over the outside contribution. -/
theorem shell_ordinary_moment {θ c : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
    ∀ T D : ℝ, T₀ ≤ T → 0 ≤ D → ∀ n : Fin 2 → ℕ,
      (∀ d, (n d:ℝ) ≤ c*T) →
      S22.shellIntegral n (fun w => S22.momentWeight θ (D+S22.shellOscillation n w) (scale T)) ≤
        ENNReal.ofReal K * S22.momentWeight θ D (scale T) := by
  obtain ⟨K, hK, T₀, hT₀, H⟩ := wordMaximum_moment sideWeight_logTail hθ hθ1 hc
  refine ⟨1+2*(4:ℝ)^θ*K, by positivity, T₀, hT₀, fun T D hT hD n hn => ?_⟩
  have hp : 0 < scale T := scale_pos (by linarith)
  rw [shellIntegral_eq]
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal (1+(D/scale T)^θ) + ENNReal.ofReal ((4:ℝ)^θ) *
        (ENNReal.ofReal (1+(wordMaximum (v 0)/scale T)^θ) +
          ENNReal.ofReal (1+(wordMaximum (v 1)/scale T)^θ)) ∂pairedLaw n :=
      lintegral_mono fun v => shell_weight_le n v hθ.le hθ1.le hD hp
    _ = ENNReal.ofReal (1+(D/scale T)^θ) + ENNReal.ofReal ((4:ℝ)^θ) *
        ((∫⁻ v, ENNReal.ofReal (1+(wordMaximum v / scale T)^θ) ∂P33.wordLaw sideWeight (n 0)) +
          ∫⁻ v, ENNReal.ofReal (1+(wordMaximum v / scale T)^θ) ∂P33.wordLaw sideWeight (n 1)) := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_const_mul _ (measurable_of_countable _),
        lintegral_add_left (measurable_of_countable _),
        pairedLaw_lintegral_eval n 0 (fun v => ENNReal.ofReal (1+(wordMaximum v/scale T)^θ)),
        pairedLaw_lintegral_eval n 1 (fun v => ENNReal.ofReal (1+(wordMaximum v/scale T)^θ))]
      simp
    _ ≤ ENNReal.ofReal (1+(D/scale T)^θ) + ENNReal.ofReal ((4:ℝ)^θ) *
        (ENNReal.ofReal K + ENNReal.ofReal K) := by
      gcongr
      · exact H T hT (n 0) (hn 0)
      · exact H T hT (n 1) (hn 1)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add hK.le hK.le,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), S22.momentWeight,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hd : 0 ≤ (D/scale T)^θ := by positivity
      have hk : 0 ≤ (4:ℝ)^θ*K := by positivity
      nlinarith

end CriticalFK.P421
