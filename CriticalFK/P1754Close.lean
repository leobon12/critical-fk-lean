import CriticalFK.P1754Limit
import CriticalFK.P1754Nu

/-! P1754: the limit normalizer integrated over the fibre, with the cutoff (`lowMass`) and without it
(`topMass`); off finitely many hyperplanes of base points the two are uniformly close. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1754
open I01 P1298 P1429 P1428

variable (c : FiniteChartCode)

variable {r : ℕ} (L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ))

def lowMass (m : ℕ) (a : Fin c.firsts → ℝ) : ℝ≥0∞ := ∫⁻ u, lowAt c m u.2 ∂nu (Free c) L a
def topMass (a : Fin c.firsts → ℝ) : ℝ≥0∞ := ∫⁻ u, topAt c u.2 ∂nu (Free c) L a

theorem finite_of_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ≥0∞) (D : ℝ) (h : ∀ x, f x ≤ ENNReal.ofReal D) : ∫⁻ x, f x ∂μ ≠ ∞ := by
  refine ((lintegral_mono h).trans_lt ?_).ne
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem ne_of_pos {X : Type} [MeasurableSpace X] (μ : Measure X) (hμ : μ univ ≠ 0)
    (f : X → ℝ≥0∞) (hf : Measurable f) (h : ∀ x, f x ≠ 0) : ∫⁻ x, f x ∂μ ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff hf]
  exact fun h0 => hμ (measure_mono_null (fun u _ => h u) h0)

theorem error_bound {X : Type} [MeasurableSpace X] (μ : Measure X) (f g s : X → ℝ≥0∞)
    (hf : Measurable f) (hs : Measurable s) (t K : ℝ≥0∞) (h : ∀ x, g x ≤ f x + t * (K * s x)) :
    ∫⁻ x, g x ∂μ ≤ ∫⁻ x, f x ∂μ + t * (K * ∫⁻ x, s x ∂μ) := by
  refine (lintegral_mono h).trans (le_of_eq ?_)
  rw [lintegral_add_left hf, lintegral_const_mul _ (hs.const_mul _), lintegral_const_mul _ hs]

theorem low_finite (hL : Function.Injective L) (m : ℕ) (a) : lowMass c L m a ≠ ∞ := by
  have := nu_finite (ι := Free c) L hL a
  obtain ⟨D, -, hD⟩ := low_bound c m
  exact finite_of_bound (nu (Free c) L a) (fun u => lowAt c m u.2) D fun u => hD u.2

theorem low_pos (m : ℕ) (a) : lowMass c L m a ≠ 0 :=
  ne_of_pos (nu (Free c) L a) (nu_ne L a) (fun u => lowAt c m u.2) (low_measurable c m)
    fun u => low_ne c m u.2

theorem low_top (m : ℕ) (a) : lowMass c L m a ≤ topMass c L a := lintegral_mono fun u => low_le_top c m u.2

/-- **Uniform error of the cutoff**, off finitely many hyperplanes. -/
theorem top_close (hL : Function.Injective L) :
    ∃ B : Finset (Fin c.firsts → ℝ), (∀ w ∈ B, w ≠ 0 ∧ ∀ t, ∑ k, w k * L t k = 0) ∧
      ∀ η > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ a, (∀ w ∈ B, η ≤ |∑ k, w k * a k|) →
        ∀ m, topMass c L a ≤ lowMass c L m a + tail m * C := by
  obtain ⟨Q, hQ⟩ := sing_coordinates c
  obtain ⟨B, hB, hbd⟩ := singular_bound L hL Q
  refine ⟨B, hB, fun η hη => ?_⟩
  obtain ⟨C, hC, h⟩ := hbd η hη
  have hsm : Measurable (singAt c) := by
    simp only [funext hQ]
    exact Finset.measurable_prod _ fun k _ => sing_measurable.comp (measurable_pi_apply k)
  refine ⟨errC c * ((∫⁻ x : Free c → ℝ, ∏ k, bell (x k)) * C),
    ENNReal.mul_ne_top (errC_ne c) (ENNReal.mul_ne_top bell_box hC), fun a ha m => ?_⟩
  refine (error_bound (nu (Free c) L a) (fun u => lowAt c m u.2) (fun u => topAt c u.2)
    (fun u => singAt c u.2) (low_measurable c m) (hsm.comp measurable_snd) (tail m) (errC c)
    fun u => top_le c m u.2).trans ?_
  rw [nu_second L a (singAt c) hsm]
  refine add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right ?_ _) _) _)
  refine le_trans (le_of_eq ?_) (h a ha)
  exact lintegral_congr fun t => by rw [hQ]

def one : NuisanceRecord c →ᵇ ℝ := BoundedContinuousFunction.const _ 1

theorem mean_one (m : ℕ) (u : Coord c) :
    limitMean (sweepLimit m) (one c) u = (lowAt c m u.2).toReal := by
  simp only [limitMean, one, BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul,
    mul_one, measureReal_def, kernel_univ]

theorem mean_integral (m : ℕ) (a) :
    ∫ u, limitMean (sweepLimit m) (one c) u ∂nu (Free c) L a = (lowMass c L m a).toReal := by
  obtain ⟨D, -, hD⟩ := low_bound c m
  simp only [mean_one]
  exact integral_toReal (low_measurable c m).aemeasurable
    (ae_of_all _ fun u => (hD u.2).trans_lt ENNReal.ofReal_lt_top)

theorem low_continuous (hL : Function.Injective L) (m : ℕ) :
    Continuous fun a => (lowMass c L m a).toReal := by
  obtain ⟨D, hD0, hD⟩ := low_bound c m
  let G : Coord c →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (limitMean (sweepLimit m) (one c)) (limitMean_continuous (sweepLimit m) (one c)) D fun u => by
      rw [mean_one, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal hD0 (hD u.2)
  refine continuous_iff_seqContinuous.2 fun a a₀ ha => ?_
  have h := (nu_limit (ι := Free c) L hL ha).2.2 G
  simp only [Function.comp_def, ← mean_integral]
  exact h

end CriticalFK.P1754
