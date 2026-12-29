import CriticalFK.P32RegularStart
import CriticalFK.F04CauchyCharacteristic
import CriticalFK.F04LevyTransfer

/-! Two-sided regularity of zero for the Cauchy process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.CauchyRegularity
open MoT.Lev
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma negative_mass_lower {t : ℝ≥0} (ht : 0 < t) :
    ENNReal.ofReal (1 / (2 * (1 + (Real.pi / 2) ^ 2))) ≤
      cauchyMeasure 0 (F04.cauchyTimeScale t) (Iio 0) := by
  have ht' : 0 < (t : ℝ) := ht
  have h := F04.SmallBall.interval_lower ht (a := -(t : ℝ)) (b := 0)
    (c := 1 / (2 * (1 + (Real.pi / 2) ^ 2) * (t : ℝ)))
    (by positivity) (by linarith) (fun u hu =>
      F04.SmallBall.density_lower ht (abs_le.2 ⟨hu.1.le, hu.2.le.trans t.2⟩))
  have he : (0 - -(t : ℝ)) * (1 / (2 * (1 + (Real.pi / 2) ^ 2) * (t : ℝ))) =
      1 / (2 * (1 + (Real.pi / 2) ^ 2)) := by field_simp; ring
  rw [he] at h
  exact h.trans (measure_mono fun _ hu => hu.2)

lemma neg_law {Z : Ω → ℝ} {γ : ℝ≥0} (hZ : HasLaw Z (cauchyMeasure 0 γ) P) :
    HasLaw (fun ω => -Z ω) (cauchyMeasure 0 γ) P := by
  have hh : HasLaw (fun ω => (-1 : ℝ) * Z ω) (cauchyMeasure 0 γ) P := by
    refine ⟨hZ.aemeasurable.const_mul _, Measure.ext_of_charFun (funext fun u => ?_)⟩
    rw [charFun_map_mul_comp hZ.aemeasurable, hZ.map_eq,
      F04.cauchy_characteristic, F04.cauchy_characteristic]
    simp
  simpa only [neg_one_mul] using hh

lemma ae_falls (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, X t ω < 0 := by
  apply LevyRegularity.ae_falls_of_lower hX hm
    (c := ENNReal.ofReal (1 / (2 * (1 + (Real.pi / 2) ^ 2)))) (by positivity)
  intro n
  rw [(hLaw _).measure_eq measurableSet_Iio]
  exact negative_mass_lower (by positivity)

lemma ae_both_signs (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      (∃ t ≤ ε, X t ω < 0) ∧ (∃ t ≤ ε, 0 < X t ω) := by
  have hneg : IsLevy (fun t ω => -X t ω) P := by
    simpa only [neg_one_mul] using F04.Transfer.levy_scale hX (-1)
  filter_upwards [ae_falls hX hm hLaw,
    ae_falls hneg (fun t => (hm t).neg) (fun t => neg_law (hLaw t))] with ω h₁ h₂ ε hε
  refine ⟨h₁ ε hε, ?_⟩
  obtain ⟨t, ht, hx⟩ := h₂ ε hε
  exact ⟨t, ht, neg_neg_iff_pos.1 hx⟩

#print axioms ae_both_signs
end CriticalFK.P32.CauchyRegularity
