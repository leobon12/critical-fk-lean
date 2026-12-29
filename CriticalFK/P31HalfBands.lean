import CriticalFK.P31HalfSums
import CriticalFK.P31BandMaximal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def HalfGood (ν : Measure JumpSpace) : Prop :=
  (∀ (n : ℕ) (t : ℝ≥0),
    ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν ≠ ⊤) ∧
  ν ({0} ×ˢ univ) = 0

def bandThreshold (r : ℝ) (n : ℕ) : ℝ := cutoff n ^ ((2 - r) / 4)

lemma half_good_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {κ r : ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 ≤ κ) (hr : 0 < r) :
    ∀ᵐ ω ∂P, HalfGood (N ω) :=
  (half_poisson_finite hN hκ hr).and (half_poisson_zero_time hN hm)

lemma half_band_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {κ r : ℝ}
    (hN : MoT.Lev.IsPoisson N (MoT.Lev.leb.prod (halfMeasure κ r)) P)
    (hm : Measurable N) (hκ : 0 ≤ κ) (hr0 : 0 < r) (hr2 : r < 2)
    (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    P {ω | HalfGood (N ω) ∧ ∃ t ≤ T,
      2 * bandThreshold r n ≤
        |halfTruncation (halfMeasure κ r) (N ω) (n + 1) t -
          halfTruncation (halfMeasure κ r) (N ω) n t|} ≤
      ENNReal.ofReal (2 * T * (κ / (2 - r)) * cutoff n ^ ((2 - r) / 2)) := by
  have ha : 0 < bandThreshold r n := Real.rpow_pos_of_pos (cutoff_pos n) _
  refine (measure_mono ?_).trans
    ((band_maximal hN hm measurableSet_Ioc (shell_mass_finite hκ hr0 n)
      (shell_first_finite hκ hr0 n) (shell_second_finite hκ hr2 n) T hT ha).trans
      (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨hgood, t, ht, he⟩
    refine ⟨fun s => ?_, ?_, t, ht, ?_⟩
    · exact ne_top_of_le_ne_top (hgood.1 (n + 1) s)
        (lintegral_mono' (Measure.restrict_mono
          (prod_mono subset_rfl Ioc_subset_Ioi_self) le_rfl) le_rfl)
    · exact measure_mono_null (prod_mono subset_rfl (subset_univ _)) hgood.2
    · rwa [halfTruncation_sub _ hgood.1] at he
  · have hsq : bandThreshold r n ^ 2 = cutoff n ^ ((2 - r) / 2) := by
      unfold bandThreshold
      rw [← Real.rpow_natCast, ← Real.rpow_mul (cutoff_pos n).le]
      congr 1
      push_cast
      ring
    have hsplit : cutoff n ^ (2 - r) =
        cutoff n ^ ((2 - r) / 2) * cutoff n ^ ((2 - r) / 2) := by
      rw [← Real.rpow_add (cutoff_pos n), add_halves]
    have hp : 0 < cutoff n ^ ((2 - r) / 2) := Real.rpow_pos_of_pos (cutoff_pos n) _
    calc
      2 * T * bandVariance (halfMeasure κ r) (shell n) / bandThreshold r n ^ 2 ≤
          2 * T * (κ * cutoff n ^ (2 - r) / (2 - r)) / bandThreshold r n ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (shell_variance_bound hκ hr2 n) (by positivity))
          (sq_nonneg _)
      _ = _ := by
        rw [hsq, hsplit]
        field_simp
        <;> ring

end CriticalFK.P31
