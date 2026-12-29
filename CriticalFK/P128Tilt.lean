import CriticalFK.P95Ballot
import CriticalFK.S06DefsEstimates

/-! P128. Undoing the endpoint tilt on a band, a two-event Hoelder inequality, and the two
convergent series of the grid argument (U4.10-grid, p.50). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P128
open CriticalFK.S04

/-- The variance of the semicircle average at an integer scale. -/
lemma variance_eq (n : ℕ) {x : ℝ} (hx : x ∈ enlargedInterval) :
    averageVariance n x = 2 * ((n : ℝ) + Real.log 4) := by
  obtain ⟨κ, hκ⟩ := (HigherDimLFPP.field_exists_impl 2 (by norm_num)).1
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise 2
  rw [P95.variance_eq hW hκ x n, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num), ← real_inner_self_eq_norm_sq, P95.inner_vec hκ (abs_le.2 hx),
    min_self]

/-- On a set where the average is large, the plain law is a small multiple of the tilted law. -/
lemma undo_tilt (n : ℕ) {x : ℝ} (hx : x ∈ enlargedInterval) {E : Set PlaneField} {u : ℝ}
    (hE : ∀ h ∈ E, 2 * (n : ℝ) + u ≤ semicircleAverage h n x) :
    pinnedLaw E ≤ ENNReal.ofReal (4 * Real.exp (-(n : ℝ) - u)) * gaussianTilt 1 n x E := by
  have h4 : Real.exp (-Real.log 4) = 4⁻¹ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]
  have h1 : ENNReal.ofReal (Real.exp ((n : ℝ) + u - Real.log 4)) * pinnedLaw E ≤
      gaussianTilt 1 n x E := by
    refine le_trans ?_ (withDensity_apply_le _ _)
    rw [← setLIntegral_const]
    refine setLIntegral_mono ?_ fun h hh => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    · exact (((P95.measurable_average (n : ℝ) x).const_mul 1 |>.sub_const _).exp).ennreal_ofReal
    · rw [variance_eq n hx]
      have := hE h hh
      linarith
  calc pinnedLaw E = ENNReal.ofReal (4 * Real.exp (-(n : ℝ) - u)) *
        (ENNReal.ofReal (Real.exp ((n : ℝ) + u - Real.log 4)) * pinnedLaw E) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have : 4 * Real.exp (-(n : ℝ) - u) * Real.exp ((n : ℝ) + u - Real.log 4) = 1 := by
          rw [mul_assoc, ← Real.exp_add, show -(n : ℝ) - u + ((n : ℝ) + u - Real.log 4) =
            -Real.log 4 by ring, h4]
          norm_num
        rw [this, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

/-- Hoelder for two events: `Q(E) ≤ Q(B)^{5/6} Q(F)^{1/6}` for `E ⊆ B ∩ F`. -/
lemma two_events {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {E B F : Set Ω}
    (hB : E ⊆ B) (hF : E ⊆ F) : Q E ≤ Q B ^ (5/6 : ℝ) * Q F ^ (1/6 : ℝ) := by
  calc Q E = Q E ^ (5/6 : ℝ) * Q E ^ (1/6 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
    _ ≤ _ := by gcongr

/-- The scale series: the logarithm is absorbed by the strict gain `5/4 > 1`. -/
lemma scale_series (m : ℕ) : Summable fun n : ℕ =>
    (1 + Real.log (2 + ((n + 4 : ℕ) : ℝ))) ^ m * ((n + 4 : ℕ) : ℝ) ^ (-(5/4 : ℝ)) := by
  have hs : Summable fun n : ℕ => (((n + 4 : ℕ) : ℝ)) ^ (-(9/8 : ℝ)) :=
    (summable_nat_add_iff 4).2 (Real.summable_nat_rpow.2 (by norm_num))
  obtain ⟨e, he, hem⟩ : ∃ e : ℝ, 0 < e ∧ e * m ≤ 1/8 := by
    refine ⟨1 / (8 * (m + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (hs.mul_left ((1 + 2 ^ e / e) ^ m))
  · have : 0 ≤ Real.log (2 + ((n + 4 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
    positivity
  · set N : ℝ := ((n + 4 : ℕ) : ℝ) with hN
    have hN4 : (4 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [n.cast_nonneg (α := ℝ)]
    have hN0 : 0 < N := by linarith
    have h0 : 0 ≤ Real.log (2 + N) := Real.log_nonneg (by linarith)
    have h1 : 1 + Real.log (2 + N) ≤ (1 + 2 ^ e / e) * N ^ e := by
      have a : Real.log (2 + N) ≤ (2 + N) ^ e / e := Real.log_le_rpow_div (by linarith) he
      have b : (2 + N) ^ e ≤ 2 ^ e * N ^ e := by
        rw [← Real.mul_rpow (by norm_num) hN0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) he.le
      have c : 1 ≤ N ^ e := Real.one_le_rpow (by linarith) he.le
      have d : (2 + N) ^ e / e ≤ 2 ^ e / e * N ^ e := by
        rw [div_mul_eq_mul_div]; gcongr
      linarith
    calc (1 + Real.log (2 + N)) ^ m * N ^ (-(5/4 : ℝ))
        ≤ ((1 + 2 ^ e / e) * N ^ e) ^ m * N ^ (-(5/4 : ℝ)) := by gcongr
      _ = (1 + 2 ^ e / e) ^ m * (N ^ (e * m) * N ^ (-(5/4 : ℝ))) := by
          rw [mul_pow, Real.rpow_mul hN0.le, Real.rpow_natCast]; ring
      _ ≤ (1 + 2 ^ e / e) ^ m * (N ^ (1/8 : ℝ) * N ^ (-(5/4 : ℝ))) := by
          gcongr
          linarith
      _ = _ := by rw [← Real.rpow_add hN0]; norm_num

/-- The band series. -/
lemma band_series (m : ℕ) : Summable fun j : ℕ => (1 + (j : ℝ)) ^ m * Real.exp (-(j : ℝ)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul m one_pos)
  refine (h.mul_left (Real.exp 1)).congr fun j => ?_
  push_cast
  rw [show -1 * ((j : ℝ) + 1) = -(j : ℝ) - 1 by ring, Real.exp_sub]
  have := Real.exp_pos 1
  field_simp
  ring

end CriticalFK.P128
