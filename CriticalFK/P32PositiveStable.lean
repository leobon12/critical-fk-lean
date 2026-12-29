import CriticalFK.P32StableLaw
import MoT.SGAPC

/-! A nonzero increasing self-similar Lévy process has a positive stable Laplace exponent. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.PositiveStable
open MoT.Lev MoT.SGAP
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma exists_stableSub {p : ℝ} (hp : 0 < p) (hX : IsStable p X P)
    (hm : ∀ᵐ ω ∂P, Monotone (path X ω)) (hne : ¬ ∀ᵐ ω ∂P, X 1 ω = 0) :
    ∃ c : ℝ, 0 < c ∧ IsStableSub p c X P := by
  have hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ X t ω := by
    filter_upwards [hm, hX.zero] with ω hm h0 t
    exact h0 ▸ hm (zero_le : 0 ≤ t)
  have hb (l : ℝ) (hl : 0 ≤ l) : phi X P l ≤ 1 := by
    calc phi X P l ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P := by
          apply lintegral_mono_ae
          filter_upwards [hn] with ω h
          exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hl (h 1))))
      _ = 1 := by simp
  have hr (l : ℝ) (hl : 0 ≤ l) : (l ^ p) ^ (1 / p) = l := by
    rw [← Real.rpow_mul hl, mul_one_div_cancel hp.ne', Real.rpow_one]
  obtain ⟨c, hc⟩ := exists_exponent
    (g := fun t => phi X P ((t : ℝ) ^ (1 / p))) (phi_mul hp hX)
    (fun t ht => by
      have hm : AEMeasurable (fun ω => ENNReal.ofReal
          (Real.exp (-((t : ℝ) ^ (1 / p) * X 1 ω)))) P :=
        ((hX.meas 1).const_mul _).neg.exp.ennreal_ofReal
      obtain ⟨ω, hω⟩ := ((lintegral_eq_zero_iff' hm).1 ht).exists
      exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hω)
    (t₀ := 1) one_pos
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hb _ (by positivity)))
    (fun t _ => (hb _ (by positivity)).trans le_self_add)
  have hL (t : ℝ≥0) (l : ℝ) (hl : 0 ≤ l) :
      ∫ ω, Real.exp (-l * X t ω) ∂P = Real.exp (c * t * l ^ p) := by
    have h1 := hc ((l ^ p).toNNReal * t)
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Real.rpow_nonneg hl p)] at h1
    rw [Real.mul_rpow (Real.rpow_nonneg hl p) t.coe_nonneg, hr l hl,
      ← phi_scale hp hX] at h1
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => (Real.exp_pos _).le)
      ((hX.meas t).const_mul _).exp.aestronglyMeasurable]
    simp only [neg_mul]
    rw [h1, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    congr 1
    ring
  have hc0 : c ≤ 0 := by
    have h1 := hc 1
    simp only [NNReal.coe_one, Real.one_rpow, mul_one] at h1
    have h2 := hb 1 zero_le_one
    rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
    exact Real.exp_le_one_iff.1 h2
  have hcne : c ≠ 0 := by
    intro hz
    apply hne
    have hbound : (fun ω => Real.exp (-(X 1 ω))) ≤ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [hn] with ω h
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (h 1))
    have hi : Integrable (fun ω => Real.exp (-(X 1 ω))) P :=
      (integrable_const 1).mono' (hX.meas 1).neg.exp.aestronglyMeasurable (hbound.mono fun ω h => by
        simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h)
    have he : ∫ ω, Real.exp (-(X 1 ω)) ∂P = ∫ _ : Ω, (1 : ℝ) ∂P := by
      have hh := hL 1 1 zero_le_one
      simpa [hz] using hh
    have hae := (integral_eq_iff_of_ae_le hi (integrable_const 1) hbound).1 he
    filter_upwards [hae] with ω h
    exact neg_eq_zero.1 ((Real.exp_eq_one_iff _).1 h)
  refine ⟨-c, neg_pos.2 (lt_of_le_of_ne hc0 hcne), hX.toIsLevy, hm, ?_⟩
  intro t q hq
  rw [hL t q hq]
  congr 1
  ring

#print axioms exists_stableSub
end CriticalFK.P32.PositiveStable
