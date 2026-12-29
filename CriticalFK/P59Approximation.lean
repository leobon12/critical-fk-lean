import CriticalFK.P59Probability
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

lemma probability_abs_bound {X G Z : Ω → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hZ : 0 ≤ᵐ[P] Z) (hiZ : Integrable Z P)
    (hiG : Integrable (fun ω => G ω ^ 2) P)
    (hXZ : ∀ᵐ ω ∂P, |X ω| ≤ |G ω| + Z ω) :
    P.real {ω | ε ≤ |X ω|} ≤
      4 / ε ^ 2 * (∫ ω, G ω ^ 2 ∂P) + 2 / ε * (∫ ω, Z ω ∂P) := by
  have hsub : {ω | ε ≤ |X ω|} ≤ᵐ[P]
      {ω | ε ^ 2 / 4 ≤ G ω ^ 2} ∪ {ω | ε / 2 ≤ Z ω} := by
    filter_upwards [hXZ] with ω hω hx
    by_contra hn
    have hg : G ω ^ 2 < ε ^ 2 / 4 := lt_of_not_ge (fun h => hn (Or.inl h))
    have hz : Z ω < ε / 2 := lt_of_not_ge (fun h => hn (Or.inr h))
    have ha : |G ω| < ε / 2 := by nlinarith [sq_abs (G ω), abs_nonneg (G ω)]
    change ε ≤ |X ω| at hx
    linarith
  have hG := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => sq_nonneg (G ω)) hiG (ε ^ 2 / 4)
  have hZ' := mul_meas_ge_le_integral_of_nonneg hZ hiZ (ε / 2)
  have hbG : P.real {ω | ε ^ 2 / 4 ≤ G ω ^ 2} ≤ 4 / ε ^ 2 * ∫ ω, G ω ^ 2 ∂P := by
    have hh : P.real {ω | ε ^ 2 / 4 ≤ G ω ^ 2} ≤ (∫ ω, G ω ^ 2 ∂P) / (ε ^ 2 / 4) :=
      (le_div_iff₀ (by positivity : 0 < ε ^ 2 / 4)).2
      (by simpa only [mul_comm] using hG)
    convert hh using 1 <;> field_simp <;> ring
  have hbZ : P.real {ω | ε / 2 ≤ Z ω} ≤ 2 / ε * ∫ ω, Z ω ∂P := by
    have hh : P.real {ω | ε / 2 ≤ Z ω} ≤ (∫ ω, Z ω ∂P) / (ε / 2) :=
      (le_div_iff₀ (by positivity : 0 < ε / 2)).2
      (by simpa only [mul_comm] using hZ')
    convert hh using 1 <;> field_simp <;> ring
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hsub.measure_le).trans
    ((measureReal_union_le _ _).trans (add_le_add hbG hbZ))

/-- An arbitrarily accurate L² part and a uniformly small nonnegative L¹
remainder imply convergence in probability. The L² bounds are eventual and
retain the extra positive tolerance. -/
lemma inMeasure_of_L2_L1_approx {l : Filter ι} {X : ι → Ω → ℝ}
    {a b : ℝ → ℝ} (N : ℝ) (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n ≥ N, ∃ G Z : ι → Ω → ℝ,
      (∀ᶠ i in l, (0 ≤ᵐ[P] Z i) ∧ Integrable (Z i) P ∧
        Integrable (fun ω => G i ω ^ 2) P ∧
        (∀ᵐ ω ∂P, |X i ω| ≤ |G i ω| + Z i ω) ∧ (∫ ω, Z i ω ∂P) ≤ a n) ∧
      ∀ ζ > 0, ∀ᶠ i in l, (∫ ω, G i ω ^ 2 ∂P) ≤ b n + ζ) :
    TendstoInMeasure P X l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simp only [sub_zero, Real.norm_eq_abs]
  apply tendsto_order.2
  constructor
  · intro c hc
    exact Eventually.of_forall fun _ => hc.trans_le measureReal_nonneg
  · intro η hη
    have hlim : Tendsto (fun n => 4 / ε ^ 2 * b n + 2 / ε * a n) atTop (𝓝 0) := by
      simpa using (hb.const_mul (4 / ε ^ 2)).add (ha.const_mul (2 / ε))
    obtain ⟨n, hn, hnsmall⟩ := ((eventually_ge_atTop N).and
      (hlim.eventually (gt_mem_nhds (half_pos hη)))).exists
    obtain ⟨G, Z, he, hq⟩ := h n hn
    let ζ := η * ε ^ 2 / 16
    have hζ : 0 < ζ := by dsimp [ζ]; positivity
    filter_upwards [he, hq ζ hζ] with i hi hqi
    have hprob := probability_abs_bound hε hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1
    have hcoeff : 0 ≤ 4 / ε ^ 2 := by positivity
    have hcoeff' : 0 ≤ 2 / ε := by positivity
    have hbnd := hprob.trans (add_le_add (mul_le_mul_of_nonneg_left hqi hcoeff)
      (mul_le_mul_of_nonneg_left hi.2.2.2.2 hcoeff'))
    have hzval : 4 / ε ^ 2 * ζ = η / 4 := by dsimp [ζ]; field_simp; ring
    calc
      P.real {ω | ε ≤ |X i ω|} ≤ 4 / ε ^ 2 * (b n + ζ) + 2 / ε * a n := hbnd
      _ = (4 / ε ^ 2 * b n + 2 / ε * a n) + η / 4 := by rw [mul_add, hzval]; ring
      _ < η := by linarith

end CriticalFK.P59
