import CriticalFK.S19DefsAnalysis
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P383

/-- Markov's bound for a finite family of events, with no measurability or
independence requirement on the original events. -/
theorem finite_event_count {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (E : ι → Set Ω) {r : ℝ} (hr : 0 < r)
    {q : ℝ≥0∞} (hq : ∀ i ∈ s, μ (E i) ≤ q) :
    μ {ω | r < ((s.filter fun i => ω ∈ E i).card : ℝ)} ≤
      s.card * q / ENNReal.ofReal r := by
  classical
  let F : Ω → ℝ≥0∞ := fun ω =>
    ∑ i ∈ s, (toMeasurable μ (E i)).indicator (fun _ => 1) ω
  have hm (i : ι) : Measurable ((toMeasurable μ (E i)).indicator
      (fun _ : Ω => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hFm : Measurable F := Finset.measurable_sum s (fun i _ => hm i)
  have hbound (ω : Ω) : ((s.filter fun i => ω ∈ E i).card : ℝ≥0∞) ≤ F ω := by
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : ω ∈ E i
    · simp [h, Set.indicator_of_mem (subset_toMeasurable μ (E i) h)]
    · simp [h]
  have hint : (∫⁻ ω, F ω ∂μ) ≤ s.card * q := by
    rw [show (∫⁻ ω, F ω ∂μ) = ∑ i ∈ s, μ (E i) by
      dsimp [F]
      rw [lintegral_finsetSum s (fun i _ => hm i)]
      simp [lintegral_indicator, measurableSet_toMeasurable]]
    simpa using Finset.sum_le_sum hq
  refine (measure_mono fun ω hω => ?_).trans
    ((meas_ge_le_lintegral_div hFm.aemeasurable
      (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hint _))
  have hh : ENNReal.ofReal r ≤ ((s.filter fun i => ω ∈ E i).card : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hω.le
  exact hh.trans (hbound ω)

def boxIndices (ε : ℝ) : Finset (ℤ × ℤ) :=
  let I := Finset.Icc (-1 : ℤ) (⌈ε⁻¹⌉ + 1)
  I ×ˢ I

def boxCenter (ε : ℝ) (ij : ℤ × ℤ) : ℂ := ⟨ε * ij.1, ε * ij.2⟩

theorem heatBox_subset_ball {ε : ℝ} {ij : ℤ × ℤ} {w : ℂ}
    (hw : w ∈ S19.heatBox ε ij.1 ij.2) :
    ‖w - boxCenter ε ij‖ ≤ 2 * ε := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hr : |(w - boxCenter ε ij).re| ≤ ε := by
    change |w.re - ε * ij.1| ≤ ε
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have hi : |(w - boxCenter ε ij).im| ≤ ε := by
    change |w.im - ε * ij.2| ≤ ε
    rw [abs_of_nonneg (sub_nonneg.mpr h3)]
    linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem boxCenter_bound {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {ij : ℤ × ℤ} (hij : ij ∈ boxIndices ε) : ‖boxCenter ε ij‖ ≤ 4 := by
  have hmul := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ε⁻¹) hε
  rw [mul_add, mul_inv_cancel₀ hε.ne'] at hmul
  have hcoord (i : ℤ) (hi : i ∈ Finset.Icc (-1 : ℤ) (⌈ε⁻¹⌉ + 1)) :
      |ε * i| ≤ 2 := by
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have h1 : (-1 : ℝ) ≤ i := by exact_mod_cast hi1
    have h2 : (i : ℝ) ≤ (⌈ε⁻¹⌉ : ℝ) + 1 := by exact_mod_cast hi2
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hε.le,
      mul_le_mul_of_nonneg_left h2 hε.le]
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by change |ε * ij.1| + |ε * ij.2| ≤ 4; linarith [hcoord _ hi, hcoord _ hj])

theorem boxIndices_card {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ((boxIndices ε).card : ℝ) ≤ 25 * ε⁻¹ ^ 2 := by
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hceil : (0 : ℤ) ≤ ⌈ε⁻¹⌉ := Int.ceil_nonneg (by positivity)
  have hc : ((Finset.Icc (-1 : ℤ) (⌈ε⁻¹⌉ + 1)).card : ℝ) =
      (⌈ε⁻¹⌉ : ℝ) + 3 := by
    have := Int.card_Icc_of_le (a := -1) (b := ⌈ε⁻¹⌉ + 1) (by omega)
    have he : ((Finset.Icc (-1 : ℤ) (⌈ε⁻¹⌉ + 1)).card : ℤ) = ⌈ε⁻¹⌉ + 3 := by omega
    exact_mod_cast he
  have hb : (⌈ε⁻¹⌉ : ℝ) + 3 ≤ 5 * ε⁻¹ := by
    linarith [Int.ceil_lt_add_one ε⁻¹]
  simp only [boxIndices, Finset.card_product, Nat.cast_mul, hc]
  nlinarith [sq_nonneg ((⌈ε⁻¹⌉ : ℝ) + 3 - 5 * ε⁻¹),
    mul_self_le_mul_self (by positivity : 0 ≤ (⌈ε⁻¹⌉ : ℝ) + 3) hb]

theorem measurable_coldCount (ε t : ℝ) : Measurable (S19.coldCount ε t) := by
  classical
  have hm (ij : ℤ × ℤ) : MeasurableSet {f : C(ℂ, ℝ) |
      ∃ z ∈ S19.heatBox ε ij.1 ij.2, f z < -t * Real.log ε⁻¹} := by
    have he : {f : C(ℂ, ℝ) | ∃ z ∈ S19.heatBox ε ij.1 ij.2,
        f z < -t * Real.log ε⁻¹} =
        ⋃ z ∈ S19.heatBox ε ij.1 ij.2, {f | f z < -t * Real.log ε⁻¹} := by
      ext f
      simp
    rw [he]
    exact (isOpen_biUnion fun z _ => isOpen_lt (continuous_eval_const z)
      continuous_const).measurableSet
  have he : S19.coldCount ε t = fun f : C(ℂ, ℝ) =>
      ∑ ij ∈ boxIndices ε, if (∃ z ∈ S19.heatBox ε ij.1 ij.2,
        f z < -t * Real.log ε⁻¹) then (1 : ℕ) else 0 := by
    funext f
    simp [S19.coldCount, boxIndices]
  rw [he]
  exact Finset.measurable_sum _ fun ij _ => measurable_const.ite (hm ij) measurable_const

end CriticalFK.P383
