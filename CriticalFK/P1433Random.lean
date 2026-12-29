import CriticalFK.P1433Expand
import IGBlueprint.Lib.N62_4ChartLawShift

/-! P1433: a random smooth function whose law keeps its null sets under the shift by each member of a smooth family. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open IGBlueprint.Lib.N62_4ChartLaw
namespace CriticalFK.P1433

theorem gauss_shift {d : ℕ → ℝ} (hd : Summable fun n => |d n|) : gauss.map (fun y n => y n + d n) ≪ gauss := by
  let b : PredictableShift := fun n _ => d n
  have h := shift_ac_stopped b (fun n => measurable_const) (M := (∑' n, |d n|) * ∑' n, |d n|) fun n z => by
    have e : sumSq b n z = ∑ m ∈ Finset.range n, d m ^ 2 := by
      induction n with
      | zero => simp [sumSq]
      | succ n ih => rw [sumSq, ih, Finset.sum_range_succ]
    rw [e]
    calc ∑ m ∈ Finset.range n, d m ^ 2 ≤ ∑ m ∈ Finset.range n, (∑' n, |d n|) * |d m| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (hd.le_tsum m fun _ _ => abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hd.sum_le_tsum _ fun _ _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
  exact h

theorem gauss_summable {v : ℕ → ℝ} (h0 : ∀ n, 0 ≤ v n) (hv : Summable v) :
    ∀ᵐ y ∂gauss, ∑' n, ENNReal.ofReal (|y n| * v n) ≠ ⊤ := by
  have hm : ∀ n, Measurable fun y : ℕ → ℝ => ENNReal.ofReal (|y n| * v n) := fun n => by fun_prop
  let c : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 1
  have hc : c ≠ ⊤ := by
    have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    have h2 := h1.abs.lintegral_lt_top
    exact h2.ne
  have e : ∀ n, ∫⁻ y, ENNReal.ofReal (|y n| * v n) ∂gauss = c * ENNReal.ofReal (v n) := by
    intro n
    have hp : MeasurePreserving (fun y : ℕ → ℝ => y n) gauss (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n
    simp only [ENNReal.ofReal_mul (abs_nonneg _)]
    rw [lintegral_mul_const _ (by fun_prop)]
    congr 1
    exact hp.lintegral_comp (f := fun x => ENNReal.ofReal |x|) (by fun_prop)
  refine (ae_lt_top (Measurable.tsum hm) ?_).mono fun y hy => hy.ne
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  simp only [e]
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hc (by rw [← ENNReal.ofReal_tsum_of_nonneg h0 hv]; exact ENNReal.ofReal_ne_top)

theorem random {F : ℝ × ℂ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F)
    (h0 : ∀ w, F (0, w) = 0) (h1 : ∀ w, F (1, w) = 0) {K : Set ℂ} (hK : ∀ w ∉ K, ∀ s, F (s, w) = 0) :
    ∃ G : (ℕ → ℝ) → ℂ → ℝ, Measurable (fun p : (ℕ → ℝ) × ℂ => G p.1 p.2) ∧ (∀ y, ContDiff ℝ (⊤ : ℕ∞) (G y)) ∧
      (∀ y, ∀ w ∉ K, G y w = 0) ∧ ∀ s ∈ Ico (0 : ℝ) 1, ∃ T : (ℕ → ℝ) → ℕ → ℝ, Measurable T ∧
        gauss.map T ≪ gauss ∧ ∀ᵐ y ∂gauss, ∀ w, G (T y) w = G y w + F (s, w) := by
  obtain ⟨b, v, hb, hbK, hv, hbv, hd⟩ := expansion hF hc h0 h1
  have hv0 : ∀ k n, 0 ≤ v k n := fun k n => (norm_nonneg _).trans (hbv k n 0)
  let Y : Set (ℕ → ℝ) := {y | ∀ k, ∑' n, ENNReal.ofReal (|y n| * v k n) ≠ ⊤}
  have hYm : MeasurableSet Y := by
    have e : Y = ⋂ k, (fun y : ℕ → ℝ => ∑' n, ENNReal.ofReal (|y n| * v k n)) ⁻¹' {⊤}ᶜ := by
      ext y; simp [Y]
    rw [e]
    exact MeasurableSet.iInter fun k => (Measurable.tsum fun n => by fun_prop) (measurableSet_singleton _).compl
  have hYs : ∀ y ∈ Y, ∀ k, Summable fun n => |y n| * v k n := fun y hy k => by
    have := ENNReal.summable_toReal (hy k)
    refine this.congr fun n => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (hv0 k n))]
  have hYa : ∀ᵐ y ∂gauss, y ∈ Y := ae_all_iff.2 fun k => gauss_summable (hv0 k) (hv k)
  have hbd : ∀ (y : ℕ → ℝ) (k n : ℕ) (w : ℂ), ‖iteratedFDeriv ℝ k (fun w => y n * b n w) w‖ ≤ |y n| * v k n := by
    intro y k n w
    have e : (fun w => y n * b n w) = y n • b n := rfl
    rw [e, iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (R := ℝ) (f := b n) (i := k)
      ((hb n).of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbv k n w) (abs_nonneg _)
  have hsum : ∀ y ∈ Y, ∀ w, Summable fun n => y n * b n w := fun y hy w => by
    refine Summable.of_norm_bounded (hYs y hy 0) fun n => ?_
    have := hbd y 0 n w
    rwa [norm_iteratedFDeriv_zero] at this
  let G : (ℕ → ℝ) → ℂ → ℝ := fun y w => if y ∈ Y then ∑' n, y n * b n w else 0
  refine ⟨G, ?_, fun y => ?_, fun y w hw => ?_, fun s hs => ?_⟩
  · have hA : MeasurableSet {p : (ℕ → ℝ) × ℂ | p.1 ∈ Y} := measurable_fst hYm
    refine measurable_of_tendsto_metrizable
      (f := fun N (p : (ℕ → ℝ) × ℂ) => if p.1 ∈ Y then ∑ n ∈ Finset.range N, p.1 n * b n p.2 else 0) (fun N => ?_) ?_
    · refine Measurable.ite hA (Finset.measurable_fun_sum _ fun n _ => ?_) measurable_const
      exact ((measurable_pi_apply n).comp measurable_fst).mul ((hb n).continuous.measurable.comp measurable_snd)
    · refine tendsto_pi_nhds.2 fun p => ?_
      by_cases h : p.1 ∈ Y
      · simp only [G, ite_eq_left h]; exact (hsum _ h p.2).hasSum.tendsto_sum_nat
      · simp only [G, ite_eq_right h]; exact tendsto_const_nhds
  · by_cases h : y ∈ Y
    · have e : G y = fun w => ∑' n, y n * b n w := by funext w; simp only [G, ite_eq_left h]
      rw [e]
      exact contDiff_tsum (fun n => contDiff_const.mul (hb n)) (fun k _ => hYs y h k) fun k n w _ => hbd y k n w
    · have e : G y = fun _ => 0 := by funext w; simp only [G, ite_eq_right h]
      rw [e]; exact contDiff_const
  · have : ∀ n, b n w = 0 := fun n => hbK n w (hK w hw)
    simp [G, this]
  · obtain ⟨d, hd1, hd2⟩ := hd s hs
    have hT : Measurable fun (y : ℕ → ℝ) n => y n + d n := by fun_prop
    refine ⟨fun y n => y n + d n, hT, gauss_shift hd1, ?_⟩
    have ha := ae_of_ae_map (f := fun (y : ℕ → ℝ) n => y n + d n) hT.aemeasurable ((gauss_shift hd1).ae_le hYa)
    filter_upwards [hYa, ha] with y h1 h2 w
    simp only [G, ite_eq_left h1, ite_eq_left h2, add_mul]
    exact ((hsum y h1 w).hasSum.add (hd2 w)).tsum_eq

end CriticalFK.P1433
