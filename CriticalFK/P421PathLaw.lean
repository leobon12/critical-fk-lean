import CriticalFK.P421PrefixPath
import CriticalFK.P162FunctionalLimit

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421
open S08

def sequenceLaw (q : ℤ → ℝ) : Measure RawSequence :=
  Measure.infinitePi (fun _ : ℕ => P33.moveLaw q)
def scaledPathLaw (q : ℤ → ℝ) (T : ℝ) : Measure VectorPath :=
  (sequenceLaw q).map (rawSequencePath (scale T) 0)

lemma sequenceLaw_probability {q : ℤ → ℝ} (hq : P33.LogTail q) :
    IsProbabilityMeasure (sequenceLaw q) := by
  letI := hq.isProbabilityMeasure_move
  unfold sequenceLaw
  infer_instance

lemma scaledPathLaw_probability {q : ℤ → ℝ} (hq : P33.LogTail q) (T : ℝ) :
    IsProbabilityMeasure (scaledPathLaw q T) := by
  letI := sequenceLaw_probability hq
  exact (Measure.isProbabilityMeasure_map_iff
    (P162.measurable_rawSequencePath _ _).aemeasurable).2 inferInstance

lemma sequenceLaw_lintegral_prefix {q : ℤ → ℝ} (hq : P33.LogTail q) (n : ℕ)
    (f : (Fin n → RawMove) → ℝ≥0∞) :
    (∫⁻ w, f (fun i : Fin n => w i) ∂sequenceLaw q) = ∫⁻ v, f v ∂P33.wordLaw q n := by
  rw [← P33.word_restrict hq n]
  exact (lintegral_map (measurable_of_countable _)
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)).symm

lemma scaledPathLaw_eq {q : ℤ → ℝ} (hq : P33.LogTail q) (T : ℝ) :
    scaledPathLaw q T =
      (Measure.infinitePi (fun _ : ℕ => P162.qStepLaw q (scale T))).map
        (P162.sumPath (P162.mesh (scale T)) 0) := by
  letI := hq.isProbabilityMeasure_move
  exact P162.q_path_iid_law (fun n => P33.word_restrict hq n) (scale T) 0

lemma scaledPathLaw_weak {q : ℤ → ℝ} (hq : P33.LogTail q) {T : ℕ → ℝ}
    (hT : ∀ n, clockThreshold ≤ T n) (hlim : Tendsto T atTop atTop) :
    S03.WeakLimit (fun n => scaledPathLaw q (T n)) (rawLimitLaw 0) := by
  simp_rw [scaledPathLaw_eq hq]
  exact P162.logTail_functional_limit hq (fun n => scale_above_one (hT n))
    (scale_tendsto.comp hlim) tendsto_const_nhds

lemma scaledPathLaw_moment {q : ℤ → ℝ} (hq : P33.LogTail q)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (t : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ ∃ T₀ : ℝ, clockThreshold ≤ T₀ ∧
      ∀ T, T₀ ≤ T →
      (∫⁻ x, ENNReal.ofReal (1+(pairMaximum x t)^α) ∂scaledPathLaw q T) ≤
        ENNReal.ofReal K := by
  obtain ⟨K,hK,T₀,hT₀,H⟩ := wordMaximum_moment hq hα hα1
    (show 0 < (t : ℝ)+1 by positivity)
  refine ⟨(2:ℝ)^α*K, by positivity, max T₀ clockThreshold, le_max_right _ _, fun T hT => ?_⟩
  have hTc := (le_max_right _ _).trans hT
  have hTT := (le_max_left _ _).trans hT
  have hP := scale_above_one hTc
  have hP0 : 0 < scale T := by linarith
  let n := ⌊t / P162.mesh (scale T)⌋₊
  have hn : (n:ℝ) ≤ ((t:ℝ)+1)*T := by
    have h0 : 0 ≤ T := le_trans (by norm_num : (0:ℝ)≤2) (clockThreshold_two.trans hTc)
    have hf := floor_time_le hTc t
    dsimp [n]
    linarith
  have hm : Measurable (fun x => ENNReal.ofReal (1+(pairMaximum x t)^α)) :=
    (measurable_const.add ((measurable_pairMaximum t).pow_const α)).ennreal_ofReal
  rw [scaledPathLaw, lintegral_map hm (P162.measurable_rawSequencePath _ _)]
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal ((2:ℝ)^α)*
        ENNReal.ofReal (1+(wordMaximum (fun i : Fin n => w i)/scale T)^α) ∂sequenceLaw q := by
      apply lintegral_mono
      intro w
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hmax := pairMaximum_raw_le hP w t
      have hpow := Real.rpow_le_rpow (pairMaximum_nonneg (rawSequencePath (scale T) 0 w) t)
        hmax hα.le
      have hM : 0 ≤ wordMaximum (fun i : Fin n => w i)/scale T :=
        div_nonneg (wordMaximum_nonneg _) hP0.le
      have he : 2*wordMaximum (fun i : Fin n => w i)/scale T =
          2*(wordMaximum (fun i : Fin n => w i)/scale T) := by ring
      rw [he, Real.mul_rpow (by norm_num) hM] at hpow
      have htwo : (1:ℝ) ≤ 2^α := Real.one_le_rpow (by norm_num) hα.le
      nlinarith
    _ = ENNReal.ofReal ((2:ℝ)^α)*
        (∫⁻ v, ENNReal.ofReal (1+(wordMaximum v/scale T)^α) ∂P33.wordLaw q n) := by
      rw [lintegral_const_mul (f := fun w : RawSequence =>
        ENNReal.ofReal (1+(wordMaximum (fun i : Fin n => w i)/scale T)^α)) _ ((measurable_of_countable
        (fun v : Fin n → RawMove => ENNReal.ofReal (1+(wordMaximum v/scale T)^α))).comp
          (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))]
      rw [sequenceLaw_lintegral_prefix hq n
        (fun v => ENNReal.ofReal (1+(wordMaximum v/scale T)^α))]
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul le_rfl (H T hTT n hn) zero_le zero_le

end CriticalFK.P421
