import CriticalFK.P576Scale
import CriticalFK.P576Station
import CriticalFK.P576Dil

/-! The infimum of the central oscillations of every helper run in the selected aperture
is zero or infinite. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}

def coreScore {d : ℕ} (k : Fin (2*d)) (x : BaseReading d) : ℝ≥0∞ :=
  if S20.ExactlyOnePositive x.main then coreInf ((P575.selected x).helper k).record else 0

lemma measurable_coreScore {d : ℕ} (k : Fin (2*d)) : Measurable (coreScore k) :=
  (measurable_coreInf.comp (continuous_record.measurable.comp ((measurable_helper k).comp
    P575.measurable_selected))).ite P575.measurableSet_positive measurable_const

theorem core_dichotomy (hs : S20.AdmissibleSequence c s) (hl : LiftFacts c buffers s interval)
    (hν : IsPassageExtraction c buffers s interval φ ν) (a : Fin c.moment)
    (hst : S20.L10_12_stationarity (passageSystem c buffers s interval φ ν a))
    (hco : S20.L10_12_core (passageSystem c buffers s interval φ ν a))
    (ha0 : ∀ᵐ w ∂ν, S20.ExactlyOnePositive (w 0 a).main →
      (P575.selected (w 0 a)).crossing = ∞ ∧ (P575.selected (w 0 a)).kind ≠ .none) :
    ∀ᵐ w ∂ν, ∀ k, S20.ExactlyOnePositive (w 0 a).main →
      coreInf ((P575.selected (w 0 a)).helper k).record = 0 ∨
        coreInf ((P575.selected (w 0 a)).helper k).record = ∞ := by
  have hP := hν.2.1
  have hR : 2 ≤ c.shellRatio := hs.1.2.2.2.2.2.2.2
  have hinv := shift_invariant hs hl hν
  have hm : Measurable fun w : PassageArray c.moment => passageOf (w 0 a) :=
    measurable_passageOf.comp (P575.measurable_base 0 a)
  have hm' : Measurable fun (w : PassageArray c.moment) h a => (w h a).main :=
    measurable_pi_iff.mpr fun h => measurable_pi_iff.mpr fun a =>
      measurable_main.comp (P575.measurable_base h a)
  have hc0 : ∀ᵐ w ∂ν, CoreFacts (w 0 a).main := ae_of_ae_map hm.aemeasurable hco.2
  have hd : ∀ᵐ w ∂ν, ∀ a, S20.DilationCoherent c.shellRatio fun h => (w h a).main :=
    ae_of_ae_map hm'.aemeasurable hst.2.2.2
  have hc1 : ∀ᵐ w ∂ν, CoreFacts (w 1 a).main := ae_shift hinv hc0
  have ha1 : ∀ᵐ w ∂ν, S20.ExactlyOnePositive (w 1 a).main →
      (P575.selected (w 1 a)).crossing = ∞ ∧ (P575.selected (w 1 a)).kind ≠ .none :=
    ae_shift hinv ha0
  have hcov : ∀ k, ∀ᵐ w ∂ν, coreScore k (w 1 a) = (c.shellRatio : ℝ≥0∞) * coreScore k (w 0 a) := by
    intro k
    filter_upwards [hc0, hd, hc1, ha1, ae_isPoint hs hl hν] with w h0 hd h1 ha1 ⟨L,hL,hw⟩
    obtain ⟨hiff,hhalf⟩ := half_dilate (R := c.shellRatio) (by omega) h0 h1
      (fun j => (hd a).1 0 j) (fun t b ht => (hd a).2 0 t b false ht)
    by_cases he : S20.ExactlyOnePositive (w 0 a).main
    · have he1 := hiff.mpr he
      obtain ⟨hcr,hk⟩ := ha1 he1
      unfold coreScore
      rw [ite_eq_left he, ite_eq_left he1]
      unfold P575.selected at hcr hk ⊢
      rw [hhalf he] at hcr hk ⊢
      exact coreInf_dilation (by omega) (point_dilation hw hR a _ _ k hk hcr)
        (point_anti hw 0 a _ _ k)
    · unfold coreScore
      rw [ite_eq_right he, ite_eq_right fun h => he (hiff.mp h), mul_zero]
  have hall : ∀ k, ∀ᵐ w ∂ν, coreScore k (w 0 a) = 0 ∨ coreScore k (w 0 a) = ∞ := fun k =>
    P575.stationary_dilation_zero_or_top ν P575.shift P575.measurable_shift hinv
      (fun w => coreScore k (w 0 a)) ((measurable_coreScore k).comp (P575.measurable_base 0 a))
      c.shellRatio (P575.shellRatio_gt_one hs.1) (hcov k)
  filter_upwards [ae_all_iff.mpr hall] with w hw k he
  simpa only [coreScore, ite_eq_left he] using hw k

end CriticalFK.P576
