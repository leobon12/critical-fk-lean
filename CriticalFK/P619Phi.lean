import CriticalFK.P619Side
import CriticalFK.P619Refresh
import CriticalFK.P619Slab

/-! P619: the relative area near the loop is at most a function `Phi` of the field, the log-radius and the shape. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

/-- The bound for the relative area: near height 0, and by the area of one of two fixed disks. -/
def rel (K : ℕ) (s : ℝ) (p : CField × ℝ × ChainShape) (l : ℝ) : ℝ≥0∞ :=
  (if |p.2.1| ≤ p.2.2.2.1 then 1 else 0) + (S41.area 2 p.1 (slabI K p.2.1 p.2.2) / S41.area 2 p.1 bIn) ^ s +
    (S41.area 2 p.1 (slabI K p.2.1 p.2.2) / S41.area 2 p.1 bOut) ^ s * (ENNReal.ofReal (Real.exp 1) / ENNReal.ofReal (l ^ 2)) ^ s

variable {G : Set ChainShape}

def Phi (G : Set ChainShape) (K : ℕ) (s : ℝ) (p : CField × ℝ × ChainShape) : ℝ≥0∞ :=
  len s (gEll G p).toReal * rel K s p (gEll G p).toReal

theorem measurable_Phi (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) (K : ℕ) (s : ℝ) : Measurable (Phi G K s) := by
  have m1 : Measurable fun p => (gEll G p).toReal := (measurable_gEll mG hG).ennreal_toReal
  have m2 : ∀ S : Set ℂ, MeasurableSet S → Measurable fun p : CField × ℝ × ChainShape => S41.area 2 p.1 S := fun S hS => (measurable_area hS).comp measurable_fst
  refine ((measurable_len s).comp m1).mul ((Measurable.add ?_ ?_).add ?_)
  · exact Measurable.ite (measurableSet_le measurable_snd.fst.abs measurable_snd.snd.snd.fst) measurable_const measurable_const
  · exact ((measurable_slabArea K).div (m2 _ Metric.isOpen_ball.measurableSet)).pow_const s
  · exact (((measurable_slabArea K).div (m2 _ Metric.isOpen_ball.measurableSet)).pow_const s).mul
      ((measurable_const.div (m1.pow_const 2).ennreal_ofReal).pow_const s)

/-- Pointwise for a valid cut. -/
theorem near_le {r : Rec deletedPlane} (H : Hole r) (hT : Turns r.core.1) (hg : (readCut r.1).2.2 ∈ G) {ρ : ℝ} (hρ : 0 < ρ) {K : ℕ} (hK1 : 1 ≤ (K : ℝ)) (hK : 1 - Real.log ρ ≤ K)
    {s : ℝ} (hs : 0 < s) :
    low r.rim.core.1 * g₂ ρ s r.core.1 ≤ Phi G K s (readCut r.1) := by
  have hl : 0 < (perim 2 r.core.1).toReal := ENNReal.toReal_pos H.finite.1.1.ne' H.finite.1.2.1.ne
  have he : gEll G (readCut r.1) = perim 2 r.core.1 := by
    rw [core_perim H hT]; exact gEll_eq (h := r.1.1.1) (t := logRadius r.1.2) hg
  rw [Phi, he, len, ite_eq_left hl, g₂]
  set l := (perim 2 r.core.1).toReal
  by_cases h1 : mass 2 r.rim.core.1 ≤ ENNReal.ofReal (Real.exp 1)
  swap
  · rw [low, ite_eq_right h1, zero_mul]; exact bot_le
  by_cases h2 : mass 2 r.core.1 ≤ ENNReal.ofReal (l ^ 2)
  swap
  · rw [near, ite_eq_right h2, mul_zero, mul_zero, mul_zero]; exact bot_le
  rw [low, ite_eq_left h1, one_mul, near, ite_eq_left h2, mul_one]
  refine mul_le_mul_right ?_ _
  have hsp : (readCut r.1).2.2.2.1 = loopSpan r.1.2 := ite_eq_left (show surroundsZero r.1.2 from H.around)
  set t := logRadius r.1.2
  set w := loopSpan r.1.2
  have hA : annulus ρ r.core.1 ≤ S41.area 2 r.1.1.1 (slabI K t (readCut r.1).2.2) := by
    refine (core_annulus H hρ).trans (measure_mono ?_)
    have h := slab_sub hK1 hK t (readCut r.1).2.2
    rwa [hsp] at h
  have hL : ENNReal.ofReal (l ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hE : ENNReal.ofReal (Real.exp 1) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos 1)).ne'
  show _ ≤ (if |t| ≤ (readCut r.1).2.2.2.1 then (1 : ℝ≥0∞) else 0) + (S41.area 2 r.1.1.1 (slabI K t (readCut r.1).2.2) / S41.area 2 r.1.1.1 bIn) ^ s +
    (S41.area 2 r.1.1.1 (slabI K t (readCut r.1).2.2) / S41.area 2 r.1.1.1 bOut) ^ s * (ENNReal.ofReal (Real.exp 1) / ENNReal.ofReal (l ^ 2)) ^ s
  rw [hsp]
  by_cases h3 : |t| ≤ w
  · rw [ite_eq_left h3, add_assoc]
    refine le_trans ?_ le_self_add
    refine ENNReal.rpow_le_one ?_ hs.le
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (measure_mono (subset_univ _)).trans h2)
  rw [ite_eq_right h3, zero_add]
  rcases lt_abs.1 (not_le.1 h3) with h4 | h4
  · refine le_trans ?_ le_self_add
    refine ENNReal.rpow_le_rpow (ENNReal.div_le_div hA ?_) hs.le
    refine (core_mass H fun z hz => ?_).trans h2
    have h5 := bIn_norm hz
    exact ⟨norm_ne_zero_iff.1 (by linarith [h5.1]), h5.2.trans (Real.one_lt_exp_iff.2 (by linarith))⟩
  · refine le_trans ?_ le_add_self
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    refine ENNReal.rpow_le_rpow ?_ hs.le
    have h5 : S41.area 2 r.1.1.1 bOut ≤ ENNReal.ofReal (Real.exp 1) := by
      refine (rim_mass H fun z hz => ?_).trans h1
      have h5 := bOut_norm hz
      exact ⟨norm_ne_zero_iff.1 (by linarith [h5.1]), (Real.exp_lt_one_iff.2 (by linarith)).trans h5.1⟩
    calc _ ≤ S41.area 2 r.1.1.1 (slabI K t (readCut r.1).2.2) / ENNReal.ofReal (l ^ 2) := ENNReal.div_le_div_right hA _
      _ = S41.area 2 r.1.1.1 (slabI K t (readCut r.1).2.2) / ENNReal.ofReal (Real.exp 1) * (ENNReal.ofReal (Real.exp 1) / ENNReal.ofReal (l ^ 2)) := by
          rw [← mul_div_assoc, ENNReal.div_mul_cancel hE ENNReal.ofReal_ne_top]
      _ ≤ _ := mul_le_mul_left (ENNReal.div_le_div_left h5 _) _

end CriticalFK.P619
