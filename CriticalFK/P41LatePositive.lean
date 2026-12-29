import CriticalFK.P41Dyadic
import CriticalFK.P41Continuity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31 MoT.S04L1

/-- The finite low-visit event on the elapsed-time path. -/
def visitPath (a v T : ℝ) : Set MoT.HalfPath :=
  {w | ∃ s ∈ Icc v T, w (s - a).toNNReal < barrier s}

def badPath (a v T : ℝ) : Set MoT.HalfPath := alive (T - a).toNNReal ∩ visitPath a v T

lemma measurableSet_visitPath (a v T : ℝ) : MeasurableSet (visitPath a v T) := by
  have h : IsOpen (visitPath a v T) := by
    unfold visitPath
    simp only [setOf_exists, setOf_and]
    exact isOpen_iUnion fun s => (show IsOpen {w : MoT.HalfPath | s ∈ Icc v T} by
      by_cases h : s ∈ Icc v T <;> simp [h]).inter
        (isOpen_lt (continuous_eval_const _) continuous_const)
  exact h.measurableSet

lemma measurableSet_badPath (a v T : ℝ) : MeasurableSet (badPath a v T) :=
  (MoT.S04L1.measurableSet_alive _).inter (measurableSet_visitPath a v T)

lemma badPath_stop (a v T : ℝ) (w : MoT.HalfPath) :
    stopPath (T - a).toNNReal w ∈ badPath a v T ↔ w ∈ badPath a v T := by
  have he : ∀ s : ℝ, s ≤ T → stopPath (T - a).toNNReal w (s - a).toNNReal = w (s - a).toNNReal := by
    intro s hs
    simp only [stopPath, ContinuousMap.coe_mk, min_eq_left
      (Real.toNNReal_mono (sub_le_sub_right hs a))]
  have hal : stopPath (T - a).toNNReal w ∈ alive (T - a).toNNReal ↔ w ∈ alive (T - a).toNNReal := by
    apply forall₂_congr
    intro u hu
    simp only [stopPath, ContinuousMap.coe_mk, min_eq_left hu]
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [hal]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨s, hs, h⟩ <;> exact ⟨s, hs, by simpa only [he s hs.2] using h⟩

lemma bad_eq_preimage {δ a v T R : ℝ} (hav : a ≤ v) (hvT : v ≤ T) :
    brownBad δ a v T R = rhoPath δ R ⁻¹' badPath a v T := by
  ext w
  rw [brownBad, alive_eq_preimage (hav.trans hvT)]
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨s, hs, h⟩ <;>
    exact ⟨s, hs, by simpa only [rho_eq_path w (hav.trans hs.1)] using h⟩

lemma badPath_subset_late (a v T : ℝ) : badPath a v T ⊆ latePath a v := by
  rintro w ⟨_, s, hs, h⟩
  exact ⟨s, hs.1, h⟩

lemma bad_lintegral_positive {δ a v T R : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a)
    (hv : 2 * a + 2 ≤ v) (hT : v ≤ T) (hR : 0 < R) :
    (∫⁻ w in brownBad δ a v T R, ENNReal.ofReal (weight δ (brownRho δ a R w T)) ∂brownLaw) ≤
      ENNReal.ofReal (2 * dyadicConstant * (1 + R) * v ^ (-1 / 8 : ℝ)) := by
  have hav : a ≤ v := by linarith
  simp_rw [rho_eq_path (δ := δ) (a := a) (R := R) (s := T) _ (hav.trans hT)]
  rw [bad_eq_preimage hav hT, path_event_lintegral δ R _ (measurableSet_badPath a v T)
    (continuous_weight δ).measurable.ennreal_ofReal,
    E1_weight_event hδ hR _ (measurableSet_badPath a v T) (badPath_stop a v T) (fun _ hw => hw.1)]
  calc
    _ ≤ ENNReal.ofReal (weight δ R) * ENNReal.ofReal (dyadicConstant * v ^ (-1 / 8 : ℝ)) := by
      exact mul_le_mul_right ((measure_mono (badPath_subset_late a v T)).trans
        (conditioned_late_bound hδ.le hR.le ha hv)) _
    _ = ENNReal.ofReal (weight δ R * (dyadicConstant * v ^ (-1 / 8 : ℝ))) :=
      (ENNReal.ofReal_mul (weight_bounds hδ.le hR.le).1).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_right (weight_bounds hδ.le hR.le).2
        (mul_nonneg dyadicConstant_pos.le (Real.rpow_nonneg (by linarith : 0 ≤ v) (-1 / 8 : ℝ)))
      nlinarith [mul_nonneg dyadicConstant_pos.le (Real.rpow_nonneg (by linarith : 0 ≤ v) (-1 / 8 : ℝ))]

end CriticalFK.P41
