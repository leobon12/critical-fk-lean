import CriticalFK.P41Markov
import MoT.S04L1K

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31 MoT.S04L1

lemma aliveInf_iff (t : ℝ≥0) (w : MoT.HalfPath) :
    w ∈ aliveInf ↔ w ∈ alive t ∧ shiftPath t w ∈ aliveInf := by
  constructor
  · intro h
    exact ⟨fun u _ => h u, fun u => h (t + u)⟩
  · rintro ⟨h1, h2⟩ u
    rcases le_total u t with hut | htu
    · exact h1 u hut
    · simpa [shiftPath, add_tsub_cancel_of_le htu] using h2 (u - t)

lemma srv_eq_weight {δ : ℝ} (hδ : δ ≠ 0) (y : ℝ) :
    srv 1 δ y = δ * weight δ y := by
  simp only [srv, weight, if_neg hδ, div_one]
  field_simp

/-- The finite-horizon harmonic weighting is the law conditioned to stay positive. -/
lemma E1_weight_event {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (t : ℝ≥0)
    {A : Set MoT.HalfPath} (hA : MeasurableSet A)
    (hstop : ∀ w, stopPath t w ∈ A ↔ w ∈ A) (hpos : A ⊆ alive t) :
    E1 1 δ R (A.indicator (fun w => ENNReal.ofReal (weight δ (w t)))) =
      ENNReal.ofReal (weight δ R) * condPosFrom 1 δ R A := by
  let F : MoT.HalfPath × MoT.HalfPath → ℝ≥0∞ := (A ×ˢ aliveInf).indicator 1
  have hF : Measurable F := measurable_one.indicator (hA.prod measurableSet_aliveInf)
  have hl : ∀ w : MoT.HalfPath, F (stopPath t w, shiftPath t w) =
      aliveInf.indicator (A.indicator 1) w := by
    intro w
    have hm : (stopPath t w, shiftPath t w) ∈ A ×ˢ aliveInf ↔ w ∈ aliveInf ∩ A := by
      change (stopPath t w ∈ A ∧ shiftPath t w ∈ aliveInf) ↔ (w ∈ aliveInf ∧ w ∈ A)
      rw [hstop, aliveInf_iff t w]
      exact ⟨fun h => ⟨⟨hpos h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    change (A ×ˢ aliveInf).indicator _ _ = _
    rw [indicator_indicator]
    by_cases hw : w ∈ aliveInf ∩ A
    · rw [indicator_of_mem (hm.mpr hw), indicator_of_mem hw]
      rfl
    · rw [indicator_of_notMem (mt hm.mp hw), indicator_of_notMem hw]
  have hr : ∀ w : MoT.HalfPath, E1 1 δ (w t) (fun w' => F (stopPath t w, w')) =
      ENNReal.ofReal δ * A.indicator (fun w => ENNReal.ofReal (weight δ (w t))) w := by
    intro w
    by_cases hw : w ∈ A
    · have he : (fun w' => F (stopPath t w, w')) = aliveInf.indicator 1 := by
        funext w'
        change (A ×ˢ aliveInf).indicator _ _ = _
        by_cases hw' : w' ∈ aliveInf
        · rw [indicator_of_mem (show (stopPath t w, w') ∈ A ×ˢ aliveInf from
            ⟨(hstop w).mpr hw, hw'⟩), indicator_of_mem hw']
          rfl
        · rw [indicator_of_notMem (show (stopPath t w, w') ∉ A ×ˢ aliveInf from fun h => hw' h.2),
            indicator_of_notMem hw']
      rw [he, E1_aliveInf (by norm_num : (0 : ℝ) < 1) hδ (hpos hw t le_rfl),
        indicator_of_mem hw]
      change ENNReal.ofReal (srv 1 δ (w t)) = _
      rw [srv_eq_weight hδ.ne', ENNReal.ofReal_mul hδ.le]
    · have he : (fun w' => F (stopPath t w, w')) = 0 := by
        funext w'
        exact indicator_of_notMem (fun h => hw ((hstop w).mp h.1)) _
      rw [he, indicator_of_notMem hw, mul_zero, E1]
      simp
  have h := E1_markov 1 δ R t hF
  simp only [hl, hr] at h
  rw [E1_survive (by norm_num : (0 : ℝ) < 1) hδ hR (measurable_one.indicator hA),
    lintegral_indicator_one hA] at h
  have he : E1 1 δ R (fun w => ENNReal.ofReal δ *
      A.indicator (fun w => ENNReal.ofReal (weight δ (w t))) w) =
      ENNReal.ofReal δ * E1 1 δ R (A.indicator (fun w => ENNReal.ofReal (weight δ (w t)))) := by
    unfold E1
    exact lintegral_const_mul _ (by
      exact (((continuous_weight δ).measurable.comp (measurable_eval t)).ennreal_ofReal.indicator hA).comp
        (measurable_lin_right 1 δ R))
  rw [he, srv_eq_weight hδ.ne', ENNReal.ofReal_mul hδ.le, mul_assoc] at h
  have hi := congrArg (fun x : ℝ≥0∞ => (ENNReal.ofReal δ)⁻¹ * x) h
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδ).ne'
    ENNReal.ofReal_ne_top, one_mul] using hi.symm

end CriticalFK.P41
