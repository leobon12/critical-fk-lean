import CriticalFK.P41Harmonic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31 MoT.S04L1

lemma E1_weight {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R) (t : ℝ≥0) :
    E1 1 δ R ((alive t).indicator (fun w => ENNReal.ofReal (weight δ (w t)))) =
      ENNReal.ofReal (weight δ R) := by
  rcases eq_or_lt_of_le t.coe_nonneg with h | ht
  · have ht0 : t = 0 := by exact_mod_cast h.symm
    subst t
    unfold E1
    calc
      _ = ∫⁻ _w : MoT.HalfPath, ENNReal.ofReal (weight δ R) ∂brownLaw := by
        apply lintegral_congr_ae
        filter_upwards [ae_wiener_zero] with w hw
        have hl : lin 1 δ R w 0 = R := by simp [lin, hw]
        have ha : lin 1 δ R w ∈ alive 0 := by
          intro s hs
          have : s = 0 := le_antisymm hs (by positivity)
          simpa [this, hl] using hR
        rw [indicator_of_mem ha, hl]
      _ = _ := by simp
  · rw [E1_killed (by norm_num : (0 : ℝ) < 1) δ hR ht
      (continuous_weight δ).measurable.ennreal_ofReal, killed_weight_mass hδ ht hR]

lemma alive_add_iff (s t : ℝ≥0) (w : MoT.HalfPath) :
    w ∈ alive (s + t) ↔ w ∈ alive s ∧ shiftPath s w ∈ alive t := by
  constructor
  · intro h
    exact ⟨fun u hu => h u (hu.trans (le_self_add)),
      fun u hu => h (s + u) (by simpa [add_comm] using add_le_add_left hu s)⟩
  · rintro ⟨h1, h2⟩ u hu
    rcases le_total u s with hus | hsu
    · exact h1 u hus
    · have h := h2 (u - s) ((tsub_le_iff_right).mpr (by simpa [add_comm] using hu))
      simpa [shiftPath, add_tsub_cancel_of_le hsu] using h

/-- Harmonicity with an arbitrary measurable observation of the path up to `s`. -/
lemma E1_weight_prefix {δ R : ℝ} (hδ : 0 ≤ δ) (s t : ℝ≥0)
    {A : Set MoT.HalfPath} (hA : MeasurableSet A)
    (hstop : ∀ w, stopPath s w ∈ A ↔ w ∈ A) (hpos : A ⊆ alive s) :
    E1 1 δ R ((A ∩ alive (s + t)).indicator
      (fun w => ENNReal.ofReal (weight δ (w (s + t))))) =
    E1 1 δ R (A.indicator (fun w => ENNReal.ofReal (weight δ (w s)))) := by
  let F : MoT.HalfPath × MoT.HalfPath → ℝ≥0∞ := (A ×ˢ alive t).indicator
    (fun p => ENNReal.ofReal (weight δ (p.2 t)))
  have hF : Measurable F :=
    ((continuous_weight δ).measurable.comp ((measurable_eval t).comp measurable_snd)).ennreal_ofReal.indicator
      (hA.prod (MoT.S04L1.measurableSet_alive t))
  have hleft : ∀ w : MoT.HalfPath, F (stopPath s w, shiftPath s w) =
      (A ∩ alive (s + t)).indicator (fun w => ENNReal.ofReal (weight δ (w (s + t)))) w := by
    intro w
    have hm : (stopPath s w, shiftPath s w) ∈ A ×ˢ alive t ↔ w ∈ A ∩ alive (s + t) := by
      simp only [mem_prod, mem_inter_iff, hstop, alive_add_iff]
      exact ⟨fun h => ⟨h.1, hpos h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    by_cases hw : w ∈ A ∩ alive (s + t)
    · change (A ×ˢ alive t).indicator _ (stopPath s w, shiftPath s w) = _
      rw [indicator_of_mem (hm.mpr hw), indicator_of_mem hw]
      rfl
    · simp only [F, indicator_of_notMem hw, indicator_of_notMem (mt hm.mp hw)]
  have hright : ∀ w : MoT.HalfPath,
      E1 1 δ (w s) (fun w' => F (stopPath s w, w')) =
        A.indicator (fun w => ENNReal.ofReal (weight δ (w s))) w := by
    intro w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      have he : (fun w' => F (stopPath s w, w')) =
          (alive t).indicator (fun w' => ENNReal.ofReal (weight δ (w' t))) := by
        funext w'
        by_cases hw' : w' ∈ alive t
        · change (A ×ˢ alive t).indicator _ (stopPath s w, w') = _
          rw [indicator_of_mem (show (stopPath s w, w') ∈ A ×ˢ alive t from
            ⟨(hstop w).mpr hw, hw'⟩), indicator_of_mem hw']
        · simp only [F, indicator_of_notMem hw',
            indicator_of_notMem (show (stopPath s w, w') ∉ A ×ˢ alive t from fun h => hw' h.2)]
      rw [he, E1_weight hδ (hpos hw s le_rfl)]
    · rw [indicator_of_notMem hw]
      have he : (fun w' => F (stopPath s w, w')) = 0 := by
        funext w'
        exact indicator_of_notMem (fun h => hw ((hstop w).mp h.1)) _
      rw [he, E1]
      simp
  have h := E1_markov 1 δ R s hF
  simpa only [hleft, hright] using h

/-- The moving lower barrier, expressed in elapsed time. -/
def goodPath (a : ℝ) (t : ℝ≥0) : Set MoT.HalfPath :=
  {w | ∀ u ≤ t, barrier (a + u) ≤ w u}

lemma measurableSet_goodPath (a : ℝ) (t : ℝ≥0) : MeasurableSet (goodPath a t) := by
  have hc : IsClosed (goodPath a t) := by
    unfold goodPath
    simp only [setOf_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_eval_const u)
  exact hc.measurableSet

lemma goodPath_stop (a : ℝ) (t : ℝ≥0) (w : MoT.HalfPath) :
    stopPath t w ∈ goodPath a t ↔ w ∈ goodPath a t := by
  apply forall₂_congr
  intro u hu
  simp only [stopPath, ContinuousMap.coe_mk, min_eq_left hu]

lemma goodPath_alive {a : ℝ} (ha : 0 < a) (t : ℝ≥0) : goodPath a t ⊆ alive t := by
  intro w hw u hu
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [u.coe_nonneg]) _) (hw u hu)

lemma good_eq_preimage {δ a T R : ℝ} (hT : a ≤ T) :
    brownGood δ a T R = rhoPath δ R ⁻¹' goodPath a (T - a).toNNReal := by
  ext w
  constructor
  · intro h t ht
    have ht' : (t : ℝ) ≤ T - a := by
      simpa [Real.toNNReal_of_nonneg (sub_nonneg.mpr hT)] using
        (show (t : ℝ) ≤ ((T - a).toNNReal : ℝ) from ht)
    have hs : a + t ∈ Icc a T := ⟨by linarith [t.coe_nonneg], by linarith⟩
    have H := h (a + t) hs
    simpa [rho_eq_path w hs.1] using H
  · intro h s hs
    rw [rho_eq_path w hs.1]
    have hu : (s - a).toNNReal ≤ (T - a).toNNReal :=
      Real.toNNReal_mono (sub_le_sub_right hs.2 a)
    have H := h (s - a).toNNReal hu
    simpa [Real.toNNReal_of_nonneg (sub_nonneg.mpr hs.1)] using H

end CriticalFK.P41
