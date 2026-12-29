import CriticalFK.F04BoxExit
import CriticalFK.F04StandardBorel
import BrownianMotion.Auxiliary.StoppedProcess

/-! # Measurable finite stopped paths, with their stopping time retained. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def stopPath (t : ℝ≥0) (w : CadlagPath) : CadlagPath :=
  ⟨fun s => w.val (min s t), by
    have h := IsCadlag.stoppedProcess (X := fun s (_ : Unit) => w.val s) (ω := ())
      w.2 (fun _ => (t : WithTop ℝ≥0))
    convert! h using 1⟩

lemma stopPath_apply (t s : ℝ≥0) (w : CadlagPath) : (stopPath t w).val s = w.val (min s t) := rfl

lemma stopPath_stopPath (s t : ℝ≥0) (w : CadlagPath) :
    stopPath s (stopPath t w) = stopPath (min s t) w := by
  apply Subtype.ext
  funext r
  simp only [stopPath_apply, min_assoc]

lemma measurable_stopPath : Measurable (fun p : ℝ≥0 × CadlagPath => stopPath p.1 p.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  exact measurable_cadlag_evaluation.comp
    (measurable_snd.prodMk (measurable_const.min measurable_fst))

abbrev StoppedPath := ℝ≥0 × CadlagPath

def stoppedSample (τ : CadlagPath → ℝ≥0) (w : CadlagPath) : StoppedPath :=
  (τ w, stopPath (τ w) w)

lemma measurable_stoppedSample {τ : CadlagPath → ℝ≥0} (hm : Measurable τ) :
    Measurable (stoppedSample τ) :=
  hm.prodMk (measurable_stopPath.comp (hm.prodMk measurable_id))

lemma hitting_min_stopPath (z : ℝ × ℝ) (a b : ℝ) (T ρ : ℝ≥0) (w : CadlagPath) :
    min ρ (boxExit z a b T (stopPath ρ w)) = min ρ (boxExit z a b T w) := by
  apply le_antisymm
  · by_contra hn
    have hlt : min ρ (boxExit z a b T w) < min ρ (boxExit z a b T (stopPath ρ w)) :=
      lt_of_not_ge hn
    have hb : boxExit z a b T w < min ρ (boxExit z a b T (stopPath ρ w)) := by
      simpa only [min_lt_iff, not_lt_of_ge (min_le_left _ _), false_or] using hlt
    obtain ⟨s, hs, hUs⟩ := (hittingBtwn_lt_iff _
      ((min_le_right _ _).trans (boxExit_le z a b T (stopPath ρ w)))).mp hb
    have hsρ : s < ρ := hs.2.trans_le (min_le_left _ _)
    have hsb : s < boxExit z a b T (stopPath ρ w) := hs.2.trans_le (min_le_right _ _)
    have hv := boxExit_before z a b T (stopPath ρ w) hsb
    rw [stopPath_apply, min_eq_left hsρ.le] at hv
    exact hUs hv
  · by_contra hn
    have hlt : min ρ (boxExit z a b T (stopPath ρ w)) < min ρ (boxExit z a b T w) :=
      lt_of_not_ge hn
    have hb : boxExit z a b T (stopPath ρ w) < min ρ (boxExit z a b T w) := by
      simpa only [min_lt_iff, not_lt_of_ge (min_le_left _ _), false_or] using hlt
    obtain ⟨s, hs, hUs⟩ := (hittingBtwn_lt_iff _
      ((min_le_right _ _).trans (boxExit_le z a b T w))).mp hb
    have hsρ : s < ρ := hs.2.trans_le (min_le_left _ _)
    have hsb : s < boxExit z a b T w := hs.2.trans_le (min_le_right _ _)
    have hv := boxExit_before z a b T w hsb
    change z + (stopPath ρ w).val s ∉ Icc a b ×ˢ Icc a b at hUs
    rw [stopPath_apply, min_eq_left hsρ.le] at hUs
    exact hUs hv

def restrictStopped (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) (v : StoppedPath) : StoppedPath :=
  (min v.1 (boxExit z a b T v.2), stopPath (min v.1 (boxExit z a b T v.2)) v.2)

lemma restrictStopped_sample (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0)
    {τ : CadlagPath → ℝ≥0} (hle : ∀ w, boxExit z a b T w ≤ τ w) (w : CadlagPath) :
    restrictStopped z a b T (stoppedSample τ w) = stoppedSample (boxExit z a b T) w := by
  have ht := hitting_min_stopPath z a b T (τ w) w
  rw [min_eq_right (hle w)] at ht
  apply Prod.ext
  · exact ht
  · change stopPath (min (τ w) (boxExit z a b T (stopPath (τ w) w)))
      (stopPath (τ w) w) = stopPath (boxExit z a b T w) w
    rw [ht, stopPath_stopPath, min_eq_left (hle w)]

#print axioms hitting_min_stopPath
#print axioms restrictStopped_sample

end CriticalFK.F04.Localization
