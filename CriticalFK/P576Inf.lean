import CriticalFK.P576Abs

/-! The infimum of the central oscillations and the two kinds of core. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

def coreInf (w : S20.TangentRecord) : ℝ≥0∞ := ⨅ j, w.oscillation j

lemma continuous_oscillation (j : ℕ) :
    Continuous (fun w : S20.TangentRecord => w.oscillation j) :=
  (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp tangentHomeo.continuous))

lemma measurable_coreInf : Measurable coreInf :=
  Measurable.iInf fun j => (continuous_oscillation j).measurable

lemma coreInf_dilation {R : ℕ} (hR : 1 ≤ R) {w w' : S20.TangentRecord}
    (hw : ∀ j, w'.oscillation j = R * w.oscillation (R*(j+1)-1)) (hmono : Antitone w.oscillation) :
    coreInf w' = (R : ℝ≥0∞) * coreInf w := by
  have he : (⨅ j, w.oscillation (R * (j + 1) - 1)) = coreInf w := by
    apply le_antisymm
    · refine le_iInf fun j => (iInf_le _ j).trans (hmono ?_)
      have hh := Nat.mul_le_mul_right (j + 1) hR
      omega
    · exact le_iInf fun j => iInf_le _ _
  simp only [coreInf, hw]
  rw [← ENNReal.mul_iInf_of_ne (by exact_mod_cast (Nat.ne_of_gt hR)) (ENNReal.natCast_ne_top R)]
  exact congrArg (fun x : ℝ≥0∞ => (R : ℝ≥0∞) * x) he

lemma core_alternative (w : S20.TangentRecord) (hmono : Antitone w.oscillation)
    (hprop : (∃ j, w.oscillation j < ∞) → ∀ j, w.oscillation j < ∞)
    (hlim : coreInf w = 0 ∨ coreInf w = ∞) : S20.SingularCore w ∨ S20.FiniteCore w := by
  rcases hlim with hz | ht
  · right
    have ht := tendsto_atTop_iInf hmono
    have hz' : (⨅ j, w.oscillation j) = 0 := hz
    rw [hz'] at ht
    refine ⟨hprop ?_, ht⟩
    exact (ht.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  · left
    intro j
    exact top_le_iff.mp (ht ▸ iInf_le w.oscillation j)

end CriticalFK.P576
