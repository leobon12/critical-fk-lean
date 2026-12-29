import CriticalFK.F04OpenEntrance
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Occupation estimates at an entrance time: deterministic and Tonelli steps. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Occupation

def occupation (w : ℝ≥0 → ℝ) (a r L : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc 0 L, (Ioo (a - r) (a + r)).indicator (fun _ => (1 : ℝ≥0∞))
    (w t.toNNReal)

lemma mean_occupation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {X : ℝ≥0 → Ω → ℝ} (hm : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (a r L : ℝ) :
    (∫⁻ ω, occupation (fun t => X t ω) a r L ∂P) =
      ∫⁻ t in Icc 0 L, P {ω | X t.toNNReal ω ∈ Ioo (a - r) (a + r)} := by
  unfold occupation
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro t
    have hmt : Measurable (fun ω => X t.toNNReal ω) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have h := lintegral_indicator_const_comp (μ := P) (s := Ioo (a - r) (a + r))
      hmt measurableSet_Ioo (1 : ℝ≥0∞)
    rw [one_mul] at h
    exact h
  · exact ((measurable_const.indicator measurableSet_Ioo).comp
      (hm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst))).aemeasurable

lemma translate_integral (f : ℝ → ℝ≥0∞) (L s : ℝ) :
    (∫⁻ t in Icc 0 L, f (t + s)) = ∫⁻ t in Icc s (L + s), f t := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight s) f (Icc s (L + s))
  have he : (fun t => t + s) ⁻¹' Icc s (L + s) = Icc 0 L := by
    ext t
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rwa [he] at h

lemma shift_occupation_le (w : ℝ≥0 → ℝ) {a r L : ℝ} {s M : ℝ≥0}
    (hs : s ≤ M) (hw : w s ∈ Icc (a - r) (a + r)) :
    occupation (fun u => w (s + u) - w s) 0 r L ≤
      occupation w a (2 * r) ((M : ℝ) + L) := by
  let f : ℝ → ℝ≥0∞ := fun t =>
    (Ioo (a - 2 * r) (a + 2 * r)).indicator (fun _ => 1) (w t.toNNReal)
  calc
    _ ≤ ∫⁻ t in Icc 0 L, f (t + (s : ℝ)) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have he : (t + (s : ℝ)).toNNReal = s + t.toNNReal := by
        apply NNReal.coe_injective
        change ↑(t + (s : ℝ)).toNNReal = (s : ℝ) + ↑t.toNNReal
        calc
          _ = t + (s : ℝ) := Real.coe_toNNReal _ (by linarith [ht.1, s.property])
          _ = (s : ℝ) + ↑t.toNNReal := by rw [Real.coe_toNNReal t ht.1]; ring
      dsimp [f]
      rw [he]
      by_cases h : w (s + t.toNNReal) - w s ∈ Ioo (0 - r) (0 + r)
      · have hh : w (s + t.toNNReal) ∈ Ioo (a - 2 * r) (a + 2 * r) := by
          constructor <;> linarith [hw.1, hw.2, h.1, h.2]
        simp only [indicator_of_mem h, indicator_of_mem hh, le_refl]
      · simp only [indicator_of_notMem h, zero_le]
    _ = ∫⁻ t in Icc (s : ℝ) (L + (s : ℝ)), f t := translate_integral f L s
    _ ≤ ∫⁻ t in Icc 0 ((M : ℝ) + L), f t := by
      apply lintegral_mono_set
      intro t ht
      have hs' : (s : ℝ) ≤ M := hs
      exact ⟨s.property.trans ht.1, by linarith [ht.2]⟩
    _ = _ := rfl

#print axioms mean_occupation
#print axioms shift_occupation_le

end CriticalFK.F04.Occupation
