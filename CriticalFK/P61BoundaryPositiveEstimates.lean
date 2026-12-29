import CriticalFK.P61BoundaryPositiveBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma good_mass_facts (hM : C0_Masses) {z : ℝ} {r : ℝ} {K : Set ℝ} {a b n T : ℝ}
    (hA : Admissible z r K a) (hb : 0 < b) (han : a ≤ n) (hnT : n ≤ T)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) :
    Integrable (mass f (goodDensity b n 0 T)) (S01.diskLaw z r) ∧
    AEMeasurable (yMass b 0 T f) (S01.diskLaw z r) ∧
    (∀ᵐ h ∂S01.diskLaw z r, 0 ≤ mass f (goodDensity b n 0 T) h ∧
      mass f (goodDensity b n 0 T) h ≤ yMass b 0 T f h) := by
  have hT0 : 0 ≤ T := by linarith [hA.2.2.2.1]
  have hmass := ((hM z r K a hA b hb).2 n han T hnT 0 ⟨le_rfl, gapMax_mem.1.le⟩).2 f hf
  have hgi := hmass (goodDensity b n 0 T) (by simp)
  have hyi := hmass (fun h x => exponential criticalExponent T h x * S31.weight 0 (max 0 (deficit b h x T))) (by simp)
  refine ⟨hgi.2.2, ?_, ?_⟩
  · change AEMeasurable (fun h => mass f (fun h x => exponential (criticalExponent-0) T h x *
        S31.weight 0 (max 0 (deficit b h x T))) h) (S01.diskLaw z r)
    simpa only [sub_zero] using hyi.1
  filter_upwards [hgi.2.1, hyi.2.1] with h hgi hyi
  refine ⟨integral_nonneg (fun x => mul_nonneg (hf.2 x) (good_zero_bounds hT0 hnT b h x).1), ?_⟩
  simp only [yMass, S32.Kernel.yMass, sub_zero]
  apply integral_mono hgi hyi
  intro x
  exact mul_le_mul_of_nonneg_left (good_zero_bounds hT0 hnT b h x).2 (hf.2 x)

lemma killed_mean_le_good_bad (hA2 : S31.A2_BrownianSplitting) (hM : C0_Masses) (hB : S31.B1_Harmonic)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {a b n T : ℝ}
    (hA : Admissible z r K a) (hb : 0 < b) (han : a ≤ n) (hnT : n ≤ T)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) :
    (∫ h, mass f (truncatedDensity b a 0 a) h ∂S01.diskLaw z r) ≤
      (∫ h, mass f (goodDensity b n 0 T) h ∂S01.diskLaw z r) +
      ∫ h, mass f (badDensity b a n 0 T) h ∂S01.diskLaw z r := by
  have hT0 : 0 ≤ T := by linarith [hA.2.2.2.1]
  have hmass := ((hM z r K a hA b hb).2 n han T hnT 0 ⟨le_rfl, gapMax_mem.1.le⟩).2 f hf
  have hgi := hmass (goodDensity b n 0 T) (by simp)
  have hbi := hmass (badDensity b a n 0 T) (by simp)
  have hxi := hmass (truncatedDensity b a 0 T) (by simp)
  have hle : ∀ᵐ h ∂S01.diskLaw z r, mass f (truncatedDensity b a 0 T) h ≤
      mass f (goodDensity b n 0 T) h + mass f (badDensity b a n 0 T) h := by
    filter_upwards [hxi.2.1, hgi.2.1, hbi.2.1] with h hxi hgi hbi
    unfold S32.mass S32.Kernel.mass
    rw [← integral_add hgi hbi]
    apply integral_mono hxi (hgi.add hbi)
    intro x
    dsimp only [Pi.add_apply]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (truncated_split_le (a := a) hT0 hnT b h x) (hf.2 x)
  have hmean := integral_mono_ae hxi.2.2 (hgi.2.2.add hbi.2.2) hle
  dsimp only [Pi.add_apply] at hmean
  rw [integral_add hgi.2.2 hbi.2.2] at hmean
  rw [← truncated_mass_mean hA2 hB hA hb.le (han.trans hnT) hf]
  exact hmean

end CriticalFK.P61.Boundary
