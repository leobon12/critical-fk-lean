import CriticalFK.P1078Record

/-! The entire past in a bounded Dirichlet window. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1078
open S10 P201 P203

theorem bounded_recovery (hF : S43.U6_1a) {U : Window}
    (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) (C : Set Layer)
    (hC : MeasurableSet C) :
    ∃ D : Set Layer, MeasurableSet D ∧ ∀ᵐ h ∂gffLaw U (fun _ => c),
      generationLayer U c n h ∈ C ↔ generationLayer U c (n + 1) h ∈ D := by
  letI := gff_prob hU.2 c
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) gap_pos
  apply P465.past_of_fill (B := generationBound c (n + 1))
    (S := Icc (-generationBound c n) (generationBound c n))
    (S1 := Icc (-generationBound c (n + 1)) (generationBound c (n + 1)))
    (Sel := univ) (H := HH (2 * heightGap) (2 * heightGap)) hU.2
    (generationBound_nonneg c (n + 1))
    (fun s hs => (abs_le.2 hs).trans (by rw [generationBound_succ]; linarith))
    measurableSet_Icc MeasurableSet.univ
    (filler ⟨hF.1, hF.2.1⟩ U hg hg (by linarith))
    (generationLayer_reveals hF hU c n)
    (fun s hs _ => by
      rw [generationBound_succ]
      obtain ⟨hl, hr⟩ := hs
      constructor <;> rw [abs_le] <;> constructor <;> linarith)
    (fun s hs => abs_le.2 hs)
    (generationLayer_reveals hF hU c (n + 1))
    (ae_of_all _ fun h => ⟨rfl, fun _ _ => rfl⟩) hC

theorem bounded_fresh (hF : S43.U6_1a) {U : Window}
    (hU : S43.BoundedDisk U) (c : ℝ) (n : ℕ) (E : Set (Fld U))
    (hE : MeasurableSet[P1013.generationPast U c n] E) (φ : Test U) :
    (∫ h in E, cis (h φ) ∂gffLaw U (fun _ => c)) =
      ∫ h in E, charGaussian (∫ z, layerMean U (generationLayer U c n h) z * φ z)
        (greenCov (points U \ (generationLayer U c n h).trace) φ φ)
          ∂gffLaw U (fun _ => c) := by
  obtain ⟨C, hC, he⟩ := past_le_recordSpace (bounded_recovery hF hU c) n E hE
  rw [setIntegral_congr_set he, setIntegral_congr_set he]
  exact (generationLayer_reveals hF hU c n).ident C hC φ

#print axioms bounded_fresh
end CriticalFK.P1078
