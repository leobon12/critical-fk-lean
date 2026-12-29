import CriticalFK.P1078Fill
import CriticalFK.P1078Record
import CriticalFK.P202Layers

/-! Generations and their entire earlier record from exterior filling inputs. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1078
open S10 P201 P203

theorem generation_facts (hFib : FibreStep) (hLim : StageLimit) (hGeom : FillGeometry)
    (hF : S43.U6_1a) {U : Window} (hU : IsDirichletDomain U) (c : ℝ) (n : ℕ) :
    IsRev U (gffLaw U (fun _ => c))
      (Icc (-generationBound c n) (generationBound c n)) (generationLayer U c n) ∧
    ∀ᵐ h ∂gffLaw U (fun _ => c), Bornology.IsBounded (generationLayer U c n h).trace := by
  letI := P202.prob_gff hU c
  have hu := P202.admissible_of_dirichlet hU
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  induction n with
  | zero =>
    have hm := hF.1.1 U hU c (2 * heightGap) (2 * heightGap) hg hg (by linarith)
    refine ⟨?_, ?_⟩
    · apply (tv_reveals hm).mono
      intro s hs
      have hc := abs_le.1 (le_refl |c|)
      rcases hs with rfl | rfl
      · change -(|c| + (0 + 1 : ℕ) * (2 * heightGap)) ≤ c - 2 * heightGap ∧
          c - 2 * heightGap ≤ |c| + (0 + 1 : ℕ) * (2 * heightGap)
        norm_num
        constructor <;> linarith
      · change -(|c| + (0 + 1 : ℕ) * (2 * heightGap)) ≤ c + 2 * heightGap ∧
          c + 2 * heightGap ≤ |c| + (0 + 1 : ℕ) * (2 * heightGap)
        norm_num
        constructor <;> linarith
    · exact ae_of_ae_map (measurable_id.prodMk hm.1).aemeasurable
        (P202.ae_bounded_trace hU hm.2)
  | succ n ih =>
    have hB := generationBound_nonneg c (n + 1)
    obtain ⟨hd, hc, hb⟩ := hGeom hF U hU c (generationBound c n)
      (Icc (-generationBound c n) (generationBound c n))
      (generationBound_nonneg c n) (fun s hs => abs_le.2 hs) measurableSet_Icc
      (generationLayer U c n) ih.1 ih.2
    have hstep := fill_general hFib hLim (B := generationBound c (n + 1)) hu hB
      (fun s (hs : s ∈ Icc (-generationBound c n) (generationBound c n)) =>
        (abs_le.2 hs).trans (by rw [generationBound_succ]; linarith))
      MeasurableSet.univ
      (P201.filler ⟨hF.1, hF.2.1⟩ U hg hg (by linarith))
      (fun V hV ℓ => hF.1.1 V hV ℓ _ _ hg hg (by linarith)) ih.1 hd hc
      (fun s hs _ => by
        rw [generationBound_succ]
        obtain ⟨hl, hr⟩ := hs
        constructor <;> rw [abs_le] <;> constructor <;> linarith)
    refine ⟨hstep.mono ?_, hb⟩
    rintro s (⟨_, hs⟩ | ⟨t, ht, _, rfl | rfl⟩)
    · exact (hs (mem_univ s)).elim
    · rw [generationBound_succ]
      obtain ⟨hl, hr⟩ := ht
      constructor <;> linarith
    · rw [generationBound_succ]
      obtain ⟨hl, hr⟩ := ht
      constructor <;> linarith

theorem generation_recovery (hFib : FibreStep) (hLim : StageLimit) (hGeom : FillGeometry)
    (hF : S43.U6_1a) {U : Window} (hU : IsDirichletDomain U) (c : ℝ) (n : ℕ)
    (C : Set Layer) (hC : MeasurableSet C) :
    ∃ D : Set Layer, MeasurableSet D ∧ ∀ᵐ h ∂gffLaw U (fun _ => c),
      generationLayer U c n h ∈ C ↔ generationLayer U c (n + 1) h ∈ D := by
  letI := P202.prob_gff hU c
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) gap_pos
  have hA := generation_facts hFib hLim hGeom hF hU c n
  have hL := generation_facts hFib hLim hGeom hF hU c (n + 1)
  obtain ⟨hd, hc, hb⟩ := hGeom hF U hU c (generationBound c n)
    (Icc (-generationBound c n) (generationBound c n))
    (generationBound_nonneg c n) (fun s hs => abs_le.2 hs) measurableSet_Icc
    (generationLayer U c n) hA.1 hA.2
  apply past_general hFib hLim (B := generationBound c (n + 1))
    (S := Icc (-generationBound c n) (generationBound c n))
    (S1 := Icc (-generationBound c (n + 1)) (generationBound c (n + 1)))
    (Sel := univ) (H := HH (2 * heightGap) (2 * heightGap))
    (P202.admissible_of_dirichlet hU) (generationBound_nonneg c (n + 1))
    (fun s hs => (abs_le.2 hs).trans (by rw [generationBound_succ]; linarith))
    MeasurableSet.univ (filler ⟨hF.1, hF.2.1⟩ U hg hg (by linarith))
    (fun V hV ℓ => hF.1.1 V hV ℓ _ _ hg hg (by linarith)) hA.1 hd hc
    (fun s hs _ => by
      rw [generationBound_succ]
      obtain ⟨hl, hr⟩ := hs
      constructor <;> rw [abs_le] <;> constructor <;> linarith)
    (fun s hs => abs_le.2 hs) hL.1
    (ae_of_all _ fun h => ⟨rfl, fun _ _ => rfl⟩) hC

theorem Gap4_from_interfaces (hFib : FibreStep) (hLim : StageLimit) (hGeom : FillGeometry) :
    P1013.Gap4 := by
  intro hF
  exact fresh_of_recovery
    (fun U hU c n => (generation_facts hFib hLim hGeom hF hU c n).1)
    (fun U hU c n C hC => generation_recovery hFib hLim hGeom hF hU c n C hC)

end CriticalFK.P1078
