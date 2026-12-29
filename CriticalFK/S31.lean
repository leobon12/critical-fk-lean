import CriticalFK.S31StatementsBrownian
import CriticalFK.S31StatementsCircles
import CriticalFK.S31StatementsLimits
import CriticalFK.S01StatementsLocal

/-! Short logical assembly. The named analytic obligations remain propositions;
these theorems prove exactly what follows once their proofs are supplied. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S31

theorem diskCandidate_of (hE : E1_Existence) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    DiskCandidate z r (diskChaos z r) := by
  have h := hE z r hr
  simpa only [diskChaos, dif_pos h] using h.choose_spec

/-- E2.1 assembly, including its extra whole-plane reference clause.
from: E1_Existence, F1_NoAtoms, F3_FullSupport, R0_ReferenceSelection,
R0_SelectorIdentification, R1_SignedRadius. -/
theorem E2_1_of (hE : E1_Existence) (hN : F1_NoAtoms) (hF : F3_FullSupport)
    (hR : R0_ReferenceSelection) (hS : R0_SelectorIdentification)
    (hT : R1_SignedRadius) : S01.E2_1 := by
  refine ⟨hR, ?_⟩
  intro z r hr
  obtain ⟨hMeas, hEq⟩ := hS z r hr
  obtain ⟨hNear, hRad⟩ := hT z r hr
  have hLocal := (diskCandidate_of hE z r hr).2.1
  refine ⟨hMeas, ?_, ?_, ?_⟩
  · filter_upwards [hLocal, hN z r hr, hF z r hr, hEq] with h hl hn hf he
    rw [← he]
    exact ⟨hl, hn, hf⟩
  · intro f hf
    obtain ⟨hm, hl, ht⟩ := hNear f hf
    have he : (fun h => ∫ x, f x ∂diskChaos z r h) =ᵐ[S01.diskLaw z r]
        (fun h => ∫ x, f x ∂S01.criticalChaos h) := by
      filter_upwards [hEq] with h hh
      rw [hh]
    exact ⟨hm, hl.congr he, ht.congr_right he⟩
  · intro f hf
    obtain ⟨hm, hi, ht, _, _⟩ := hRad f hf
    refine ⟨hm, hi, ht.congr_right ?_⟩
    filter_upwards [hEq] with h hh
    rw [hh]

/-- SH and zero assembly: AE selector identification is enough for these limits.
from: R0_SelectorIdentification, R1_SignedRadius. -/
theorem U2_1_SHZero_of (hS : R0_SelectorIdentification) (hT : R1_SignedRadius) :
    S01.U2_1_SHZero := by
  intro z r hr f hf
  obtain ⟨_, _, _, hSH, hZero⟩ := (hT z r hr).2 f hf
  refine ⟨hSH.congr_right ?_, hZero⟩
  filter_upwards [(hS z r hr).2] with h hh
  rw [hh]

end CriticalFK.S31
