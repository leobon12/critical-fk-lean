import CriticalFK.S03StatementsAnalytic
import CriticalFK.P76PVChange

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76
open S03

theorem isResolvent_hilbert {x : ℝ} {C : Cut} (h : IsResolvent x C) :
    HilbertData (cutA x C) (cutB x C) (c x) (cutDensity x C) ∧
      F03.densityMass (cutA x C) (cutB x C) (cutDensity x C) = 1 ∧
      (∀ t ∈ Ioo (cutA x C) (cutB x C), 0 < cutDensity x C t) ∧
      ∀ p : ℕ, F p x = ∫ t in cutA x C..cutB x C,
        (c x-sqrt t)^p * cutDensity x C t / (2*sqrt t) := by
  rcases h with ⟨hl, hr, _, _, hbc, hc, hd, hzl, hzr, hpos, hm, hmom, hPV⟩
  have hab : C.left < C.right := hl.trans_lt hr
  have hca : 0 ≤ c x-C.left := by linarith
  have hcb : 0 ≤ c x-C.right := by linarith
  have horder := square_coordinate_order hab hbc
  refine ⟨⟨horder.1, horder.2, transformed_continuous hab.le hbc hc,
    transformed_contDiff hab hbc hd, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [cutDensity, cutA, alpha, sqrt_sq hcb, sub_sub_cancel] using hzr
  · simpa only [cutDensity, cutB, beta, sqrt_sq hca, sub_sub_cancel] using hzl
  · exact resolvent_hilbert hab hbc hc hPV
  · exact (integral_sqrt_coordinate hab.le hbc hc).symm.trans hm
  · intro t ht
    exact hpos _ (sqrt_coordinate_mem_open hab hbc ht)
  · intro p
    exact (hmom p).trans (integral_sqrt_coordinate hab.le hbc
      ((continuousOn_id.pow p).mul hc))

/-- U3.hilbertSetup, with only its named predecessor as a hypothesis. -/
theorem U3_hilbertSetup_of (h : CriticalFK.S03.U3_resolvent) :
    CriticalFK.S03.U3_hilbertSetup := by
  intro x hx hxX
  exact isResolvent_hilbert (h x hx hxX)

theorem spectralCut_isResolvent_of_exists {x : ℝ} (h : ∃ C, IsResolvent x C) :
    IsResolvent x (spectralCut x) := by
  simpa only [spectralCut, dite_eq_left h] using h.choose_spec

end CriticalFK.P76
