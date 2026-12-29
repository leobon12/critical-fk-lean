import CriticalFK.P588
import CriticalFK.P554
import CriticalFK.P572
import CriticalFK.I01TopActual11

/-! P588, part 2: the three statements of the end of Section 11.6 (pp.209--210).
The script of `AddressCount_actual_of` has two branches: the first is for the statement with
the hypothesis `CriticalExponent ξ`, the second for the
text before that change. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P588

/-- p.210: an event of lifted probability at least 1/2 whose mass is at most the largest value
of (11.21). -/
theorem AddressCount_actual_of (hL : CriticalFK.I01.L11_1_actual)
    (hR : CriticalFK.I01.RetainedProbability_actual) (hD : CriticalFK.I01.CodeDomination_actual)
    (hE : CriticalFK.I01.E11_21_actual) : CriticalFK.I01.AddressCount_actual := by
  obtain ⟨C, c₀, hC, hc, hL⟩ := hL
  first
  | intro ξ e buffers B Cb aPlus bMinus he hξ hb hB hCb h1 h2 h3
    obtain ⟨Cabs, hCabs, h⟩ := core hR hD hE hC hc ξ e buffers B Cb aPlus bMinus he hb hB hCb
      h1 h2 h3
    refine ⟨Cabs, hCabs, fun d hd ε' hε' => ?_⟩
    obtain ⟨R, hR2, h⟩ := h d hd ε' hε'
    exact ⟨R, hR2, fun s interval hs hf => h s interval hs hf (hL _ buffers s interval hb hs hf hξ)⟩
  | intro ξ e buffers B Cb aPlus bMinus he hb hB hCb h1 h2 h3
    obtain ⟨Cabs, hCabs, h⟩ := core hR hD hE hC hc ξ e buffers B Cb aPlus bMinus he hb hB hCb
      h1 h2 h3
    refine ⟨Cabs, hCabs, fun d hd ε' hε' => ?_⟩
    obtain ⟨R, hR2, h⟩ := h d hd ε' hε'
    exact ⟨R, hR2, fun s interval hs hf => h s interval hs hf (hL _ buffers s interval hb hs hf)⟩

/-- P11.13 as a contradiction; `E11_19_helpers` is proved (P572). -/
theorem NoPersistentFailure_of (hA : CriticalFK.I01.AddressCount_actual) :
    CriticalFK.I01.NoPersistentFailure :=
  I01.NoPersistentFailure_of hA P572.E11_19_helpers_of

/-- P10.9 and P11.13 for exponents with `StartClose`; `PersistentFailureExtraction` is
proved (P554). -/
theorem BadTimeBound_close_of (hn : CriticalFK.I01.NoPersistentFailure) :
    CriticalFK.I01.BadTimeBound_close :=
  I01.BadTimeBound_close_of P554.PersistentFailureExtraction_of hn

end CriticalFK.P588
