import CriticalFK.P384
import CriticalFK.F14TutteBridge
import CriticalFK.S19StatementsAssembly

/-! P386: uniform domination of the stopped word, from the likelihood of F14. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P386
open F14 S19

theorem raw_prod (w : Word) :
    (w.map rawAtom).prod = ENNReal.ofReal (rawWeight markedRawWeight w) := by
  induction w with
  | nil => simp [rawWeight]
  | cons a w ih =>
    have h : rawWeight markedRawWeight (a :: w) =
        markedRawWeight a * rawWeight markedRawWeight w := by simp [rawWeight]
    rw [List.map_cons, List.prod_cons, ih, h, ENNReal.ofReal_mul (markedRawWeight_nonneg a),
      rawAtom, P384.marked_eq]

theorem StoppedDomination_of : CriticalFK.S19.StoppedDomination := by
  obtain ⟨C, hC, p₀, hp₀, h⟩ := F14.stopped_word_domination
  refine ⟨C, hC, p₀, fun p hp w => ?_⟩
  have hp0 : 0 < p := by omega
  unfold rawStoppedAtom
  split_ifs with hw
  · rw [P384.word_eq p hp0, raw_prod, ← ENNReal.ofReal_mul hC.le]
    exact h p hp w
  · rw [P384.word_eq p hp0, segmentWordMass_invalid p hp0 w
      (fun hs => hw ⟨hp0, segmentBudget_pos p, hs⟩)]
    exact zero_le

end CriticalFK.P386
