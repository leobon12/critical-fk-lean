import CriticalFK.P1300Marks
import CriticalFK.P1402Links

/-! P1300, PLAN for `P563.Gap4`, common with the plan of `P1299.Gap1` (K32). The likelihood of the raw key
rests on the seven pieces `P1402.Gap1` to `P1402.Gap7` (`P1402Plan.lean`; the last one is used for `P1299.Gap1`
only) and on the uniform tail, for which P1403 uses the pieces of `P1302Plan.lean`. The earlier pieces
`Gap1` to `Gap6` of this file are left out: they are superseded, and the first and the third of them were
false for the size-biased first run (`P1402Bias.lean`). Only the fresh tapes `Gap7` stay here. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1300
open I01

/-- FRESH TAPES GIVEN THE KEY. Changing the seeds of `P1118.listIndex` (injective by the new clause of
`Separable`) changes neither the chart nor the key: with the corrected readers no seed of a retained disk is
read, because pieces own disjoint darts and a fresh disk is read from its own root. Then resample: `P1302.fresh`,
`P1302.resample`. The error is the mass where the names of two births agree. Compare `P1115Congr.lean`
(`Agree`, `admissible_congr`) for the congruence; `P564.Gap3` is the conditional form with the old
readers. -/
def Gap7 : Prop := FreshKeysAt At.fixed

/-- The corrected readers stand in `I01`. -/
theorem installed : At.fixed = At.now := by
  have h₁ : @P1300.inputs = @MosaicPiece.inputs := by
    funext x p
    cases hr : p.request <;> simp only [P1300.inputs, MosaicPiece.inputs, FreshStart, hr] <;> rfl
  have h₂ : @P1300.ownedDarts = @MosaicPiece.ownedDarts := by
    funext x p
    cases hr : p.request <;> simp only [P1300.ownedDarts, MosaicPiece.ownedDarts, hr]
  unfold At.now
  rw [← h₁, ← h₂]
  rfl

theorem fresh_of (h7 : Gap7) : FreshKeys := by
  have h : FreshKeysAt At.now := by rw [← installed]; exact h7
  exact fresh_now ▸ h

/-- With the tail `P1299.Gap2` as one named piece. -/
theorem Gap4_of_tail (hB : I01.BlockReadoutBorel) (h1 : P1402.Gap1) (h2 : P1402.Gap2)
    (h3 : P1402.Gap3) (h4 : P1402.Gap4) (h5 : P1402.Gap5) (h6 : P1402.Gap6) (hT : P1299.Gap2)
    (h7 : Gap7) : P563.Gap4 :=
  Gap4_of_keys hB (P1402.KeyLikelihood_of hB h1 h2 h3 h4 h5 h6 hT) (fresh_of h7)

/-- THE PLAN. -/
theorem Gap4_final_plan (hB : I01.BlockReadoutBorel) (h1 : P1402.Gap1) (h2 : P1402.Gap2)
    (h3 : P1402.Gap3) (h4 : P1402.Gap4) (h5 : P1402.Gap5) (h6 : P1402.Gap6) (h7 : Gap7)
    (k1 : P1302.Gap1) (k2 : P1302.Gap2) (k3 : P1302.Gap3) (k4 : P1302.Gap4) (k5 : P1302.Gap5)
    (k6 : P1302.Gap6) : P563.Gap4 :=
  Gap4_of_tail hB h1 h2 h3 h4 h5 h6 (P1403.Gap2_of_gaps k1 k2 k3 k4 k5 k6) h7

#print axioms Gap4_final_plan

end CriticalFK.P1300
