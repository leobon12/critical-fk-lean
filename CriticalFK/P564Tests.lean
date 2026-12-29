import CriticalFK.I01StatementsActualDensity

/-! P564, tests of `I01.U7_4_nuisance_actual`.
1. The scales of a raw key do not read the chunk discrepancies.
2. `MosaicPiece.Separate` and `NoTerminalReuse` allow a terminal inside of a terminal. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P564
open I01

/-- Two keys which differ only in the discrepancies of the nuisance chunks have the same
scales, however large the difference is. -/
theorem keyScales_blind (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c)
    (e e' : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts)
    (w : Fin c.key.schema.sweeps → List S08.RawMove) :
    keyScales c P (a,(e,Y,w)) = keyScales c P (a,(e',Y,w)) := rfl

/-- Two terminals at different addresses are always separate, also when the second
address is a descendant of the first. -/
theorem separate_nested {x : PalmSample} (p q : MosaicPiece x) (a b : S12.Address)
    (t u : MosaicTime) (hp : p.request = .terminal a t) (hq : q.request = .terminal b u)
    (h : a ≠ b) : p.Separate q := by
  simpa [MosaicPiece.Separate, hp, hq] using h

end CriticalFK.P564
