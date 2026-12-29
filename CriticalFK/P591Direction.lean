import CriticalFK.I01DefsTreeCharts

/-! The direction bit of a stopped caller, and the repaired cut. `I01.terminalEntry` sets the bit `positive` of a stopped caller to false: the loop
outside of its active slot is a loop at the tip. The primed names here are the installed texts. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal NNReal
namespace CriticalFK.P591
open I01

/-- The entry of a stopped caller has no sign and no direction bit. -/
theorem terminalEntry_direction (x : PalmSample) (p : MosaicPiece x)
    (c : FanCaller (ST1.representative x.2.1.1.1)) (D : EmbeddedDisk (ST1.representative x.2.1.1.1))
    (hc : mosaicCaller x p.request.address = some c) (hD : p.terminalCell = some D)
    (h : ¬(p.last = 0 ∧ c.fresh = true)) :
    ∃ d, terminalEntry x p = some d ∧ d.fresh = false ∧ d.disk = D ∧
      d.positive = false ∧ callerDirection x.2.1 d = false := by
  refine ⟨⟨D,c.poolKey,c.originalRim,c.eligible.filter (· ∈ D.boundary),0,false,false⟩,?_,
    rfl,rfl,rfl,by simp [callerDirection]⟩
  simp [terminalEntry,hc,hD,h]

/-- The same bits stand in the mode of the entry; `cutSign` adds the sign of the caller in `finiteChartCut`. -/
theorem terminalEntry_mode (x : PalmSample) (p : MosaicPiece x)
    (c : FanCaller (ST1.representative x.2.1.1.1)) (D : EmbeddedDisk (ST1.representative x.2.1.1.1))
    (hc : mosaicCaller x p.request.address = some c) (hD : p.terminalCell = some D)
    (h : ¬(p.last = 0 ∧ c.fresh = true)) :
    ((terminalEntry x p).map (callerMode x.2.1)).map (fun e => (e.1,e.2.1)) =
      some (false,(false,false)) := by
  obtain ⟨d,hd,hf,_,hpos,hdir⟩ := terminalEntry_direction x p c D hc hD h
  simp [hd,callerMode,hf,callerNode,hdir,hpos]

/-! Repaired text (for `terminalEntry` and `finiteChartCut` in `I01DefsChartCuts`). -/

/-- A stop inside a route is not surrounded by one loop, exactly as in `terminalCaller`. -/
def terminalEntry' (x : PalmSample) (p : MosaicPiece x) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let c ← mosaicCaller x p.request.address
  let D ← p.terminalCell
  if p.last = 0 ∧ c.fresh = true then some c else
    some ⟨D, c.poolKey, c.originalRim, c.eligible.filter (· ∈ D.boundary), 0, false, false⟩

/-- Sign and direction at its birth of the caller which a terminal stops. -/
def terminalSign (x : PalmSample) (p : MosaicPiece x) : Option (Bool × Bool) :=
  match p.request with
  | .terminal _ _ => (mosaicCaller x p.request.address).map
      fun c => (c.positive,callerDirection x.2.1 c)
  | _ => none

/-- The signs of the entries which are terminals, with the indices of `cutEntry`. -/
def cutSign (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Option (Fin c.blocks) → ℕ → Option (Bool × Bool)
  | some b, i =>
    if (blockDisks (actualBlockAtom c b x P m)).length ≤ i then none else
      let d := blockDiskAt (actualBlockAtom c b x P m) i
      if d.2.1 then none else do
        let t ← (compiledLayout c b).terminals[d.2.2.1]?
        let p ← (finiteMosaicPieces x P c.key.requests m)[t]?
        terminalSign x p
  | none, i =>
    if (∃ g ∈ c.groups, i.unpair.1 ∈ g) ∨ i.unpair.2 ≠ 0 then none else do
      let p ← (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?
      terminalSign x p

/-- The mode of an entry; only the two sign bits of a terminal are changed. -/
def signedMode (s : Option (Bool × Bool)) (e : EntryMode) : EntryMode := (e.1,s.getD e.2.1,e.2.2)

/-- After the repair the entry of a stopped caller has no direction bit. -/
theorem terminalEntry'_direction (x : PalmSample) (p : MosaicPiece x)
    (c : FanCaller (ST1.representative x.2.1.1.1)) (D : EmbeddedDisk (ST1.representative x.2.1.1.1))
    (hc : mosaicCaller x p.request.address = some c) (hD : p.terminalCell = some D)
    (h : ¬(p.last = 0 ∧ c.fresh = true)) :
    ∃ d, terminalEntry' x p = some d ∧ d.positive = false ∧ callerDirection x.2.1 d = false := by
  refine ⟨⟨D,c.poolKey,c.originalRim,c.eligible.filter (· ∈ D.boundary),0,false,false⟩,?_,rfl,by
    simp [callerDirection]⟩
  simp [terminalEntry',hc,hD,h]

end CriticalFK.P591
#print axioms CriticalFK.P591.terminalEntry_direction
#print axioms CriticalFK.P591.terminalEntry_mode
#print axioms CriticalFK.P591.terminalEntry'_direction
