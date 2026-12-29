import CriticalFK.P2046Spot

/-! P2128: corrected order of the sides of a piece. The word of the central ring can begin with inner letters. The raw block (`actualChunkRuns`) shows only the length of its first run, that is all
inner letters up to the second outer one, and not how many of them stand BEFORE the first outer letter. So the first outer base of a central slice gets the place 0, the inner ones of its run follow.
`rawSides` is the text for `P1856Defs.lean`; the other lemmas are what the finished users need. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P2128
open I01

/-- Sides of a slice of the central ring: first the outer base at which it begins, then all others in the order of the ring. -/
def headSides {x : PalmSample} (p : MosaicPiece x) : List (S03.TutteSide (ST1.representative x.2.1.1.1)) :=
  let r := p.panel
  let I := (List.finRange r.length).filter fun i => p.outerStart ≤ r.baseIndex i ∧ r.baseIndex i < p.outerStop
  let q := fun i => decide (r.outerBase i = true ∧ r.baseIndex i = p.outerStart)
  ((I.filter q ++ I.filter fun i => !q i).filterMap r.flag).map Sum.inl

/-- Sides of a piece in the order of the RAW BLOCK: a terminal disk is rooted at its active slot, a slice of the central ring begins with its first outer base. -/
def rawSides {x : PalmSample} (p : MosaicPiece x) : List (S03.TutteSide (ST1.representative x.2.1.1.1)) :=
  match p.request with
  | .terminal _ _ => (p.terminalCell.map (·.sides)).getD []
  | .central _ _ => headSides p
  | _ => p.sides

theorem head_perm {x : PalmSample} {p : MosaicPiece x} {t u} (h : p.request = .central t u) : (headSides p).Perm p.sides := by
  have h1 : p.sides = p.panel.sides p.outerStart p.outerStop := by simp only [MosaicPiece.sides, h]
  rw [h1]
  exact ((List.filter_append_perm _ _).filterMap _).map _

/-- For `P2138.side_cell` and `P2045.mid_piece`. -/
theorem raw_central {x : PalmSample} {p : MosaicPiece x} {t u} (h : p.request = .central t u) : (rawSides p).Perm (p.panel.sides p.outerStart p.outerStop) := by
  have h1 : p.sides = p.panel.sides p.outerStart p.outerStop := by simp only [MosaicPiece.sides, h]
  have h2 : rawSides p = headSides p := by simp only [rawSides, h]
  rw [h2, ← h1]; exact head_perm h

/-- The text of `P1856Defs` is this one now. -/
theorem raw_same {x : PalmSample} (p : MosaicPiece x) : rawSides p = P1856.rawSides p := rfl

/-- Nothing changes for the other pieces. -/
theorem raw_old {x : PalmSample} {p : MosaicPiece x} (_h : ∀ t u, p.request ≠ .central t u) : rawSides p = P1856.rawSides p := rfl

/-- For `P2046.flag_reads`. -/
theorem rawSides_toBase (x : PalmSample) (p : MosaicPiece x) : rawSides (P536.toBase x p) = rawSides p := by
  have hp := P536.panel_toBase x p (P536.freshBit x p)
  have h0 := P2046.rawSides_toBase x p
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | central _ _ =>
    exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) =>
      let I := (List.finRange r.length).filter fun k => i ≤ r.baseIndex k ∧ r.baseIndex k < j
      let q := fun k => decide (r.outerBase k = true ∧ r.baseIndex k = i)
      ((I.filter q ++ I.filter fun k => !q k).filterMap r.flag).map (Sum.inl (β := S03.TutteTriangle (ST1.representative x.2.1.1.1)))) hp
  | _ => exact h0
end CriticalFK.P2128
#print axioms CriticalFK.P2128.rawSides_toBase
#print axioms CriticalFK.P2128.raw_old
