import CriticalFK.P1404Pieces
import CriticalFK.P1404Stable

/-! P1982: `P1404.Soft` with one more case: a disk which is kept whole and inherits its list, with another target. Its frame differs, and only
its interfaces show this. The lemmas of `P1404Soft` and `P1404Raw`, word for word, but for the interfaces consumed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1982
open I01 P564 P1115
open P1404 (Soft isFresh diskOf rel_pairwise rel_mem rel_mem')

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M}

inductive Rel : MosaicPiece (tapeAt M t u) → MosaicPiece (tapeAt M t v) → Prop where
  | soft {p p'} (h : Soft p p') : Rel p p'
  | loose (a) (z z' : PeelState (ST1.representative M)) (hz : z'.disk = z.disk) (ha : z'.frame.active = z.frame.active)
      (h : isFresh (tapeAt M t v) a = isFresh (tapeAt M t u) a) :
      Rel ⟨.terminal a .start, 0, 0, some z, some z, [], 0, 0⟩ ⟨.terminal a .start, 0, 0, some z', some z', [], 0, 0⟩

namespace Rel
variable {p q : MosaicPiece (tapeAt M t u)} {p' q' : MosaicPiece (tapeAt M t v)}

theorem request (h : Rel p p') : p'.request = p.request := by cases h with | soft h => exact h.request | loose => rfl
theorem first (h : Rel p p') : p'.first = p.first := by cases h with | soft h => exact h.first | loose => rfl
theorem last (h : Rel p p') : p'.last = p.last := by cases h with | soft h => exact h.last | loose => rfl
theorem events (h : Rel p p') : p'.events = p.events := by cases h with | soft h => exact h.events | loose => rfl
theorem outerStart (h : Rel p p') : p'.outerStart = p.outerStart := by cases h with | soft h => exact h.outerStart | loose => rfl
theorem outerStop (h : Rel p p') : p'.outerStop = p.outerStop := by cases h with | soft h => exact h.outerStop | loose => rfl
theorem before (h : Rel p p') : diskOf p'.before = diskOf p.before := by
  cases h with | soft h => exact h.before | loose a z z' hz => exact congrArg some hz
theorem after (h : Rel p p') : diskOf p'.after = diskOf p.after := by
  cases h with | soft h => exact h.after | loose a z z' hz => exact congrArg some hz
theorem outerCount (h : Rel p p') : p'.outerCount = p.outerCount := by cases h with | soft h => exact h.outerCount | loose => rfl

theorem cell (h : Rel p p') : p'.cell = p.cell := by
  cases h with | soft h => exact h.cell | loose a z z' hz => exact congrArg EmbeddedDisk.cell hz
theorem owned (h : Rel p p') : p'.ownedDarts = p.ownedDarts := by
  cases h with
  | soft h => exact h.owned
  | loose a z z' hz => exact congrArg (fun D : EmbeddedDisk (ST1.representative M) => Set.range D.dart) hz

theorem separate (h : Rel p p') (h' : Rel q q') (hs : p.Separate q) : p'.Separate q' := by
  obtain ⟨r,a,b,z,w,l,i,j⟩ := p
  obtain ⟨r',a',b',z',w',l',i',j'⟩ := q
  obtain ⟨s,c,d,y,x,g,f,e⟩ := p'
  obtain ⟨s',c',d',y',x',g',f',e'⟩ := q'
  obtain rfl : s = r := h.request
  obtain rfl : s' = r' := h'.request
  obtain rfl : c = a := h.first
  obtain rfl : c' = a' := h'.first
  obtain rfl : d = b := h.last
  obtain rfl : d' = b' := h'.last
  obtain rfl : f = i := h.outerStart
  obtain rfl : f' = i' := h'.outerStart
  obtain rfl : e = j := h.outerStop
  obtain rfl : e' = j' := h'.outerStop
  cases s <;> cases s' <;> exact hs

theorem apart (h : Rel p p') (h' : Rel q q') (hs : p.Apart q) : p'.Apart q' := by
  unfold MosaicPiece.Apart
  rw [h.cell, h'.cell]
  exact hs

theorem outputs (h : Rel p p') : p'.outputs = p.outputs := by cases h with | soft h => exact h.outputs | loose => rfl

theorem terminalCell (h : Rel p p') : p'.terminalCell = p.terminalCell := by
  cases h with
  | soft h => exact h.terminalCell
  | loose a z z' hz ha h =>
    refine congrArg some ?_
    refine (congrArg (fun b : Bool => if 0 = 0 ∧ b = true then z'.disk else z'.pointedDisk) h).trans ?_
    have : z'.pointedDisk = z.pointedDisk := by unfold PeelState.pointedDisk; rw [hz, ha]
    rw [this, hz]; rfl

theorem panel (h : Rel p p') : p.request.isChunk = true → p'.panel = p.panel := by
  intro hc
  cases h with | soft h => exact h.panel hc | loose => cases hc

theorem innerCount (h : Rel p p') : p'.innerCount = p.innerCount := by cases h with | soft h => exact h.innerCount | loose => rfl

theorem sweep (h : Rel p p') (hs : p.request.isSweep = true) : p' = conv u v p := by
  cases h with | soft h => exact h.sweep hs | loose => cases hs

theorem instruction (h : Rel p p') {P : ℝ} {m : MosaicMarks} (i : ℕ)
    (hs : ∀ a, p.request = .fresh a → ∃ c, mosaicCaller (tapeAt M t u) a = some c ∧ mosaicCaller (tapeAt M t v) a = some c ∧
      sourceSeed v.2 c.disk.key = sourceSeed u.2 c.disk.key) : p'.instruction P m i = p.instruction P m i := by
  cases h with | soft h => exact h.instruction i hs | loose => rfl

theorem valid (h : Rel p p') {P : ℝ} {qs : MosaicRequests} {m : MosaicMarks}
    (ht : ∀ s, ValidTime (tapeAt M t u) P qs m p.request.address s → ValidTime (tapeAt M t v) P qs m p.request.address s)
    (hs : ∀ a, p.request = .fresh a → ∀ c, mosaicCaller (tapeAt M t u) a = some c → mosaicCaller (tapeAt M t v) a = some c ∧
      sourceSeed v.2 c.disk.key = sourceSeed u.2 c.disk.key)
    (hv : p.Valid P qs m) : p'.Valid P qs m := by
  cases h with
  | soft h => exact h.valid ht hs hv
  | loose a z z' hz ha h => exact ⟨hv.1, rfl, rfl, ht _ hv.2.2.2.1, hv.2.2.2.2⟩

end Rel

structure Same (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (u v : Tape M) (t : ST1.Flag (ST4.size k)) : Prop where
  pieces : List.Forall₂ Rel (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) (finiteMosaicPieces (tapeAt M t v) P c.key.requests m)
  marks : ∀ i, birthValue c (tapeAt M t v) i = birthValue c (tapeAt M t u) i

section
variable {l : List (MosaicPiece (tapeAt M t u))} {l' : List (MosaicPiece (tapeAt M t v))} (h : List.Forall₂ Rel l l')
include h

theorem rel_sweep (j : ℕ) : pieceWithSweep l' j = (pieceWithSweep l j).map (conv u v) := by
  have h1 : List.Forall₂ Rel (l.filter fun p => p.request.isSweep) (l'.filter fun p => p.request.isSweep) :=
    List.rel_filter (fun p p' hp => by dsimp only; rw [hp.request]) h
  unfold pieceWithSweep
  rcases P1404.rel_get h1 j with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
  · rw [h2, h3]; rfl
  · rw [h2, h3]
    exact congrArg some (h4.sweep (List.mem_filter.1 (List.mem_of_getElem? h2)).2)

theorem rel_chunk {B : Type} (F : MosaicPiece (tapeAt M t u) → B) (F' : MosaicPiece (tapeAt M t v) → B)
    (hF : ∀ p p', Rel p p' → p.request.isChunk = true → F' p' = F p) (j : ℕ) :
    (pieceWithChunk l' j).map F' = (pieceWithChunk l j).map F := by
  have h1 : List.Forall₂ Rel (l.filter fun p => p.request.isChunk) (l'.filter fun p => p.request.isChunk) :=
    List.rel_filter (fun p p' hp => by dsimp only; rw [hp.request]) h
  unfold pieceWithChunk
  rcases P1404.rel_get h1 j with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
  · rw [h2, h3]; rfl
  · rw [h2, h3]
    exact congrArg some (hF p p' h4 (List.mem_filter.1 (List.mem_of_getElem? h2)).2)

theorem rel_map {B : Type} (F : MosaicPiece (tapeAt M t u) → B) (F' : MosaicPiece (tapeAt M t v) → B)
    (hF : ∀ p p', Rel p p' → F' p' = F p) (j : ℕ) : (l'[j]?).map F' = (l[j]?).map F := by
  rcases P1404.rel_get h j with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
  · rw [h2, h3]; rfl
  · rw [h2, h3]; exact congrArg some (hF p p' h4)

end

section
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} (h : Same c P m u v t)
include h

theorem word_same (i : ℕ) : actualSweep (tapeAt M t v) P c.key.requests m i = actualSweep (tapeAt M t u) P c.key.requests m i := by
  unfold actualSweep
  rw [rel_sweep h.pieces]
  cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i <;> rfl

theorem outer_same (i : ℕ) :
    ((pieceWithChunk (finiteMosaicPieces (tapeAt M t v) P c.key.requests m) i).map (·.outerCount)).getD 0 =
    ((pieceWithChunk (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i).map (·.outerCount)).getD 0 :=
  congrArg (·.getD 0) (rel_chunk h.pieces _ _ (fun _ _ hp _ => hp.outerCount) i)

theorem runs_same (i : ℕ) : actualChunkRuns (tapeAt M t v) P c.key.requests m i = actualChunkRuns (tapeAt M t u) P c.key.requests m i := by
  have key : ∀ w : Tape M, actualChunkRuns (tapeAt M t w) P c.key.requests m i =
      ((pieceWithChunk (finiteMosaicPieces (tapeAt M t w) P c.key.requests m) i).map fun p => (List.range p.outerCount).map fun k =>
        ((List.finRange p.panel.length).filter (fun j => p.panel.baseIndex j = p.outerStart+k)).length - 1).getD [] := by
    intro w
    unfold actualChunkRuns
    cases pieceWithChunk (finiteMosaicPieces (tapeAt M t w) P c.key.requests m) i <;> rfl
  rw [key, key]
  let F : ∀ w : Tape M, MosaicPiece (tapeAt M t w) → List ℕ := fun _ p => (List.range p.outerCount).map fun k =>
    ((List.finRange p.panel.length).filter (fun j => p.panel.baseIndex j = p.outerStart+k)).length - 1
  refine congrArg (·.getD []) (rel_chunk h.pieces (F u) (F v) (fun p p' hp hc => ?_) i)
  simp only [F]
  rw [hp.outerCount, hp.outerStart]
  exact congrArg (fun r : RingPanel (ST1.representative M) => (List.range p.outerCount).map fun k =>
    ((List.finRange r.length).filter (fun j => r.baseIndex j = p.outerStart+k)).length - 1) (hp.panel hc)

theorem e_same : (chartCoordinates c.key (tapeAt M t v) P m).e = (chartCoordinates c.key (tapeAt M t u) P m).e := by
  funext i
  exact congrArg₂ (fun a b : ℤ => a - b)
    (congrArg (·.getD 0) (rel_chunk h.pieces (fun p => (p.innerCount : ℤ)) (fun p => (p.innerCount : ℤ))
      (fun _ _ hp _ => congrArg Nat.cast hp.innerCount) i.val))
    (congrArg (·.getD 0) (rel_chunk h.pieces (fun p => (p.outerCount : ℤ)) (fun p => (p.outerCount : ℤ))
      (fun _ _ hp _ => congrArg Nat.cast hp.outerCount) i.val))

theorem y_same : (chartCoordinates c.key (tapeAt M t v) P m).Y = (chartCoordinates c.key (tapeAt M t u) P m).Y := by
  funext i
  have hb := h.marks i
  simp only [birthValue] at hb
  simp only [chartCoordinates]
  split
  · rename_i birth j hq
    rw [hq] at hb
    exact hb
  · rename_i a hq
    cases ha : c.key.schema.first[i] with
    | freshMark birth j => exact absurd ha (hq birth j)
    | outer j =>
      exact congrArg (·.getD 0) (rel_chunk h.pieces (fun p => (p.outerCount : ℤ)) (fun p => (p.outerCount : ℤ))
        (fun _ _ hp _ => congrArg Nat.cast hp.outerCount) j)
    | bridge j =>
      have he := rel_map h.pieces (fun p => p.events) (fun p => p.events) (fun _ _ hp => hp.events) j
      have key : ∀ w : Tape M, mosaicFirstValue (tapeAt M t w) P c.key.requests m (.bridge j) =
          match ((((finiteMosaicPieces (tapeAt M t w) P c.key.requests m)[j]?).map (·.events)).bind (·.head?)).map (·.step) with
          | some (F14.Step.bridge _ k) => (k : ℤ)
          | _ => 0 := by
        intro w
        simp only [mosaicFirstValue]
        cases (finiteMosaicPieces (tapeAt M t w) P c.key.requests m)[j]? <;> rfl
      refine (key v).trans (Eq.trans ?_ (key u).symm)
      exact congrArg (fun o : Option (List (PeelEvent (ST1.representative M))) =>
        match (o.bind (·.head?)).map (·.step) with
          | some (F14.Step.bridge _ k) => (k : ℤ)
          | _ => 0) he
    | sweepLeft j | sweepRight j =>
      simp only [mosaicFirstValue, rel_sweep h.pieces]
      cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) j <;> rfl

theorem disk_same (i : ℕ) :
    (((finiteMosaicPieces (tapeAt M t v) P c.key.requests m)[i]?).bind (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩ =
    (((finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[i]?).bind (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩ := by
  rcases P1404.rel_get h.pieces i with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
  · rw [h2, h3]; rfl
  · rw [h2, h3]
    exact congrArg (fun o : Option (EmbeddedDisk (ST1.representative M)) => (o.map (·.filling)).getD ⟨0,S03.pointDisk⟩) h4.terminalCell

theorem atom_same (b : Fin c.blocks) : actualBlockAtom c b (tapeAt M t v) P m = actualBlockAtom c b (tapeAt M t u) P m := by
  rw [atom_eq, atom_eq, show actualSweep (tapeAt M t v) P c.key.requests m =
    actualSweep (tapeAt M t u) P c.key.requests m from funext (word_same h)]
  simp only [outer_same h, runs_same h, y_same h, e_same h, disk_same h]

theorem raw_same : rawChartKey c (tapeAt M t v) P m = rawChartKey c (tapeAt M t u) P m := by
  unfold rawChartKey
  simp only [atom_same h, word_same h, y_same h, e_same h]

end

section
variable {l : List (MosaicPiece (tapeAt M t u))} {l' : List (MosaicPiece (tapeAt M t v))} (R : List.Forall₂ Rel l l')
include R

theorem rel_pred (i : ℕ) : piecePredecessor l' i = piecePredecessor l i := by
  unfold piecePredecessor
  refine congrArg List.getLast? (List.filter_congr fun j _ => ?_)
  rcases P1404.rel_get R j with ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp⟩
  · rw [h1, h2]
  · rcases P1404.rel_get R i with ⟨h3, h4⟩ | ⟨q, q', h3, h4, hq⟩
    · rw [h1, h2, h3, h4]
    · rw [h1, h2, h3, h4]
      have key : ∀ (x : PalmSample) (p q : MosaicPiece x), (match q.before with
          | none => false
          | some z => decide ((p.after.map (fun w => w.disk.key = z.disk.key)).getD False ∨
              ∃ e ∈ p.events, e.child.key = z.disk.key)) =
          ((diskOf q.before).map fun D => decide (((diskOf p.after).map (fun E => E.key = D.key)).getD False ∨
              ∃ e ∈ p.events, e.child.key = D.key)).getD false := by
        intro x p q
        cases q.before with
        | none => rfl
        | some z => cases p.after <;> rfl
      have := (key _ p' q').trans (Eq.trans (by rw [hq.before, hp.after, hp.events]) (key _ p q).symm)
      have := Bool.eq_iff_iff.1 this
      refine Bool.eq_iff_iff.2 ?_
      dsimp only
      cases hz : q.before <;> cases hz' : q'.before <;> rw [hz, hz'] at this <;> simpa using this

end
end CriticalFK.P1982
