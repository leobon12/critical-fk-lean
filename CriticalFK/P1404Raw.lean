import CriticalFK.P1404Soft
import CriticalFK.P1118

/-! P1404: charts with related pieces and equal birth marks have the same raw key and the same retained disks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 P564

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M}

structure Same (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (u v : Tape M) (t : ST1.Flag (ST4.size k)) : Prop where
  pieces : List.Forall₂ Soft (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) (finiteMosaicPieces (tapeAt M t v) P c.key.requests m)
  marks : ∀ i, birthValue c (tapeAt M t v) i = birthValue c (tapeAt M t u) i

section
variable {l : List (MosaicPiece (tapeAt M t u))} {l' : List (MosaicPiece (tapeAt M t v))} (h : List.Forall₂ Soft l l')
include h

theorem soft_sweep (j : ℕ) : pieceWithSweep l' j = (pieceWithSweep l j).map (conv u v) := by
  have h1 : List.Forall₂ Soft (l.filter fun p => p.request.isSweep) (l'.filter fun p => p.request.isSweep) :=
    List.rel_filter (fun p p' hp => by dsimp only; rw [hp.request]) h
  unfold pieceWithSweep
  rcases rel_get h1 j with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
  · rw [h2, h3]; rfl
  · rw [h2, h3]
    exact congrArg some (h4.sweep (List.mem_filter.1 (List.mem_of_getElem? h2)).2)

theorem soft_chunk {B : Type} (F : MosaicPiece (tapeAt M t u) → B) (F' : MosaicPiece (tapeAt M t v) → B)
    (hF : ∀ p p', Soft p p' → p.request.isChunk = true → F' p' = F p) (j : ℕ) :
    (pieceWithChunk l' j).map F' = (pieceWithChunk l j).map F := by
  have h1 : List.Forall₂ Soft (l.filter fun p => p.request.isChunk) (l'.filter fun p => p.request.isChunk) :=
    List.rel_filter (fun p p' hp => by dsimp only; rw [hp.request]) h
  unfold pieceWithChunk
  rcases rel_get h1 j with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
  · rw [h2, h3]; rfl
  · rw [h2, h3]
    exact congrArg some (hF p p' h4 (List.mem_filter.1 (List.mem_of_getElem? h2)).2)

theorem soft_get {B : Type} (F : MosaicPiece (tapeAt M t u) → B) (F' : MosaicPiece (tapeAt M t v) → B)
    (hF : ∀ p p', Soft p p' → F' p' = F p) (j : ℕ) : (l'[j]?).map F' = (l[j]?).map F := by
  rcases rel_get h j with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
  · rw [h2, h3]; rfl
  · rw [h2, h3]; exact congrArg some (hF p p' h4)

end

section
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} (h : Same c P m u v t)
include h

theorem word_same (i : ℕ) : actualSweep (tapeAt M t v) P c.key.requests m i = actualSweep (tapeAt M t u) P c.key.requests m i := by
  unfold actualSweep
  rw [soft_sweep h.pieces]
  cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i <;> rfl

theorem outer_same (i : ℕ) :
    ((pieceWithChunk (finiteMosaicPieces (tapeAt M t v) P c.key.requests m) i).map (·.outerCount)).getD 0 =
    ((pieceWithChunk (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) i).map (·.outerCount)).getD 0 :=
  congrArg (·.getD 0) (soft_chunk h.pieces _ _ (fun _ _ hp _ => hp.outerCount) i)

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
  refine congrArg (·.getD []) (soft_chunk h.pieces (F u) (F v) (fun p p' hp hc => ?_) i)
  simp only [F]
  rw [hp.outerCount, hp.outerStart]
  exact congrArg (fun r : RingPanel (ST1.representative M) => (List.range p.outerCount).map fun k =>
    ((List.finRange r.length).filter (fun j => r.baseIndex j = p.outerStart+k)).length - 1) (hp.panel hc)

theorem e_same : (chartCoordinates c.key (tapeAt M t v) P m).e = (chartCoordinates c.key (tapeAt M t u) P m).e := by
  funext i
  exact congrArg₂ (fun a b : ℤ => a - b)
    (congrArg (·.getD 0) (soft_chunk h.pieces (fun p => (p.innerCount : ℤ)) (fun p => (p.innerCount : ℤ))
      (fun _ _ hp _ => congrArg Nat.cast hp.innerCount) i.val))
    (congrArg (·.getD 0) (soft_chunk h.pieces (fun p => (p.outerCount : ℤ)) (fun p => (p.outerCount : ℤ))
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
      exact congrArg (·.getD 0) (soft_chunk h.pieces (fun p => (p.outerCount : ℤ)) (fun p => (p.outerCount : ℤ))
        (fun _ _ hp _ => congrArg Nat.cast hp.outerCount) j)
    | bridge j =>
      have he := soft_get h.pieces (fun p => p.events) (fun p => p.events) (fun _ _ hp => hp.events) j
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
      simp only [mosaicFirstValue, soft_sweep h.pieces]
      cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) j <;> rfl

theorem disk_same (i : ℕ) :
    (((finiteMosaicPieces (tapeAt M t v) P c.key.requests m)[i]?).bind (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩ =
    (((finiteMosaicPieces (tapeAt M t u) P c.key.requests m)[i]?).bind (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩ := by
  rcases rel_get h.pieces i with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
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

theorem block_same (b : Fin c.blocks) (i : ℕ) :
    P562.actualBlockDiskRepaired c b (tapeAt M t v) P m i = P562.actualBlockDiskRepaired c b (tapeAt M t u) P m i := by
  have hk := atom_same h b
  unfold P562.actualBlockDiskRepaired
  rw [hk]
  split_ifs with h1
  · rfl
  unfold P562.actualBlockDiskLegacy
  rw [hk]
  dsimp only
  split_ifs with h2
  · cases (compiledLayout c b).sweeps[(blockDiskAt (actualBlockAtom c b (tapeAt M t u) P m) i).2.2.1]? with
    | none => rfl
    | some s =>
      dsimp only [bind, Option.bind]
      rw [soft_sweep h.pieces]
      cases pieceWithSweep (finiteMosaicPieces (tapeAt M t u) P c.key.requests m) s <;> rfl
  · cases (compiledLayout c b).terminals[(blockDiskAt (actualBlockAtom c b (tapeAt M t u) P m) i).2.2.1]? with
    | none => rfl
    | some s =>
      dsimp only [bind, Option.bind]
      rcases rel_get h.pieces s with ⟨h2, h3⟩ | ⟨p, p', h2, h3, h4⟩
      · rw [h2, h3]
      · rw [h2, h3]; exact h4.terminalCell

theorem lists_same : P1118.listsOf c (tapeAt M t v) P m = P1118.listsOf c (tapeAt M t u) P m := by
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (funext fun b => ?_))))
  change (List.range (blockDisks (actualBlockAtom c b (tapeAt M t v) P m)).length).map
    (P562.actualBlockDiskRepaired c b (tapeAt M t v) P m) = (List.range (blockDisks (actualBlockAtom c b (tapeAt M t u) P m)).length).map
    (P562.actualBlockDiskRepaired c b (tapeAt M t u) P m)
  rw [atom_same h]
  exact List.map_congr_left fun i _ => block_same h b i

end
end CriticalFK.P1404
