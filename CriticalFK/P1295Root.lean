import CriticalFK.P1118Block
import CriticalFK.P873Leaf
import CriticalFK.P1290Gap2

/-! P1295: the area at the root of an actual continuation is the volume which the payload
records for the disk of this entry. Exact at every finite realized chart; it passes to the
weak limit as a closed relation. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1295
open I01 P559

/-- Area of a complete filling in the unit of the primary pair. -/
def fillArea (P : ℝ) (D : S08.Filling) : ℝ≥0∞ :=
  ENNReal.ofReal (pairAreaUnit P * (S03.diskVolume D.2 : ℝ))

/-- The area read from the caller which enters rank i. -/
def entryArea {x : PalmSample} (P : ℝ)
    (d : Option (FanCaller (ST1.representative x.2.1.1.1))) : ℝ≥0∞ :=
  nodeArea (((d.map fun d => callerTree x.2.1 d P (pairAreaUnit P)).getD S12.emptyPrimary) [])

theorem entryArea_none {x : PalmSample} (P : ℝ) :
    entryArea (x := x) P none = 0 := rfl

theorem entryArea_some {x : PalmSample} (P : ℝ) (d : FanCaller (ST1.representative x.2.1.1.1)) :
    entryArea P (some d) = fillArea P d.disk.filling := rfl

theorem fillArea_point (P : ℝ) : fillArea P ⟨0,S03.pointDisk⟩ = 0 := by
  have h : S03.diskVolume S03.pointDisk = 0 := rfl
  simp [fillArea, h]

theorem detached_disk {k : ℕ} {x : FiniteSample k} (c : FanCaller (ST1.representative x.1.1))
    (e : PeelEvent (ST1.representative x.1.1)) : (detachedCaller x c e).disk = e.child := by
  unfold detachedCaller
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem state_none {x : PalmSample} {n : S12.Address} (h : mosaicCaller x n = none) (l : ℕ) :
    mosaicState x n l = none := by simp [mosaicState, h]

theorem terminal_area {x : PalmSample} (P : ℝ) (p : MosaicPiece x)
    (hp : mosaicCaller x p.request.address = none → p.after = none)
    (hz : p.last = 0 → p.after = mosaicState x p.request.address 0) :
    entryArea P (terminalEntry x p) = fillArea P (p.terminalDisk.getD ⟨0,S03.pointDisk⟩) := by
  cases hc : mosaicCaller x p.request.address with
  | none =>
    have e : p.terminalCell = none := by simp [MosaicPiece.terminalCell, hp hc]
    simp only [terminalEntry, hc, e, MosaicPiece.terminalDisk, Option.bind_eq_bind,
      Option.bind_none, Option.map_none, Option.getD_none, entryArea_none, fillArea_point]
  | some c =>
    cases ha : p.after with
    | none =>
      have e : p.terminalCell = none := by simp [MosaicPiece.terminalCell, ha]
      simp only [terminalEntry, hc, e, MosaicPiece.terminalDisk, Option.bind_eq_bind,
        Option.bind_none, Option.bind_some, Option.map_none, Option.getD_none, entryArea_none,
        fillArea_point]
    | some z =>
      by_cases h : p.last = 0 ∧ c.fresh = true
      · have hz' := hz h.1
        rw [ha, P873.state_zero hc] at hz'
        obtain rfl := Option.some.inj hz'
        have h' : p.last = 0 ∧ ((mosaicCaller x p.request.address).map (·.fresh)).getD
            false = true := by simpa [hc] using h
        have e : p.terminalCell = some c.disk := by
          unfold MosaicPiece.terminalCell
          rw [ha, Option.map_some, ite_eq_left h']
          rfl
        simp only [terminalEntry, hc, e, MosaicPiece.terminalDisk, Option.bind_eq_bind,
          Option.bind_some, ite_eq_left h, entryArea_some, Option.map_some, Option.getD_some]
      · have h' : ¬ (p.last = 0 ∧ ((mosaicCaller x p.request.address).map (·.fresh)).getD
            false = true) := by simpa [hc] using h
        have e : p.terminalCell = some z.pointedDisk := by
          unfold MosaicPiece.terminalCell
          rw [ha, Option.map_some, ite_eq_right h']
        simp only [terminalEntry, hc, e, MosaicPiece.terminalDisk, Option.bind_eq_bind,
          Option.bind_some, ite_eq_right h, entryArea_some, Option.map_some, Option.getD_some]

section entry
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem blockDisk_mem {a : BlockAtom c b} {d : BlockDisk} (h : d ∈ blockDisks a) :
    (∃ i : Fin (compiledLayout c b).terminals.length, d = (a.2 i,(false,i.val,0))) ∨
    ∃ (i : Fin (compiledLayout c b).sweeps.length) (k : Fin (a.1.1.1.1 i)),
      d = ((a.1.1.1.2 i k).2.2,(true,i.val,k.val)) := by
  unfold blockDisks at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    exact .inl ⟨i, rfl⟩
  · rw [List.mem_mergeSort] at h
    obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h
    exact .inr ⟨i, k, rfl⟩

theorem read_shape {h : ℕ} {t : ℕ} {p : MosaicPiece x}
    (hp : (finiteMosaicPieces x P h m)[t]? = some p) :
    ∃ q i, (mosaicRequests h)[t]? = some q ∧ p = readMosaicPiece x P (mosaicRequests h) m i q := by
  unfold finiteMosaicPieces at hp
  rw [List.getElem?_map] at hp
  obtain ⟨⟨q, i⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  rw [List.getElem?_zipIdx] at hq
  obtain ⟨q', hq0, hq'⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨rfl, -⟩ := Prod.mk.inj hq'
  exact ⟨_, _, hq0, rfl⟩

theorem sweep_piece {h s : ℕ} {p : MosaicPiece x}
    (hp : pieceWithSweep (finiteMosaicPieces x P h m) s = some p) {k : ℕ}
    {e : PeelEvent (ST1.representative x.2.1.1.1)} (he : p.events[k]? = some e) :
    ∃ d, mosaicCaller x p.request.address = some d := by
  have hf : p ∈ (finiteMosaicPieces x P h m).filter (fun p => p.request.isSweep) :=
    List.mem_of_getElem? hp
  obtain ⟨hm, hs⟩ := List.mem_filter.1 hf
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hm
  obtain ⟨q, i, -, rfl⟩ := read_shape ht
  rw [P873.read_request] at hs
  cases q <;> try simp [MosaicRequest.isSweep] at hs
  rename_i a u v
  cases hc : mosaicCaller x a with
  | none => simp [readMosaicPiece, MosaicRequest.address, mosaicTrace, hc] at he
  | some d => exact ⟨d, hc⟩

theorem sweep_area {h s k : ℕ} (hk : k < (actualSweep x P h m s).length) :
    entryArea P ((pieceWithSweep (finiteMosaicPieces x P h m) s).bind fun p => sweepEntry x p k) =
      fillArea P (actualSweep x P h m s)[k].2.2 := by
  cases hp : pieceWithSweep (finiteMosaicPieces x P h m) s with
  | none => simp [actualSweep, hp] at hk
  | some p =>
    have hk' : k < p.events.length := by simpa [actualSweep, hp] using hk
    have he : p.events[k]? = some p.events[k] := List.getElem?_eq_getElem hk'
    obtain ⟨d, hd⟩ := sweep_piece hp he
    have hv : (actualSweep x P h m s)[k].2.2 = p.events[k].child.filling := by
      simp [actualSweep, hp, eventDecoration]
    rw [hv]
    simp only [Option.bind_some, sweepEntry, hd, he, Option.bind_eq_bind]
    rw [entryArea_some, detached_disk]

theorem stop_area {t : ℕ} (ht : retainedTerminal c.key.requests t = true) :
    entryArea P (((finiteMosaicPieces x P c.key.requests m)[t]?).bind (terminalEntry x)) =
      fillArea P ((((finiteMosaicPieces x P c.key.requests m)[t]?).bind
        (·.terminalDisk)).getD ⟨0,S03.pointDisk⟩) := by
  cases hp : (finiteMosaicPieces x P c.key.requests m)[t]? with
  | none => simp only [Option.bind_none, Option.getD_none, entryArea_none, fillArea_point]
  | some p =>
    simp only [Option.bind_some]
    obtain ⟨q, j, hq, rfl⟩ := read_shape hp
    unfold retainedTerminal at ht
    rw [hq] at ht
    cases q <;> try cases ht
    apply terminal_area
    · intro hc
      exact state_none hc _
    · intro h0
      rw [P873.read_request]
      change requestStep x P _ m _ _ = 0 at h0
      change mosaicState x _ (requestStep x P _ m _ _) = _
      rw [h0]

/-- On a realized chart the volume of the payload at rank i is the root area of the caller. -/
theorem entry_area (hx : c.Realized x P m) (i : ℕ) :
    entryArea P (blockEntry c b x P m i) =
      fillArea P (blockDiskAt (actualBlockAtom c b x P m) i).1 := by
  unfold blockEntry
  split_ifs with hi
  · rw [P562.blockDiskAt_outside _ i hi, entryArea_none, fillArea_point]
  have hd : blockDiskAt (actualBlockAtom c b x P m) i ∈ blockDisks (actualBlockAtom c b x P m) := by
    unfold blockDiskAt
    rw [List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  dsimp only
  rcases blockDisk_mem hd with ⟨r, hr⟩ | ⟨r, k, hr⟩
  · rw [hr]
    have hs : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [Bool.false_eq_true, ite_false, hs, Option.bind_eq_bind, Option.bind_some]
    obtain ⟨-, ht⟩ := P1118.terminal_group hx (P1118.layout_terminal (List.mem_of_getElem? hs))
    exact stop_area ht
  · rw [hr]
    have hs : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, hs, Option.bind_eq_bind, Option.bind_some]
    exact sweep_area k.isLt
end entry

#print axioms entry_area
end CriticalFK.P1295
