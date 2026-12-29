import CriticalFK.P1291Entry

/-! P1340: a fresh entry of a block is a fresh caller of a located disk, and the payload of the
same rank carries this disk. An absent entry has the point disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1340
open I01 S03 S08 S48 P656 P659

variable {x : PalmSample}

/-- A caller marked fresh is the fresh caller of its disk. -/
def Plain {k : ℕ} (y : FiniteSample k) (c : FanCaller (ST1.representative y.1.1)) : Prop :=
  c.fresh = true → c = freshCaller y c.disk c.positive

theorem detached_plain {k : ℕ} (y : FiniteSample k) (c : FanCaller (ST1.representative y.1.1)) (e) :
    Plain y (detachedCaller y c e) := by
  intro h
  rcases e with ⟨step, inst, C, Z⟩
  cases step with
  | face => rfl
  | bridge =>
    by_cases he : c.eligible.filter (· ∈ C.boundary) = []
    · simp only [detachedCaller, ite_eq_left he]; rfl
    · simp only [detachedCaller, ite_eq_right he] at h; cases h

theorem plain_mosaic (a : List ℕ) :
    ∀ {c d : FanCaller (ST1.representative x.2.1.1.1)}, Plain x.2.1 c →
      descendMosaicCaller x c a = some d → Plain x.2.1 d := by
  induction a with
  | nil => intro c d hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hc h
    unfold descendMosaicCaller at h
    obtain ⟨⟨f, q, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih (detached_plain _ _ _) h

theorem mosaic_plain {a : S12.Address} {c} (h : mosaicCaller x a = some c) : Plain x.2.1 c := by
  unfold mosaicCaller at h
  obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp h
  have g : ∀ D s, Plain x.2.1 (freshCaller x.2.1 D s) := fun _ _ _ => rfl
  rcases a with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact g _ _
  · exact plain_mosaic a (g pair.2 true) h
  · exact plain_mosaic (i :: a) (g pair.1 true) h

variable {c : FiniteChartCode} {b : Fin c.blocks} {P : ℝ} {m : MosaicMarks}

theorem actualDisk_iff {i : ℕ} (hi : ¬ (blockDisks (actualBlockAtom c b x P m)).length ≤ i) (D) :
    actualBlockDisk c b x P m i = some D ↔ (
      let d := blockDiskAt (actualBlockAtom c b x P m) i
      (if d.2.1 then
        ((compiledLayout c b).sweeps[d.2.2.1]?).bind fun s =>
        (pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s).bind fun piece =>
        (piece.events[d.2.2.2]?).bind fun event => some event.child
      else
        ((compiledLayout c b).terminals[d.2.2.1]?).bind fun t =>
        ((finiteMosaicPieces x P c.key.requests m)[t]?).bind fun piece => piece.terminalCell) =
          some D) := by
  unfold actualBlockDisk
  rw [ite_eq_right hi]
  rfl

/-- The state after a retained terminal is a state of its caller. -/
theorem terminal_after (hr : c.Realized x P m) {r : ℕ} {t : ℕ} {p : MosaicPiece x}
    (hs : (compiledLayout c b).terminals[r]? = some t)
    (hp : (finiteMosaicPieces x P c.key.requests m)[t]? = some p) :
    p.after = mosaicState x p.request.address p.last := by
  obtain ⟨-, ht⟩ := P1118.terminal_group hr (P1118.layout_terminal (List.mem_of_getElem? hs))
  obtain ⟨q, j, hq, rfl⟩ := P1295.read_shape hp
  unfold retainedTerminal at ht
  rw [hq] at ht
  cases q <;> try cases ht
  rw [P873.read_request]
  rfl

theorem diskAt_mem {i : ℕ} (hi : ¬ (blockDisks (actualBlockAtom c b x P m)).length ≤ i) :
    blockDiskAt (actualBlockAtom c b x P m) i ∈ blockDisks (actualBlockAtom c b x P m) := by
  unfold blockDiskAt
  rw [List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

theorem sweep_length {r : ℕ} (k : ℕ) (hk : k < (actualSweep x P c.key.requests m r).length) :
    ∃ p e, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) r = some p ∧
      p.events[k]? = some e ∧
      (actualSweep x P c.key.requests m r)[k].2.2 = e.child.filling := by
  cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) r with
  | none => simp [actualSweep, hp] at hk
  | some p =>
    have hw : actualSweep x P c.key.requests m r = p.events.map eventDecoration := by
      simp only [actualSweep, hp, Option.map_some, Option.getD_some]
    have hk' : k < p.events.length := by simpa [hw] using hk
    refine ⟨p, p.events[k], rfl, List.getElem?_eq_getElem hk', ?_⟩
    simp only [hw, List.getElem_map]
    rfl

/-- What the payload of a fresh entry carries. -/
theorem entry_fresh (hx : x.2.2.2 = false) (hr : c.Realized x P m) {i : ℕ} {d}
    (hd : blockEntry c b x P m i = some d) (hf : d.fresh = true) :
    d = freshCaller x.2.1 d.disk d.positive ∧ P1291.Good d ∧
      actualBlockDisk c b x P m i = some d.disk ∧
      (blockDiskAt (actualBlockAtom c b x P m) i).1 = d.disk.filling := by
  unfold blockEntry at hd
  split_ifs at hd with hi
  have hdisk := actualDisk_iff (c := c) (b := b) (x := x) (P := P) (m := m) hi
  dsimp only at hd
  rcases P1295.blockDisk_mem (diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at hd hdisk
    have hs : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [Bool.false_eq_true, ite_false, hs, Option.bind_eq_bind, Option.bind_some] at hd hdisk
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    have hq := terminal_after hr hs hp
    unfold terminalEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
    split_ifs at hd with h0
    swap
    · obtain rfl := Option.some.inj hd
      cases hf
    obtain rfl := Option.some.inj hd
    have hc : p.terminalCell = some c'.disk := by
      unfold MosaicPiece.terminalCell
      rw [hq, h0.1, hc']
      simp [mosaicState, hc', h0.2]
    refine ⟨mosaic_plain hc' hf, P1291.mosaic_good hx hc', (hdisk _).2 (by rw [hp]; exact hc), ?_⟩
    rw [hrr]
    have : (((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]?).bind
        (·.terminalDisk)).getD ⟨0, S03.pointDisk⟩ = c'.disk.filling := by
      rw [hp, Option.bind_some, MosaicPiece.terminalDisk, hc]; rfl
    exact this
  · rw [hrr] at hd hdisk
    have hs : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, hs, Option.bind_eq_bind, Option.bind_some] at hd hdisk
    obtain ⟨p, e, hp, he, hw⟩ := sweep_length (c := c) (x := x) (P := P) (m := m) k.val k.isLt
    simp only [hp, Option.bind_some, sweepEntry, he, Option.bind_eq_bind] at hd hdisk
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain rfl := Option.some.inj hd
    have hg := P1291.mosaic_good hx hc'
    have hmem : e ∈ callerTrace x.2.1 c' := by
      obtain ⟨-, j, a, t, u, hr', hg'⟩ := P1118.sweep_piece hp
      have := List.mem_of_getElem? (P1118.sweep_event hg' he)
      rw [hr'] at hc'
      have hc'' : mosaicCaller x a = some c' := hc'
      simpa [mosaicTrace, hc''] using this
    refine ⟨detached_plain _ _ _ hf, ⟨detached_valid hmem, detached_located hg.2 hmem⟩,
      (hdisk _).2 (by rw [P1295.detached_disk]), ?_⟩
    rw [hrr, P1295.detached_disk]
    exact hw

/-- An absent entry has the point disk. -/
theorem entry_none (hr : c.Realized x P m) {i : ℕ} (hd : blockEntry c b x P m i = none) :
    (blockDiskAt (actualBlockAtom c b x P m) i).1 = ⟨0, S03.pointDisk⟩ := by
  unfold blockEntry at hd
  split_ifs at hd with hi
  · unfold blockDiskAt
    rw [List.getElem?_eq_none hi]
    rfl
  dsimp only at hd
  rcases P1295.blockDisk_mem (diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at hd ⊢
    have hs : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [Bool.false_eq_true, ite_false, hs, Option.bind_eq_bind, Option.bind_some] at hd
    change (((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]?).bind
        (·.terminalDisk)).getD ⟨0, S03.pointDisk⟩ = _
    cases hp : (finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]? with
    | none => rfl
    | some p =>
      have hq := terminal_after hr hs hp
      rw [hp, Option.bind_some] at hd
      have : p.terminalCell = none := by
        cases hc : mosaicCaller x p.request.address with
        | none =>
          unfold MosaicPiece.terminalCell
          rw [hq, P1295.state_none hc]; rfl
        | some c' =>
          cases hD : p.terminalCell with
          | none => rfl
          | some D =>
            simp only [terminalEntry, hc, hD, Option.bind_eq_bind, Option.bind_some] at hd
            split_ifs at hd
      rw [Option.bind_some, MosaicPiece.terminalDisk, this]
      rfl
  · exfalso
    rw [hrr] at hd
    have hs : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    obtain ⟨p, e, hp, he, -⟩ := sweep_length (c := c) (x := x) (P := P) (m := m) k.val k.isLt
    simp only [ite_true, hs, hp, he, sweepEntry, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨-, j, a, t, u, hr', hg'⟩ := P1118.sweep_piece hp
    obtain ⟨c', hc'⟩ := P1118.caller_of_trace (P1118.sweep_event hg' he)
    rw [hr', show MosaicRequest.address (.sweep a t u) = a from rfl, hc'] at hd
    cases hd

end CriticalFK.P1340
