import CriticalFK.P1295Root
import CriticalFK.P1311Slices
import CriticalFK.P1291Local
import CriticalFK.K20Tapes

/-! P1291: an entry which is not fresh. Its caller starts at slot 0 of a located disk; the payload
of the same rank is the query tree of this disk with its localized seeds. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1291
open I01 S03 S08 S48 P656 P659

variable {x : PalmSample}

/-- Valid caller in a located disk. -/
def Good (c : FanCaller (ST1.representative x.2.1.1.1)) : Prop :=
  CallerValid (x := x.2.1) c ∧ Located c.disk

theorem good_mosaic (a : List ℕ) :
    ∀ {c d : FanCaller (ST1.representative x.2.1.1.1)}, Good c →
      descendMosaicCaller x c a = some d → Good d := by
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
    exact ih ⟨detached_valid (List.mem_of_getElem? he),
      detached_located hc.2 (List.mem_of_getElem? he)⟩ h

theorem mosaic_good (hx : x.2.2.2 = false) {a : S12.Address} {c}
    (h : mosaicCaller x a = some c) : Good c := by
  obtain ⟨e, ⟨-, hp, -, -, hf, hn, hcr, i, -, h0⟩, he⟩ := chosen_cut P660.ring_law x hx
  have hs := ringSides_of_cut e hp hx hf hn hcr h0
  obtain ⟨h1, h2⟩ := P505.embeddedCut_injective _ he
  unfold mosaicCaller at h
  rw [he] at h
  simp only [Option.bind_eq_bind] at h
  have g1 : Good (freshCaller x.2.1 (ringDisk e x.2.2 false) true) :=
    ⟨fresh_valid _ h1 _, hs.located _⟩
  have g2 : Good (freshCaller x.2.1 (ringDisk e x.2.2 true) true) :=
    ⟨fresh_valid _ h2 _, hs.located _⟩
  rcases a with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact g1
  · exact good_mosaic a g2 h
  · exact good_mosaic (i :: a) g1 h

theorem state_good (hx : x.2.2.2 = false) {a : S12.Address} {i : ℕ} {z}
    (h : mosaicState x a i = some z) : Located z.disk ∧ Function.Injective z.disk.dart := by
  refine ⟨?_, (P1118.state_fit h).injective⟩
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have hg := mosaic_good hx hc
  split_ifs at h
  · cases Option.some.inj h; exact hg.2
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (caller_trace_located hg.2 (List.mem_of_getElem? he)).2

theorem rerootAt_located {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (hD : Located D)
    (hi : Function.Injective D.dart) (i : ℕ) :
    Located (D.rerootAt i) ∧ Function.Injective (D.rerootAt i).dart := by
  refine ⟨?_, (P1118.rerootAt_fit ⟨P1118.located_exact hD, hi⟩ i).injective⟩
  unfold EmbeddedDisk.rerootAt
  split
  · rename_i h
    obtain ⟨r, hr, hf, hn, hc, hb⟩ := h.choose_spec.choose_spec
    have hit : ∀ j, boundaryDart D.filling.2 (j + i) = some ((diskNext D.filling.2)^[j] r) := by
      intro j
      induction j with
      | zero => simpa using hr
      | succ j ih =>
        rw [show j + 1 + i = j + i + 1 by omega, (P160.boundary_some ih).2,
          Function.iterate_succ_apply']
    exact hD.reroot (E := ⟨D.filling.1, h.choose⟩) (i := i) (r := h.choose_spec.choose)
      ⟨rfl, hf, hn, hc, fun j hj => (hb j hj).trans (by rw [P160.boundary_mod, hit])⟩
  · exact hD

/-- What the comparison needs of an entry which is not fresh. -/
structure Inherited (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) (d : FanCaller (ST1.representative x.2.1.1.1)) : Prop where
  good : Good d
  source : d.sourceIndex = 0
  disk : actualBlockDisk c b x P m i = some d.disk
  filling : (blockDiskAt (actualBlockAtom c b x P m) i).1 = d.disk.filling

theorem detached_source {k : ℕ} {y : FiniteSample k} (c : FanCaller (ST1.representative y.1.1)) (e)
    (h : (detachedCaller y c e).fresh = false) : (detachedCaller y c e).sourceIndex = 0 := by
  rcases e with ⟨step, inst, C, Z⟩
  cases step with
  | face => exact absurd h (by simp [detachedCaller, freshCaller])
  | bridge =>
    by_cases he : c.eligible.filter (· ∈ C.boundary) = []
    · exact absurd h (by simp only [detachedCaller, ite_eq_left he]; simp [freshCaller])
    · simp only [detachedCaller, ite_eq_right he]

variable {c : FiniteChartCode} {b : Fin c.blocks} {P : ℝ} {m : MosaicMarks}

theorem entry_inherited (hx : x.2.2.2 = false) (hr : c.Realized x P m) {i : ℕ} {d}
    (hd : blockEntry c b x P m i = some d) (hf : d.fresh = false) : Inherited c b x P m i d := by
  unfold blockEntry at hd
  split_ifs at hd with hi
  have hm : blockDiskAt (actualBlockAtom c b x P m) i ∈ blockDisks (actualBlockAtom c b x P m) := by
    unfold blockDiskAt
    rw [List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  dsimp only at hd
  have hdisk : ∀ D, (actualBlockDisk c b x P m i = some D ↔ (
      let d := blockDiskAt (actualBlockAtom c b x P m) i
      (if d.2.1 then
        ((compiledLayout c b).sweeps[d.2.2.1]?).bind fun s =>
        (pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s).bind fun piece =>
        (piece.events[d.2.2.2]?).bind fun event => some event.child
      else
        ((compiledLayout c b).terminals[d.2.2.1]?).bind fun t =>
        ((finiteMosaicPieces x P c.key.requests m)[t]?).bind fun piece => piece.terminalCell) =
          some D)) := by
    intro D
    unfold actualBlockDisk
    rw [ite_eq_right hi]
    rfl
  rcases P1295.blockDisk_mem hm with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at hd hdisk
    have hs : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [Bool.false_eq_true, ite_false, hs, Option.bind_eq_bind, Option.bind_some] at hd hdisk
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    have hq : p.after = mosaicState x p.request.address p.last := by
      obtain ⟨-, ht⟩ := P1118.terminal_group hr (P1118.layout_terminal (List.mem_of_getElem? hs))
      obtain ⟨q, j, hq, rfl⟩ := P1295.read_shape hp
      unfold retainedTerminal at ht
      rw [hq] at ht
      cases q <;> try cases ht
      rw [P873.read_request]
      rfl
    unfold terminalEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
    split_ifs at hd with h0
    · obtain rfl := Option.some.inj hd
      rw [h0.2] at hf; cases hf
    · obtain rfl := Option.some.inj hd
      have hloc : Located D ∧ Function.Injective D.dart := by
        unfold MosaicPiece.terminalCell at hD
        obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
        have := state_good hx (hq ▸ hz)
        split_ifs at hD
        · exact hD ▸ this
        · exact hD ▸ rerootAt_located this.1 this.2 _
      refine ⟨⟨⟨hloc.2, fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2,
        (Nat.eq_zero_or_pos _).symm⟩, hloc.1⟩, rfl, (hdisk D).2 (by rw [hp]; exact hD), ?_⟩
      rw [hrr]
      have : (((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]?).bind
          (·.terminalDisk)).getD ⟨0, S03.pointDisk⟩ = D.filling := by
        rw [hp, Option.bind_some, MosaicPiece.terminalDisk, hD]; rfl
      exact this
  · rw [hrr] at hd hdisk
    have hs : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, hs, Option.bind_eq_bind, Option.bind_some] at hd hdisk
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    unfold sweepEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain rfl := Option.some.inj hd
    have hg := mosaic_good hx hc'
    have hmem : e ∈ callerTrace x.2.1 c' := by
      obtain ⟨-, j, a, t, u, hr', hg'⟩ := P1118.sweep_piece hp
      have := List.mem_of_getElem? (P1118.sweep_event hg' he)
      rw [hr'] at hc'
      have hc'' : mosaicCaller x a = some c' := hc'
      simpa [mosaicTrace, hc''] using this
    refine ⟨⟨detached_valid hmem, detached_located hg.2 hmem⟩, detached_source _ _ hf,
      (hdisk _).2 (by rw [hp, Option.bind_some, he, P1295.detached_disk]; rfl), ?_⟩
    rw [hrr, P1295.detached_disk]
    have hw : actualSweep x P c.key.requests m (compiledLayout c b).sweeps[r] =
        p.events.map eventDecoration := by simp only [actualSweep, hp, Option.map_some, Option.getD_some]
    have key : ∀ (L : List (S08.RawMove × StepDecoration)) (k : ℕ) (hk : k < L.length),
        L = p.events.map eventDecoration → p.events[k]? = some e → L[k].2.2 = e.child.filling := by
      rintro L k hk rfl he
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 he
      rw [List.getElem_map, h2]; rfl
    exact key _ k.val k.isLt hw he

/-- The payload of an inherited entry. -/
theorem inherited_payload {i : ℕ} {d} (h : Inherited c b x P m i d) (r : LocalReading c b)
    {J : JoinedDisk d.disk.filling.1 d.disk.filling.2} (hJ : joinedDisk d.disk.filling.2 = some J)
    (q : ℕ) : payloadTree (actualBlockPair c b x P m r).2 i (q + 1) [] =
      .inr (callerNode (J.sample, localizedDiskSeeds x.2.1 d.disk J)
        (diskQueryCaller J (localizedDiskSeeds x.2.1 d.disk J) (diskEntryQuery q))
        (Encodable.encode ([] : S12.Address)) P (pairAreaUnit P)) := by
  have hs : actualBlockSeeds c b x P m i = localizedDiskSeeds x.2.1 d.disk J := by
    exact K20.seeds_disk h.disk hJ
  have h1 : payloadTree (actualBlockPair c b x P m r).2 i (q + 1) =
      diskQueryTree (blockDiskAt (actualBlockAtom c b x P m) i).1.2
        (actualBlockSeeds c b x P m i) P (pairAreaUnit P) (diskEntryQuery q) := by
    have h0 : ∀ v : ℕ × ℕ, v = (i, q + 1) → (match v.2 with
        | 0 => diskFreshTree (blockDiskAt (actualBlockAtom c b x P m) v.1).1.2
          (actualBlockSeeds c b x P m v.1) P (pairAreaUnit P)
        | j+1 => diskQueryTree (blockDiskAt (actualBlockAtom c b x P m) v.1).1.2
          (actualBlockSeeds c b x P m v.1) P (pairAreaUnit P) (diskEntryQuery j)) =
        diskQueryTree (blockDiskAt (actualBlockAtom c b x P m) i).1.2
          (actualBlockSeeds c b x P m i) P (pairAreaUnit P) (diskEntryQuery q) := by
      rintro v rfl; rfl
    exact h0 _ (Nat.unpair_pair i (q + 1))
  have h2 : ∀ F : S08.Filling, F = d.disk.filling → ∀ u, diskQueryTree F.2 u P (pairAreaUnit P)
      (diskEntryQuery q) = diskQueryTree d.disk.filling.2 u P (pairAreaUnit P) (diskEntryQuery q) := by
    rintro F rfl u; rfl
  rw [h1, h2 _ h.filling, hs]
  unfold diskQueryTree
  simp only [hJ, descendCaller]

end CriticalFK.P1291
