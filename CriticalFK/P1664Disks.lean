import CriticalFK.P1664Decode

/-! P1664: every disk of an actual block has a name; without a disk the filling is the point. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1664
open I01 S48 P967

variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem size_eq {a : S12.Address} {d} (h : mosaicCaller x a = some d) {j : ℕ} {e}
    (he : (mosaicTrace x a)[j]? = some e) : sizes (word x a) j = e.child.filling.1 := by
  obtain ⟨y, -, hy⟩ := P874.request_event h he
  unfold sizes word
  rw [List.getElem?_map, he, Option.map_some, Option.map_some, Option.getD_some]
  exact P910.event_child hy

theorem caller_of_event {a : S12.Address} {j : ℕ} {e} (he : (mosaicTrace x a)[j]? = some e) :
    ∃ d, mosaicCaller x a = some d := by
  cases h : mosaicCaller x a with
  | none => unfold mosaicTrace at he; rw [h] at he; cases he
  | some d => exact ⟨d, rfl⟩

/-- A detached disk of a sweep has the name of its rank. -/
theorem sweep_named {i j : ℕ} (hj : j < (mosaicRequests c.key.requests).length) {a : S12.Address}
    {t u : MosaicTime} (hq : (mosaicRequests c.key.requests)[j] = .sweep a t u) {k : ℕ} {e}
    (he : (mosaicTrace x a)[k]? = some e)
    (hk : k ∈ Finset.Ico (stepOf P (mosaicRequests c.key.requests) m a t (word x a))
      (min (stepOf P (mosaicRequests c.key.requests) m a u (word x a)) (word x a).length))
    (hr : ahead (sizes (word x a)) (stepOf P (mosaicRequests c.key.requests) m a t (word x a))
      (min (stepOf P (mosaicRequests c.key.requests) m a u (word x a)) (word x a).length) k ≤ i) :
    ∃ κ : Name c.key.requests i, named P c.key.requests m κ x = some e.child := by
  obtain ⟨d, hd⟩ := caller_of_event he
  refine ⟨(⟨j,hj⟩,some (some ⟨_,Nat.lt_succ_of_le hr⟩)), ?_⟩
  unfold named
  have hadd : nameAddress c.key.requests ((⟨j,hj⟩,some (some ⟨_,Nat.lt_succ_of_le hr⟩)) :
      Name c.key.requests i) = a := congrArg MosaicRequest.address hq
  rw [hadd, palmFound_eq hd]
  have : nameSpot P c.key.requests m ((⟨j,hj⟩,some (some ⟨_,Nat.lt_succ_of_le hr⟩)) :
      Name c.key.requests i) = .kid (kidRule P (mosaicRequests c.key.requests) m a t u
        (ahead (sizes (word x a)) (stepOf P (mosaicRequests c.key.requests) m a t (word x a))
      (min (stepOf P (mosaicRequests c.key.requests) m a u (word x a)) (word x a).length) k)) :=
    (congrArg (fun r => reqSpot P (mosaicRequests c.key.requests) m r (some (some _))) hq :)
  rw [this]
  dsimp only [spotAt]
  rw [← word_eq hd, kidRule_eq hk, Option.bind_some, ← P874.requestTrace_eq hd, he]
  rfl

/-- The entry of the atom is the detached disk of the event. -/
theorem entry_event {r : Fin (compiledLayout c b).sweeps.length} {p : MosaicPiece x}
    (hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (compiledLayout c b).sweeps[r] = some p)
    (k : Fin ((actualBlockAtom c b x P m).1.1.1.1 r)) :
    ∃ e, p.events[k.val]? = some e ∧ (entryOf (actualBlockAtom c b x P m) r k).1 = e.child.filling := by
  have hw : actualSweep x P c.key.requests m (compiledLayout c b).sweeps[r] =
      p.events.map eventDecoration := by
    simp only [actualSweep, hp, Option.map_some, Option.getD_some]
  have key : ∀ (L : List (S08.RawMove × StepDecoration)) (k : ℕ) (hk : k < L.length),
      L = p.events.map eventDecoration → ∃ e, p.events[k]? = some e ∧ L[k].2.2 = e.child.filling := by
    rintro L k hk rfl
    rw [List.length_map] at hk
    exact ⟨p.events[k], List.getElem?_eq_getElem hk, by rw [List.getElem_map]; rfl⟩
  exact key _ k.val k.isLt hw

theorem entry_length {r : Fin (compiledLayout c b).sweeps.length} {p : MosaicPiece x}
    (hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (compiledLayout c b).sweeps[r] = some p) :
    (actualBlockAtom c b x P m).1.1.1.1 r = p.events.length := by
  change (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[r]).length = _
  simp only [actualSweep, hp, Option.map_some, Option.getD_some, List.length_map]

theorem sweep_disk {i : ℕ} (hi : i < (blockDisks (actualBlockAtom c b x P m)).length)
    {r : Fin (compiledLayout c b).sweeps.length} {k}
    (h : blockDiskAt (actualBlockAtom c b x P m) i = entryOf (actualBlockAtom c b x P m) r k) :
    ∃ p e, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (compiledLayout c b).sweeps[r] = some p ∧
      p.events[k.val]? = some e ∧ (blockDiskAt (actualBlockAtom c b x P m) i).1 = e.child.filling ∧
      ∃ κ : Name c.key.requests i, named P c.key.requests m κ x = some e.child := by
  rcases P1291.sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h0 | ⟨j, a, t, u, hj, hall⟩
  · exfalso
    have := k.isLt
    change k.val < (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[r]).length at this
    have h0' := h0 x P m
    simp only [Fin.getElem_fin] at h0'
    simp [actualSweep, h0'] at this
  have hp := hall x P m
  obtain ⟨e, he, hf⟩ := entry_event hp k
  refine ⟨_, e, hp, he, by rw [h]; exact hf, ?_⟩
  obtain ⟨hjl, hq⟩ := List.getElem?_eq_some_iff.1 hj
  set l := requestStep x P (mosaicRequests c.key.requests) m a t with hl
  set R := requestStep x P (mosaicRequests c.key.requests) m a u with hR
  have hev : ∀ k' e', (((mosaicTrace x a).drop l).take (R - l))[k']? = some e' →
      (mosaicTrace x a)[l + k']? = some e' ∧ k' < R - l := by
    intro k' e' h
    rw [List.getElem?_take, List.getElem?_drop] at h
    split_ifs at h with hh
    exact ⟨h, hh⟩
  have he0 : (mosaicTrace x a)[l + k.val]? = some e ∧ k.val < R - l := hev _ _ he
  obtain ⟨d, hd⟩ := caller_of_event he0.1
  have hwl : (word x a).length = (mosaicTrace x a).length := List.length_map _
  have hkl := (List.getElem?_eq_some_iff.1 he0.1).1
  have hsize : ∀ k', (entryOf (actualBlockAtom c b x P m) r k').1.1 = sizes (word x a) (l + k'.val) := by
    intro k'
    obtain ⟨e', he', hf'⟩ := entry_event hp k'
    rw [hf', size_eq hd (hev _ _ he').1]
  refine sweep_named (m := m) (P := P) hjl hq he0.1 ?_ ?_
  · rw [← requestStep_eq, ← requestStep_eq, Finset.mem_Ico, ← hl, ← hR]
    omega
  · rw [← requestStep_eq, ← requestStep_eq, ← hl, ← hR]
    refine le_trans ?_ (rank_le _ hi h)
    unfold ahead
    refine (Finset.card_le_card (t := (Finset.univ.filter fun k' => _).image fun k' => l + k'.val)
      fun j' hj' => ?_).trans Finset.card_image_le
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj'
    rw [Finset.mem_Ico] at h1
    have h3 : j' - l < (actualBlockAtom c b x P m).1.1.1.1 r := by
      rw [entry_length hp]
      change j' - l < (((mosaicTrace x a).drop l).take (R - l)).length
      rw [List.length_take, List.length_drop]
      omega
    refine Finset.mem_image.2 ⟨⟨j' - l,h3⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hsize, hsize]
      have h4 : l + (j' - l) = j' := by omega
      unfold Ahead at h2
      simp only [h4, Fin.lt_def]
      omega
    · change l + (j' - l) = j'
      omega

/-- **Decoding.** -/
theorem decode (hr : c.Realized x P m) (i : ℕ) :
    match actualBlockDisk c b x P m i with
    | none => (blockDiskAt (actualBlockAtom c b x P m) i).1 = ⟨0,S03.pointDisk⟩
    | some D => (blockDiskAt (actualBlockAtom c b x P m) i).1 = D.filling ∧
        ∃ κ : Name c.key.requests i, named P c.key.requests m κ x = some D := by
  by_cases hi : (blockDisks (actualBlockAtom c b x P m)).length ≤ i
  · have h1 : actualBlockDisk c b x P m i = none := by unfold actualBlockDisk; rw [ite_eq_left hi]
    rw [h1]
    unfold blockDiskAt
    rw [List.getElem?_eq_none hi]; rfl
  have hm : blockDiskAt (actualBlockAtom c b x P m) i ∈ blockDisks (actualBlockAtom c b x P m) := by
    unfold blockDiskAt
    rw [List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  rcases P1295.blockDisk_mem hm with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · have hs : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    have h1 : actualBlockDisk c b x P m i =
        ((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]?).bind
          (·.terminalCell) := by
      unfold actualBlockDisk
      rw [ite_eq_right hi, hrr]
      simp only [Bool.false_eq_true, ite_false, hs, Option.bind_eq_bind, Option.bind_some]
    have h2 : (blockDiskAt (actualBlockAtom c b x P m) i).1 =
        (((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]?).bind
          (·.terminalDisk)).getD ⟨0, S03.pointDisk⟩ := by rw [hrr]; rfl
    rw [h1, h2]
    cases hp : (finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[r]]? with
    | none => rfl
    | some p =>
      simp only [Option.bind_some, MosaicPiece.terminalDisk]
      cases hD : p.terminalCell with
      | none => rfl
      | some D =>
        refine ⟨rfl, ?_⟩
        have ht := (P1118.terminal_group hr (P1118.layout_terminal (List.mem_of_getElem? hs))).2
        have hg := P1118.piece_get hp
        obtain ⟨q, j, hq, hpq⟩ := P1295.read_shape hp
        have hqr : p.request = q := by rw [hpq, P873.read_request]
        unfold retainedTerminal at ht
        rw [hq] at ht
        cases q <;> try cases ht
        obtain ⟨hjl, hq'⟩ := List.getElem?_eq_some_iff.1 hq
        rw [hqr] at hg
        rw [hg] at hD
        exact terminal_named hr hjl hq' hD
  · obtain ⟨p, e, hp, he, hf, hκ⟩ := sweep_disk (not_le.1 hi) (k := k) hrr
    have hs : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    have h1 : actualBlockDisk c b x P m i = some e.child := by
      unfold actualBlockDisk
      rw [ite_eq_right hi, hrr]
      simp only [ite_true, hs, Option.bind_eq_bind, Option.bind_some, hp, he]
      rfl
    rw [h1]
    exact ⟨hf, hκ⟩

end CriticalFK.P1664
