import CriticalFK.P1664Disks
import CriticalFK.P1882Tape
import CriticalFK.P1291Tail
import CriticalFK.P956Geometry

/-! P1882: an entry which is not fresh comes from the caller of a request; its disk has a name with the address of this caller. The first three
proofs are those of `P1664Decode` and `P1664Disks`, with the address in the conclusion. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1882
open I01 S48 P967 P1664 P843 P1716 P1291

variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The disk of an admissible terminal has a name with its address (proof of `P1664.terminal_named`). -/
theorem terminal_name (hr : c.Realized x P m) {j i : ℕ} (hj : j < (mosaicRequests c.key.requests).length)
    {a : S12.Address} {t : MosaicTime} (hq : (mosaicRequests c.key.requests)[j] = .terminal a t)
    {D} (hD : (readMosaicPiece x P (mosaicRequests c.key.requests) m j (.terminal a t)).terminalCell = some D) :
    ∃ κ : Name c.key.requests i, nameAddress c.key.requests κ = a ∧ named P c.key.requests m κ x = some D := by
  have hj? : (mosaicRequests c.key.requests)[j]? = some (.terminal a t) := by rw [List.getElem?_eq_getElem hj, hq]
  have hmem : readMosaicPiece x P (mosaicRequests c.key.requests) m j (.terminal a t) ∈ finiteMosaicPieces x P c.key.requests m := by
    unfold finiteMosaicPieces
    exact List.mem_map.2 ⟨(.terminal a t,j), List.mem_zipIdx_iff_getElem?.2 hj?, rfl⟩
  have hv : ValidTime x P (mosaicRequests c.key.requests) m a t := (hr.1.2.1 _ hmem).2.2.2.1
  obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
  change mosaicState x a (requestStep x P (mosaicRequests c.key.requests) m a t) = some z at hz
  have hc : ∃ d, mosaicCaller x a = some d := by
    cases h : mosaicCaller x a with
    | none => unfold mosaicState at hz; rw [h] at hz; cases hz
    | some d => exact ⟨d, rfl⟩
  obtain ⟨d, hd⟩ := hc
  have hlen := state_length hd hz
  change (if requestStep x P (mosaicRequests c.key.requests) m a t = 0 ∧ ((mosaicCaller x a).map (·.fresh)).getD false = true
    then z.disk else z.pointedDisk) = D at hD
  rw [hd] at hD
  have hadd : ∀ o, nameAddress c.key.requests ((⟨j,hj⟩,o) : Name c.key.requests i) = a := fun o => by
    exact congrArg MosaicRequest.address hq
  rw [state_eq hd] at hz
  by_cases h0 : requestStep x P (mosaicRequests c.key.requests) m a t = 0 ∧ d.fresh = true
  · refine ⟨(⟨j,hj⟩,none), hadd _, ?_⟩
    unfold named
    rw [hadd, palmFound_eq hd]
    have : nameSpot P c.key.requests m ((⟨j,hj⟩,none) : Name c.key.requests i) = .whole := by
      exact (congrArg (fun r => reqSpot P (mosaicRequests c.key.requests) m r none) hq :)
    rw [this]
    rw [h0.1] at hz
    have h1 : z.disk = d.disk := by rw [← Option.some.inj hz]
    rw [ite_eq_left (by exact h0), h1] at hD
    exact congrArg some hD
  · refine ⟨(⟨j,hj⟩,some none), hadd _, ?_⟩
    unfold named
    rw [hadd, palmFound_eq hd]
    have : nameSpot P c.key.requests m ((⟨j,hj⟩,some none) : Name c.key.requests i) =
        .front (frontRule P (mosaicRequests c.key.requests) m a t) := by
      exact (congrArg (fun r => reqSpot P (mosaicRequests c.key.requests) m r (some none)) hq :)
    rw [this]
    dsimp only [spotAt]
    rw [← word_eq hd, front_value hr hj? hv hlen, Option.bind_some, ite_eq_right h0, hz]
    rw [ite_eq_right (by exact h0)] at hD
    exact congrArg some hD

/-- A detached disk of a sweep has the name of its rank. -/
theorem sweep_name {i j : ℕ} (hj : j < (mosaicRequests c.key.requests).length) {a : S12.Address}
    {t u : MosaicTime} (hq : (mosaicRequests c.key.requests)[j] = .sweep a t u) {k : ℕ} {e}
    (he : (mosaicTrace x a)[k]? = some e)
    (hk : k ∈ Finset.Ico (stepOf P (mosaicRequests c.key.requests) m a t (word x a))
      (min (stepOf P (mosaicRequests c.key.requests) m a u (word x a)) (word x a).length))
    (hr : ahead (sizes (word x a)) (stepOf P (mosaicRequests c.key.requests) m a t (word x a))
      (min (stepOf P (mosaicRequests c.key.requests) m a u (word x a)) (word x a).length) k ≤ i) :
    ∃ κ : Name c.key.requests i, nameAddress c.key.requests κ = a ∧ named P c.key.requests m κ x = some e.child := by
  obtain ⟨d, hd⟩ := caller_of_event he
  refine ⟨(⟨j,hj⟩,some (some ⟨_,Nat.lt_succ_of_le hr⟩)), congrArg MosaicRequest.address hq, ?_⟩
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

theorem sweep_place {i : ℕ} (hi : i < (blockDisks (actualBlockAtom c b x P m)).length)
    {r : Fin (compiledLayout c b).sweeps.length} {k}
    (h : blockDiskAt (actualBlockAtom c b x P m) i = entryOf (actualBlockAtom c b x P m) r k) :
    ∃ p e, pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (compiledLayout c b).sweeps[r] = some p ∧
      p.events[k.val]? = some e ∧ (blockDiskAt (actualBlockAtom c b x P m) i).1 = e.child.filling ∧
      ∃ κ : Name c.key.requests i, nameAddress c.key.requests κ = p.request.address ∧ named P c.key.requests m κ x = some e.child := by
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
  change ∃ κ : Name c.key.requests i, nameAddress c.key.requests κ = a ∧ _
  refine sweep_name (m := m) (P := P) hjl hq he0.1 ?_ ?_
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

/-- The entry `d` comes from the caller `c'` at the address of the name κ. -/
structure From (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) {i : ℕ} (κ : Name c.key.requests i)
    (c' d : FanCaller (ST1.representative x.2.1.1.1)) : Prop where
  caller : mosaicCaller x (nameAddress c.key.requests κ) = some c'
  found : named P c.key.requests m κ x = some d.disk
  pool : d.poolKey = c'.poolKey
  rim : d.originalRim = c'.originalRim
  below : Below d.disk c'.disk
  lost : ∃ s ∈ c'.poolKey.drop 2, Avoids d.disk s
  kind : (∃ e ∈ callerTrace x.2.1 c', d = detachedCaller x.2.1 c' e) ∨
    ∃ l z, P872.before (P872.start x.2.1 c') (callerTrace x.2.1 c') l = some z ∧ d = stopped (x := x.2.1) c' z

/-- The root callers. -/
theorem root_of (hx : x.2.2.2 = false) {a : S12.Address} {c'} (h : mosaicCaller x a = some c') : ∃ pair, embeddedCut (markedLoop x) = some pair ∧
    P659.Located (if sideOf a then pair.2 else pair.1) ∧ Function.Injective (if sideOf a then pair.2 else pair.1).dart ∧
    walk x.2.1 (freshCaller x.2.1 (if sideOf a then pair.2 else pair.1) true) (rulesOf a (palmBlue x)) = some c' := by
  rw [mosaic_walk] at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨i1, i2⟩ := P505.embeddedCut_injective _ hp
  refine ⟨pair, hp, ?_, ?_, h⟩
  · cases sideOf a
    · have h : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by unfold mosaicCaller; rw [hp]; rfl
      exact (P1291.mosaic_good hx h).2
    · have h : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by unfold mosaicCaller; rw [hp]; rfl
      exact (P1291.mosaic_good hx h).2
  · cases sideOf a
    exacts [i1, i2]

theorem self_twin (hx : x.2.2.2 = false) {a : S12.Address} {c'} (h : mosaicCaller x a = some c') :
    Twin x.2.1.1 x.2.1.2 x.2.1.2 c' c' := by
  obtain ⟨pair, -, h1, h2, h3⟩ := root_of hx h
  exact walk_twin (k := x.1) (y := x.2.1.1) (w := x.2.1.2) h1 h2 h3

theorem from_kid (hx : x.2.2.2 = false) {i : ℕ} {κ : Name c.key.requests i} {c'} {e}
    (h1 : mosaicCaller x (nameAddress c.key.requests κ) = some c') (h2 : named P c.key.requests m κ x = some e.child)
    (he : e ∈ callerTrace x.2.1 c') (hf : (detachedCaller x.2.1 c' e).fresh = false) :
    From c x P m κ c' (detachedCaller x.2.1 c' e) := by
  have hd : (detachedCaller x.2.1 c' e).disk = e.child := P505.detachedCaller_disk ..
  have hs : (detachedCaller x.2.1 c' e).poolKey = c'.poolKey ∧ (detachedCaller x.2.1 c' e).originalRim = c'.originalRim := by
    rcases P957.detached_shape x.2.1 c' e with ⟨pos, h⟩ | ⟨-, h⟩
    · rw [h] at hf; cases hf
    · rw [h]; exact ⟨rfl, rfl⟩
  exact ⟨h1, by rw [hd]; exact h2, hs.1, hs.2, by rw [hd]; exact (caller_below he).1,
    by rw [hd]; exact ((self_twin hx h1).step he).1, .inl ⟨e, he, rfl⟩⟩

theorem from_front (hx : x.2.2.2 = false) {i : ℕ} {κ : Name c.key.requests i} {c'} {l : ℕ} {z}
    (h1 : mosaicCaller x (nameAddress c.key.requests κ) = some c') (h2 : named P c.key.requests m κ x = some z.pointedDisk)
    (hz : P872.before (P872.start x.2.1 c') (callerTrace x.2.1 c') l = some z) (h0 : ¬ (l = 0 ∧ c'.fresh = true)) :
    From c x P m κ c' (stopped (x := x.2.1) c' z) := by
  have hr : Below z.pointedDisk z.disk := (P1118.rerootAt_range z.disk _).subset
  have hT := self_twin hx h1
  have hz' := hz
  unfold P872.before at hz'
  refine ⟨h1, h2, rfl, rfl, ?_, ?_, .inr ⟨l, z, hz, rfl⟩⟩
  · split_ifs at hz' with hl
    · cases hz'; exact hr
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz'
      exact hr.trans (caller_below (List.mem_of_getElem? he)).2
  · split_ifs at hz' with hl
    · cases hz'
      rcases hT with ⟨-, -, s, a1, a2⟩ | ⟨E, b, h, -⟩
      · exact ⟨s, a1, Below.avoids hr a2⟩
      · exact absurd ⟨hl, by rw [h]; rfl⟩ h0
    · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz'
      obtain ⟨s, a1, a2⟩ := (hT.step (List.mem_of_getElem? he)).2
      exact ⟨s, a1, Below.avoids hr a2⟩

/-- **Every entry which is not fresh comes from the caller of a request.** -/
theorem entry_from (hx : x.2.2.2 = false) (hr : c.Realized x P m) {i : ℕ} {d}
    (hd : blockEntry c b x P m i = some d) (hf : d.fresh = false) : ∃ (κ : Name c.key.requests i) (c' : _), From c x P m κ c' d := by
  unfold blockEntry at hd
  split_ifs at hd with hi
  have hm : blockDiskAt (actualBlockAtom c b x P m) i ∈ blockDisks (actualBlockAtom c b x P m) := by
    unfold blockDiskAt
    rw [List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  dsimp only at hd
  rcases P1295.blockDisk_mem hm with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at hd
    have hs : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [Bool.false_eq_true, ite_false, hs, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨-, ht⟩ := P1118.terminal_group hr (P1118.layout_terminal (List.mem_of_getElem? hs))
    obtain ⟨q, j, hq, rfl⟩ := P1295.read_shape hp
    unfold retainedTerminal at ht
    rw [hq] at ht
    cases q <;> try cases ht
    rename_i a t
    have hg := P1118.piece_get hp
    rw [P873.read_request] at hg
    obtain ⟨hjl, hq'⟩ := List.getElem?_eq_some_iff.1 hq
    unfold terminalEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
    have hc'' : mosaicCaller x a = some c' := by rw [P873.read_request] at hc'; exact hc'
    split_ifs at hd with h0
    · obtain rfl := Option.some.inj hd
      rw [h0.2] at hf; cases hf
    · obtain rfl := Option.some.inj hd
      have hD' : (readMosaicPiece x P (mosaicRequests c.key.requests) m (compiledLayout c b).terminals[r] (.terminal a t)).terminalCell = some D :=
        hg ▸ hD
      obtain ⟨κ, h1, h2⟩ := terminal_name (i := i) hr hjl hq' hD'
      obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
      have hz0 : mosaicState x a (requestStep x P (mosaicRequests c.key.requests) m a t) = some z := hz
      have hz' := hz0
      rw [P874.requestState_eq hc'', P874.requestTrace_eq hc''] at hz'
      have h3 : ¬ (requestStep x P (mosaicRequests c.key.requests) m a t = 0 ∧ c'.fresh = true) := h0
      rw [ite_eq_right (by
        rintro ⟨q1, q2⟩
        have hq2 : mosaicCaller x (readMosaicPiece x P (mosaicRequests c.key.requests) m j (.terminal a t)).request.address = some c' := hc'
        exact h3 ⟨q1, by simpa [hq2] using q2⟩)] at hD
      subst hD
      exact ⟨κ, c', from_front hx (h1 ▸ hc'') h2 hz' h3⟩
  · rw [hrr] at hd
    have hs : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, hs, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨p', e, hp', he, -, κ, h1, h2⟩ := sweep_place (not_le.1 hi) (k := k) hrr
    obtain rfl := Option.some.inj (hp.symm.trans hp')
    unfold sweepEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e', he', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain rfl := Option.some.inj (he.symm.trans he')
    obtain rfl := Option.some.inj hd
    refine ⟨κ, c', from_kid hx (h1 ▸ hc') h2 ?_ hf⟩
    obtain ⟨-, j, a, t, u, hr', hg'⟩ := P1118.sweep_piece hp
    have := List.mem_of_getElem? (P1118.sweep_event hg' he)
    rw [hr'] at hc'
    have hc'' : mosaicCaller x a = some c' := hc'
    simpa [mosaicTrace, hc''] using this

end CriticalFK.P1882
