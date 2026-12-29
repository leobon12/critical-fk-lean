import CriticalFK.P1404Off
import CriticalFK.P1118
import CriticalFK.P1404Resample

/-! P1404: the private seeds of a chart are neither a sign of an exposed ring nor a seed of a needed caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ}

theorem alive_of {c : FiniteChartCode} {m : MosaicMarks} (h : Good c P x m) : Alive x P (mosaicRequests c.key.requests) m where
  toAdm := adm_of h.1.1
  live := fun i r hi hr => by
    have hg : (finiteMosaicPieces x P c.key.requests m)[i]? = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) := by
      rw [pieces_get, pieceAt, hi]; rfl
    exact h.2.1 _ (List.mem_of_getElem? hg) (by rw [request_eq]; exact hr)

theorem kept_of {h : ℕ} {m : MosaicMarks} {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {s : P1118.Place}
    (hD : P1118.At x P h m D s) : ∃ i, Kept x P (mosaicRequests h) m i D := by
  have hf := hD.fit
  rcases s with j | ⟨r, k⟩
  · obtain ⟨p, a, t, hp, hr, hD⟩ := hD
    have hq := P1118.piece_get hp
    have hd := (P1118.terminal_darts hp hr hD).2
    rw [hr] at hq
    have hp' := hp
    rw [pieces_get, pieceAt] at hp'
    obtain ⟨r0, h1, h2⟩ := Option.map_eq_some_iff.mp hp'
    obtain rfl : r0 = .terminal a t := by rw [← hr, ← h2, request_eq]
    obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.mp hD
    refine ⟨j, hf, _, h1, .inl ⟨a, t, z, rfl, ?_, ?_⟩⟩
    · rw [hq] at hz; exact hz
    · rw [hd]; unfold MosaicPiece.ownedDarts; rw [hr, hz]; rfl
  · obtain ⟨p, e, hp, he, rfl⟩ := hD
    obtain ⟨hm, -, a, t, u, hr, -⟩ := P1118.sweep_piece hp
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    have hg := P1118.piece_get hj
    rw [hr] at hg
    rw [pieces_get, pieceAt] at hj
    obtain ⟨r0, h1, h2⟩ := Option.map_eq_some_iff.mp hj
    obtain rfl : r0 = .sweep a t u := by rw [← hr, ← h2, request_eq]
    have hev := P1118.sweep_event hg he
    refine ⟨j, hf, _, h1, .inr ⟨a, t, u, p.first + k, e, rfl, ?_, ?_, hev, rfl⟩⟩
    · rw [← hg]; omega
    · rw [← hg]
      have h3 : p.events.length ≤ p.last - p.first := by rw [hg]; exact List.length_take_le _ _
      have h4 := (List.getElem?_eq_some_iff.mp he).1
      omega

/-- A private seed belongs to a rank or is the image of a local key of a retained disk. -/
theorem private_key {c : FiniteChartCode} {m : MosaicMarks} (h : c.Realized x P m) {s : SeedKey}
    (hs : s ∈ range (P1118.listIndex c (P1118.listsOf c x P m))) : s.1 = 5 ∨
      ∃ (i : ℕ) (D : _) (J : JoinedDisk D.filling.1 D.filling.2) (q : SeedKey), Kept x P (mosaicRequests c.key.requests) m i D ∧
        P1118.moved D J q = some s := by
  obtain ⟨t, hs⟩ := hs
  unfold P1118.listIndex at hs
  rw [P1118.listsOf_get] at hs
  have hs : P1118.readKey c (M := ST1.representative x.2.1.1.1) (P562.actualBlockDiskRepaired c t.1 x P m t.2.1) t = s := hs
  have h0 := hs
  rcases P1118.readKey_cases c (P562.actualBlockDiskRepaired c t.1 x P m t.2.1) t with h1 | ⟨D, J, hD, hJ, h1⟩
  · exact .inl (congrArg Prod.fst (hs.symm.trans h1))
  · obtain ⟨w, -, hw⟩ := P1118.disk_place h hD
    obtain ⟨i, hi⟩ := kept_of hw
    have h2 := h0.symm.trans h1
    rw [h2]
    unfold P1118.diskIndex
    cases hm : P1118.moved D J t.2.2 with
    | none => exact .inl rfl
    | some v => exact .inr ⟨i, D, J, _, hi, hm⟩

theorem loop_out {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {J : JoinedDisk D.filling.1 D.filling.2} (hD : P1118.Fit D)
    {t : ST1.Flag (ST4.size x.1)} (ht : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∉ range D.dart) {q j}
    (h : P1118.moved D J q = some (0, j, physicalLoopKey (ST1.representative x.2.1.1.1) t)) : False := by
  unfold P1118.moved at h
  split_ifs at h with h1 h2 h3
  · obtain ⟨l, hl, h⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨a, t', u, -, -, hu, he⟩ := P659.translatedLoop_some hl
    simp only [Prod.mk.injEq] at h
    obtain ⟨b, hb⟩ := P1118.exact_whole hD.exact hu (he.trans h.2.2)
    exact ht ⟨b, hb⟩
  · obtain ⟨l, hl, h⟩ := Option.map_eq_some_iff.mp h
    have := congrArg Prod.fst h
    dsimp only at this
    rcases h3 with h3 | h3 <;> rw [h3] at this <;> exact absurd this (by decide)

theorem slot_out {a : S12.Address} {c} (hc : mosaicCaller x a = some c)
    {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {J : JoinedDisk D.filling.1 D.filling.2} (hD : P1118.Fit D)
    (hm : Misses x a (range D.dart)) {q ch j} (hch : ch ≠ 0) (h : P1118.moved D J q = some (ch, c.disk.key, j)) : False := by
  obtain ⟨c', hc', k, hk, hmk⟩ := hm
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain ⟨φ, hφ⟩ := hD.names (J := J)
  unfold P1118.moved at h
  split_ifs at h with h1 h2 h3
  · obtain ⟨l, hl, h⟩ := Option.map_eq_some_iff.mp h
    exact hch (congrArg Prod.fst h).symm
  · obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
    have hbk : b = c.disk.key := congrArg (fun q : SeedKey => q.2.1) h
    subst hbk
    obtain ⟨c0, l, -, -, -, -, hl, hv⟩ := P659.birthMap_some (P1118.birth_map hφ hb)
    simp only [EmbeddedDisk.key, List.cons.injEq] at hv
    have hk' : k ∈ P659.sortedImage φ l := by
      rw [← hv.2.2, List.mem_mergeSort]; exact hk
    have : ∃ i ∈ l, φ i = k := by simpa [P659.sortedImage] using hk'
    obtain ⟨i, hi, hik⟩ := this
    obtain ⟨d, rfl⟩ := hl i hi
    exact hmk _ ⟨d, rfl⟩ ((hφ d).symm.trans hik)

end CriticalFK.P1404
