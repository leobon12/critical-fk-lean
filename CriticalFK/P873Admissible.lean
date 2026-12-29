import CriticalFK.P873Joined

/-! P873: the remaining clauses of `finiteMosaicAdmissible` for a joined schedule. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01

/-- Interior tests follow from raw validity as soon as the time unit is positive. -/
theorem read_interior {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i k : ℕ}
    {r : MosaicRequest} (hT : 0 < F05.peelingTime P)
    (h : (readMosaicPiece x P q m i r).Valid P q m) :
    ((readMosaicPiece x P q m i r).instruction P m k).Interior := by
  cases r with
  | fresh a =>
    obtain ⟨-, -, -, c, hc, -, h0, h1, -⟩ := h
    simp only [readMosaicPiece, MosaicPiece.instruction, S12.MosaicInstruction.Interior, hc,
      Option.map_some, Option.getD_some]
    exact ⟨h0, h1⟩
  | sweep a t s =>
    obtain ⟨-, -, -, -, -, hlt, -⟩ := h
    change 0 < (((_ - _ : ℕ) : ℝ) / F05.peelingTime P)
    exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hlt) hT
  | bridge a ε =>
    simp only [MosaicPiece.instruction, read_request, S12.MosaicInstruction.Interior]
  | face a ε =>
    simp only [MosaicPiece.instruction, read_request, S12.MosaicInstruction.Interior]
  | terminal a t =>
    simp only [MosaicPiece.instruction, read_request, S12.MosaicInstruction.Interior]
  | central t s =>
    obtain ⟨-, -, -, -, -, -, -, h0, h1, hlt, -⟩ := h
    simp only [MosaicPiece.instruction, read_request, S12.MosaicInstruction.Interior]
    refine ⟨h0, ?_, h1⟩
    by_contra! hle
    exact absurd hlt (not_lt.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))))
  | chunk a ε t s =>
    simp only [MosaicPiece.instruction, read_request, S12.MosaicInstruction.Interior]
    simp only [readMosaicPiece] at h
    split at h
    · exact absurd h.2.1 (by simp)
    · obtain ⟨-, -, -, -, -, -, -, -, h0, h1, hlt, -⟩ := h
      refine ⟨h0, ?_, h1⟩
      by_contra! hle
      exact absurd hlt
        (not_lt.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))))

theorem mosaic_ordered (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    (finiteMosaic x P h m).Ordered := by
  intro i j hij
  have hm := List.mem_of_getLast? hij
  rw [List.mem_filter, List.mem_range] at hm
  refine ⟨hm.1, ?_⟩
  by_contra! hle
  have hn : (finiteMosaicPieces x P h m)[i]? = none := by
    rw [List.getElem?_eq_none_iff]
    simpa [finiteMosaic] using hle
  have := hm.2
  rw [hn] at this
  cases hj : (finiteMosaicPieces x P h m)[j]? <;> simp [hj] at this

theorem terminal_instruction {x : PalmSample} {P : ℝ} {m : MosaicMarks} {k : ℕ}
    {p : MosaicPiece x} (h : (p.instruction P m k).isTerminal = true) :
    ∃ a t, p.request = .terminal a t ∧ (p.instruction P m k).polygon = Encodable.encode a := by
  unfold MosaicPiece.instruction at h ⊢
  cases hr : p.request <;> simp only [hr, S12.MosaicInstruction.isTerminal, reduceCtorEq] at h ⊢
  exact ⟨_, _, rfl, by simp [S12.MosaicInstruction.polygon, MosaicPiece.polygon, hr,
    MosaicRequest.address]⟩

/-- Two blocks have no mark key in common. -/
def KeysApart (b c : Block) : Prop := ∀ r ∈ b.q, ∀ s ∈ c.q, ∀ (lo hi lo' hi' : ℚ) (k : ℕ),
  MosaicTime.mark lo hi k ∈ r.times → MosaicTime.mark lo' hi' k ∈ s.times → False

theorem Block.Marks.apart {b c : Block} {i j : ℕ} (hb : b.Marks i) (hc : c.Marks j) (h : i ≠ j) :
    KeysApart b c := fun r hr s hs _ _ _ _ _ h1 h2 =>
  h ((hb.2 r hr _ _ _ h1).symm.trans (hc.2 s hs _ _ _ h2))

variable {bs : List Block} (hsh : ∀ b ∈ bs, b.Shape) (x : PalmSample) (P : ℝ) (u : Seeds)
include hsh

omit hsh in
/-- One key never cuts two axes: inside of a block by its own marks, and two blocks share no key. -/
theorem joined_marks (hm : bs.Pairwise KeysApart)
    (hs : ∀ b ∈ bs, MarksSeparate b.q (fun _ => 0, b.l)) :
    MarksSeparate (joined bs) (u, joinedRanks bs) := by
  have key : ∀ {i : ℕ} {a : MosaicRequest}, (joined bs)[i]? = some a →
      ∃ (e : ℕ × ℕ) (b : Block) (r : MosaicRequest), bs[e.1]? = some b ∧ b.q[e.2]? = some r ∧
        a = renReq (place bs e.1) id r ∧ (joinedRanks bs)[i]?.getD 0 = b.l[e.2]?.getD 0 := by
    intro i a hi
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hi)
    obtain ⟨b, r, hb, hbr, -⟩ := slot_block he
    have hq : reqAt bs e = some r := by simp [reqAt, hb, hbr]
    exact ⟨e, b, r, hb, hbr, by rw [hq, Option.getD_some],
      by simp [joinedRanks, he, hb]⟩
  intro i j a a' hi hj lo hi' lo' hi'' k h h'
  obtain ⟨⟨f, i1⟩, b, r, hb, hr, rfl, hl⟩ := key hi
  obtain ⟨⟨f', j1⟩, b', r', hb', hr', rfl, hl'⟩ := key hj
  obtain ⟨k1, hk1, h1⟩ := mark_ren h
  obtain ⟨k2, hk2, h2⟩ := mark_ren h'
  change k = k1 at hk1
  change k = k2 at hk2
  subst hk1 hk2
  change _ ∧ _ ∧ markAxis ((joinedRanks bs)[i]?.getD 0) _ = markAxis ((joinedRanks bs)[j]?.getD 0) _
  rw [markAxis_ren, markAxis_ren, hl, hl']
  by_cases hf : f = f'
  · subst hf
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    exact hs b (List.mem_of_getElem? hb) i1 j1 r r' hr hr' _ _ _ _ _ h1 h2
  · exfalso
    obtain ⟨g1, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨g2, rfl⟩ := List.getElem?_eq_some_iff.mp hb'
    rcases Nat.lt_or_gt_of_ne hf with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hm _ _ g1 g2 hlt r (List.mem_of_getElem? hr) r'
        (List.mem_of_getElem? hr') _ _ _ _ _ h1 h2
    · exact List.pairwise_iff_getElem.mp hm _ _ g2 g1 hlt r' (List.mem_of_getElem? hr') r
        (List.mem_of_getElem? hr) _ _ _ _ _ h2 h1

theorem joined_shape (hm : bs.Pairwise KeysApart)
    (hs : ∀ b ∈ bs, MarksSeparate b.q (fun _ => 0, b.l)) :
    marksHaveShape (joined bs) (u, joinedRanks bs) := by
  refine ⟨by simp [joined, joinedRanks], fun k r hk hr => ?_, joined_marks u hm hs⟩
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hk)
  obtain ⟨b, r, hb, hbr, -⟩ := slot_block he
  have hq : reqAt bs e = some r := by simp [reqAt, hb, hbr]
  rw [hq, Option.getD_some, renReq_isJump] at hr
  simp only [joinedRanks, List.getElem?_map, he, Option.map_some, hb, Option.bind_some,
    (hsh b (List.mem_of_getElem? hb)).2.1 _ r hbr hr, Option.getD_some]

theorem joined_nodup : (mosaicSchema (joined bs)).first.Nodup := by
  refine schema_nodup _ fun r hr a hra => ?_
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨e, he, hre⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hk)
  obtain ⟨b, r', hb, hbr, -⟩ := slot_block he
  have hq : reqAt bs e = some r' := by simp [reqAt, hb, hbr]
  rw [hq, Option.getD_some, hra] at hre
  refine (hsh b (List.mem_of_getElem? hb)).2.2 r' (List.mem_of_getElem? hbr) a ?_
  cases r' <;> simp_all [renReq]

theorem joined_noReuse (hsep : (finiteMosaicPieces x P (code bs) (u, joinedRanks bs)).Pairwise
      MosaicPiece.Separate) :
    (finiteMosaic x P (code bs) (u, joinedRanks bs)).NoTerminalReuse := by
  intro i j hi hj hij hti
  have hi' : i < (finiteMosaicPieces x P (code bs) (u, joinedRanks bs)).length := by
    simpa [finiteMosaic] using hi
  have hj' : j < (finiteMosaicPieces x P (code bs) (u, joinedRanks bs)).length := by
    simpa [finiteMosaic] using hj
  simp only [finiteMosaic, List.getElem_map, List.getElem_zipIdx, zero_add] at hti ⊢
  obtain ⟨a, t, ha, hpa⟩ := terminal_instruction hti
  obtain ⟨e, b, r, he, hb, hr, hp⟩ := joined_get hsh x P u (List.getElem?_eq_getElem hi')
  obtain ⟨e', b', r', he', hb', hr', hp'⟩ := joined_get hsh x P u (List.getElem?_eq_getElem hj')
  have hrt : isTerminal r = true := by
    have h1 := congrArg MosaicPiece.request hp
    rw [ha, renPiece, Block.piece, read_request] at h1
    rw [← isTerminal_ren (place bs e.1) id r]
    exact (congrArg isTerminal h1).symm
  have ht' : termAt bs e' = true :=
    terminal_last hij he he' (by simp [termAt, reqAt, hb, hr, hrt])
  have hrt' : isTerminal r' = true := by simpa [termAt, reqAt, hb', hr'] using ht'
  obtain ⟨a', t', ha'⟩ : ∃ a' t', ((finiteMosaicPieces x P (code bs)
      (u, joinedRanks bs))[j]).request = .terminal a' t' := by
    rw [hp', renPiece, Block.piece, read_request]
    cases r' <;> simp_all [isTerminal, renReq]
  have hne := List.pairwise_iff_getElem.mp hsep i j hi' hj' hij
  rw [hpa]
  have hpj : (((finiteMosaicPieces x P (code bs) (u, joinedRanks bs))[j]).instruction P
      (u, joinedRanks bs) j).polygon = Encodable.encode a' := by
    simp [MosaicPiece.instruction, ha', S12.MosaicInstruction.polygon, MosaicPiece.polygon,
      MosaicRequest.address]
  rw [hpj]
  intro hee
  have haa : a = a' := Encodable.encode_injective hee
  simp only [MosaicPiece.Separate, ha, ha'] at hne
  exact hne haa

/-- **Blocks side by side.** `N` contains the names of all callers on the way to a request. -/
theorem joined_admissible (hT : 0 < F05.peelingTime P) (hap : bs.Pairwise Foreign)
    (hm : bs.Pairwise KeysApart) (hs : ∀ b ∈ bs, MarksSeparate b.q (fun _ => 0, b.l))
    (hv : ∀ (f : ℕ) (b : Block), bs[f]? = some b → b.Good x P u)
    (hc : ∀ z, ∃ (f : ℕ) (b : Block), bs[f]? = some b ∧ z ∈ b.region x P u)
    (hst : bs.Pairwise fun b c => ∀ (i : ℕ) (r : MosaicRequest) (j : ℕ) (s : MosaicRequest), b.q[i]? = some r → c.q[j]? = some s →
      Disjoint (stuff (b.piece x P u i r)) (stuff (c.piece x P u j s)))
    {N : List S12.Address} (hN : N.Pairwise (KeyNe x))
    (hin : ∀ b ∈ bs, ∀ r ∈ b.q, ∀ i ≤ r.address.length, r.address.take i ∈ N) :
    finiteMosaicAdmissible x P (code bs) (u, joinedRanks bs) := by
  have hsep := joined_separate hsh x P u hap hv
  have hval : ∀ p ∈ finiteMosaicPieces x P (code bs) (u, joinedRanks bs),
      p.Valid P (mosaicRequests (code bs)) (u, joinedRanks bs) := by
    intro p hp
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨e, b, r, -, hb, hr, rfl⟩ := joined_get hsh x P u hk
    rw [requests_code]
    exact valid_ren u (sits hb (hsh b (List.mem_of_getElem? hb)).1) P _
      ((hv _ b hb).valid _ r hr)
  have hstuff : (finiteMosaicPieces x P (code bs) (u, joinedRanks bs)).Pairwise
      fun p q => Disjoint (stuff p) (stuff q) := by
    rw [List.pairwise_iff_getElem]
    intro k k' hk hk' hkk
    obtain ⟨e, b, r, he, hb, hr, hp⟩ := joined_get hsh x P u (List.getElem?_eq_getElem hk)
    obtain ⟨e', b', r', he', hb', hr', hp'⟩ := joined_get hsh x P u (List.getElem?_eq_getElem hk')
    rw [hp, hp', stuff_ren, stuff_ren]
    by_cases hf : e.1 = e'.1
    · obtain ⟨f, i⟩ := e
      obtain ⟨f', i'⟩ := e'
      obtain rfl : f = f' := hf
      obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
      refine (hv f b hb).apart i r i' r' hr hr' ?_
      rintro rfl
      obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.mp he
      obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.mp he'
      exact hkk.ne (((slots_nodup bs).getElem_inj_iff).mp (h1'.trans h2'.symm))
    · obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hb'
      rcases Nat.lt_or_gt_of_ne hf with h | h
      · exact List.pairwise_iff_getElem.mp hst _ _ h1 h2 h _ _ _ _ hr hr'
      · exact (List.pairwise_iff_getElem.mp hst _ _ h2 h1 h _ _ _ _ hr' hr).symm
  refine ⟨?_, hval, hsep, ?_, ?_, mosaic_ordered _ _ _ _, joined_noReuse hsh x P u hsep, ?_,
    ⟨hstuff.imp fun h => (apart_of_stuff h).1, ?_, hstuff.imp fun h => (apart_of_stuff h).2⟩, ?_⟩
  · rw [requests_code]
    exact joined_shape hsh u hm hs
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨f, b, hb, i, r, hr, hz⟩ := hc z
    refine mem_iUnion₂.mpr ⟨_, List.mem_of_getElem? (joined_place hsh x P u hb hr), ?_⟩
    rw [cell_ren]
    exact hz
  · intro op hop
    obtain ⟨⟨p, k⟩, hpk, rfl⟩ := List.mem_map.mp hop
    have hp : p ∈ finiteMosaicPieces x P (code bs) (u, joinedRanks bs) := by
      obtain ⟨-, h⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mp hpk
      exact List.mem_of_getElem? h
    have hvp := hval p hp
    obtain ⟨⟨r, i⟩, -, rfl⟩ := List.mem_map.mp hp
    exact read_interior hT hvp
  · rw [requests_code]
    exact joined_nodup hsh
  · intro p hp a t hpa
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨e, b, r, -, hb, hr, rfl⟩ := joined_get hsh x P u hk
    have hrt : ∃ a' t', r = .terminal a' t' := by
      rw [renPiece, Block.piece, read_request] at hpa
      cases r <;> simp_all [renReq]
    obtain ⟨a', t', rfl⟩ := hrt
    exact (hv _ b hb).alive _ a' t' hr
  · have hreq : ∀ r ∈ mosaicRequests (code bs), ∀ i ≤ r.address.length, r.address.take i ∈ N := by
      intro r hr i hi
      rw [requests_code] at hr
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
      obtain ⟨e, he, hre⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hk)
      obtain ⟨b, r', hb, hbr, -⟩ := slot_block he
      have hq : reqAt bs e = some r' := by simp [reqAt, hb, hbr]
      rw [hq, Option.getD_some] at hre
      subst hre
      rw [renReq_address] at hi ⊢
      exact hin b (List.mem_of_getElem? hb) r' (List.mem_of_getElem? hbr) i hi
    intro r hr s hs i hi j hj c d hc hd he
    by_contra hne
    have hs' : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → KeyNe x v w := by
      intro v hv' w hw hvw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv'
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hw
      rcases lt_trichotomy k l with h | rfl | h
      · exact List.pairwise_iff_getElem.mp hN _ _ hk hl h
      · exact absurd rfl hvw
      · exact (List.pairwise_iff_getElem.mp hN _ _ hl hk h).symm
    exact hs' _ (hreq r hr i hi) _ (hreq s hs j hj) hne c d hc hd he

end CriticalFK.P873
