import CriticalFK.P1689Slot
import CriticalFK.P1687Uni

/-! P1687: two slots of a set which every listed part of the slots contains or misses as a whole are counted equally. One sample, no probability. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1687
open I01 S03 P872 P873 P865 P1343 P875 P1686 P1689
open P880 (chunkSlots)

theorem Uni.count {W : Set ℕ} {l : List ℕ} (H : Uni W l) (hl : l.Nodup) {a b : ℕ} (ha : a ∈ W) (hb : b ∈ W) :
    total l (Finsupp.single a 1) = total l (Finsupp.single b 1) := by
  rcases H with H | H
  · rw [total_none (H a ha), total_none (H b hb)]
  · rw [total_one hl (H a ha), total_one hl (H b hb)]

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode}

/-- What the window satisfies at one sample: `a₀` is the caller of the bridge and `f` its step. -/
structure Pure (x : PalmSample) (P : ℝ) (m : MosaicMarks) (h : ℕ) (i₀ : ℕ) (a₀ : S12.Address) (f : ℕ) (W : Set ℕ) : Prop where
  ring : ∀ (k : ℕ) (r : MosaicRequest), (mosaicRequests h)[k]? = some r → r.isChunk = true → ∀ o, Uni W (chunkSlots (readMosaicPiece x P (mosaicRequests h) m k r) o)
  side : ∀ (k : ℕ) (a : S12.Address) (t u v : MosaicTime), (mosaicRequests h)[k]? = some (.sweep a t u) → (v = t ∨ v = u) →
    (a.length < a₀.length ∨ a.length = a₀.length ∧ requestStep x P (mosaicRequests h) m a v ≤ f) →
      ∀ (s : F14.Side) w, mosaicState x a (requestStep x P (mosaicRequests h) m a v) = some w → Uni W (w.frame.sideList s)
  bridge : ∀ (k : ℕ) (a : S12.Address) (ε : ℚ), (mosaicRequests h)[k]? = some (.bridge a ε) → k ≠ i₀ →
    (a.length < a₀.length ∨ a.length = a₀.length ∧ requestStep x P (mosaicRequests h) m a (.beforeJump k) ≤ f) →
      ∀ z e, P965.jumpAt x P h m a k z e → Uni W e.child.boundary
  mark : ∀ (k : ℕ) (r : MosaicRequest), (mosaicRequests h)[k]? = some r → ¬ IsCentral r → ∀ J ≤ r.address.length, poolBirth x r.address = r.address.take J →
    (r.address.take J).length ≤ a₀.length →
      ∀ c : FanCaller (ST1.representative x.2.1.1.1), mosaicCaller x (r.address.take J) = some c → Uni W (c.disk.boundary.take c.sourceIndex) ∧
        ∀ N t, targetPoolIndex x r.address = some N → c.targetAt x.2.1 N = some t → Uni W (c.originalRim.take (c.originalRim.idxOf t))

theorem birth_take (x : PalmSample) (a : S12.Address) : ∃ J ≤ a.length, poolBirth x a = a.take J := by
  have key : ∀ J, ∃ J' ≤ a.length, a.take J = a.take J' := fun J => ⟨min J a.length, min_le_right _ _, by
    rcases le_total J a.length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.take_length, List.take_of_length_le h]⟩
  unfold poolBirth
  split
  · exact ⟨a.length, le_rfl, by rw [List.take_length]⟩
  · exact key _

/-- The request behind a mark. -/
theorem mark_request (hx : c.Realized x P m) {k : BirthMark} (hk : k ∈ c.key.marks) :
    ∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests c.key.requests)[i]? = some r ∧ ¬ IsCentral r ∧ k.1 = poolBirth x r.address ∧
      (k.2 = 0 ∨ ∃ N, k.2 = N + 1 ∧ targetPoolIndex x r.address = some N) := by
  have e : c.key = chartKey x c.key.requests := (congrArg FiniteChartCode.key hx.2).symm
  have e' : c.key.marks = chartMarkKeys x c.key.requests := congrArg SlotChartKey.marks e
  rw [e'] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hk)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  have use : ¬ IsCentral r → k ∈ callerMarkKeys x r.address → k.1 = poolBirth x r.address ∧
      (k.2 = 0 ∨ ∃ N, k.2 = N + 1 ∧ targetPoolIndex x r.address = some N) := by
    intro _ hk
    unfold callerMarkKeys at hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨rfl, .inl rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hk)
      exact ⟨rfl, .inr ⟨j, rfl, hj⟩⟩
  have hc : ¬ IsCentral r ∧ k ∈ callerMarkKeys x r.address := by
    split at hk
    · simp at hk
    · simp at hk
    · next h1 h2 => exact ⟨fun ⟨t, u, h⟩ => h2 t u h, hk⟩
  exact ⟨i, r, hi, hc.1, use hc.1 hc.2⟩

/-- **Equal counts.** -/
theorem Pure.counts (hx : c.Realized x P m) {i₀ : ℕ} {a₀ : S12.Address} {ε₀ : ℚ} (h0 : (mosaicRequests c.key.requests)[i₀]? = some (.bridge a₀ ε₀)) {W : Set ℕ}
    (H : Pure x P m c.key.requests i₀ a₀ (requestStep x P (mosaicRequests c.key.requests) m a₀ (.beforeJump i₀)) W) {a b : ℕ} (ha : a ∈ W) (hb : b ∈ W) :
    (∀ o r, ringCount c.key.requests x P m o r (Finsupp.single a 1) = ringCount c.key.requests x P m o r (Finsupp.single b 1)) ∧
      ∀ κ ∈ c.key.schema.first, κ ≠ .bridge i₀ → birthRank c.key.requests x P m κ ≤ birthRank c.key.requests x P m (.bridge i₀) →
        keyCount c.key.requests x P m κ (Finsupp.single a 1) = keyCount c.key.requests x P m κ (Finsupp.single b 1) := by
  have A := fine_of hx.1
  have rings : ∀ o r, ringCount c.key.requests x P m o r (Finsupp.single a 1) = ringCount c.key.requests x P m o r (Finsupp.single b 1) := by
    intro o j
    unfold ringCount
    cases hp : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j with
    | none => rfl
    | some p =>
      obtain ⟨i, r, hi, hr, rfl⟩ := chunk_piece hp
      exact (H.ring i r hi hr o).count (slots_nodup (chunk_tidy hr (A.valid i r hi)) _ _ _) ha hb
  refine ⟨rings, fun κ hmem hne hle => ?_⟩
  have first : ∀ {k : ℕ} {a' ε}, (mosaicRequests c.key.requests)[k]? = some (.bridge a' ε) →
      requestStep x P (mosaicRequests c.key.requests) m a' (.beforeJump k) = (readMosaicPiece x P (mosaicRequests c.key.requests) m k (.bridge a' ε)).first := by
    intro k a' ε hk
    have hd : designatedStep x P (mosaicRequests c.key.requests) m a' k = _ := (P1514.jump_first rfl hk (A.valid k _ hk)).1
    simp [requestStep, hd]
  have rk : ∀ {k : ℕ} {a' ε}, (mosaicRequests c.key.requests)[k]? = some (.bridge a' ε) → birthRank c.key.requests x P m (.bridge k) =
      toLex (a'.length + 1, 2 * requestStep x P (mosaicRequests c.key.requests) m a' (.beforeJump k) + 1) := by
    intro k a' ε hk
    have hg : (finiteMosaicPieces x P c.key.requests m)[k]? = some (readMosaicPiece x P (mosaicRequests c.key.requests) m k (.bridge a' ε)) := by
      rw [pieces_get, pieceAt, hk]; rfl
    simp only [birthRank, hg, Option.map_some, Option.getD_some, request_eq, MosaicRequest.address]
    rw [first hk]
  rw [rk h0] at hle
  have sweep : ∀ s' j', κ = sweepKey s' j' → keyCount c.key.requests x P m κ (Finsupp.single a 1) = keyCount c.key.requests x P m κ (Finsupp.single b 1) := by
    rintro s' j' rfl
    obtain ⟨i', a', t', u', hi', rfl⟩ := key_sweep hmem
    obtain ⟨d', z1, z2, hd', hz1, hz2, hb1, ha1, hlt', hv2⟩ := sweep_data (A.valid i' _ hi')
    have hp' : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (sweepRank (mosaicRequests c.key.requests) i') = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i' (.sweep a' t' u')) :=
      sweep_value hi' rfl
    have hr' : birthRank c.key.requests x P m (sweepKey s' (sweepRank (mosaicRequests c.key.requests) i')) = toLex (a'.length + 1, 2 * requestStep x P (mosaicRequests c.key.requests) m a' u') := by
      cases s' <;> simp only [sweepKey, birthRank, hp', Option.map_some, Option.getD_some, request_eq] <;> rfl
    rw [hr', Prod.Lex.toLex_le_toLex] at hle
    have c1 : a'.length < a₀.length ∨ a'.length = a₀.length ∧ requestStep x P (mosaicRequests c.key.requests) m a' u' ≤ requestStep x P (mosaicRequests c.key.requests) m a₀ (.beforeJump i₀) := by
      rcases hle with h | h <;> dsimp only at h <;> omega
    have k1 := (H.side i' a' t' u' u' hi' (.inr rfl) c1 s' z2 hz2).count (state_side ⟨a', _, hz2⟩ s') ha hb
    have k2 := (H.side i' a' t' u' t' hi' (.inl rfl) (c1.imp_right fun h => ⟨h.1, hlt'.le.trans h.2⟩) s' z1 hz1).count (state_side ⟨a', _, hz1⟩ s') ha hb
    rw [count_key]
    unfold sideCount
    simp only [hp']
    rw [hb1, ha1, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, LinearMap.sub_apply, LinearMap.sub_apply, k1, k2]
  cases κ with
  | outer j => exact rings true j
  | sweepLeft j => exact sweep .left j rfl
  | sweepRight j => exact sweep .right j rfl
  | bridge i' =>
    obtain ⟨l', hl'⟩ := List.mem_iff_getElem.1 hmem
    obtain ⟨hl1, hl2⟩ := hl'
    obtain ⟨n', a', ε, h1, h2⟩ := P876.bridge_key (c := c) (i := ⟨l', hl1⟩) (by
      show P553.coordinateFamily c.key.schema.first[l'] = 1
      rw [hl2]; rfl)
    have h1' : S12.CoordinateKey.bridge i' = .bridge n' := hl2.symm.trans h1
    cases h1'
    have hv' := A.valid i' _ h2
    obtain ⟨p, z1, e, s1, j1, g1, g2, g3, g4, g5⟩ := P876.bridge_piece h2 hx.1.2.1
    obtain ⟨z2, e2, f1, f2, f3, f4⟩ := jump_before h2 rfl hv'
    have hg : (finiteMosaicPieces x P c.key.requests m)[i']? = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i' (.bridge a' ε)) := by
      rw [pieces_get, pieceAt, h2]; rfl
    cases hg.symm.trans g1
    cases f3.symm.trans g2
    cases f4.symm.trans g3
    rw [rk h2, Prod.Lex.toLex_le_toLex] at hle
    have c1 : a'.length < a₀.length ∨ a'.length = a₀.length ∧ requestStep x P (mosaicRequests c.key.requests) m a' (.beforeJump i') ≤ requestStep x P (mosaicRequests c.key.requests) m a₀ (.beforeJump i₀) := by
      rcases hle with h | h <;> dsimp only at h <;> omega
    have U := H.bridge i' a' ε h2 (fun h => hne (h ▸ rfl)) c1 _ _ ⟨by rw [first h2]; exact f1, by rw [first h2]; exact f2⟩
    simp only [keyCount, bridgeCount, hg, Option.bind_some, g3, List.head?_cons, g4]
    exact U.count (P876.child_nodup g5) ha hb
  | freshMark b' j =>
    have hmk : ∃ k ∈ c.key.marks, Encodable.encode k.1 = b' ∧ k.2 = j := by
      rcases List.mem_append.1 hmem with h | h
      · have := (List.mem_filter.1 h).2; simp at this
      · obtain ⟨k, hk, h⟩ := List.mem_map.1 h
        cases h; exact ⟨k, hk, rfl, rfl⟩
    obtain ⟨⟨a', j'⟩, hka, rfl, rfl⟩ := hmk
    obtain ⟨i', r, hi', hc', hb', hj'⟩ := mark_request hx hka
    obtain ⟨J, hJ, hJ'⟩ := birth_take x r.address
    dsimp only at hb' hj'
    rw [hJ'] at hb'
    subst hb'
    simp only [birthRank, Encodable.encodek, Option.getD_some, Prod.Lex.toLex_le_toLex] at hle
    simp only [keyCount, markCount, Encodable.encodek, Option.getD_some]
    cases hcc : mosaicCaller x (r.address.take J) with
    | none => rfl
    | some d' =>
      obtain ⟨u1, u2⟩ := H.mark i' r hi' hc' J hJ hJ' (by rcases hle with h | h <;> omega) d' hcc
      have K := P964.clear_mosaic _ hcc
      rcases hj' with rfl | ⟨N, rfl, hN⟩
      · exact u1.count ((P656.boundary_nodup _ K.inj).sublist (List.take_sublist _ _)) ha hb
      · dsimp only
        cases ht : d'.targetAt x.2.1 N with
        | none => rfl
        | some t => exact (u2 N t hN ht).count (K.nodup.sublist (List.take_sublist _ _)) ha hb

end CriticalFK.P1687
