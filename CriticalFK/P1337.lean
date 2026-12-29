import CriticalFK.P1337Mark
import CriticalFK.P1337Size
import CriticalFK.P1337Good
import CriticalFK.P865Labels
import CriticalFK.P881Plan

/-! P1337: `P881.Gap4`, the births of the callers of a stable chart, from the histories. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1337
open I01 S08 P965 P1645 P872 P1514
open P865 (Adm adm_of firstAt pieceAt centrals isRing isBridge pieces_get firstAt_eq mem_centrals)
open P881 (coordY coordE obsAt val disc ringOf outerTotal innerTotal Expr Op run Active explores Walk Walks Births lens)
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}

theorem explores_facts {r : MosaicRequest} (h : explores r = true) : ¬ IsCentral r ∧ ∀ a, r ≠ .fresh a := by
  cases r <;> simp_all [explores, IsCentral]

theorem explores_jump {r : MosaicRequest} (h : r.isJump = true) : explores r = true := by
  cases r <;> simp_all [explores, MosaicRequest.isJump]

/-- The two states of a jump. -/
theorem jump_states {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r)
    (hr : r.isJump = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    (readMosaicPiece x P q m i r).before = mosaicState x r.address (firstAt x P m q i) ∧
      (readMosaicPiece x P q m i r).after = mosaicState x r.address (firstAt x P m q i + 1) := by
  obtain ⟨z, e, h1, h2, h3, h4⟩ := P865.jump_before hi hr hv
  rw [firstAt_eq hi]
  refine ⟨h3.trans h1.symm, ?_⟩
  obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨-, -, -, -, -, h5⟩ := step_data hd h2
  rw [h5]
  clear h1 h2 h3 h5 hv
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hr
  all_goals
    simp only [readMosaicPiece, MosaicRequest.address] at h4 ⊢
    split at h4
    · simp at h4
    · next h6 =>
      simp only [List.cons.injEq, and_true] at h4
      simp only [h4]

/-- **The shift of every working caller** is affine, without target marks. -/
theorem shift_ev (E : Env p z.1 c.key.requests z.2) (W : Walks p c z) : ∀ (N : ℕ) (a : S12.Address), a.length = N → Active c a →
    ∃ F, Good c F ∧ ∀ᶠ j in atTop, PlacedAt (p.finite j z.1) a (F (coordY p c z j) (coordE p c z j)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a haN ha
    obtain ⟨r0, hr0, rfl, hex⟩ := ha
    obtain ⟨i0, h0⟩ := List.getElem?_of_mem hr0
    obtain ⟨hc, hf⟩ := explores_facts hex
    obtain ⟨b, M, hb⟩ := key_ev E h0 hc
    have hl := alive_ev E h0 hc
    have hA := E.adm.mono fun j hj' => apart_of hj' hr0
    -- fresh exactly if the birth is the caller itself
    have fresh : ∀ᶠ j in atTop, ∀ d, mosaicCaller (p.finite j z.1) r0.address = some d → (d.fresh = true ↔ b = r0.address) := by
      filter_upwards [hA, hb] with j h1 h2 d hd
      obtain ⟨-, -, -, -, h3⟩ := birth_of h1 hd
      rw [h3, h2.1]
    by_cases hba : b = r0.address
    · refine ⟨_, Good.const 0, ?_⟩
      filter_upwards [hl, fresh] with j ⟨d, u, hd, hu⟩ h1
      exact placed_fresh hd hu ((h1 d hd).2 hba)
    have root : r0.address = [] ∨ r0.address = [0] → False := fun h => by
      obtain ⟨j, ⟨d, u, hd, hu⟩, h1⟩ := (hl.and fresh).exists
      obtain ⟨D, b', -, rfl⟩ := P964.root_call h hd
      exact hba ((h1 _ hd).1 rfl)
    obtain ⟨n, s, hn⟩ : ∃ n s, r0.address = P873.child n s := by
      rcases P1311.address_cases r0.address with h | h | h
      exacts [(root (.inl h)).elim, (root (.inr h)).elim, h]
    obtain ⟨i, r, hi, rfl, hj, hcut⟩ := cut_ev E h0 hc hf hn
    have hra : Active c r.address := ⟨r, List.mem_of_getElem? hi, rfl, explores_jump hj⟩
    obtain ⟨F, hF, hP⟩ := ih r.address.length (by rw [← haN, hn, (P1311.child_take r.address s).1]; omega) r.address rfl hra
    obtain ⟨rc, rf⟩ := explores_facts (explores_jump hj)
    obtain ⟨k, -, hk⟩ := source_ev E hi rc rf
    have hlr := alive_ev E hi rc
    -- the jump is a bridge
    have hbr : isBridge r = true := by
      obtain ⟨j, ⟨d, w, e, hd, hw, he, hd'⟩, h1, h2⟩ := (hcut.and (fresh.and E.adm)).exists
      rcases P865.jump_kind (adm_of h2) hi hj rfl he with ⟨-, h, -⟩ | ⟨⟨σ, runs, h⟩, -⟩
      · exact h
      · refine (hba ((h1 _ (hn ▸ hd')).1 ?_)).elim
        simp [detachedCaller, h, freshCaller]
    -- its place in the history
    obtain ⟨ops, hw⟩ := W r.address hra
    obtain ⟨m, o, ho, hio⟩ := hw.all i r hi rfl (.inl hj)
    have hbe := hw.belongs o (List.mem_of_getElem? ho)
    have hle := hw.lengths m o ho i hio
    obtain ⟨σ, rfl⟩ : ∃ σ, o = .bridge i σ := by
      cases o with
      | sweep i' =>
        obtain rfl := Finset.mem_singleton.1 hio
        obtain ⟨t, u, h⟩ := hbe
        rw [Option.some.inj (hi.symm.trans h)] at hj; cases hj
      | bridge i' σ => obtain rfl := Finset.mem_singleton.1 hio; exact ⟨σ, rfl⟩
      | ring i' σ =>
        obtain ⟨r', h1, h2⟩ := P881.ring_chunk hio
        rw [← Option.some.inj (hi.symm.trans h1)] at h2
        revert hbr h2
        cases r <;> simp [isBridge, MosaicRequest.isChunk]
    have main : ∀ᶠ j in atTop, PlacedAt (p.finite j z.1) r0.address (match σ with
        | .left => F (coordY p c z j) (coordE p c z j) - (run c (ringOf p c z) (coordY p c z j) ops 0 m).1 + 1
        | .right => F (coordY p c z j) (coordE p c z j) + k.size c (ringOf p c z) (coordY p c z j) (coordE p c z j) +
            (run c (ringOf p c z) (coordY p c z j) ops 0 m).2 - val c (coordY p c z j) (.bridge i)) := by
      filter_upwards [hcut, hP, hle, hk, hlr, hl, fresh, E.adm] with j ⟨d, w, e, hd, hw, he, hd'⟩ h1 ⟨h2, h3⟩ h4 ⟨d2, u2, hd2, hu2⟩ ⟨d3, u3, hd3, hu3⟩ h5 h6
      cases hd.symm.trans hd2
      rw [← hn] at hd'
      cases hd'.symm.trans hd3
      have A := adm_of h6
      obtain ⟨s', l, hs⟩ : ∃ s' l, e.step = .bridge s' l := by
        rcases P865.jump_kind A hi hj rfl he with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact h
        · rw [hbr] at h; cases h
      have hval := val_bridge hi hbr A he hs
      have hnf : (detachedCaller (p.finite j z.1).2.1 d e).fresh = false := by
        rw [← Bool.not_eq_true, h5 _ hd']; exact hba
      have hR := placed_child h1 hd hw he hs hd' hnf hu3
      have hrim := rim_sides hd hu2
      -- the history in numbers
      have hbef : P881.before c i (p.finite j z.1) (p.scale j) z.2 =
          lens (mosaicState (p.finite j z.1) r.address (firstAt (p.finite j z.1) (p.scale j) z.2 (mosaicRequests c.key.requests) i)) := by
        simp only [P881.before, pieces_get, pieceAt, hi, Option.map_some, Option.bind_some, (jump_states hi hj (A.valid i r hi)).1]
      have haft : P881.after c i (p.finite j z.1) (p.scale j) z.2 =
          lens (mosaicState (p.finite j z.1) r.address (firstAt (p.finite j z.1) (p.scale j) z.2 (mosaicRequests c.key.requests) i + 1)) := by
        simp only [P881.after, pieces_get, pieceAt, hi, Option.map_some, Option.bind_some, (jump_states hi hj (A.valid i r hi)).2]
      rw [hbef, lens_side, run_add] at h2
      rw [haft, lens_side] at h3
      simp only [run, ho] at h3
      rw [run_add] at h3
      have hbi : P881.birth r.address (p.finite j z.1) (p.scale j) z.2 = ((sideLen (p.finite j z.1) r.address 0 .left : ℤ), (sideLen (p.finite j z.1) r.address 0 .right : ℤ)) :=
        lens_side 0
      rw [hbi] at h2 h3
      have hlt := bridge_lens hw he hs
      have a1 := congrArg Prod.fst h2
      have a2 := congrArg Prod.snd h2
      have a3 := congrArg Prod.fst h3
      have a4 := congrArg Prod.snd h3
      cases s' <;> cases σ <;> simp only [Op.step, P881.shift, Prod.fst_add, Prod.snd_add] at a1 a2 a3 a4 hR ⊢
      · convert hR using 1; omega
      · exfalso; omega
      · exfalso; omega
      · convert hR using 1; rw [hval, ← h4, hrim]; omega
    cases σ with
    | left => exact ⟨_, (hF.sub (Good.run _ ops m).1).add (Good.const 1), main⟩
    | right => exact ⟨_, ((hF.add (Good.size _ k)).add (Good.run _ ops m).2).sub (Good.val (by simp)), main⟩

/-- The coordinate of the target mark. -/
theorem coord_ev (E : Env p z.1 c.key.requests z.2) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2) {a : S12.Address}
    (ha : Active c a) : ∃ (t : Fin c.key.schema.first.length) (b : S12.Address) (N : ℕ),
      c.key.schema.first[t] = .freshMark (Encodable.encode b) (N + 1) ∧
      ∀ᶠ j in atTop, poolBirth (p.finite j z.1) a = b ∧ targetPoolIndex (p.finite j z.1) a = some N ∧
        coordY p c z j t = markOf (p.finite j z.1) a := by
  obtain ⟨r0, hr0, rfl, hex⟩ := ha
  obtain ⟨i0, h0⟩ := List.getElem?_of_mem hr0
  obtain ⟨hc, hf⟩ := explores_facts hex
  obtain ⟨b, N, hb⟩ := key_ev E h0 hc
  have hm : (b, N + 1) ∈ c.key.marks := by
    obtain ⟨j, h1, h2, h3⟩ := (hb.and hR).exists
    have e : c.key.marks = chartMarkKeys (p.finite j z.1) c.key.requests := by
      conv_lhs => rw [← h3]
      rfl
    rw [e]
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨r0, hr0, ?_⟩)
    have : (b, N + 1) ∈ callerMarkKeys (p.finite j z.1) r0.address := by
      unfold callerMarkKeys; rw [h1.1, h1.2]; simp
    split
    · cases hex
    · cases hex
    · exact this
  have hk : S12.CoordinateKey.freshMark (Encodable.encode b) (N + 1) ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.2 ⟨(b, N + 1), hm, rfl⟩)
  have hlt := List.idxOf_lt_length_iff.mpr hk
  have he : c.key.schema.first[(⟨_, hlt⟩ : Fin c.key.schema.first.length)] = .freshMark (Encodable.encode b) (N + 1) := List.getElem_idxOf hlt
  refine ⟨⟨_, hlt⟩, b, N, he, ?_⟩
  filter_upwards [hb, alive_ev E h0 hc, E.adm] with j h1 ⟨d, u, hd, hu⟩ h2
  refine ⟨h1.1, h1.2, ?_⟩
  rw [← mark_value (apart_of h2 hr0) hd hu h1.2, h1.1]
  simp only [coordY, chartCoordinates]
  rw [he]
  simp

/-- Some coordinate exists: the central ring has a slice. -/
theorem first_pos (E : Env p z.1 c.key.requests z.2) : 0 < c.key.schema.first.length := by
  obtain ⟨j, ⟨d, hd, -⟩, h⟩ := ((E.ready.conv.caller []).and E.adm).exists
  obtain ⟨pair, hp⟩ := P865.cut_of (x := p.finite j z.1) (n := []) hd
  obtain ⟨i, hi, -⟩ := P865.central_full (adm_of h) hp ⟨0, (P865.central_panel hp).1⟩
  obtain ⟨t, u, hi⟩ := mem_centrals.1 hi
  exact List.length_pos_of_mem (P881.key_mem (c := c) hi (k := .outer (chunkRank (P881.reqs c) i)) (by simp [requestCoordinates]) (by simp))

theorem births (E : Env p z.1 c.key.requests z.2) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2) (W : Walks p c z) :
    Births p c z := by
  have key : ∀ a, ∃ t : Fin c.key.schema.first.length, Active c a → ∃ (b : S12.Address) (N : ℕ),
      c.key.schema.first[t] = .freshMark (Encodable.encode b) (N + 1) ∧
      ∀ᶠ j in atTop, poolBirth (p.finite j z.1) a = b ∧ targetPoolIndex (p.finite j z.1) a = some N ∧
        coordY p c z j t = markOf (p.finite j z.1) a := fun a => by
    by_cases ha : Active c a
    · obtain ⟨t, h⟩ := coord_ev E hR ha; exact ⟨t, fun _ => h⟩
    · exact ⟨⟨0, first_pos E⟩, fun h => (ha h).elim⟩
  choose t ht using key
  refine ⟨t, fun a a' ha ha' h => ?_, fun a ha => ?_, fun a ha => ?_, fun i a hi => ?_⟩
  · obtain ⟨b, N, h1, h2⟩ := ht a ha
    obtain ⟨b', N', h1', h2'⟩ := ht a' ha'
    rw [h, h1'] at h1
    simp only [S12.CoordinateKey.freshMark.injEq, Encodable.encode_inj, Nat.add_right_cancel_iff] at h1
    obtain ⟨r, hr, rfl, hex⟩ := ha
    obtain ⟨r', hr', rfl, hex'⟩ := ha'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    obtain ⟨i', hi'⟩ := List.getElem?_of_mem hr'
    have hc := (explores_facts hex).1
    have hc' := (explores_facts hex').1
    obtain ⟨j, k1, k2, ⟨d, u, hd, hu⟩, ⟨d', u', hd', hu'⟩, k3, k4⟩ := (h2.and (h2'.and ((alive_ev E hi hc).and ((alive_ev E hi' hc').and
      (E.adm.and (sit_ev E.typ)))))).exists
    exact key_inj (adm_of k3) k4 (named_of_occurs (occurs_of hi hc)) (named_of_occurs (occurs_of hi' hc')) (apart_of k3 hr) (apart_of k3 hr')
      hd hu hd' hu' (by rw [k1.1, k2.1, h1.1]) (by rw [k1.2.1, k2.2.1, h1.2])
  · obtain ⟨b, N, h1, -⟩ := ht a ha
    exact ⟨_, N, h1⟩
  · obtain ⟨b, N, h1, h2⟩ := ht a ha
    obtain ⟨F, hF, h3⟩ := shift_ev E W _ a rfl ha
    obtain ⟨g, hg, hg'⟩ := (Good.const (c := c) (-1)).sub hF
    obtain ⟨r, hr, rfl, hex⟩ := ha
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    obtain ⟨hc, hf⟩ := explores_facts hex
    obtain ⟨k, hk, h4⟩ := source_ev E hi hc hf
    refine ⟨1, g, k, .inl rfl, hk, fun a' ha' _ => ?_, ?_⟩
    · obtain ⟨b', N', h5, -⟩ := ht a' ha'
      exact hg' _ _ _ h5
    filter_upwards [h2, h3, h4, alive_ev E hi hc] with j k1 k2 k3 ⟨d, u, hd, hu⟩
    have hbi : P881.birth r.address (p.finite j z.1) (p.scale j) z.2 = ((sideLen (p.finite j z.1) r.address 0 .left : ℤ), (sideLen (p.finite j z.1) r.address 0 .right : ℤ)) :=
      lens_side 0
    have k4 := left_of k2 hd hu
    have k5 := rim_sides hd hu
    dsimp only
    rw [hbi, ← k3, k5, hg, k1.2.2, k4]
    exact ⟨by ring, rfl⟩
  · obtain ⟨k, hk, h1⟩ := source_ev E hi (by simp [IsCentral]) (by simp)
    refine ⟨k, hk, ?_⟩
    filter_upwards [h1, alive_ev E hi (by simp [IsCentral])] with j k1 ⟨d, u, hd, _⟩
    exact (terminal_rim hi hd).trans k1

/-- **The births**, from the two named statements about the limit tree. -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P881.Gap4 := by
  intro Ω _ p hp c _ bound
  filter_upwards [env_ae hT hF hp c.key.requests] with z hz hs W
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := Filter.Eventually.mono hs fun j hj => hj.2
  exact births (hz (hR.mono fun j hj => hj.1)) hR W

end CriticalFK.P1337
#print axioms CriticalFK.P1337.Gap4_of
