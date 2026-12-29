import CriticalFK.P2115Rings
import CriticalFK.P1989Whole

/-! P2115: callers which are kept whole, and so all interfaces, both sequences at once. The text of `P1989Whole`, `P1989`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)
open P1989 (frame_ports reads_rim rimZ_at rimZ_root)

variable {D : Duo} {n : Bool × ℕ → S12.Address}

/-- The target of a caller which is no fresh disk is a marked place, also if the caller is kept whole. -/
theorem rp_target (hn : D.Cal n) (hf : ∀ᶠ z in D.F, P866.freshAt (D.Z z).x (n z) = some false) : D.RP n fun z => targetAt (D.Z z).x (n z) := by
  by_cases h : ∃ z, (D.Z z).Explored (n z)
  · obtain ⟨⟨b, j⟩, i', r', h1, h2, h3⟩ := h
    refine rp_tgt ⟨hn, D.ev.2 fun b' => .of_forall fun j' => ?_⟩
    obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
    obtain ⟨s, k1, k2, _, _, _, k3, _⟩ := owner b' hr hk h1 h2
    exact ⟨i', s, k1, k2, k3.trans h3⟩
  · push Not at h
    exact rp_of (q := .loose) (hf.mono fun z hz => .loose ⟨h z, hz⟩)

theorem start_port {S : Stage} {a : S12.Address} {i : ℕ} (hi : (mosaicRequests S.h)[i]? = some (.terminal a .start)) (k : ℕ) {z} (hz : mosaicState S.x a 0 = some z) {d} (hd : mosaicCaller S.x a = some d) :
    (chartInterface S.x S.P S.h S.m (i, false, k)).map Prod.fst = (((if d.fresh = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD []).map Prod.fst := by
  have h0 : requestStep S.x S.P (mosaicRequests S.h) S.m a .start = 0 := rfl
  rw [stop_ports hi k _ _ (z := z) (by rw [h0]; exact hz)]
  simp only [h0, hd, Option.map_some, Option.getD_some, true_and]

/-- **A caller which is kept whole.** -/
theorem whole {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hs : ∃ a t, r = .terminal a t) (hx : P866.explores r = false) (k : ℕ) :
    Good D.world (D.lab i false k) := by
  have C := D.ctx
  have hn := cal_of hr
  have hn' : D.world.Cal (D.name i r.address.length) := hn
  have E : ∀ b, (mosaicRequests (D.A b).h)[i]? = some (.terminal (D.name i r.address.length (b,0)) .start) := fun b => by
    obtain ⟨t, h1, h2⟩ := term_some hr hs b
    rw [hx] at h2
    cases t <;> first | exact h1 | cases h2
  have P : ∀ᶠ z in D.F, ∃ d y, mosaicCaller (D.Z z).x (D.name i r.address.length z) = some d ∧ mosaicState (D.Z z).x (D.name i r.address.length z) 0 = some y ∧ y.disk = d.disk ∧
      y = ⟨d.disk, frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active))⟩ ∧
      ∀ k, D.lab i false k z = (((if d.fresh = true then [y.disk.boundary.zipIdx] else [(y.frame.active :: y.frame.left.reverse ++ [y.frame.target]).zipIdx, sideLabels y.frame .right])[k]?).getD []).map Prod.fst := by
    filter_upwards [known hn] with ⟨b, j⟩ ⟨d, hd⟩
    obtain ⟨y, hy, hy'⟩ := P1648.zero_state hd
    refine ⟨d, y, hd, hy, hy', ?_, fun k => start_port (S := D.Z (b,j)) (E b) k hy hd⟩
    have := P874.requestState_zero hd
    rw [hy] at this
    exact Option.some.inj this
  have Fr : Settles D.F fun z => P866.freshAt (D.Z z).x (D.name i r.address.length z) = some true := by
    refine settle ((D.up D.walk).mono fun j W => ?_)
    obtain ⟨r', hr'⟩ := partner false true hr
    have := W.fresh i r r' r.address.length hr hr' le_rfl
    rw [show D.name i r.address.length (false,j) = r.address.take r.address.length from (name_at false i _ j).trans (nm_eq hr _),
      show D.name i r.address.length (true,j) = r'.address.take r.address.length from (name_at true i _ j).trans (nm_eq hr' _)]
    exact iff_of_eq (congrArg (· = some true) this)
  rcases Fr with hf | hf
  · -- a fresh disk shows its rim
    rcases k with - | k
    · refine Good.arc C hn' (A := fun _ => 0) (B := fun z => rimLen (D.Z z).x (D.name i r.address.length z)) (rp_const hn 0) (rp_full hn) ?_ ?_
      · change ∀ᶠ z in D.F, _
        filter_upwards [rim_big hn 0] with z h; dsimp only [world]; omega
      · change ∀ᶠ z in D.F, _
        filter_upwards [P, hf] with z ⟨d, y, h1, h2, h3, _, h4⟩ h5
        have hd : d.fresh = true := by simpa [P866.freshAt, h1] using h5
        have h6 := rim_length h1
        rw [h4 0, ite_eq_left hd, h3]
        simp only [List.getElem?_cons_zero, Option.getD_some, List.zipIdx_map_fst]
        refine reads_rim (by omega) fun k w hw => ?_
        rw [zero_add]; exact rimZ_at h1 hw
    · refine Good.nil.congr ?_
      change ∀ᶠ z in D.F, _
      filter_upwards [P, hf] with z ⟨d, y, h1, h2, h3, _, h4⟩ h5
      have hd : d.fresh = true := by simpa [P866.freshAt, h1] using h5
      rw [h4 (k + 1), ite_eq_left hd]; rfl
  -- a loose disk shows two arcs which end at its target
  have hf' : ∀ᶠ z in D.F, P866.freshAt (D.Z z).x (D.name i r.address.length z) = some false := by
    filter_upwards [hf, P] with z h1 ⟨d, _, h2, _⟩
    simp only [P866.freshAt, h2, Option.map_some, Option.some.injEq] at h1 ⊢
    simpa using h1
  have hT := rp_target hn hf'
  have e : ∀ᶠ z in D.F, ∃ d, ∃ T : ℕ, mosaicCaller (D.Z z).x (D.name i r.address.length z) = some d ∧ T < d.disk.boundary.length ∧ 1 ≤ T ∧ (T : ℤ) = targetAt (D.Z z).x (D.name i r.address.length z) ∧
      D.lab i false 0 z = d.disk.boundary.take (T + 1) ∧ D.lab i false 1 z = d.disk.boundary[0]?.getD 0 :: (d.disk.boundary.drop (T + 1)).reverse ∧
      ∀ k, D.lab i false (k + 2) z = [] := by
    filter_upwards [P, hf', rim_big hn 1] with z ⟨d, y, h1, h2, h3, h4, h5⟩ h6 ⟨h7, h8⟩
    have hd : d.fresh = false := by simpa [P866.freshAt, h1] using h6
    have h9 := (P964.clear_mosaic _ h1).shape.resolve_left fun h => by rw [hd] at h; cases h.1
    have hTT : (d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active) : ℤ) = targetAt (D.Z z).x (D.name i r.address.length z) := by simp [targetAt, h1]
    have hR := rim_length h1
    rw [show d.sourceIndex = 0 from h9.2] at h4
    generalize d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active) = T at h4 hTT
    have hlt : T < d.disk.boundary.length := by omega
    obtain ⟨f1, f2⟩ := frame_ports hlt (f := y.frame) (by rw [h4])
    rw [ite_eq_right (by omega)] at f1 f2
    refine ⟨d, T, h1, hlt, by omega, hTT, ?_, ?_, fun k => ?_⟩
    · rw [h5 0, ite_eq_right (by simp [hd]), ← f1]; exact List.zipIdx_map_fst _ _
    · rw [h5 1, ite_eq_right (by simp [hd]), ← f2]; exact List.zipIdx_map_fst _ _
    · rw [h5 (k + 2), ite_eq_right (by simp [hd])]; rfl
  rcases k with - | - | k
  · refine Good.arc C hn' (A := fun _ => 0) (B := fun z => targetAt (D.Z z).x (D.name i r.address.length z) + 1) (rp_const hn 0) (rp_add hT 1) ?_ ?_
    · change ∀ᶠ z in D.F, _
      filter_upwards [rim_big hn 1] with z h; dsimp only [world]; omega
    · change ∀ᶠ z in D.F, _
      filter_upwards [e] with z ⟨d, T, h1, h2, h0, h3, h4, _⟩
      rw [h4]
      refine reads_rim (by rw [List.length_take]; omega) fun k w hw => ?_
      rw [zero_add]
      rw [List.getElem?_take] at hw
      split_ifs at hw
      exact rimZ_at h1 hw
  · have K : Good D.world fun z => (D.lab i false 1 z).reverse := by
      refine Good.arc C hn' (A := fun z => targetAt (D.Z z).x (D.name i r.address.length z) + 1) (B := fun z => rimLen (D.Z z).x (D.name i r.address.length z) + 1) (rp_add hT 1) (rp_add (rp_full hn) 1) ?_ ?_
      · change ∀ᶠ z in D.F, _
        filter_upwards [rim_big hn 1] with z h; dsimp only [world]; omega
      · change ∀ᶠ z in D.F, _
        filter_upwards [e] with z ⟨d, T, h1, h2, h0, h3, _, h4, _⟩
        have h5 := rim_length h1
        have root : d.disk.boundary[0]? = some (d.disk.boundary[0]?.getD 0) := by
          rw [List.getElem?_eq_getElem (show 0 < d.disk.boundary.length by omega)]; rfl
        rw [h4, List.reverse_cons, List.reverse_reverse]
        refine reads_rim (by simp only [List.length_append, List.length_drop, List.length_singleton]; omega) fun k w hw => ?_
        have hk := (List.getElem?_eq_some_iff.1 hw).1
        simp only [List.length_append, List.length_drop, List.length_singleton] at hk
        rw [List.getElem?_append] at hw
        split_ifs at hw with h6
        · rw [List.getElem?_drop] at hw
          rw [← h3]; exact_mod_cast rimZ_at h1 hw
        · rw [List.length_drop] at h6 hw
          obtain rfl : k = d.disk.boundary.length - (T + 1) := by omega
          obtain rfl : d.disk.boundary[0]?.getD 0 = w := by simpa using hw
          have := rimZ_root h1 root
          have e : targetAt (D.Z z).x (D.name i r.address.length z) + 1 + ((d.disk.boundary.length - (T + 1) : ℕ) : ℤ) = rimLen (D.Z z).x (D.name i r.address.length z) := by omega
          rw [← e] at this; exact this
    exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)
  · refine Good.nil.congr ?_
    change ∀ᶠ z in D.F, _
    exact e.mono fun z ⟨_, _, _, _, _, _, _, _, h⟩ => h k

/-- An interface of an unknown number. -/
theorem lab_none {S : Stage} (i : ℕ) (b : Bool) (k : ℕ) (hi : (mosaicRequests S.h)[i]? = none) : (chartInterface S.x S.P S.h S.m (i, b, k)).map Prod.fst = [] := by
  have : chartInterface S.x S.P S.h S.m (i, b, k) = [] := by
    have hget : (finiteMosaicPieces S.x S.P S.h S.m)[i]? = none := by
      simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hi, Option.map_none]
    unfold chartInterface
    dsimp only
    rw [hget]
  rw [this]; rfl

/-- **Every interface is good.** -/
theorem port (D : Duo) (i : ℕ) (b : Bool) (k : ℕ) : Good D.world (D.lab i b k) := by
  cases hr : (mosaicRequests (D.A false).h)[i]? with
  | none =>
    refine Good.nil.congr ?_
    change ∀ᶠ z in D.F, _
    refine .of_forall fun ⟨c, j⟩ => lab_none (S := D.Z (c,j)) i b k ?_
    cases h : (mosaicRequests (D.A c).h)[i]? with
    | none => exact h
    | some u => obtain ⟨u', h'⟩ := partner c false h; rw [hr] at h'; cases h'
  | some r =>
    -- pieces without interfaces on one side
    have mute : (∀ (S : Stage) (r' : MosaicRequest), (mosaicRequests S.h)[i]? = some r' → r'.isSweep = r.isSweep → r'.isChunk = r.isChunk → isRing r' = isRing r → r'.isJump = r.isJump → P866.moves r' = P866.moves r →
        (chartInterface S.x S.P S.h S.m (i, b, k)).map Prod.fst = []) → Good D.world (D.lab i b k) := fun h => by
      refine Good.nil.congr ?_
      change ∀ᶠ z in D.F, _
      refine .of_forall fun ⟨c, j⟩ => ?_
      obtain ⟨u, h1, _, h2, h3, h4, _, h5, h6⟩ := req_at hr c
      exact h (D.Z (c,j)) u h1 h6 h5 h4 h2 h3
    have quiet : b = true → r.isSweep = false → r.isChunk = false → Good D.world (D.lab i b k) := fun hb h1 h2 => mute fun S r' h3 h4 h5 _ _ _ => by
      subst hb
      rw [P965.quiet_port fun r'' hr'' => by cases h3.symm.trans hr''; exact ⟨h4.trans h1, h5.trans h2⟩]; rfl
    have dumb : b = false → P866.moves r = false → Good D.world (D.lab i b k) := fun hb h1 => mute fun S r' h3 _ _ _ _ h4 => by
      subst hb
      have h4 := h4.trans h1
      rw [P1647.interface_eq _ _ h3]
      cases r' <;> first | (cases h4; done) | rfl
    cases b
    · cases r with
      | fresh a => exact dumb rfl rfl
      | central a b => exact dumb rfl rfl
      | sweep n t u => exact sweep hr rfl false k
      | terminal n t =>
        cases hx : P866.explores (.terminal n t) with
        | false => exact whole hr ⟨n, t, rfl⟩ hx k
        | true => exact stop hr ⟨n, t, rfl⟩ hx k
      | bridge n ε => exact jump_in hr rfl k
      | face n ε => exact jump_in hr rfl k
      | chunk n ε t u => exact jump_in hr rfl k
    · have ring : isRing r = true → Good D.world (D.lab i true k) := fun hR => by
        rcases k with - | - | k
        · exact outer hr hR
        · exact inner hr hR
        · refine Good.nil.congr ?_
          change ∀ᶠ z in D.F, _
          refine D.ev.2 fun c => ?_
          obtain ⟨u, h1, _, _, _, h5, _⟩ := req_at hr c
          filter_upwards [D.up (valid_at h1)] with j hv
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h2⟩ := P1648.face_read h1 (h5.trans hR) hv
          exact congrArg (List.map Prod.fst) (h2 k)
      cases r with
      | fresh a => exact quiet rfl rfl rfl
      | central a b => exact central hr k
      | sweep n t u => exact sweep hr rfl true k
      | terminal n t => exact quiet rfl rfl rfl
      | bridge n ε => exact quiet rfl rfl rfl
      | face n ε => exact ring rfl
      | chunk n ε t u => exact ring rfl

end CriticalFK.P2115.Duo
