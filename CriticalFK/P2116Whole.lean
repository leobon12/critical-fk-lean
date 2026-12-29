import CriticalFK.P2116Into

/-! P2116: disks which are kept whole as consumers of a sweep, both sequences at once: a fresh disk shows its rim, a disk with the target list of an earlier one shows the two arcs of its rim between the root and the target.
Then all consumers (`to_all`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 S08 P965 P873 P1514 P1649 P1995
open P2115 (Settles World Ctx Fixed kid Duo ite_const)
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

/-- A caller which is kept whole is explored by no other request. -/
theorem not_explored {S : Stage} (hA : finiteMosaicAdmissible S.x S.P S.h S.m) {i : ℕ} {a : S12.Address} (h : (mosaicRequests S.h)[i]? = some (.terminal a .start)) : ¬ S.Explored a := by
  rintro ⟨i', r, h1, h2, h3⟩
  have h1 : (mosaicRequests S.h)[i']? = some r := h1
  have A := P865.adm_of hA
  have hv := A.valid i' r h1
  have hne : i' ≠ i := by
    rintro rfl
    cases h1.symm.trans h; cases h3
  have sp := A.separate i' r i _ h1 h hne
  unfold MosaicPiece.Separate at sp
  rw [P865.request_eq, P865.request_eq] at sp
  have f0 : (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i (.terminal a .start)).first = 0 := rfl
  have ju : ∀ {f ε}, r.isJump = true → jumpOf r = some (f, ε) → (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i' r).last ≤ 0 → False := fun {f ε} hj hf h => by
    obtain ⟨⟨k, e⟩, he⟩ := Option.isSome_iff_exists.1 (show (mosaicJump S.x r.address S.P ε f (S.m.2[i']?.getD 0)).isSome = true by
      cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact P1311.jump_piece rfl hv)
    obtain ⟨e1, e2, -⟩ := P2110.jump_steps (S := S) h1 hf he
    unfold Stage.last at e2; rw [P2110.piece_eq h1] at e2
    have e2 : (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i' r).last = k + 1 := e2
    omega
  cases r with
  | fresh => cases h3
  | central => cases h3
  | terminal b t => exact sp h2
  | sweep b t u => have := sp h2; rw [f0] at this; have := hv.2.2.2.2.2.1; omega
  | bridge b ε => exact ju rfl rfl (f0 ▸ sp h2)
  | face b ε => exact ju rfl rfl (f0 ▸ sp h2)
  | chunk b ε t u => exact ju rfl rfl (f0 ▸ sp h2)

theorem rim_at {x : PalmSample} {n : S12.Address} {d} (hd : mosaicCaller x n = some d) {p v : ℕ} : Rim x n p v ↔ d.disk.boundary[p]? = some v :=
  ⟨fun ⟨d', h1, h2⟩ => by cases hd.symm.trans h1; exact h2, fun h => ⟨d, hd, h⟩⟩

variable {D : Duo} (G : ∀ b, P1338.Good (D.A b).p (D.A b).ω (D.A b).h (D.A b).m) (K : ∀ b, ∃ l, ∀ᶠ j in atTop, chartMarkKeys ((D.A b).p.finite j (D.A b).ω) (D.A b).h = l)
variable {i k i' k' : ℕ} {r r' : MosaicRequest}

include G K in
/-- **Disks which are kept whole as consumers.** -/
theorem to_whole (P : Src D i k r) (hr' : (mosaicRequests (D.A false).h)[i']? = some r') (hs : ∃ a t, r' = .terminal a t) (hx : P866.explores r' = false) (hk : k' < 2) :
    Fixed D.world.F fun z => carry2 (port D i true k z) (port D i' false k' z) := by
  have C := D.ctx
  have hn := Duo.cal_of hr'
  have hn' : D.world.Cal (D.name i' r'.address.length) := hn
  have E : ∀ b, (mosaicRequests (D.A b).h)[i']? = some (.terminal (D.name i' r'.address.length (b,0)) .start) := fun b => by
    obtain ⟨t, h1, h2⟩ := Duo.term_some hr' hs b
    rw [hx] at h2
    cases t <;> first | exact h1 | cases h2
  have hw : ¬ D.world.Rd (D.name i' r'.address.length) := fun ⟨_, h⟩ => by
    obtain ⟨j, h1, h2⟩ := ((D.ev.1 h false).and (D.up (D.E false).adm)).exists
    exact not_explored (S := (D.A false).stage j) h2 (E false) h1
  have L : ∀ᶠ z in D.F, ∃ d, mosaicCaller (D.Z z).x (D.name i' r'.address.length z) = some d ∧
      port D i' false k' z = (((if d.fresh = true then [d.disk.boundary.zipIdx] else
        [((frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active))).active :: (frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active))).left.reverse ++
          [(frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active))).target]).zipIdx,
          sideLabels (frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active))) .right])[k']?).getD []) := by
    filter_upwards [Duo.known hn] with ⟨b, j⟩ ⟨d, hd⟩
    refine ⟨d, hd, ?_⟩
    have h0 : requestStep (D.Z (b,j)).x (D.Z (b,j)).P (mosaicRequests (D.A b).h) (D.Z (b,j)).m (D.name i' r'.address.length (b,0)) .start = 0 := rfl
    have hz := P874.requestState_zero hd
    refine (stop_ports (E b) k' (D.Z (b,j)).x (D.Z (b,j)).P (z := P874.start (D.Z (b,j)).x d) (by rw [h0]; exact hz)).trans ?_
    have hd' : mosaicCaller (D.Z (b,j)).x (D.name i' r'.address.length (b,0)) = some d := hd
    simp only [h0, hd', Option.map_some, Option.getD_some, true_and]
    rfl
  have Fr : Settles D.F fun z => P866.freshAt (D.Z z).x (D.name i' r'.address.length z) = some true := by
    refine Duo.settle ((D.up D.walk).mono fun j W => ?_)
    obtain ⟨r₂, hr₂⟩ := Duo.partner false true hr'
    have := W.fresh i' r' r₂ r'.address.length hr' hr₂ le_rfl
    rw [show D.name i' r'.address.length (false,j) = r'.address.take r'.address.length from (Duo.name_at false i' _ j).trans (Duo.nm_eq hr' _),
      show D.name i' r'.address.length (true,j) = r₂.address.take r'.address.length from (Duo.name_at true i' _ j).trans (Duo.nm_eq hr₂ _)]
    exact iff_of_eq (congrArg (· = some true) this)
  have hD : ∀ ε : ℤ, (ε = 1 ∧ k' = 0 ∨ ε = -1 ∧ k' = 1) → Straight D.world.F (-(sg (sideOf k) * ε)) (port D i true k) (port D i' false k') := fun ε hε => by
    refine straight G K i k i' k' ?_
    rw [← sg_nat]
    rcases hε with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> congr 2 <;> simp [sideOf, sg]
  have big := Duo.rim_big hn 1
  rcases Fr with hf | hf
  · -- a fresh disk shows its rim
    interval_cases k'
    · refine use_rim C (free G) P hn' hw (ε := 1) (lo := fun _ => 0) (hi := fun z => rimLen (D.Z z).x (D.name i' r'.address.length z)) (g := False) (Duo.rp_const hn 0) (Duo.rp_full hn) ?_
        (w := fun _ => 0) (b₀ := fun z => rimLen (D.Z z).x (D.name i' r'.address.length z)) (.inl ⟨rfl, fun _ => rfl, fun _ => rfl⟩) ?_ (hD 1 (.inl ⟨rfl, rfl⟩))
      · change ∀ᶠ z in D.F, _
        filter_upwards [big] with z h
        exact ⟨le_rfl, le_rfl, by change 0 < rimLen (D.Z z).x _; omega⟩
      · change ∀ᶠ z in D.F, _
        filter_upwards [L, hf] with z ⟨d, h1, h2⟩ h3 v b
        have hd : d.fresh = true := by simpa [P866.freshAt, h1] using h3
        have h5 := P1649.rim_length h1
        have ra : ∀ p, Rim (D.world.x z) (D.name i' r'.address.length z) p v ↔ d.disk.boundary[p]? = some v := fun p => rim_at h1
        rw [h2, ite_eq_left hd]
        change (v, b) ∈ d.disk.boundary.zipIdx ↔ _
        rw [List.mem_zipIdx_iff_getElem?]
        simp only [ra, false_and, or_false, zero_add, one_mul]
        constructor
        · intro h
          have := (List.getElem?_eq_some_iff.1 h).1
          exact ⟨b, h, by omega, by omega, rfl⟩
        · rintro ⟨p, h, -, -, h4⟩
          obtain rfl : b = p := by exact_mod_cast h4
          exact h
    · refine use_none ?_
      change ∀ᶠ z in D.F, _
      filter_upwards [L, hf] with z ⟨d, h1, h2⟩ h3
      have hd : d.fresh = true := by simpa [P866.freshAt, h1] using h3
      exact .inr (by rw [h2, ite_eq_left hd]; rfl)
  -- a loose disk shows two arcs which end at its target
  have hf' : ∀ᶠ z in D.F, P866.freshAt (D.Z z).x (D.name i' r'.address.length z) = some false := by
    filter_upwards [hf, L] with z h1 ⟨d, h2, _⟩
    simp only [P866.freshAt, h2, Option.map_some, Option.some.injEq] at h1 ⊢
    simpa using h1
  have hT := Duo.rp_target hn hf'
  have e : ∀ᶠ z in D.F, ∃ d, ∃ T : ℕ, mosaicCaller (D.Z z).x (D.name i' r'.address.length z) = some d ∧ T < d.disk.boundary.length ∧ 0 < T ∧ (T : ℤ) = targetAt (D.Z z).x (D.name i' r'.address.length z) ∧
      (d.disk.boundary.length : ℤ) = rimLen (D.Z z).x (D.name i' r'.address.length z) ∧
      port D i' false k' z = ([((frameAt d.disk.boundary 0 T).active :: (frameAt d.disk.boundary 0 T).left.reverse ++ [(frameAt d.disk.boundary 0 T).target]).zipIdx, sideLabels (frameAt d.disk.boundary 0 T) .right][k']?).getD [] := by
    filter_upwards [L, hf', big] with z ⟨d, h1, h5⟩ h6 ⟨h7, h8⟩
    have hd : d.fresh = false := by simpa [P866.freshAt, h1] using h6
    have h9 := (P964.clear_mosaic _ h1).shape.resolve_left fun h => by rw [hd] at h; cases h.1
    have hTT : (d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active) : ℤ) = targetAt (D.Z z).x (D.name i' r'.address.length z) := by simp [targetAt, h1]
    have hR := P1649.rim_length h1
    rw [ite_eq_right (by simp [hd]), show d.sourceIndex = 0 from h9.2] at h5
    generalize d.disk.boundary.idxOf ((d.target (D.Z z).x.2.1).getD d.active) = T at h5 hTT
    exact ⟨d, T, h1, by omega, by omega, hTT, by omega, h5⟩
  interval_cases k'
  · refine use_rim C (free G) P hn' hw (ε := 1) (lo := fun _ => 0) (hi := fun z => targetAt (D.Z z).x (D.name i' r'.address.length z) + 1) (g := False) (Duo.rp_const hn 0) (Duo.rp_add hT 1) ?_
      (w := fun _ => 0) (b₀ := fun z => rimLen (D.Z z).x (D.name i' r'.address.length z)) (.inl ⟨rfl, fun _ => rfl, fun _ => rfl⟩) ?_ (hD 1 (.inl ⟨rfl, rfl⟩))
    · change ∀ᶠ z in D.F, _
      filter_upwards [big] with z h
      exact ⟨le_rfl, by change _ ≤ rimLen (D.Z z).x _; omega, by change 0 < rimLen (D.Z z).x _; omega⟩
    · change ∀ᶠ z in D.F, _
      filter_upwards [e] with z ⟨d, T, h1, h2, h3, h4, h5, h6⟩ v b
      have ra : ∀ p, Rim (D.world.x z) (D.name i' r'.address.length z) p v ↔ d.disk.boundary[p]? = some v := fun p => rim_at h1
      rw [h6]
      change (v, b) ∈ (List.zipIdx _) ↔ _
      rw [P1981.frame_left h3 h2, List.mem_zipIdx_iff_getElem?]
      simp only [ra, false_and, or_false, zero_add, one_mul, List.getElem?_take, ← h4]
      constructor
      · intro h
        split_ifs at h with h7
        exact ⟨b, h, by omega, by omega, rfl⟩
      · rintro ⟨p, h, -, h7, h8⟩
        obtain rfl : b = p := by exact_mod_cast h8
        rw [ite_eq_left (by omega)]; exact h
  · refine use_rim C (free G) P hn' hw (ε := -1) (lo := fun z => targetAt (D.Z z).x (D.name i' r'.address.length z) + 1) (hi := fun z => rimLen (D.Z z).x (D.name i' r'.address.length z)) (g := True) (Duo.rp_add hT 1) (Duo.rp_full hn) ?_
      (w := fun z => rimLen (D.Z z).x (D.name i' r'.address.length z)) (b₀ := fun _ => 0) (.inr ⟨rfl, fun _ => rfl, fun _ => rfl⟩) ?_ (hD (-1) (.inr ⟨rfl, rfl⟩))
    · change ∀ᶠ z in D.F, _
      filter_upwards [big] with z h
      exact ⟨by omega, le_rfl, by change 0 < rimLen (D.Z z).x _; omega⟩
    · change ∀ᶠ z in D.F, _
      filter_upwards [e] with z ⟨d, T, h1, h2, h3, h4, h5, h6⟩ v b
      have ra : ∀ p, Rim (D.world.x z) (D.name i' r'.address.length z) p v ↔ d.disk.boundary[p]? = some v := fun p => rim_at h1
      rw [h6]
      change (v, b) ∈ sideLabels _ _ ↔ _
      rw [P1981.frame_right h3 h2]
      simp only [ra, true_and, ← h4, ← h5]
      refine or_congr ⟨fun ⟨p, a1, a2, a3⟩ => ⟨p, a2, by omega, by have := (List.getElem?_eq_some_iff.1 a2).1; omega, by omega⟩, fun ⟨p, a1, a2, a3, a4⟩ => ⟨p, by omega, a1, by omega⟩⟩ ?_
      exact and_congr_right fun _ => by constructor <;> intro h <;> omega

theorem inputs_le {x : PalmSample} (p : MosaicPiece x) : p.inputs.length ≤ 2 := by
  unfold MosaicPiece.inputs PeelState.freshSides
  split
  · split <;> simp
  · split <;> simp
  · split
    · split_ifs <;> simp
    · simp
  · split
    · split_ifs <;> simp
    · simp
  · split
    · split_ifs <;> simp
    · simp
  · simp
  · simp

theorem outputs_le {x : PalmSample} (p : MosaicPiece x) : p.outputs.length ≤ 2 := by
  unfold MosaicPiece.outputs PeelState.freshSides
  split <;> (try split) <;> simp

/-- A piece has at most two interfaces on each side. -/
theorem port_big {S : Stage} (i : ℕ) (b : Bool) {k : ℕ} (hk : 2 ≤ k) : chartInterface S.x S.P S.h S.m (i, b, k) = [] := by
  cases hr : (mosaicRequests S.h)[i]? with
  | none =>
    exact List.map_eq_nil_iff.1 (Duo.lab_none i b k hr)
  | some r =>
    rw [P1647.interface_eq _ _ hr]
    rw [List.getElem?_eq_none (by cases b; exacts [(inputs_le _).trans hk, (outputs_le _).trans hk])]; rfl

include G K in
/-- **Every consumer of a sweep.** -/
theorem to_all (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hs : r.isSweep = true) (k i' k' : ℕ) : Fixed D.world.F fun z => carry2 (port D i true k z) (port D i' false k' z) := by
  by_cases hk : 2 ≤ k
  · exact use_none (.of_forall fun z => .inl (port_big (S := D.Z z) i true hk))
  by_cases hk' : 2 ≤ k'
  · exact use_none (.of_forall fun z => .inr (port_big (S := D.Z z) i' false hk'))
  push Not at hk hk'
  have P := sweep_inst hr hs hk
  cases hr' : (mosaicRequests (D.A false).h)[i']? with
  | none =>
    refine use_none (.of_forall fun ⟨c, j⟩ => .inr (List.map_eq_nil_iff.1 (Duo.lab_none (S := D.Z (c,j)) i' false k' ?_)))
    cases h : (mosaicRequests (D.A c).h)[i']? with
    | none => exact h
    | some u => obtain ⟨u', h'⟩ := Duo.partner c false h; rw [hr'] at h'; cases h'
  | some r' =>
    by_cases hm : P866.moves r' = true
    swap
    · refine use_none (.of_forall fun ⟨c, j⟩ => .inr ?_)
      obtain ⟨u, h1, _, _, h4, _⟩ := Duo.req_at hr' c
      have h4 := h4.trans (Bool.not_eq_true _ ▸ hm)
      refine (P1647.interface_eq _ _ h1 false k').trans ?_
      cases u <;> first | (cases h4; done) | rfl
    cases hr0 : r' with
    | fresh a => rw [hr0] at hm; cases hm
    | central a b => rw [hr0] at hm; cases hm
    | sweep n t u => exact to_sweep G K P hr' (by rw [hr0]; rfl) hk'
    | terminal n t =>
      cases hx : P866.explores r' with
      | false => exact to_whole G K P hr' ⟨n, t, hr0⟩ hx hk'
      | true => exact to_stop G K P hr' ⟨n, t, hr0⟩ hx hk'
    | bridge n ε => exact to_jump G K P hr' (by rw [hr0]; rfl) hk'
    | face n ε => exact to_jump G K P hr' (by rw [hr0]; rfl) hk'
    | chunk n ε t u => exact to_jump G K P hr' (by rw [hr0]; rfl) hk'

end CriticalFK.P2116
