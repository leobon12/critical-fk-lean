import CriticalFK.P2070Walk

/-! P2070: all rows of the two codes have the same lifts (`lifts2_of`): one good sample of c is compared with one realization of c' (after `P1801.lifts_of`), the rest is `P866.Lifts` of each code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P1801 (prts Ports endAt adr OnceAll Comm Plain Shadow Honest Direct mem_comm port_lt ports_mem comm_sorted match_values mem_branch wit_spec witness_first witness_second once zero_end first_end ends_mem known_of)
open P1800 (labels)

variable {c c' : FiniteChartCode} {s t : BoundaryPort} {x x' x0 : PalmSample} {P P' P0 : ℝ} {m m' m0 : MosaicMarks}

/-- A common slot at a position 0 is there in every realization: `P1801.Roles`. -/
theorem roles2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hp : Ports s t) {y} (hy : y ∈ Comm c s t x P m) (h0 : y.2.2 = 0 ∨ y.1.2 = 0) :
    ∃ y' ∈ Comm c' s t x' P' m', Near2 c x P m c' x' P' m' s y.1.2 y'.1.2 := by
  obtain ⟨h3, h4, h5⟩ := mem_comm.1 hy
  obtain ⟨i, o, k⟩ := s
  obtain ⟨i', o', k'⟩ := t
  obtain rfl : o = true := hp.source
  obtain rfl : o' = false := hp.consumer
  obtain ⟨⟨v, a⟩, ⟨w, b⟩⟩ := y
  obtain rfl : w = v := h5
  dsimp only at h3 h4 h0 ⊢
  obtain ⟨hs, ht⟩ := ports_mem hp (port_lt h3) (port_lt h4)
  have hend : w ∈ P1801.ends c x P m := by
    rcases h0 with rfl | rfl
    · obtain ⟨l, hl⟩ := zero_end hx (K.once _ _ _ hx) ht h4
      exact (ends_mem ht hl).1
    · exact (ends_mem hs (first_end h3)).1
  obtain ⟨w', hw⟩ := match_ex2 K hx hx' hs hend
  obtain ⟨⟨_, a'⟩, g1, rfl⟩ := List.mem_map.1 (match_mem2 K hx hx' hs hw (List.mem_map.2 ⟨_, h3, rfl⟩))
  obtain ⟨⟨_, b'⟩, g2, g3⟩ := List.mem_map.1 (match_mem2 K hx hx' ht hw (List.mem_map.2 ⟨_, h4, rfl⟩))
  dsimp only at g3 hw
  subst g3
  exact ⟨((_, a'), (_, b')), mem_comm.2 ⟨g1, g2, rfl⟩, match_near2 K hx hx' hs rfl hw h3 g1⟩

/-- As many branches. -/
theorem branches2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hp : Ports s t) (h1 : s.1 < (P865.reqs c).length) (h2 : t.1 < (P865.reqs c).length)
    {rev : Bool} (e1 : rev = transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t))
    (e2 : rev = transportReversed (chartInterface x' P' c'.key.requests m' s) (chartInterface x' P' c'.key.requests m' t)) :
    (transportValues (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) rev).length =
      (transportValues (chartInterface x' P' c'.key.requests m' s) (chartInterface x' P' c'.key.requests m' t) rev).length := by
  have e : (chartPorts c.key.requests true).flatMap (fun s => (chartPorts c.key.requests false).map fun t =>
        (transportSignature (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t)
          (transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t))).length) =
      (chartPorts c.key.requests true).flatMap fun s => (chartPorts c.key.requests false).map fun t =>
        (transportSignature (chartInterface x' P' c'.key.requests m' s) (chartInterface x' P' c'.key.requests m' t)
          (transportReversed (chartInterface x' P' c'.key.requests m' s) (chartInterface x' P' c'.key.requests m' t))).length := by
    have k := K.branches
    rw [← congrArg FiniteChartCode.transports hx.2, ← congrArg FiniteChartCode.transports hx'.2] at k
    simp only [finiteChartCode, List.map_flatMap, List.map_map] at k
    rw [K.ports_eq, K.ports_eq] at k
    exact k.symm
  obtain ⟨i, o, k⟩ := s
  obtain ⟨i', o', k'⟩ := t
  obtain ⟨rfl, rfl, hk, hk'⟩ := hp
  have h := P1629.flat_inj e (i, true, k) (P1629.port_range h1 true hk) (i', false, k') (P1629.port_range h2 false hk')
  rwa [← e1, ← e2, P965.signature_length, P965.signature_length] at h

/-- The first slot of the consumer has a class. -/
theorem head2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hp : Ports s t) {y y'} (hy : y ∈ Comm c s t x P m) (hy' : y' ∈ Comm c' s t x' P' m')
    (hn : Near2 c x P m c' x' P' m' s y.1.2 y'.1.2) (h : ((chartInterface x P c.key.requests m t).head?).map Prod.fst = some y.1.1) :
    ((chartInterface x' P' c'.key.requests m' t).head?).map Prod.fst = some y'.1.1 := by
  obtain ⟨h1, h2, -⟩ := mem_comm.1 hy
  obtain ⟨h1', -, -⟩ := mem_comm.1 hy'
  have hs := (ports_mem hp (port_lt h1) (port_lt h2)).1
  have := near_end2 K hx hx' (q := t) (l := false) hs hp.source h1 h1' hn (by change (List.map _ _).head? = _; rw [List.head?_map]; exact h)
  change (List.map _ _).head? = _ at this
  rwa [List.head?_map] at this

/-- A terminal at a birth passes over. -/
theorem birth_mate (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') {i : ℕ} {a a' : S12.Address} (hK : Mate c c' a a') (h : AtBirth c i a ∧ freshAt x a = some true) :
    AtBirth c' i a' ∧ freshAt x' a' = some true := by
  obtain ⟨k1, k2⟩ := h
  refine ⟨?_, by rw [← K.fresh hx hx' hK]; exact k2⟩
  obtain ⟨r', l1, l2, -⟩ := form_get K.form k1
  have l3 := (mate_inj K.form (mate_address K.form k1 l1) hK).1 rfl
  unfold AtBirth
  rw [l1]
  cases r' with
  | terminal b u =>
    cases u with
    | start => exact congrArg some (congrArg (fun a => MosaicRequest.terminal a .start) l3)
    | _ => exact l2.elim
  | _ => exact l2.elim

/-- First the type at c, then the pair. -/
theorem SameType2.comp (K : Kin c c') (ht : t.1 < (P865.reqs c).length) (hf : ∀ a, a <+: adr c t → freshAt x0 a = freshAt x a) {v0 v v'} (h : P1801.SameType c t x0 v0 x v) (h' : SameType2 c x c' x' t v v') :
    SameType2 c x0 c' x' t v0 v' := by
  intro a a' hK ha
  obtain ⟨h1, h2⟩ := h a ha
  obtain ⟨k1, k2⟩ := h' a a' hK ha
  refine ⟨h1.trans k1, fun hv hb => ?_⟩
  obtain ⟨h3, h4⟩ := h2 hv hb
  obtain ⟨k3, k4⟩ := k2 (h1.1 hv) (by rwa [← hf a ha])
  exact ⟨h3.trans k3, h4.trans k4⟩

theorem row_ports {q : Row} (hq : q.In c) (hx : c.Realized x P m) : Ports q.source q.consumer := by
  obtain ⟨g, -, o1, o2, -, -⟩ := row_origin hq hx
  exact ⟨(port_kind o1).1, (port_kind o2).1, (port_kind o1).2, (port_kind o2).2⟩

/-- **One good pair**: `P1801.lifts_of`. -/
theorem pair_of (K : Kin c c') (h0 : c.Realized x0 P0 m0) (hx' : c'.Realized x' P' m') (A : Shadow2 c c') (H : Plain c) (H' : Plain c')
    (F : ∀ s t, Ports s t → ∀ y' ∈ Comm c' s t x' P' m', ∃ y ∈ Comm c s t x0 P0 m0, Near2 c x0 P0 m0 c' x' P' m' s y.1.2 y'.1.2)
    (V : Honest c x0 P0 m0) (V' : Honest2 c x0 P0 m0 c' x' P' m') (D : Direct c x0 P0 m0) {q : Row} (hq : q.In c) :
    SameType2 c x0 c' x' q.consumer (P1801.slot c q x0 P0 m0) (P1801.slot c' q x' P' m') ∧ ((P1801.wit c q x0 P0 m0).1.2 = 0 ↔ (P1801.wit c' q x' P' m').1.2 = 0) ∧
      (((chartInterface x0 P0 c.key.requests m0 q.consumer).head?.map Prod.fst = some (P1801.slot c q x0 P0 m0)) ↔
        ((chartInterface x' P' c'.key.requests m' q.consumer).head?.map Prod.fst = some (P1801.slot c' q x' P' m'))) := by
  have hq' := K.row_in hq
  have hp := row_ports hq h0
  have r0 : q.rev = transportReversed (chartInterface x0 P0 c.key.requests m0 q.source) (chartInterface x0 P0 c.key.requests m0 q.consumer) := (row_origin hq h0).choose_spec.2.2.2.1
  have r1 : q.rev = transportReversed (chartInterface x' P' c'.key.requests m' q.source) (chartInterface x' P' c'.key.requests m' q.consumer) := (row_origin hq' hx').choose_spec.2.2.2.1
  have hr : q.rev = P1684.nat q.source.2.2 q.consumer.2.2 ∨ ∀ y ∈ Comm c q.source q.consumer x0 P0 m0, y.2.2 = 0 := by rw [r0]; exact D _ _ hp
  obtain ⟨v1, v2⟩ := V _ _ q.rev hp hr
  have W0 : P1801.wit c q x0 P0 m0 ∈ P1801.branchPairs (chartInterface x0 P0 c.key.requests m0 q.source) (chartInterface x0 P0 c.key.requests m0 q.consumer) q.rev q.branch := P1801.witness_mem (wit_spec hq h0)
  have W1 : P1801.wit c' q x' P' m' ∈ P1801.branchPairs (chartInterface x' P' c'.key.requests m' q.source) (chartInterface x' P' c'.key.requests m' q.consumer) q.rev q.branch := P1801.witness_mem (wit_spec hq' hx')
  have M0 : P1801.wit c q x0 P0 m0 ∈ Comm c q.source q.consumer x0 P0 m0 := (mem_branch.1 W0).1
  have M1 : P1801.wit c' q x' P' m' ∈ Comm c' q.source q.consumer x' P' m' := (mem_branch.1 W1).1
  have i1 : q.source.1 < (P865.reqs c).length := port_lt (mem_comm.1 M0).1
  have i2 : q.consumer.1 < (P865.reqs c).length := port_lt (mem_comm.1 M0).2.1
  obtain ⟨p1, p2, p3, p4⟩ := H _ _ hp x0 P0 m0 h0
  obtain ⟨q1, q2, q3, q4⟩ := H' _ _ hp x' P' m' hx'
  -- branches correspond
  have M : ∀ y0 ∈ Comm c q.source q.consumer x0 P0 m0, ∀ y ∈ Comm c' q.source q.consumer x' P' m', Near2 c x0 P0 m0 c' x' P' m' q.source y0.1.2 y.1.2 →
      ((transportValues (chartInterface x0 P0 c.key.requests m0 q.source) (chartInterface x0 P0 c.key.requests m0 q.consumer) q.rev)[q.branch]? = some (pairValue q.rev y0) ↔
        (transportValues (chartInterface x' P' c'.key.requests m' q.source) (chartInterface x' P' c'.key.requests m' q.consumer) q.rev)[q.branch]? = some (pairValue q.rev y)) := by
    intro y0 hy0 y hy hn
    rw [values_eq, values_eq]
    refine match_values (R := fun y0 y => Near2 c x0 P0 m0 c' x' P' m' q.source y0.1.2 y.1.2) (comm_sorted p1 p3) (comm_sorted q1 q3)
      (fun y hy => F _ _ hp y hy) (fun y0 a w0 b y a' w b' h1 h2 e => V' _ _ q.rev hp hr y0 a w0 b e y a' w b' h1 h2) ?_
      (fun y0 a w0 b y a' w b' h1 h2 e l => near_order2 h1 h2 (fun h => e (v1 y0 a w0 b h)) l) (fun y a w b u d e => (v2 y a w b e).2.1 u d) hy0 hy hn
    rw [← values_eq, ← values_eq]
    exact branches2 K h0 hx' hp i1 i2 r0 r1
  have U : ∀ {S T : List (ℕ × ℕ)} (y w), y ∈ P1801.branchPairs S T q.rev q.branch → w ∈ P1801.branchPairs S T q.rev q.branch → y.2.2 = w.2.2 → y.1.2 = w.1.2 := by
    intro S T y w hy hw e
    have h1 := (mem_branch.1 hy).2.symm.trans (mem_branch.1 hw).2
    simp only [Option.some.injEq, pairValue, e] at h1
    split_ifs at h1 <;> omega
  have near : Near2 c x0 P0 m0 c' x' P' m' q.source (P1801.wit c q x0 P0 m0).1.2 (P1801.wit c' q x' P' m').1.2 → (SameType2 c x0 c' x' q.consumer (P1801.slot c q x0 P0 m0) (P1801.slot c' q x' P' m') ∧ ((P1801.wit c q x0 P0 m0).1.2 = 0 ↔ (P1801.wit c' q x' P' m').1.2 = 0) ∧
      (((chartInterface x0 P0 c.key.requests m0 q.consumer).head?.map Prod.fst = some (P1801.slot c q x0 P0 m0)) ↔
        ((chartInterface x' P' c'.key.requests m' q.consumer).head?.map Prod.fst = some (P1801.slot c' q x' P' m')))) := fun hn => by
    obtain ⟨z1, -, z3⟩ := A _ _ hp x0 P0 m0 x' P' m' h0 hx' _ M0 _ M1 hn
    exact ⟨z3, z1, head2 K h0 hx' hp M0 M1 hn, head2 K.symm hx' h0 hp M1 M0 hn.symm⟩
  -- a role of the first witness
  have role : ((P1801.wit c q x0 P0 m0).2.2 = 0 ∨ ((P1801.wit c' q x' P' m').2.2 ≠ 0 ∧ (P1801.wit c q x0 P0 m0).1.2 = 0)) →
      Near2 c x0 P0 m0 c' x' P' m' q.source (P1801.wit c q x0 P0 m0).1.2 (P1801.wit c' q x' P' m').1.2 := by
    intro h
    obtain ⟨y, hy, hn⟩ := roles2 K h0 hx' hp M0 (h.imp_right And.right)
    have hb := mem_branch.2 ⟨hy, (M _ M0 y hy hn).1 (mem_branch.1 W0).2⟩
    obtain ⟨z1, z2, -⟩ := A _ _ hp x0 P0 m0 x' P' m' h0 hx' _ M0 y hy hn
    rcases h with h | ⟨h, h'⟩
    · have := witness_first (wit_spec hq' hx') hb (z2.1 h)
      rwa [U _ _ hb W1 ((z2.1 h).trans this.symm)] at hn
    · have := witness_second (wit_spec hq' hx') h hb (z1.1 h')
      rwa [(z1.1 h').trans this.symm] at hn
  have role' : ((P1801.wit c' q x' P' m').2.2 = 0 ∨ ((P1801.wit c q x0 P0 m0).2.2 ≠ 0 ∧ (P1801.wit c' q x' P' m').1.2 = 0)) →
      Near2 c x0 P0 m0 c' x' P' m' q.source (P1801.wit c q x0 P0 m0).1.2 (P1801.wit c' q x' P' m').1.2 := by
    intro h
    obtain ⟨y, hy, hn⟩ := roles2 K.symm hx' h0 hp M1 (h.imp_right And.right)
    have hb := mem_branch.2 ⟨hy, (M y hy _ M1 hn.symm).2 (mem_branch.1 W1).2⟩
    obtain ⟨z1, z2, -⟩ := A _ _ hp x0 P0 m0 x' P' m' h0 hx' y hy _ M1 hn.symm
    rcases h with h | ⟨h, h'⟩
    · have := witness_first (wit_spec hq h0) hb (z2.2 h)
      rw [U _ _ hb W0 ((z2.2 h).trans this.symm)] at hn; exact hn.symm
    · have := witness_second (wit_spec hq h0) h hb (z1.2 h')
      rw [(z1.2 h').trans this.symm] at hn; exact hn.symm
  by_cases c1 : (P1801.wit c q x0 P0 m0).2.2 = 0
  · exact near (role (.inl c1))
  by_cases c2 : (P1801.wit c' q x' P' m').2.2 = 0
  · exact near (role' (.inl c2))
  by_cases c3 : (P1801.wit c q x0 P0 m0).1.2 = 0
  · exact near (role (.inr ⟨c2, c3⟩))
  by_cases c4 : (P1801.wit c' q x' P' m').1.2 = 0
  · exact near (role' (.inr ⟨c1, c4⟩))
  -- no role
  obtain ⟨w0, hw0, n2⟩ := F _ _ hp _ M1
  have b2 := (M w0 hw0 _ M1 n2).2 (mem_branch.1 W1).2
  obtain ⟨l1, l2, l3⟩ := A _ _ hp x0 P0 m0 x' P' m' h0 hx' w0 hw0 _ M1 n2
  have ty := (v2 _ M0 w0 hw0 (Option.some.inj ((mem_branch.1 W0).2.symm.trans b2))).2.2 c1 (fun h => c2 (l2.1 h)) c3 (fun h => c4 (l1.1 h))
  have hd : ¬ ((chartInterface x0 P0 c.key.requests m0 q.consumer).head?).map Prod.fst = some (P1801.slot c q x0 P0 m0) := by
    intro h
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 h
    have := once p3 (List.mem_of_head? hu) (mem_comm.1 M0).2.1 (e.trans (mem_comm.1 M0).2.2.symm)
    exact c1 (this ▸ p4 u hu)
  have hd' : ¬ ((chartInterface x' P' c'.key.requests m' q.consumer).head?).map Prod.fst = some (P1801.slot c' q x' P' m') := by
    intro h
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 h
    have := once q3 (List.mem_of_head? hu) (mem_comm.1 M1).2.1 (e.trans (mem_comm.1 M1).2.2.symm)
    exact c2 (this ▸ q4 u hu)
  exact ⟨SameType2.comp K i2 (fun _ _ => rfl) ty l3, ⟨fun h => (c3 h).elim, fun h => (c4 h).elim⟩, ⟨fun h => (hd h).elim, fun h => (hd' h).elim⟩⟩

theorem wit_eq : P866.wit = P1801.wit := by funext c q x P m; rfl
theorem slot_eq : P866.slot = P1801.slot := by funext c q x P m; unfold P866.slot P1801.slot; rw [wit_eq]

/-- **The lifts at all pairs**, from the lifts of each code and one pair. -/
theorem lifts2_of (K : Kin c c') (hl : Lifts c) (hl' : Lifts c') (h0 : c.Realized x0 P0 m0) (h0' : c'.Realized x' P' m') (h : ∀ q : Row, q.In c → SameLift2 c x0 P0 m0 c' x' P' m' q) : Lifts2 c c' := by
  intro q hq x P m y Q n hx hy
  obtain ⟨a1, a2, a3⟩ := h q hq
  obtain ⟨b1, b2, b3, b4⟩ := hl q hq x P m x0 P0 m0 hx h0
  obtain ⟨d1, d2, d3, d4⟩ := hl' q (K.row_in hq) x' P' m' y Q n h0' hy
  have i2 := consumer_lt hq h0
  have adq : ∀ {c : FiniteChartCode}, adr c q.consumer = q.address c := rfl
  refine ⟨?_, (b3.trans a2).trans d3, (b4.trans a3).trans d4⟩
  refine SameType2.comp K i2 (fun a ha => (K.steady.1 _ _ _ _ _ _ hx h0).fresh a (known_of (List.getElem?_eq_getElem i2) ha))
    (fun a ha => ⟨b1 a ha, b2 a ha⟩) ?_
  intro a a' hK ha
  obtain ⟨h1, h2⟩ := a1 a a' hK ha
  have ha' : a' <+: q.address c' := (prefix_iff K.form (K.adr i2) hK).1 ha
  refine ⟨h1.trans (d1 a' ha'), fun hv hb => ?_⟩
  obtain ⟨h3, h4⟩ := h2 hv hb
  obtain ⟨h5, h6⟩ := d2 a' ha' (h1.1 hv) fun h => hb (birth_mate K.symm h0' h0 (mate_symm K.form hK) h)
  exact ⟨h3.trans h5, h4.trans h6⟩

end CriticalFK.P2070
