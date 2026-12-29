import CriticalFK.P1192Entries
import CriticalFK.P1232Slots
import CriticalFK.P1230Slots
import CriticalFK.P872Owner
import CriticalFK.P1118Pieces

/-! P1192: the code of a chart shows the side of every designated bridge. The bridge consumes the active
slot, which both input ports show, and the paired slot, which only the port of its own side shows. Both
are ends of a port, so the rows of the two ports in `portSignature` have two entries and one entry. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1192
open I01 S08 S03 F14

/-! ### Port signatures -/

def endsOf (B : List (List ℕ)) : List ℕ :=
  (B.flatMap fun a => a.head?.toList ++ a.getLast?.toList).dedup

theorem mem_endsOf {B : List (List ℕ)} {a : List ℕ} (h : a ∈ B) {z : ℕ}
    (hz : a.head? = some z ∨ a.getLast? = some z) : z ∈ endsOf B := by
  refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨a,h,List.mem_append.2 ?_⟩)
  rcases hz with hz | hz <;> rw [hz] <;> simp

/-- Number of ends which a port shows. -/
def shown (S : List (List (Option ℕ))) (r : ℕ) : ℕ := (S[r]?.getD []).countP Option.isSome

theorem shown_signature {B : List (List ℕ)} {r : ℕ} {a : List ℕ} (h : B[r]? = some a) :
    shown (portSignature B) r = ((endsOf B).filter (· ∈ a)).length := by
  have e : (portSignature B)[r]? = some ((endsOf B).map fun z =>
      if z ∈ a.filter (· ∈ endsOf B) then some ((a.filter (· ∈ endsOf B)).idxOf z) else none) := by
    unfold portSignature
    rw [List.getElem?_map, h]
    rfl
  rw [shown, e, Option.getD_some, List.countP_map, List.countP_eq_length_filter]
  refine congrArg List.length (List.filter_congr fun z hz => ?_)
  by_cases ha : z ∈ a <;> simp [ha, hz]

theorem shown_one {B : List (List ℕ)} {r v : ℕ} (h : B[r]? = some [v]) :
    shown (portSignature B) r ≤ 1 := by
  rw [shown_signature h]
  refine (List.Nodup.subperm (l₂ := [v]) ((List.nodup_dedup _).filter _) fun z hz => ?_).length_le
  simpa using (List.mem_filter.1 hz).2

theorem shown_two {B : List (List ℕ)} {r v w : ℕ} (h : B[r]? = some [v,w]) (hvw : v ≠ w) :
    2 ≤ shown (portSignature B) r := by
  rw [shown_signature h]
  have hB := List.mem_of_getElem? h
  refine (List.Nodup.subperm (l₁ := [v,w]) (by simpa using hvw) fun z hz => ?_).length_le
  refine List.mem_filter.2 ⟨?_,by simpa using hz⟩
  rcases List.mem_cons.1 hz with rfl | hz
  · exact mem_endsOf hB (.inl rfl)
  · exact mem_endsOf hB (.inr (by simpa using (List.mem_singleton.1 hz).symm))

/-! ### What a bridge consumes -/

theorem filter_one {l : List ℕ} (h : l.Nodup) {w : ℕ} (hw : w ∈ l) :
    l.filter (fun t => decide (t = w)) = [w] := by
  induction l with
  | nil => simp at hw
  | cons a l ih =>
    rw [List.nodup_cons] at h
    by_cases ha : a = w
    · subst ha
      rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
      intro t ht q
      exact h.1 (of_decide_eq_true q ▸ ht)
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      exact ih h.2 ((List.mem_cons.1 hw).resolve_left (Ne.symm ha))

theorem bridgeSlots_data {b c : SlotFrame} {s : Side} {j w : ℕ} (h : bridgeSlots b s j w = some c) :
    ∃ a, j + 2 ≤ (b.sideList s).length ∧ (b.sideList s)[(b.sideList s).length - j - 1]? = some w ∧
      (b.sideList s)[(b.sideList s).length - j - 2]? = some a ∧
      c = b.replace s ((b.sideList s).take ((b.sideList s).length - j - 2)) a := by
  unfold bridgeSlots at h
  split_ifs at h with h1
  dsimp only at h
  split_ifs at h with h2
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with h3
  exact ⟨a,h2,hd.trans (congrArg some h3.1),ha,(Option.some.inj h).symm⟩

section event
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
  {e : PeelEvent (ST1.representative x.1.1)}

/-- The slots which the input port of side s shows. -/
def consumed (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1))
    (s : Side) : List ℕ :=
  (z.frame.active :: (z.frame.sideList s).reverse).filter
    (· ∉ e.after.disk.boundary ++ e.child.boundary)

theorem slots_iff {y : PeelState (ST1.representative x.1.1)} (hy : y.Valid) {t : ℕ} :
    t ∈ y.disk.boundary ↔ t ∈ y.frame.slots := by
  obtain ⟨_,_,i,hi⟩ := hy
  rw [← List.mem_reverse (as := y.frame.slots), hi, List.mem_rotate]

theorem mem_slots (b : SlotFrame) (t : ℕ) :
    t ∈ b.slots ↔ t = b.target ∨ t ∈ b.left ∨ t = b.active ∨ t ∈ b.right := by
  simp only [SlotFrame.slots, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil,
    or_false, or_assoc]

theorem consumed_bridge (h : IsPeelEvent x z e) {s : Side} {j : ℕ} (hs : e.step = .bridge s j) :
    ∃ w, w ≠ z.frame.active ∧ consumed z e s = [z.frame.active,w] ∧
      consumed z e s.other = [z.frame.active] := by
  have hch := CriticalFK.P799.bridgeBoundaries_of k x z e h s j hs
  obtain ⟨hz,ha,hap,-,hst⟩ := h
  rw [hs] at hst
  cases hi : e.instruction with
  | face _ _ _ _ => rw [hi] at hst; exact hst.elim
  | bridge s' j' w =>
    rw [hi] at hst hap
    obtain ⟨rfl,rfl,-⟩ := hst
    obtain ⟨a,h1,h2,h3,h4⟩ := bridgeSlots_data hap
    set b := z.frame with hb
    set xs := b.sideList s with hxs
    have hnd : b.slots.Nodup := hz.2.1
    simp only [SlotFrame.slots, List.nodup_cons, List.nodup_append, List.nodup_reverse, List.mem_append,
      List.mem_singleton, List.mem_reverse, not_or] at hnd
    have hold : ∀ t, t ∈ e.after.disk.boundary ++ e.child.boundary ↔
        t ∈ e.after.frame.slots ∨ t ∈ P799.bridgeList b s j := fun t => by
      rw [List.mem_append, slots_iff ha, hch]
    have hxn : xs.Nodup := by cases s <;> [exact hnd.2.1.1; exact hnd.2.2.1]
    have hidx : ∀ {m n t : ℕ}, xs[m]? = some t → xs[n]? = some t → m = n := fun e1 e2 => by
      obtain ⟨p1,q1⟩ := List.getElem?_eq_some_iff.1 e1
      obtain ⟨p2,q2⟩ := List.getElem?_eq_some_iff.1 e2
      exact hxn.getElem_inj_iff.1 (q1.trans q2.symm)
    -- the slots of the survivor
    have hsl : ∀ t, t ∈ e.after.frame.slots ↔ t = b.target ∨ t ∈ b.sideList s.other ∨ t = a ∨
        t ∈ xs.take (xs.length - j - 2) := fun t => by
      rw [mem_slots, h4]
      cases s <;> simp only [SlotFrame.replace, SlotFrame.sideList, Side.other] <;> tauto
    have hact : b.active ∉ xs ∧ b.active ∉ b.sideList s.other ∧ b.active ≠ b.target := by
      have k1 : b.active ∉ b.left := fun q => hnd.2.1.2.2 _ q _ rfl rfl
      have k2 : b.active ∉ b.right := fun q => hnd.2.2.2 _ (.inr rfl) _ q rfl
      refine ⟨?_,?_,fun q => hnd.1.1.2 q.symm⟩ <;> cases s <;> assumption
    have hdis : ∀ t ∈ xs, t ∉ b.sideList s.other ∧ t ≠ b.target := fun t ht => by
      cases s
      · exact ⟨fun q => hnd.2.2.2 _ (.inl ht) _ q rfl,fun q => hnd.1.1.1 (q ▸ ht)⟩
      · exact ⟨fun q => hnd.2.2.2 _ (.inl q) _ ht rfl,fun q => hnd.1.2 (q ▸ ht)⟩
    have hwx : w ∈ xs := List.mem_of_getElem? h2
    have hax : a ∈ xs := List.mem_of_getElem? h3
    have ha1 : b.active ∉ e.after.disk.boundary ++ e.child.boundary := by
      rw [hold, hsl, P1230.mem_bridgeList]
      rintro ((q | q | q | q) | ⟨m,-,q⟩)
      · exact hact.2.2 q
      · exact hact.2.1 q
      · exact hact.1 (q ▸ hax)
      · exact hact.1 (List.mem_of_mem_take q)
      · exact hact.1 (List.mem_of_getElem? q)
    have hw1 : w ∉ e.after.disk.boundary ++ e.child.boundary := by
      rw [hold, hsl, P1230.mem_bridgeList]
      rintro ((q | q | q | q) | ⟨m,hm,q⟩)
      · exact (hdis w hwx).2 q
      · exact (hdis w hwx).1 q
      · have := hidx h2 (q ▸ h3); omega
      · obtain ⟨m,q⟩ := List.mem_iff_getElem?.1 q
        rw [List.getElem?_take] at q
        split_ifs at q with hm
        have := hidx h2 q; omega
      · have := hidx h2 q
        change xs.length - j ≤ m at hm
        omega
    have hrest : ∀ t ∈ xs, t ≠ w → t ∈ e.after.disk.boundary ++ e.child.boundary := by
      intro t ht htw
      rw [hold, hsl, P1230.mem_bridgeList]
      obtain ⟨m,hm⟩ := List.mem_iff_getElem?.1 ht
      have hml := (List.getElem?_eq_some_iff.1 hm).1
      by_cases c1 : m < xs.length - j - 2
      · exact .inl (.inr (.inr (.inr (List.mem_iff_getElem?.2 ⟨m,by
          rw [List.getElem?_take, ite_eq_left c1]; exact hm⟩))))
      by_cases c2 : m = xs.length - j - 2
      · rw [c2, h3] at hm
        exact .inl (.inr (.inr (.inl (Option.some.inj hm).symm)))
      by_cases c3 : m = xs.length - j - 1
      · rw [c3, h2] at hm
        exact absurd (Option.some.inj hm).symm htw
      · exact .inr ⟨m,by change xs.length - j ≤ m; omega,hm⟩
    refine ⟨w,fun q => hact.1 (q ▸ hwx),?_,?_⟩
    · have hf : xs.reverse.filter (· ∉ e.after.disk.boundary ++ e.child.boundary) = [w] := by
        have q1 : ∀ t ∈ xs.reverse, decide (t ∉ e.after.disk.boundary ++ e.child.boundary) =
            decide (t = w) := fun t ht => by
          refine decide_eq_decide.2 ⟨fun q => ?_,fun q => q ▸ hw1⟩
          by_contra hne
          exact q (hrest t (List.mem_reverse.1 ht) hne)
        rw [List.filter_congr q1]
        exact filter_one (List.nodup_reverse.2 hxn) (List.mem_reverse.2 hwx)
      change List.filter _ (b.active :: xs.reverse) = _
      rw [List.filter_cons_of_pos (by simpa using ha1), hf]
    · change List.filter _ (b.active :: (b.sideList s.other).reverse) = _
      rw [List.filter_cons_of_pos (by simpa using ha1), List.filter_eq_nil_iff.2]
      intro t ht
      simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
      exact (hold t).2 (.inl ((hsl t).2 (.inr (.inl (List.mem_reverse.1 ht)))))

end event

/-! ### The code -/

variable {c : FiniteChartCode}

theorem code_ports {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : c.Realized x P m) :
    c.ports = portSignature ((chartPorts c.key.requests true ++ chartPorts c.key.requests false).map
      fun q => (chartInterface x P c.key.requests m q).map Prod.fst) :=
  (congrArg FiniteChartCode.ports h.2).symm

/-- The place of an input port in the signature. -/
theorem port_place {t : ℕ} (ht : t < (mosaicRequests c.key.requests).length) (i : ℕ) (hi : i < 2) :
    ∃ r : ℕ, (chartPorts c.key.requests true ++ chartPorts c.key.requests false)[r]? = some (t,false,i) := by
  refine List.mem_iff_getElem?.1 (?_ : ((t,false,i) : BoundaryPort) ∈ _)
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨t,List.mem_range.2 ht,?_⟩)
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp [piecePorts]

theorem bridge_port {x : PalmSample} {P : ℝ} {m : MosaicMarks} {t i : ℕ} {p : MosaicPiece x} {z e a ε}
    (hp : (finiteMosaicPieces x P c.key.requests m)[t]? = some p) (hr : p.request = .bridge a ε)
    (hz : p.before = some z) (he : p.events.head? = some e) (hi : i < 2) :
    (chartInterface x P c.key.requests m (t,false,i)).map Prod.fst =
      consumed (x := x.2.1) z e (if i = 0 then .left else .right) := by
  have key : ∀ s, (((sideLabels z.frame s).filter
      (fun a => a.1 ∉ e.after.disk.boundary ++ e.child.boundary)).map fun a => (a.1,0)).map
        (Prod.fst : ℕ × ℕ → ℕ) = consumed (x := x.2.1) z e s := fun s => by
    rw [List.map_map]
    change List.map Prod.fst _ = _
    unfold consumed sideLabels
    conv_rhs => rw [← List.zipIdx_map_fst 0 (z.frame.active :: (z.frame.sideList s).reverse)]
    rw [List.filter_map]
    rfl
  have : i = 0 ∨ i = 1 := by omega
  simp only [chartInterface, hp, Bool.false_eq_true, ite_false, MosaicPiece.inputs, hr, hz, he,
    PeelState.freshSides, List.map_cons, List.map_nil]
  rcases this with rfl | rfl
  · exact key .left
  · exact key .right

/-- State, event and step of a designated bridge. -/
theorem bridge_data {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : c.Realized x P m) {t a ε}
    (hr : requestAt c t = some (.bridge a ε)) :
    ∃ p z e s j, (finiteMosaicPieces x P c.key.requests m)[t]? = some p ∧ p.request = .bridge a ε ∧
      p.before = some z ∧ p.after = some e.after ∧ p.events = [e] ∧ IsPeelEvent x.2.1 z e ∧
      e.step = .bridge s j ∧ (mosaicTrace x a)[p.first]? = some e := by
  have hg := pieces_get c x P m t
  rw [hr] at hg
  obtain ⟨p,hp,hq⟩ := Option.map_eq_some_iff.1 hg
  have hv := h.1.2.1 p (List.mem_of_getElem? hp)
  have hread := P1118.piece_get hp
  rw [hq] at hread
  cases hc : mosaicCaller x a with
  | none =>
    exfalso
    have := hv.2.1
    rw [hread] at this
    cases hj : mosaicJump x a P ε false (m.2[t]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at this
    | some je => simp [readMosaicPiece, MosaicRequest.address, hj, mosaicState, hc] at this
  | some d =>
    rw [hread] at hv
    obtain ⟨e,z,h1,h2,-,-,h3⟩ := P872.jump_read hc (r := .bridge a ε) rfl rfl hv
    obtain ⟨z',hz',hv',-,-,-⟩ := P872.step_data hc h1
    obtain rfl : z = z' := Option.some.inj (h2.symm.trans hz')
    cases hj : mosaicJump x a P ε false (m.2[t]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j,e'⟩ := je
      have hs : (∃ s i, e'.step = .bridge s i) ∧ (mosaicTrace x a)[j]? = some e' := by
        obtain ⟨j',h4,h5⟩ := Option.bind_eq_some_iff.1 hj
        obtain ⟨e'',h6,h7⟩ := Option.bind_eq_some_iff.1 h5
        cases Option.some.inj h7
        have h8 := (List.mem_filter.1 (List.mem_of_getElem? h4)).2
        rw [h6] at h8
        refine ⟨?_,h6⟩
        cases hs : e'.step <;> simp_all
      obtain ⟨⟨s,i,hs⟩,ht⟩ := hs
      have hf : (readMosaicPiece x P (mosaicRequests c.key.requests) m t (.bridge a ε)).first = j := by
        simp only [readMosaicPiece, MosaicRequest.address, hj]
      rw [hf] at h1 h2
      obtain rfl : e = e' := Option.some.inj (h1.symm.trans ht)
      refine ⟨p,z,e,s,i,hp,hq,?_,?_,?_,hv',hs,?_⟩
      · rw [hread]; simp only [readMosaicPiece, MosaicRequest.address, hj]; exact h2
      · rw [hread]; simp only [readMosaicPiece, MosaicRequest.address, hj]
      · rw [hread]; simp only [readMosaicPiece, MosaicRequest.address, hj]
      · rw [hread, hf]; exact ht

/-- **The code shows the side of a designated bridge**, by the numbers of ends in its two input ports. -/
theorem side_iff {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : c.Realized x P m) {t a ε r}
    (hr : requestAt c t = some (.bridge a ε))
    (h0 : (chartPorts c.key.requests true ++ chartPorts c.key.requests false)[r]? = some (t,false,0))
    {p : MosaicPiece x} {e s j} (hp : (finiteMosaicPieces x P c.key.requests m)[t]? = some p)
    (he : p.events.head? = some e) (hs : e.step = .bridge s j) : s = .left ↔ 2 ≤ shown c.ports r := by
  obtain ⟨p',z,e',s',j',h1,h2,h3,-,h5,h6,h7,-⟩ := bridge_data h hr
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans h1)
  obtain rfl : e' = e := by rw [h5] at he; exact Option.some.inj he
  obtain ⟨rfl,rfl⟩ : s' = s ∧ j' = j := by rw [h7] at hs; cases hs; exact ⟨rfl,rfl⟩
  obtain ⟨w,w1,w2,w3⟩ := consumed_bridge h6 h7
  have hport := bridge_port (c := c) (i := 0) hp h2 h3 he (by norm_num)
  have hB : ((chartPorts c.key.requests true ++ chartPorts c.key.requests false).map
      fun q => (chartInterface x P c.key.requests m q).map Prod.fst)[r]? =
        some (consumed (x := x.2.1) z e' .left) := by
    rw [List.getElem?_map, h0]
    exact congrArg some hport
  rw [code_ports h]
  cases s' with
  | left => rw [w2] at hB; exact iff_of_true rfl (shown_two hB w1.symm)
  | right =>
    have w4 : consumed (x := x.2.1) z e' .left = [z.frame.active] := w3
    rw [w4] at hB
    refine iff_of_false (by simp) ?_
    have := shown_one hB
    omega

/-- Two realizations of one code have their designated bridges on the same sides. -/
theorem side_eq {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} (h : c.Realized x P m)
    (h' : c.Realized x' P' m') {t a ε} (hr : requestAt c t = some (.bridge a ε))
    {p : MosaicPiece x} {p' : MosaicPiece x'} {e e' s s' j j'}
    (hp : (finiteMosaicPieces x P c.key.requests m)[t]? = some p)
    (hp' : (finiteMosaicPieces x' P' c.key.requests m')[t]? = some p')
    (he : p.events.head? = some e) (he' : p'.events.head? = some e')
    (hs : e.step = .bridge s j) (hs' : e'.step = .bridge s' j') : s = s' := by
  obtain ⟨r,h0⟩ := port_place (c := c) (List.getElem?_eq_some_iff.1 hr).1 0 (by norm_num)
  have k := (side_iff h hr h0 hp he hs).trans (side_iff h' hr h0 hp' he' hs').symm
  cases s <;> cases s' <;> simp_all

#print axioms side_eq
end CriticalFK.P1192
