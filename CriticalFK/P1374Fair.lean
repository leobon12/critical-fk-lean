import CriticalFK.P656FanPlaced
import CriticalFK.P659Placement
import CriticalFK.P486Inst
import CriticalFK.P872Disk

/-! P1374: the geometry invariant `P656.Placed` for all callers of a fan, up to the name of the
colour of the rim (no assumption on the start flag of the loop). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1374
open I01 S03 S08 S48 P490 P486 P84 P656

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The same disk with another colour name. -/
def paint (D : EmbeddedDisk M) (b : Bool) : EmbeddedDisk M := { D with blue := b }

/-- The geometry invariant for one of the two colour names. -/
def Fair (D : EmbeddedDisk M) : Prop := ∃ b, Placed (paint D b)

theorem Fair.turn {D : EmbeddedDisk M} (h : Fair D) : Turn D.filling (fun a => sideOrigin M (D.dart a)) := by
  obtain ⟨b, hb⟩ := h
  exact hb.vertex

/-- A disk with exact darts and vertex and colour turns is fair. -/
theorem fair_of {D : EmbeddedDisk M} (h : P872.Exact D) (h1 : Turn D.filling (fun a => sideOrigin M (D.dart a)))
    (h2 : Turn D.filling (fun a => P70.sideColor M (D.dart a))) : Fair D := by
  have heq : ∀ a, Slot D.filling.2 a →
      P70.sideColor M (D.dart (diskFlip D.filling.2 a)) = P70.sideColor M (D.dart a) := by
    intro a ha
    rw [h.1]
    exact (not_ne_iff.mp (fun hn => ha.uncrossed ((h.2.1 a).2 ((P70.sideColor_flip _ _).1 hn)))).symm
  by_cases h0 : ∃ r, boundaryDart D.filling.2 0 = some r
  · obtain ⟨r, hr⟩ := h0
    refine ⟨P70.sideColor M (D.dart r), h.1, h.2.1, h1, h2, ?_⟩
    rintro a ⟨m, hm⟩
    exact boundary_const h2 heq _ a r hm hr
  · refine ⟨true, h.1, h.2.1, h1, h2, ?_⟩
    rintro a ⟨m, hm⟩
    exact absurd (bd_exists D.filling.2 (pos_of_dart a) 0) h0

section ring
variable {R I β : Type} [Finite I] (G : RingData R I) {p : ℕ} {D : Disk p}

/-- `P659.cut_vertex_turn` without the clauses on colours. -/
theorem turn_cut (e : TutteSide M ≃ R ⊕ (I × Bool)) (flip : ∀ y, e (tutteFlip M y) = G.gFlip (e y))
    (next : ∀ y, e (tutteNext M y) = G.gNext (e y)) (emb : DiskDart D → R)
    (emb_a : ∀ d, G.a (emb d) = emb (dA D d)) (emb_p : ∀ d, G.p (emb d) = emb (dP D d))
    (bd : ∀ d, Bd D d ↔ ∃ i, G.base i = emb d) (base : ∀ i d, G.base i = emb d → G.w i = true)
    (v : TutteSide M → β) (hv : ∀ a, v (tutteNext M (tutteFlip M a)) = v a) :
    Turn ⟨p, D⟩ (fun a => v (e.symm (.inl (emb a)))) := by
  let F : G.Y → β := v ∘ e.symm
  have hF : ∀ y, F (G.gFlip y) = F (G.gNext y) := by
    intro y
    obtain ⟨a, rfl⟩ := e.surjective y
    rw [← flip, ← next]
    simp only [F, Function.comp_apply, Equiv.symm_apply_apply]
    have hh := (hv (tutteFlip M a)).symm
    rw [P70.tutteFlip_involutive M a] at hh
    exact hh
  have key : ∀ d, F (.inl (emb (diskFlip D d))) = F (.inl (emb (diskNext D d))) := by
    intro d
    have hh := hF (.inl (emb d))
    change F (.inl (G.a (emb d))) = _ at hh
    rw [emb_a, dA_apply] at hh
    rw [hh]
    by_cases hd : Bd D d
    · obtain ⟨i, hi⟩ := (bd d).1 hd
      have hw : G.w i = true := base i d hi
      rw [← hi, G.gNext_base, hw]
      have hb := P659.ring_blue_vertex G F hF (G.s i) ⟨i, hw⟩
      rw [show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i,
        (G.b_true i hw).2, hi, emb_p, dP_apply] at hb
      exact hb
    · rw [G.gNext_out _ (fun i hi => hd ((bd d).2 ⟨i, hi⟩)), emb_p, dP_apply]
  intro a
  exact (key (diskFlip D a)).symm.trans (by rw [P490.flip_flip]; rfl)
end ring

/-- Vertex and colour turns in both disks of a ring cut, for every marked flag. -/
theorem cut_turns {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} (hkl : 0 < k + l)
    (e : TutteSide M ≃ RingDart D E) (h1 : ∀ a, e (tutteFlip M a) = ringFlip D E (e a))
    (h2 : ∀ a, e (tutteNext M a) = ringNext w D E (e a)) {β : Type}
    (v : TutteSide M → β) (hv : ∀ a, v (tutteNext M (tutteFlip M a)) = v a) :
    Turn ⟨k, D⟩ (fun a => v (e.symm (.inl (.inl a)))) ∧ Turn ⟨l, E⟩ (fun a => v (e.symm (.inl (.inr a)))) := by
  obtain ⟨G, ha, hp, hw, hs, hb, hf, hn⟩ := glue_exists hkl w D E
  have hD : ∀ d, Bd D d ↔ ∃ i, G.base i = .inl d := by
    intro d
    constructor
    · intro hd
      obtain ⟨i, hi⟩ := (word_blue w).2 (bd_pos D hd)
      obtain ⟨d', h4, h5⟩ := base_true hb hi
      refine bd_all D (Q := fun d => ∃ i, G.base i = .inl d) ?_ h4 ⟨i, h5⟩ hd
      rintro d ⟨i, hi⟩
      obtain ⟨j, -, hj⟩ := G.p_base i
      exact ⟨j, by rw [← hj, hi, hp]; rfl⟩
    · rintro ⟨i, hi⟩
      cases hj : w.val i
      · obtain ⟨d', h4, h5⟩ := base_false hb hj
        rw [hi] at h5; cases h5
      · obtain ⟨d', h4, h5⟩ := base_true hb hj
        rw [hi] at h5; cases h5; exact h4
  have hE : ∀ d, Bd E d ↔ ∃ i, G.base i = .inr d := by
    intro d
    constructor
    · intro hd
      obtain ⟨i, hi⟩ := (word_red w).2 (bd_pos E hd)
      obtain ⟨d', h4, h5⟩ := base_false hb hi
      refine bd_all E (Q := fun d => ∃ i, G.base i = .inr d) ?_ h4 ⟨i, h5⟩ hd
      rintro d ⟨i, hi⟩
      obtain ⟨j, -, hj⟩ := G.p_base i
      exact ⟨j, by rw [← hj, hi, hp]; rfl⟩
    · rintro ⟨i, hi⟩
      cases hj : w.val i
      · obtain ⟨d', h4, h5⟩ := base_false hb hj
        rw [hi] at h5; cases h5; exact h4
      · obtain ⟨d', h4, h5⟩ := base_true hb hj
        rw [hi] at h5; cases h5
  constructor
  · refine turn_cut G e (fun y => (h1 y).trans (hf _).symm) (fun y => (h2 y).trans (hn _).symm) Sum.inl
      (fun d => by rw [ha]; rfl) (fun d => by rw [hp]; rfl) hD ?_ v hv
    intro i d hi
    cases hj : w.val i
    · obtain ⟨d', -, h5⟩ := base_false hb hj
      rw [hi] at h5; cases h5
    · rw [hw]; exact hj
  · have := turn_cut (rev G) (D := E) (e.trans P486.turn)
      (fun y => (congrArg P486.turn ((h1 y).trans (hf _).symm)).trans (turn_flip G _))
      (fun y => (congrArg P486.turn ((h2 y).trans (hn _).symm)).trans (turn_next G _)) Sum.inr
      (fun d => by change G.a _ = _; rw [ha]; rfl) (fun d => by change G.p _ = _; rw [hp]; rfl) hE ?_ v hv
    · exact this
    intro i d hi
    cases hj : w.val i
    · change (!G.w i) = true
      rw [hw, hj]; rfl
    · obtain ⟨d', -, h5⟩ := base_true hb hj
      rw [show G.base i = _ from hi] at h5; cases h5

theorem fair_cut {m : MarkedLoop n} {pair} (h : embeddedCut m = some pair) : Fair pair.1 ∧ Fair pair.2 := by
  have hex := P872.exact_cut h
  unfold embeddedCut at h
  dsimp only at h
  cases he : selectedCut m (bluePerimeter (ST1.representative m.map) m.loop)
      (redPerimeter (ST1.representative m.map) m.loop) with
  | none => rw [he] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [he] at h
    simp only [bind, Option.bind] at h
    split at h
    case isFalse => contradiction
    case isTrue hx =>
    cases Option.some.inj h
    obtain ⟨hf, hn, hc, i, -⟩ := hx.choose_spec
    have hkl := i.pos
    have t1 := cut_turns hkl _ hf hn (sideOrigin _) (origin_turn _)
    have t2 := cut_turns hkl _ hf hn (P70.sideColor _) P656.color_turn
    exact ⟨fair_of hex.1 t1.1 t2.1, fair_of hex.2 t1.2 t2.2⟩

section fan
variable {k : ℕ} {x : FiniteSample k}

theorem paint_piece {D C : EmbeddedDisk M} {f : DiskDart C.filling.2 → DiskDart D.filling.2} {b : Bool}
    (hf : ∀ a, D.dart (f a) = C.dart a) : inPiece D ⟨C.filling, f⟩ C.anchor b = paint C b := by
  cases C
  dsimp [inPiece, paint] at *
  congr 1
  exact funext hf

theorem fair_piece {D C : EmbeddedDisk M} {f : DiskDart C.filling.2 → DiskDart D.filling.2} {b : Bool}
    (h : Placed (inPiece D ⟨C.filling, f⟩ C.anchor b)) (hf : ∀ a, D.dart (f a) = C.dart a) : Fair C :=
  ⟨b, paint_piece hf ▸ h⟩

/-- `P656.event_placed` for fair disks. -/
theorem fair_event {z : PeelState (ST1.representative x.1.1)} (h : Fair z.disk)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    Fair a.child ∧ Fair a.after.disk := by
  obtain ⟨E, r, hr⟩ := valid_rooted ha.1
  obtain ⟨b, h⟩ := h
  have hroot := h.reroot (E := E) (r := r) hr.1.choose_spec
  rcases a with ⟨step, inst, C, Z⟩
  obtain ⟨hz, hZ, hs, hl, hm⟩ := ha
  dsimp only at hz hZ hs hl hm ⊢
  have hp : E.1 = z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
  have hq := valid_perimeter hZ
  have hpos : 0 < E.1 := by rw [hp]; simp [SideLengths.perimeter]
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p =>
      obtain ⟨rfl, rfl, hj, hm, _⟩ := hm
      have hh := P480.step_perimeter hl
      have hper : C.filling.1 + Z.disk.filling.1 + 2 = E.1 := by
        dsimp only at hj hh hq
        rw [← hj, hq, hp]
        omega
      cases s with
      | left =>
        obtain ⟨e, he, hC, hR, -⟩ := hm
        have hJ := hr.join hz.1 he
        have h1 := placed_bridge_left hroot hJ hper C.anchor
        have h2 := placed_bridge_right hroot hJ hper Z.disk.anchor
        exact ⟨fair_piece h1 (fun a => (congrArg z.disk.dart (r.apply_symm_apply _)).trans (hC a).symm),
          fair_piece h2 (fun a => (congrArg z.disk.dart (r.apply_symm_apply _)).trans (hR a).symm)⟩
      | right =>
        obtain ⟨e, he, hR, hC, -⟩ := hm
        have hJ := hr.join hz.1 he
        have hper' : Z.disk.filling.1 + C.filling.1 + 2 = E.1 := by omega
        have h1 := placed_bridge_left hroot hJ hper' Z.disk.anchor
        have h2 := placed_bridge_right hroot hJ hper' C.anchor
        exact ⟨fair_piece h2 (fun a => (congrArg z.disk.dart (r.apply_symm_apply _)).trans (hC a).symm),
          fair_piece h1 (fun a => (congrArg z.disk.dart (r.apply_symm_apply _)).trans (hR a).symm)⟩
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨rfl, rfl, hm, _⟩ := hm
      obtain ⟨hk, hsum, hper, e, he, hC, hR, -⟩ := hm
      have hJ := hr.join hz.1 he
      have hper' : Z.disk.filling.1 + 2 = E.1 + ct (I01.runWord s runs) true (I01.runWord s runs).length := by
        rw [run_true, hr.per]; exact hper
      have H := run_RW C.filling.2 Z.disk.filling.2 s hk hsum.symm (by
        rw [valid_perimeter hz] at hper
        dsimp [SlotFrame.lengths, SideLengths.perimeter] at hper
        omega)
      have h1 := placed_face_inner hroot H hJ hper' hpos C.anchor
      have h2 := placed_face_outer hroot H hJ hper' hpos Z.disk.anchor
      exact ⟨fair_piece h1 (fun a => (congrArg z.disk.dart (r.apply_symm_apply _)).trans (hC a).symm),
        fair_piece h2 (fun a => (congrArg z.disk.dart (r.apply_symm_apply _)).trans (hR a).symm)⟩

/-- A property of disks which every event keeps holds at every step of a trace. -/
theorem trace_keep {Q : EmbeddedDisk (ST1.representative x.1.1) → Prop}
    (hQ : ∀ z a, Q z.disk → IsPeelEvent x z a → Q a.child ∧ Q a.after.disk) (fuel : ℕ) :
    ∀ (z) (l : ℕ) (e z'), Q z.disk → (peelTrace x fuel z)[l]? = some e →
      P872.before z (peelTrace x fuel z) l = some z' → IsPeelEvent x z' e ∧ Q z'.disk := by
  induction fuel with
  | zero => intro z l e z' _ h; simp [peelTrace] at h
  | succ fuel ih =>
    intro z l e z' hz h hb
    unfold peelTrace at h hb
    cases hn : nextPeel x z with
    | none => simp [hn] at h
    | some a =>
      simp only [hn] at h hb
      have ha := P505.nextPeel_certificate hn
      cases l with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        simp only [P872.before, ite_true, Option.some.injEq] at hb
        subst h hb
        exact ⟨ha, hz⟩
      | succ l =>
        rw [List.getElem?_cons_succ] at h
        refine ih a.after l e z' (hQ _ _ hz ha).2 h ?_
        cases l with
        | zero => simpa [P872.before] using hb
        | succ l => simpa [P872.before] using hb

theorem caller_keep {Q : EmbeddedDisk (ST1.representative x.1.1) → Prop}
    (hQ : ∀ z a, Q z.disk → IsPeelEvent x z a → Q a.child ∧ Q a.after.disk)
    {c : FanCaller (ST1.representative x.1.1)} (hc : Q c.disk) {l : ℕ} {e z}
    (h : (callerTrace x c)[l]? = some e) (hb : P872.before (P872.start x c) (callerTrace x c) l = some z) :
    IsPeelEvent x z e ∧ Q z.disk := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at h
  | some t =>
    have e1 : callerTrace x c = peelTrace x (6 * (k+1) + 1) (P872.start x c) := by
      simp [callerTrace, ht, routeTrace, P872.start]
    rw [e1] at h hb
    exact trace_keep hQ _ _ l e z hc h hb

theorem before_exists {c : FanCaller (ST1.representative x.1.1)} {l : ℕ} {e}
    (hl : (callerTrace x c)[l]? = some e) : ∃ z, P872.before (P872.start x c) (callerTrace x c) l = some z := by
  unfold P872.before
  split_ifs with h0
  · exact ⟨_, rfl⟩
  · have := (List.getElem?_eq_some_iff.mp hl).1
    rw [List.getElem?_eq_getElem (by omega)]
    exact ⟨_, rfl⟩

theorem after_keep {Q : EmbeddedDisk (ST1.representative x.1.1) → Prop}
    (hQ : ∀ z a, Q z.disk → IsPeelEvent x z a → Q a.child ∧ Q a.after.disk)
    {c : FanCaller (ST1.representative x.1.1)} (hc : Q c.disk) {e} (h : e ∈ callerTrace x c) :
    Q e.child ∧ Q e.after.disk := by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨z, hz⟩ := before_exists hl
  obtain ⟨h1, h2⟩ := caller_keep hQ hc hl hz
  exact hQ _ _ h2 h1

theorem children_keep {Q : EmbeddedDisk (ST1.representative x.1.1) → Prop}
    (hQ : ∀ z a, Q z.disk → IsPeelEvent x z a → Q a.child ∧ Q a.after.disk)
    {c d : FanCaller (ST1.representative x.1.1)} (hc : Q c.disk) (h : d ∈ callerChildren x c) : Q d.disk := by
  rw [callerChildren, List.mem_mergeSort, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    rw [P505.detachedCaller_disk]
    exact (after_keep hQ hc he).1
  · rw [Option.mem_toList] at h
    unfold terminalCaller at h
    simp only [bind, Option.bind] at h
    split at h
    · contradiction
    dsimp only at h
    split_ifs at h
    cases Option.some.inj h
    cases hl : (callerTrace x c).getLast? with
    | none => simpa [hl] using hc
    | some e => simpa [hl] using (after_keep hQ hc (List.mem_of_getLast? hl)).2

theorem descend_keep {Q : EmbeddedDisk (ST1.representative x.1.1) → Prop}
    (hQ : ∀ z a, Q z.disk → IsPeelEvent x z a → Q a.child ∧ Q a.after.disk) (a : List ℕ) :
    ∀ {c d : FanCaller (ST1.representative x.1.1)}, Q c.disk → descendCaller x c a = some d → Q d.disk := by
  induction a with
  | nil => intro c d hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hc h
    obtain ⟨c', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ih (children_keep hQ hc (List.mem_of_getElem? h1)) h2
end fan

/-- Every caller of the fan has a fair disk. -/
theorem fair_caller (x : PalmSample) (a : S12.Address) {c} (h : finiteCaller x a = some c) : Fair c.disk := by
  unfold finiteCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := fair_cut hp
  have hQ : ∀ z a, Fair z.disk → IsPeelEvent x.2.1 z a → Fair a.child ∧ Fair a.after.disk :=
    fun z a h h' => fair_event h h'
  rcases a with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact h1
  · exact descend_keep hQ a (c := freshCaller x.2.1 pair.2 true) h2 h
  · exact descend_keep hQ (i :: a) (c := freshCaller x.2.1 pair.1 true) h1 h

end CriticalFK.P1374
#print axioms CriticalFK.P1374.fair_caller
