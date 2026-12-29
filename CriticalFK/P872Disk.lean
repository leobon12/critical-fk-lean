import CriticalFK.P872Repair
import CriticalFK.P505Incidence
import CriticalFK.P486Sheet

/-! P872: three identities which every disk of the fan inherits from the central cut: flips,
crossed darts, and the next dart at CROSSED darts (these are never boundary darts, so the
boundary of the disk needs no care). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P872
open I01 S03 ST1

variable {n : ℕ+} {M : Decorated n}

/-- The dart map respects flips, crossed darts and the triangles at crossed darts. -/
def Exact (D : EmbeddedDisk M) : Prop :=
  (∀ a, D.dart (diskFlip D.filling.2 a) = tutteFlip M (D.dart a)) ∧
  (∀ a, diskCrossed D.filling.2 a ↔ ∃ t, D.dart a = .inl t) ∧
  ∀ a, diskCrossed D.filling.2 a → D.dart (diskNext D.filling.2 a) = tutteNext M (D.dart a)

theorem crossed_off {p : ℕ} {D : Disk p} {a : DiskDart D} (h : diskCrossed D a) (i : ℕ) :
    boundaryDart D i ≠ some a := fun hi => P486.bd_un D ⟨i, hi⟩ h

theorem exact_cut {m : MarkedLoop n} {pair}
    (h : embeddedCut m = some pair) : Exact pair.1 ∧ Exact pair.2 := by
  unfold embeddedCut at h
  dsimp only at h
  cases he : selectedCut m (bluePerimeter (representative m.map) m.loop)
      (redPerimeter (representative m.map) m.loop) with
  | none => rw [he] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [he] at h
    simp only [bind, Option.bind] at h
    split at h
    case isFalse => contradiction
    case isTrue hx =>
    cases Option.some.inj h
    obtain ⟨hf, hn, hc, -⟩ := hx.choose_spec
    have key : ∀ b, hx.choose.symm (ringFlip q.2.1 q.2.2 b) =
        tutteFlip (representative m.map) (hx.choose.symm b) := fun b => by
      rw [Equiv.symm_apply_eq, hf, Equiv.apply_symm_apply]
    have keyn : ∀ b, hx.choose.symm (ringNext q.1 q.2.1 q.2.2 b) =
        tutteNext (representative m.map) (hx.choose.symm b) := fun b => by
      rw [Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]
    have keyc : ∀ b, ringCrossed q.2.1 q.2.2 b ↔ ∃ t, hx.choose.symm b = .inl t := fun b => by
      rw [hc, Equiv.apply_symm_apply]
    refine ⟨⟨fun a => key (.inl (.inl a)), fun a => keyc (.inl (.inl a)), fun a ha => ?_⟩,
      ⟨fun a => key (.inl (.inr a)), fun a => keyc (.inl (.inr a)), fun a ha => ?_⟩⟩
    · have : ringNext q.1 q.2.1 q.2.2 (.inl (.inl a)) = .inl (.inl (diskNext q.2.1 a)) := by
        have hno : ¬ ∃ i, ringBase q.1 q.2.1 q.2.2 i = some (.inl (.inl a)) := by
          rintro ⟨i, hi⟩
          unfold ringBase at hi
          split_ifs at hi
          · obtain ⟨d, hd, hda⟩ := Option.map_eq_some_iff.mp hi
            obtain rfl : d = a := by simpa using hda
            exact crossed_off ha _ hd
          · obtain ⟨d, -, hda⟩ := Option.map_eq_some_iff.mp hi
            simp at hda
        simp only [ringNext, dif_neg hno]
      have hk := keyn (.inl (.inl a))
      rw [this] at hk
      exact hk
    · have : ringNext q.1 q.2.1 q.2.2 (.inl (.inr a)) = .inl (.inr (diskNext q.2.2 a)) := by
        have hno : ¬ ∃ i, ringBase q.1 q.2.1 q.2.2 i = some (.inl (.inr a)) := by
          rintro ⟨i, hi⟩
          unfold ringBase at hi
          split_ifs at hi
          · obtain ⟨d, -, hda⟩ := Option.map_eq_some_iff.mp hi
            simp at hda
          · obtain ⟨d, hd, hda⟩ := Option.map_eq_some_iff.mp hi
            obtain rfl : d = a := by simpa using hda
            exact crossed_off ha _ hd
        simp only [ringNext, dif_neg hno]
      have hk := keyn (.inl (.inr a))
      rw [this] at hk
      exact hk

theorem exact_bridge {z : PeelState M} {D E : EmbeddedDisk M} (hz : Exact z.disk)
    (h : EmbeddedBridge z D E) : Exact D ∧ Exact E := by
  obtain ⟨e, ⟨hf, hn, hc, -⟩, hD, hE, -⟩ := h
  refine ⟨⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩, ⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩⟩
  · rw [hD, hD, ← hz.1, ← hf]; rfl
  · rw [hD, ← hz.2.1, ← hc]; rfl
  · have hx : diskCrossed z.disk.filling.2 (e (.inl (.inl a))) := (hc _).mp ha
    rw [hD, hD, ← hz.2.2 _ hx, ← hn]
    simp only [bridgeNext, if_neg (crossed_off ha _)]
  · rw [hE, hE, ← hz.1, ← hf]; rfl
  · rw [hE, ← hz.2.1, ← hc]; rfl
  · have hx : diskCrossed z.disk.filling.2 (e (.inl (.inr a))) := (hc _).mp ha
    rw [hE, hE, ← hz.2.2 _ hx, ← hn]
    simp only [bridgeNext, if_neg (crossed_off ha _)]

/-- A crossed dart is no base of a ring. -/
theorem face_free {p q : ℕ} {D : Disk p} {E : Disk q} {w : List Bool} {a : BridgeDart D E}
    (ha : bridgeCrossed D E a) : ¬ ∃ i, faceBase D E w i = some (.inl a) := by
  rintro ⟨i, hi⟩
  unfold faceBase at hi
  dsimp only at hi
  split_ifs at hi
  · obtain rfl : (.inr true : BridgeDart D E) = a := by simpa using hi
    exact ha
  · obtain ⟨d, hd, hda⟩ := Option.map_eq_some_iff.mp hi
    obtain rfl : (.inl (.inr d) : BridgeDart D E) = a := by simpa using hda
    exact crossed_off (D := E) ha _ hd
  · obtain ⟨d, hd, hda⟩ := Option.map_eq_some_iff.mp hi
    obtain rfl : (.inl (.inl d) : BridgeDart D E) = a := by simpa using hda
    exact crossed_off (D := D) ha _ hd

theorem exact_face {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)}
    {s : F14.Side} {runs : List ℕ} {D E : EmbeddedDisk (representative x.1.1)}
    (hz : Exact z.disk) (h : EmbeddedFace x z s runs D E) : Exact D ∧ Exact E := by
  obtain ⟨-, -, -, e, ⟨hf, hn, hc, -⟩, hD, hE, -⟩ := h
  refine ⟨⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩, ⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩⟩
  · rw [hD, hD, ← hz.1, ← hf]; rfl
  · rw [hD, ← hz.2.1, ← hc]; rfl
  · have hx : diskCrossed z.disk.filling.2 (e (.inl (.inl (.inl a)))) := (hc _).mp ha
    rw [hD, hD, ← hz.2.2 _ hx, ← hn]
    simp only [faceNext, dif_neg (face_free (a := .inl (.inl a)) ha)]
  · rw [hE, hE, ← hz.1, ← hf]; rfl
  · rw [hE, ← hz.2.1, ← hc]; rfl
  · have hx : diskCrossed z.disk.filling.2 (e (.inl (.inl (.inr a)))) := (hc _).mp ha
    rw [hE, hE, ← hz.2.2 _ hx, ← hn]
    simp only [faceNext, dif_neg (face_free (a := .inl (.inr a)) ha),
      if_neg (crossed_off (D := E.filling.2) ha _)]

theorem exact_event {k : ℕ} {x : FiniteSample k} {z a} (hz : Exact z.disk)
    (h : IsPeelEvent x z a) : Exact a.child ∧ Exact a.after.disk := by
  obtain ⟨-, -, -, -, h⟩ := h
  split at h
  · obtain ⟨-, -, -, h, -⟩ := h
    split_ifs at h
    · exact exact_bridge hz h
    · exact (exact_bridge hz h).symm
  · exact exact_face hz h.2.2.1
  · exact h.elim

/-- The state before the entry number `l` of a trace. -/
def before {M : Decorated n} (z : PeelState M) (tr : List (PeelEvent M)) (l : ℕ) :
    Option (PeelState M) := if l = 0 then some z else (tr[l-1]?).map (·.after)

theorem peelTrace_step {k : ℕ} (x : FiniteSample k) (fuel : ℕ) : ∀ (z) (l : ℕ) (e z'),
    Exact z.disk → (peelTrace x fuel z)[l]? = some e → before z (peelTrace x fuel z) l = some z' →
    IsPeelEvent x z' e ∧ Exact z'.disk := by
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
        simp only [before, if_true, Option.some.injEq] at hb
        subst h hb
        exact ⟨ha, hz⟩
      | succ l =>
        rw [List.getElem?_cons_succ] at h
        refine ih a.after l e z' (exact_event hz ha).2 h ?_
        cases l with
        | zero => simpa [before] using hb
        | succ l => simpa [before] using hb

/-- The first state of a caller. -/
def start {k : ℕ} (x : FiniteSample k) (c : FanCaller (representative x.1.1)) :
    PeelState (representative x.1.1) :=
  ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf ((c.target x).getD c.active))⟩

theorem callerTrace_step {k : ℕ} {x : FiniteSample k} {c : FanCaller (representative x.1.1)}
    (hc : Exact c.disk) {l : ℕ} {e z} (h : (callerTrace x c)[l]? = some e)
    (hb : before (start x c) (callerTrace x c) l = some z) : IsPeelEvent x z e ∧ Exact z.disk := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at h
  | some t =>
    have e1 : callerTrace x c = peelTrace x (6 * (k+1) + 1) (start x c) := by
      simp [callerTrace, ht, routeTrace, start]
    rw [e1] at h hb
    exact peelTrace_step x _ _ l e z hc h hb

theorem exact_after {k : ℕ} {x : FiniteSample k} {c : FanCaller (representative x.1.1)}
    (hc : Exact c.disk) {e} (h : e ∈ callerTrace x c) : Exact e.child ∧ Exact e.after.disk := by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨z, hz⟩ : ∃ z, before (start x c) (callerTrace x c) l = some z := by
    unfold before
    split_ifs with h0
    · exact ⟨_, rfl⟩
    · have := (List.getElem?_eq_some_iff.mp hl).1
      rw [List.getElem?_eq_getElem (by omega)]
      exact ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := callerTrace_step hc hl hz
  exact exact_event h2 h1

theorem exact_children {k : ℕ} {x : FiniteSample k} {c d : FanCaller (representative x.1.1)}
    (hc : Exact c.disk) (h : d ∈ callerChildren x c) : Exact d.disk := by
  rw [callerChildren, List.mem_mergeSort, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    rw [P505.detachedCaller_disk]
    exact (exact_after hc he).1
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
    | some e => simpa [hl] using (exact_after hc (List.mem_of_getLast? hl)).2

theorem exact_descend {k : ℕ} {x : FiniteSample k} (a : List ℕ) :
    ∀ {c d : FanCaller (representative x.1.1)}, Exact c.disk →
      descendCaller x c a = some d → Exact d.disk := by
  induction a with
  | nil => intro c d hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hc h
    obtain ⟨c', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ih (exact_children hc (List.mem_of_getElem? h1)) h2

/-- Every caller of the fan has an exact disk. -/
theorem exact_caller (x : PalmSample) (a : S12.Address) {c} (h : finiteCaller x a = some c) :
    Exact c.disk := by
  unfold finiteCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := exact_cut hp
  rcases a with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact h1
  · exact exact_descend a (c := freshCaller x.2.1 pair.2 true) h2 h
  · exact exact_descend (i :: a) (c := freshCaller x.2.1 pair.1 true) h1 h

/-- State and event of a request are one step of the peeling, in an exact disk. -/
theorem request_step {x : PalmSample} {a : S12.Address} {l : ℕ} {z e}
    (hz : requestState x a l = some z) (he : (requestTrace x a)[l]? = some e) :
    IsPeelEvent x.2.1 z e ∧ Exact z.disk := by
  cases hc : finiteCaller x a with
  | none => simp [requestState, hc] at hz
  | some c =>
    simp only [requestTrace, hc, Option.map_some, Option.getD_some] at he
    refine callerTrace_step (exact_caller x a hc) he ?_
    simp only [requestState, hc] at hz
    unfold before start
    split_ifs at hz ⊢ with h0
    · simpa using hz
    · simpa using hz

end CriticalFK.P872
