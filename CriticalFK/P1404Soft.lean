import CriticalFK.P1115Congr

/-! P1404: two pieces with one disk and one content, whose frames may differ only where no reader looks: in a slice of the central
ring and in an unexplored disk. All readers of a chart agree on them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 P564 P1115

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M}

abbrev isFresh (x : PalmSample) (a : S12.Address) : Bool := ((mosaicCaller x a).map (·.fresh)).getD false

/-- The disks of an optional state. -/
abbrev diskOf {n : ℕ+} {M : ST1.Decorated n} (z : Option (PeelState M)) : Option (EmbeddedDisk M) := z.map (·.disk)

inductive Soft : MosaicPiece (tapeAt M t u) → MosaicPiece (tapeAt M t v) → Prop where
  | hard (p) (h : isFresh (tapeAt M t v) p.request.address = isFresh (tapeAt M t u) p.request.address) : Soft p (conv u v p)
  | central (s r f z w e i j z' w') (hz : diskOf z' = diskOf z) (hw : diskOf w' = diskOf w)
      (h : isFresh (tapeAt M t u) [] = true) (h' : isFresh (tapeAt M t v) [] = true) :
      Soft ⟨.central s r, f, 0, z, w, e, i, j⟩ ⟨.central s r, f, 0, z', w', e, i, j⟩
  | start (a s f z w e i j z' w') (hz : diskOf z' = diskOf z) (hw : diskOf w' = diskOf w)
      (h : isFresh (tapeAt M t u) a = true) (h' : isFresh (tapeAt M t v) a = true) :
      Soft ⟨.terminal a s, f, 0, z, w, e, i, j⟩ ⟨.terminal a s, f, 0, z', w', e, i, j⟩

namespace Soft
variable {p q : MosaicPiece (tapeAt M t u)} {p' q' : MosaicPiece (tapeAt M t v)}

theorem request (h : Soft p p') : p'.request = p.request := by cases h <;> rfl
theorem first (h : Soft p p') : p'.first = p.first := by cases h <;> rfl
theorem last (h : Soft p p') : p'.last = p.last := by cases h <;> rfl
theorem events (h : Soft p p') : p'.events = p.events := by cases h <;> rfl
theorem outerStart (h : Soft p p') : p'.outerStart = p.outerStart := by cases h <;> rfl
theorem outerStop (h : Soft p p') : p'.outerStop = p.outerStop := by cases h <;> rfl
theorem before (h : Soft p p') : diskOf p'.before = diskOf p.before := by cases h <;> first | rfl | assumption
theorem after (h : Soft p p') : diskOf p'.after = diskOf p.after := by cases h <;> first | rfl | assumption

theorem outerCount (h : Soft p p') : p'.outerCount = p.outerCount := by cases h <;> rfl

theorem isSome {n : ℕ+} {M : ST1.Decorated n} {z w : Option (PeelState M)} (h : diskOf z = diskOf w) : z.isSome = w.isSome := by
  have := congrArg Option.isSome h
  simpa using this

theorem cell (h : Soft p p') : p'.cell = p.cell := by
  cases h with
  | hard => exact cell_conv p
  | central => rfl
  | start a s f z w e i j z' w' hz hw =>
    have := congrArg (fun o => (o.map EmbeddedDisk.cell).getD ∅) hw
    cases w <;> cases w' <;> first | rfl | exact this

theorem owned (h : Soft p p') : p'.ownedDarts = p.ownedDarts := by
  cases h with
  | hard => exact owned_conv p
  | central => rfl
  | start a s f z w e i j z' w' hz hw =>
    have := congrArg (fun o => (o.map fun D : EmbeddedDisk (ST1.representative M) => Set.range D.dart).getD ∅) hw
    cases w <;> cases w' <;> first | rfl | exact this

theorem separate (h : Soft p p') (h' : Soft q q') (hs : p.Separate q) : p'.Separate q' := by
  obtain ⟨r,a,b,z,w,l,i,j⟩ := p
  obtain ⟨r',a',b',z',w',l',i',j'⟩ := q
  obtain ⟨s,c,d,y,x,g,f,e⟩ := p'
  obtain ⟨s',c',d',y',x',g',f',e'⟩ := q'
  obtain rfl : s = r := h.request
  obtain rfl : s' = r' := h'.request
  obtain rfl : c = a := h.first
  obtain rfl : c' = a' := h'.first
  obtain rfl : d = b := h.last
  obtain rfl : d' = b' := h'.last
  obtain rfl : f = i := h.outerStart
  obtain rfl : f' = i' := h'.outerStart
  obtain rfl : e = j := h.outerStop
  obtain rfl : e' = j' := h'.outerStop
  cases s <;> cases s' <;> exact hs

theorem apart (h : Soft p p') (h' : Soft q q') (hs : p.Apart q) : p'.Apart q' := by
  unfold MosaicPiece.Apart
  rw [h.cell, h'.cell]
  exact hs

theorem outputs (h : Soft p p') : p'.outputs = p.outputs := by
  cases h with
  | hard =>
    exact (P536.outputs_toBase (tapeAt M t v) (conv u v p)).symm.trans
      ((by obtain ⟨q,a,b,z,w,l,i,j⟩ := p; cases q <;> rfl :
        (P536.toBase (tapeAt M t v) (conv u v p)).outputs = (P536.toBase (tapeAt M t u) p).outputs).trans
          (P536.outputs_toBase (tapeAt M t u) p))
  | central => rfl
  | start => rfl

theorem inputs (h : Soft p p') : p'.inputs = p.inputs := by
  cases h with
  | hard _ hf =>
    have : P536.toBase (tapeAt M t v) (conv u v p) = P536.toBase (tapeAt M t u) p :=
      congrArg (fun s => P536.withBit (tapeAt M t u) s p) hf
    rw [← P536.inputs_toBase (tapeAt M t v), this]
    exact P536.inputs_toBase (tapeAt M t u) p
  | central => rfl
  | start a s f z w e i j z' w' hz hw h h' =>
    have := congrArg (fun o => (o.map fun D : EmbeddedDisk (ST1.representative M) => [D.boundary.zipIdx]).getD []) hw
    have this' : ∀ (u : Tape M) (w : Option (PeelState (ST1.representative M))), isFresh (tapeAt M t u) a = true →
        MosaicPiece.inputs (x := tapeAt M t u) ⟨.terminal a s, f, 0, z, w, e, i, j⟩ =
          ((diskOf w).map fun D : EmbeddedDisk (ST1.representative M) => [D.boundary.zipIdx]).getD [] := by
      intro u w h
      cases w with
      | none => rfl
      | some w => exact ite_eq_left ⟨rfl, h⟩
    refine (this' _ _ h').trans (this.trans (this' _ _ h).symm)

theorem cell_fresh (p : MosaicPiece (tapeAt M t u)) (h : p.last = 0) (hf : isFresh (tapeAt M t u) p.request.address = true) :
    p.terminalCell = diskOf p.after := by
  refine congrArg (fun F => p.after.map F) (funext fun z => ite_eq_left ⟨h, hf⟩)

theorem terminalCell (h : Soft p p') : p'.terminalCell = p.terminalCell := by
  cases h with
  | hard _ hf =>
    exact congrArg (fun b : Bool => p.after.map fun z => if p.last = 0 ∧ b = true then z.disk else z.pointedDisk) hf
  | central s r f z w e i j z' w' hz hw h h' =>
    have h1 := cell_fresh (M := M) (t := t) (u := u) (p := ⟨.central s r, f, 0, z, w, e, i, j⟩) rfl h
    exact (cell_fresh _ rfl h').trans (hw.trans h1.symm)
  | start a s f z w e i j z' w' hz hw h h' =>
    have h1 := cell_fresh (M := M) (t := t) (u := u) (p := ⟨.terminal a s, f, 0, z, w, e, i, j⟩) rfl h
    exact (cell_fresh _ rfl h').trans (hw.trans h1.symm)

theorem panel (h : Soft p p') : p.request.isChunk = true → p'.panel = p.panel := by
  intro hc
  cases h with
  | hard => exact panel_conv p
  | central => rfl
  | start => cases hc

theorem innerCount (h : Soft p p') : p'.innerCount = p.innerCount := by
  cases h with
  | hard => exact innerCount_conv p
  | central => rfl
  | start => rfl

theorem sweep (h : Soft p p') (hs : p.request.isSweep = true) : p' = conv u v p := by
  cases h with
  | hard => rfl
  | central => cases hs
  | start => cases hs

theorem valid (h : Soft p p') {P : ℝ} {qs : MosaicRequests} {m : MosaicMarks}
    (ht : ∀ s, ValidTime (tapeAt M t u) P qs m p.request.address s → ValidTime (tapeAt M t v) P qs m p.request.address s)
    (hs : ∀ a, p.request = .fresh a → ∀ c, mosaicCaller (tapeAt M t u) a = some c → mosaicCaller (tapeAt M t v) a = some c ∧
      sourceSeed v.2 c.disk.key = sourceSeed u.2 c.disk.key)
    (hv : p.Valid P qs m) : p'.Valid P qs m := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨h1, by rw [isSome h.before]; exact h2, by rw [isSome h.after]; exact h3, ?_⟩
  cases h with
  | hard =>
    obtain ⟨q,a,b,z,w,l,i,j⟩ := p
    cases q with
    | fresh a =>
      obtain ⟨c, hc, h5, h6, h7, h8⟩ := h4
      obtain ⟨h9, h10⟩ := hs a rfl c hc
      exact ⟨c, h9, h5, h10.symm ▸ h6, h10.symm ▸ h7, h8⟩
    | sweep a s r => exact ⟨ht _ h4.1, ht _ h4.2.1, h4.2.2⟩
    | terminal a s => exact ⟨ht _ h4.1, h4.2⟩
    | _ => exact h4
  | central => exact h4
  | start => exact ⟨ht _ h4.1, h4.2⟩

theorem instruction (h : Soft p p') {P : ℝ} {m : MosaicMarks} (i : ℕ)
    (hs : ∀ a, p.request = .fresh a → ∃ c, mosaicCaller (tapeAt M t u) a = some c ∧ mosaicCaller (tapeAt M t v) a = some c ∧
      sourceSeed v.2 c.disk.key = sourceSeed u.2 c.disk.key) : p'.instruction P m i = p.instruction P m i := by
  cases h with
  | hard =>
    obtain ⟨q,a,b,z,w,l,i,j⟩ := p
    cases q with
    | fresh a =>
      obtain ⟨c, h1, h2, h3⟩ := hs a rfl
      simp only [MosaicPiece.instruction, conv, MosaicPiece.polygon, h1, h2, Option.map_some, Option.getD_some]
      exact congrArg _ h3
    | _ => rfl
  | central => rfl
  | start => rfl

end Soft

/-- Entries of two related lists. -/
theorem rel_get {A B : Type*} {R : A → B → Prop} {l : List A} {l' : List B} (h : List.Forall₂ R l l') (i : ℕ) :
    (l[i]? = none ∧ l'[i]? = none) ∨ ∃ a b, l[i]? = some a ∧ l'[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h _ ih =>
    cases i with
    | zero => exact .inr ⟨_, _, rfl, rfl, h⟩
    | succ i => simpa using ih i

theorem rel_pairwise {A B : Type*} {R : A → B → Prop} {S : A → A → Prop} {S' : B → B → Prop}
    (hR : ∀ {a a' b b'}, R a b → R a' b' → S a a' → S' b b') {l : List A} {l' : List B} (h : List.Forall₂ R l l')
    (hl : l.Pairwise S) : l'.Pairwise S' := by
  induction h with
  | nil => exact .nil
  | @cons a b l l' h h' ih =>
    rw [List.pairwise_cons] at hl ⊢
    refine ⟨fun b' hb => ?_, ih hl.2⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
    rcases rel_get h' i with ⟨-, h1⟩ | ⟨a1, b1, h1, h2, h3⟩
    · rw [h1] at hi; cases hi
    · obtain rfl := Option.some.inj (h2.symm.trans hi)
      exact hR h h3 (hl.1 _ (List.mem_of_getElem? h1))

end CriticalFK.P1404
