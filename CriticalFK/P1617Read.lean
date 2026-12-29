import CriticalFK.P1617Pieces
import CriticalFK.P1616Gap5
import CriticalFK.P1615

/-! P1617: the piece of a request in the two maps; validity of the pieces carries over. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1617
open I01 S03 P656 P659 P1158 P594

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {l : S12.Address}

theorem descend_sub (a : List ℕ) : ∀ {c d : FC x}, descendMosaicCaller x c a = some d → rg d.disk ⊆ rg c.disk := by
  induction a with
  | nil => rintro c d h; cases h; exact subset_rfl
  | cons i a ih =>
    intro c d hd
    simp only [descendMosaicCaller, bind, Option.bind_eq_some_iff] at hd
    obtain ⟨⟨f, q, r⟩, -, hd⟩ := hd
    split_ifs at hd
    simp only [Option.bind_eq_some_iff] at hd
    obtain ⟨j, -, e, he, hd⟩ := hd
    obtain ⟨i', hi'⟩ := P1616.det_child (List.mem_of_getElem? he)
    exact (ih hd).trans ((P913.children_split c).2 _ (List.mem_of_getElem? hi'))

/-- The callers outside of D correspond, also the first one. -/
theorem at_of (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hl : HoleDisk l x D) (hcut : Cut x l) {b : S12.Address} {c}
    (hc : mosaicCaller x b = some c) (hn : b = [] ∨ ¬ rg c.disk ⊆ rg D) : ∃ c', At D D' ρ b c c' := by
  obtain ⟨k, e, H⟩ := P1616.cuts_exist x h.bit
  obtain ⟨k', e', H'⟩ := P1616.cuts_exist x' h.bit'
  obtain ⟨hP, hR⟩ := P1616.roots h ht H H' hl hcut
  have mk : ∀ {c'}, mosaicCaller x' b = some c' → P1616.Pair D D' ρ c c' → P1616.St D c → At D D' ρ b c c' :=
    fun h1 h2 h3 => ⟨hc, h1, h2, h3, h2.trace P1615.Gap4_of h ht h3⟩
  rcases hn with rfl | hn
  · have h1 : c = P1616.root e false := Option.some.inj (hc.symm.trans (H.mosaic false []))
    subst h1
    exact ⟨_, mk (H'.mosaic false []) (hR false).1 (hR false).2⟩
  · obtain ⟨s, q, rfl⟩ := P1616.address_side b
    obtain ⟨c', h1, h2, h3⟩ := P1616.mosaic_pair P1615.Gap4_of h ht hP q (hR s).1 (.inl (hR s).2) c
      ((H.mosaic s q).symm.trans hc) hn
    exact ⟨c', mk ((H'.mosaic s q).trans h1) h2 h3⟩

theorem centre_of (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hl : HoleDisk l x D) (hcut : Cut x l) :
    palmBlue x' = palmBlue x ∧ PanelLift D ρ (centralPanel x) (centralPanel x') := by
  obtain ⟨k, e, H⟩ := P1616.cuts_exist x h.bit
  obtain ⟨k', e', H'⟩ := P1616.cuts_exist x' h.bit'
  refine ⟨(P1616.roots h ht H H' hl hcut).1, central_panel h H.embed H'.embed ?_⟩
  obtain ⟨s, p, i, g, a, -, hg, ha, hca⟩ := H.place hl hcut
  have hsub : rg D ⊆ rg (P659.ringDisk e x.2.2 s) := by
    rw [← P1616.core_range hca]
    obtain ⟨z, -, hz, hs⟩ := P1616.caller_state (H.root_loc hg) ha
    exact ((P913.event_split hz).1.trans hs).trans (P913.descend_subset (x := x.2.1) p hg)
  cases s
  · exact .inl hsub
  · exact .inr hsub

section one
variable {a : S12.Address} {c : FC x} {c' : FC x'} (A : At D D' ρ a c c') {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}
include A

theorem At.length : (mosaicTrace x' a).length = (mosaicTrace x a).length := A.traces.length_eq.symm

theorem At.indices (ε : ℚ) (f : Bool) : mosaicJumpIndices x' a P ε f = mosaicJumpIndices x a P ε f := by
  unfold mosaicJumpIndices
  rw [A.length]
  refine List.filter_congr fun i _ => ?_
  rw [A.steps i]

theorem At.designated (i : ℕ) : designatedStep x' P q m a i = designatedStep x P q m a i := by
  unfold designatedStep
  simp only [A.indices]

theorem At.time (t : MosaicTime) : requestStep x' P q m a t = requestStep x P q m a t := by
  cases t <;> simp only [requestStep, A.length, A.designated]

theorem At.validTime (t : MosaicTime) : ValidTime x' P q m a t ↔ ValidTime x P q m a t := by
  simp only [ValidTime, A.designated]

/-- The designated jump is the same step. -/
theorem At.jump (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {ε : ℚ} {f : Bool} {r j : ℕ} {e}
    (hj : mosaicJump x a P ε f r = some (j,e)) : ∃ z z' e', mosaicState x a j = some z ∧ mosaicState x' a j = some z' ∧
      mosaicJump x' a P ε f r = some (j,e') ∧ StepLift D D' ρ z e z' e' := by
  simp only [mosaicJump, bind, Option.bind_eq_some_iff] at hj
  obtain ⟨i, hi, e0, he, h1⟩ := hj
  cases h1
  obtain ⟨z, z', e', h2, h3, h4, S⟩ := A.step h ht he
  refine ⟨z, z', e', h2, h4, ?_, S⟩
  simp only [mosaicJump, bind, A.indices, hi, h3, Option.bind_some]
end one

variable {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {c : FC x} {c' : FC x'}

/-- **The pieces of a request correspond.** -/
theorem read_pl (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hP : palmBlue x' = palmBlue x)
    (hC : PanelLift D ρ (centralPanel x) (centralPanel x')) {r : MosaicRequest} (A : At D D' ρ r.address c c') (i : ℕ)
    (hv : (readMosaicPiece x P q m i r).before.isSome) :
    PL D D' ρ (readMosaicPiece x P q m i r) (readMosaicPiece x' P q m i r) := by
  cases r with
  | fresh a => exact fresh_pl h (A.state h ht 0)
  | central t u =>
    simp only [readMosaicPiece, hP]
    exact central_pl h (A.state h ht 0) hC
  | terminal a t =>
    have A : At D D' ρ a c c' := A
    simp only [readMosaicPiece, MosaicRequest.address, A.time] at hv ⊢
    have h1 := A.state h ht (requestStep x P q m a t)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv
    rw [hz] at h1 ⊢
    cases h2 : mosaicState x' a (requestStep x P q m a t) with
    | none => rw [h2] at h1; cases h1
    | some z' =>
      rw [h2] at h1
      cases h1 with
      | some h1 => exact terminal_pl h h1
  | sweep a t u =>
    have A : At D D' ρ a c c' := A
    simp only [readMosaicPiece, MosaicRequest.address, A.time]
    exact sweep_pl h ht A
  | bridge a ε =>
    have A : At D D' ρ a c c' := A
    simp only [readMosaicPiece, MosaicRequest.address] at hv ⊢
    cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => rw [hj] at hv; cases hv
    | some v =>
      obtain ⟨j, e⟩ := v
      obtain ⟨z, z', e', h1, h2, h3, S⟩ := A.jump h ht hj
      simp only [h3, h1, h2, ← S.lift.step]
      exact bridge_pl S h
  | face a ε =>
    have A : At D D' ρ a c c' := A
    simp only [readMosaicPiece, MosaicRequest.address] at hv ⊢
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => rw [hj] at hv; cases hv
    | some v =>
      obtain ⟨j, e⟩ := v
      obtain ⟨z, z', e', h1, h2, h3, S⟩ := A.jump h ht hj
      simp only [h3, h1, h2, ← S.lift.step]
      exact face_pl S h
  | chunk a ε t u =>
    have A : At D D' ρ a c c' := A
    simp only [readMosaicPiece, MosaicRequest.address] at hv ⊢
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => rw [hj] at hv; cases hv
    | some v =>
      obtain ⟨j, e⟩ := v
      obtain ⟨z, z', e', h1, h2, h3, S⟩ := A.jump h ht hj
      simp only [h3, h1, h2, ← S.lift.step]
      exact chunk_pl S h

theorem rel_isSome {α β : Type*} {R : α → β → Prop} {a : Option α} {b : Option β} (h : Option.Rel R a b) (ha : a.isSome) :
    b.isSome := by cases h <;> simp_all

/-- Validity of a piece. -/
theorem PL.valid (ht : Tape x x' ρ) (hP : palmBlue x' = palmBlue x) {p : MosaicPiece x} {p' : MosaicPiece x'}
    (L : PL D D' ρ p p') (A : At D D' ρ p.request.address c c') (hc : 0 < c.disk.filling.1) (hv : p.Valid P q m) :
    p'.Valid P q m := by
  obtain ⟨h0, h1, h2, hv⟩ := hv
  refine ⟨h0, rel_isSome L.before h1, rel_isSome L.after h2, ?_⟩
  have hlen := L.events.length_eq
  rw [L.request]
  cases hr : p.request with
  | fresh a =>
    rw [hr] at hv A
    obtain ⟨d, hd, hf, h3, h4, h5⟩ := hv
    obtain rfl := Option.some.inj (hd.symm.trans A.fst)
    have h6 : sourceSeed x'.2.1.2 c'.disk.key = sourceSeed x.2.1.2 d.disk.key :=
      (ht.births 1 (.inl rfl) _ _ (A.pair.lift.disk.keys hc) 0).symm
    exact ⟨c', A.snd, A.pair.lift.fresh.trans hf, by rw [h6]; exact h3, by rw [h6]; exact h4, h5⟩
  | sweep a t u =>
    rw [hr] at hv A
    have A : At D D' ρ a c c' := A
    simp only [A.validTime, L.first, L.last, ← hlen]
    exact hv
  | bridge a ε =>
    rw [hr] at hv
    simp only [← hlen]; exact hv
  | face a ε =>
    rw [hr] at hv
    simp only [← hlen]; exact hv
  | chunk a ε t u =>
    rw [hr] at hv
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, e, he, s, runs, hs, h9⟩ := hv
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
    have h7 := forall₂_get L.events j
    rw [hj] at h7
    cases h8 : p'.events[j]? with
    | none => rw [h8] at h7; cases h7
    | some e' =>
      rw [h8] at h7
      cases h7 with
      | some h7 =>
        exact ⟨g1, g2, g3, g4, g5, g6, g7, by rw [L.lo, L.hi]; exact g8, by rw [← hlen]; exact g9, e',
          List.mem_of_getElem? h8, s, runs, h7.step ▸ hs, by rw [L.hi]; exact h9⟩
  | central t u =>
    rw [hr] at hv
    simp only [L.lo, L.hi, hP]; exact hv
  | terminal a t =>
    rw [hr] at hv A
    have A : At D D' ρ a c c' := A
    simp only [A.validTime, L.first]
    exact hv

end CriticalFK.P1617
