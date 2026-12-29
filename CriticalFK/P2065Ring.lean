import CriticalFK.P2065Shift
import CriticalFK.P2065Same
import CriticalFK.P1780
import CriticalFK.P1888Links
import CriticalFK.P2011Defs

/-! P2065: the cuts of one loop at two starts are the same two disks, read from other slots; the start is found again from the first slot and its distance. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P2065
open I01 S03 P84 P579 P2011

theorem cut_parts {n : ℕ+} {m : MarkedLoop n} {pair} (h : embeddedCut m = some pair) :
    ∃ (k l : ℕ) (w : RingWord k l) (D : Disk k) (E : Disk l) (e : TutteSide (ST1.representative m.map) ≃ RingDart D E), RingInOriginal m w D E e ∧
      k = bluePerimeter (ST1.representative m.map) m.loop ∧ l = redPerimeter (ST1.representative m.map) m.loop ∧
      pair = (⟨⟨k, D⟩, fun a => e.symm (.inl (.inl a)), m.start, true⟩, ⟨⟨l, E⟩, fun a => e.symm (.inl (.inr a)), m.start, false⟩) := by
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut m (bluePerimeter (ST1.representative m.map) m.loop) (redPerimeter (ST1.representative m.map) m.loop) with
  | none => rw [hq] at h; simp only [bind, Option.bind] at h; contradiction
  | some c =>
    rw [hq] at h
    simp only [bind, Option.bind] at h
    split at h
    case isFalse => contradiction
    case isTrue hex =>
      exact ⟨_, _, c.1, c.2.1, c.2.2, hex.choose, hex.choose_spec, rfl, rfl, (Option.some.inj h).symm⟩

theorem reroot_trans {A B C : S08.Filling} {i j : ℕ} {r r'} (h : S48.IsReroot A B i r) (h' : S48.IsReroot B C j r') :
    S48.IsReroot A C (i + j) (r.trans r') := by
  obtain ⟨p, A⟩ := A; obtain ⟨p', B⟩ := B; obtain ⟨p'', C⟩ := C
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  dsimp only at h1 h1'; subst h1; subst h1'
  refine ⟨rfl, fun a => ?_, fun a => ?_, fun a => ?_, fun m hm => ?_⟩
  · simp only [Equiv.trans_apply, h2, h2']
  · simp only [Equiv.trans_apply, h3, h3']
  · rw [h4, h4']; rfl
  · have e : ((boundaryDart (Sigma.mk p A).snd m).map (r.trans r')) = ((boundaryDart (Sigma.mk p A).snd m).map r).map r' := by rw [Option.map_map]; rfl
    have hm' : m < p := hm
    rw [e, h5 m hm, h5' _ (Nat.mod_lt _ (by dsimp only; omega))]
    congr 1
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc]

theorem reroot_id (A : S08.Filling) : S48.IsReroot A A 0 (Equiv.refl _) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun m hm => by simp only [Nat.add_zero, Nat.mod_eq_of_lt hm]; simp⟩

theorem reroot_mod {A B : S08.Filling} {i : ℕ} {r} (h : S48.IsReroot A B i r) : S48.IsReroot A B (i % B.1) r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun m hm => by rw [h.2.2.2.2 m hm, Nat.add_mod_mod]⟩

/-- The links of the ring, as flags. -/
theorem strand_links {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {e : TutteSide (ST1.representative m.map) ≃ RingDart D E} (H : RingInOriginal m w D E e) :
    ∃ φ, P1311.Strand (ST1.representative m.map) (k + l) w.val φ ∧ (∀ i, e.symm (.inr (i, true)) = .inl (φ i)) ∧
      (∀ i, e.symm (.inr (i, false)) = .inl (seam (ST1.representative m.map) (φ i))) ∧ ∃ h0 : 0 < k + l, φ ⟨0, h0⟩ = m.start := by
  obtain ⟨hf, hn, hc, i, hi, h0⟩ := H
  obtain ⟨φ, h, hφ⟩ := P1311.strand_of (M := ST1.representative m.map) (w := w.val) (f := fun y => e.symm (.inr y))
    (fun a b h => Sum.inr_injective (e.symm.injective h))
    (fun i b => (hc _).2 (by rw [e.apply_symm_apply]; trivial))
    (fun i => by rw [Equiv.symm_apply_eq, hf, e.apply_symm_apply]; rfl)
    (fun i => by rw [eq_comm, Equiv.symm_apply_eq, hn, e.apply_symm_apply]; simp [ringNext])
  refine ⟨φ, h, hφ, fun i => ?_, by omega, ?_⟩
  · have h1 : (Sum.inr (i, false) : RingDart D E) = ringFlip D E (.inr (cyclicPrev i, true)) := by
      change _ = (Sum.inr (cyclicNext (cyclicPrev i), false) : RingDart D E); rw [next_prev]
    have h2 : e.symm (.inr (i, false)) = tutteFlip _ (e.symm (.inr (cyclicPrev i, true))) := by
      rw [Equiv.symm_apply_eq, hf, e.apply_symm_apply, h1]
    have h3 := h.step (cyclicPrev i)
    rw [next_prev] at h3
    rw [h2, show e.symm (.inr (cyclicPrev i, true)) = .inl (φ (cyclicPrev i)) from hφ _, h3, P1311.turn, P70.seam_involutive]
    rfl
  · have h1 := hφ i
    have h2 : i = ⟨0, by omega⟩ := Fin.ext hi
    have h0' : e (.inl m.start) = .inr (i, true) := h0
    have h1 : e.symm (.inr (i, true)) = .inl (φ i) := h1
    rw [← h0', e.symm_apply_apply] at h1
    rw [← h2]; exact (Sum.inl.inj h1).symm

theorem strand_iter {n : ℕ+} {N : ST1.Decorated n} {m : ℕ} {w : Fin m → Bool} {φ} (h : P1311.Strand N m w φ) (h0 : 0 < m) (i : Fin m) :
    φ i = (P1311.turn N)^[i.val] (φ ⟨0, h0⟩) := by
  have := h.iterate 0 i.val (by omega)
  rw [← this]; congr 1; ext; simp

variable {k : ℕ} {M : ST1.F (ST4.size k)}

/-- The marked loop of a flag. -/
abbrev ml (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) : MarkedLoop (ST4.size k) := ⟨M, _, t, rfl⟩

/-- The two disks of `A` are the two disks of `B`, read from other slots. -/
def Same {n : ℕ+} {N : ST1.Decorated n} (A B : EmbeddedDisk N × EmbeddedDisk N) : Prop :=
  ∀ red, ∃ i r, S48.IsReroot (cutSide red A).filling (cutSide red B).filling i r ∧ ∀ a, (cutSide red A).dart a = (cutSide red B).dart (r a)

/-- The pair of disks of an identification with a ring. -/
def pr {n : ℕ+} {N : ST1.Decorated n} (t : ST1.Flag n) {k l : ℕ} {D : Disk k} {E : Disk l} (e : TutteSide N ≃ RingDart D E) : EmbeddedDisk N × EmbeddedDisk N :=
  (⟨⟨k, D⟩, fun a => e.symm (.inl (.inl a)), t, true⟩, ⟨⟨l, E⟩, fun a => e.symm (.inl (.inr a)), t, false⟩)

theorem turn_loop (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) :
    (ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk (P1311.turn (ST1.representative M) t) =
      (ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t :=
  (P70.seam_component _ _).trans (P70.link_component _ _)

/-- Every later start. -/
theorem cut_iterate {L} {t : ST1.Flag (ST4.size k)} {h} {a b : ℕ} {w : RingWord a b} {D : Disk a} {E : Disk b}
    {e : TutteSide (ST1.representative M) ≃ RingDart D E} (H : RingInOriginal ⟨M, L, t, h⟩ w D E e) (j : ℕ) :
    ∃ (h' : _ = L) (w' : RingWord a b) (D' : Disk a) (E' : Disk b) (e' : TutteSide (ST1.representative M) ≃ RingDart D' E'),
      RingInOriginal ⟨M, L, (P1311.turn (ST1.representative M))^[j] t, h'⟩ w' D' E' e' ∧ ∀ s s', Same (pr s e') (pr s' e) := by
  induction j with
  | zero =>
    refine ⟨h, w, D, E, e, H, fun s s' red => ?_⟩
    cases red
    · exact ⟨0, Equiv.refl _, reroot_id _, fun _ => rfl⟩
    · exact ⟨0, Equiv.refl _, reroot_id _, fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨h', w', D', E', e', H', hs⟩ := ih
    have h2 : (ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk ((P1311.turn (ST1.representative M))^[j+1] t) = L := by
      rw [Function.iterate_succ_apply', turn_loop]; exact h'
    obtain ⟨w₂, D₂, E₂, e₂, H₂, ⟨i, r, h3, h4⟩, i', r', h5, h6⟩ := cut_step (h' := h2) H' (Function.iterate_succ_apply' _ _ _)
    refine ⟨h2, w₂, D₂, E₂, e₂, H₂, fun s s' red => ?_⟩
    obtain ⟨i₀, r₀, h7, h8⟩ := hs s s' red
    cases red
    · exact ⟨_, _, reroot_trans h3 h7, fun a => (h4 a).trans (h8 _)⟩
    · exact ⟨_, _, reroot_trans h5 h7, fun a => (h6 a).trans (h8 _)⟩

theorem cut_pr {t : ST1.Flag (ST4.size k)} {q} (h : embeddedCut (ml M t) = some q) :
    ∃ (a b : ℕ) (w : RingWord a b) (D : Disk a) (E : Disk b) (e : TutteSide (ST1.representative M) ≃ RingDart D E), RingInOriginal (ml M t) w D E e ∧
      q = pr t e ∧ a = bluePerimeter (ST1.representative M) (ml M t).loop ∧ b = redPerimeter (ST1.representative M) (ml M t).loop := by
  obtain ⟨a, b, w, D, E, e, H, h1, h2, h3⟩ := cut_parts h
  exact ⟨a, b, w, D, E, e, H, h3, h1, h2⟩

/-- **The cuts at two starts of one loop.** -/
theorem cut_same {t t' : ST1.Flag (ST4.size k)} (hb : t.2 = false) (hb' : t'.2 = false) (hL : (ml M t').loop = (ml M t).loop) {q q'}
    (h : embeddedCut (ml M t) = some q) (h' : embeddedCut (ml M t') = some q') : Same q' q := by
  obtain ⟨a, b, w, D, E, e, H, rfl, -, -⟩ := cut_pr h
  obtain ⟨a', b', w', D', E', e', H', rfl, -, -⟩ := cut_pr h'
  obtain ⟨φ, hφ, h3, h4, h0, h1⟩ := strand_links H
  obtain ⟨i, c, hi⟩ := P1888.on_ring H (t := t') hL
  have hφi := strand_iter hφ h0 i
  rw [h1] at hφi
  have ht : t' = (P1311.turn (ST1.representative M))^[i.val] t := by
    rw [← hφi]
    have h5 : e.symm (.inr (i, c)) = .inl t' := by rw [← hi, e.symm_apply_apply]
    cases c
    · rw [h4] at h5
      rw [← Sum.inl.inj h5, P70.seam_bit, hφi, P1311.iterate_bit] at hb'
      change (!t.2) = false at hb'
      rw [hb] at hb'; cases hb'
    · rw [h3] at h5
      exact (Sum.inl.inj h5).symm
  obtain ⟨h2, w₂, D₂, E₂, e₂, H₂, hs⟩ := cut_iterate H i.val
  let x : PalmSample := palm k M (ST1.cornerMarks _) (fun _ => 0) t
  subst ht
  exact P1780.ring_unique (x := x) (h := h2) H₂ H' (fun _ _ _ _ e' => Same (pr _ e') (pr t e)) (hs _ t)

/-- The dart at the slot 0. -/
def at0 {n : ℕ+} {N : ST1.Decorated n} (A : EmbeddedDisk N) : Option (TutteSide N) := (boundaryDart A.filling.2 0).map A.dart

/-- The first triangle of the colour is one of the first `K`. -/
def Near (red : Bool) (K : ℕ) (t : ST1.Flag (ST4.size k)) (M : ST1.F (ST4.size k)) : Prop :=
  ∃ j < K, P1311.letter (ST1.representative M) ((P1311.turn (ST1.representative M))^[j] t) = !red

/-- **The start is found again** from the first slot of a colour and the distance to it. -/
theorem start_found (red : Bool) {K : ℕ} {t : ST1.Flag (ST4.size k)} (hN : Near red K t M) {q} (h : embeddedCut (ml M t) = some q) :
    ∃ j < K, ∀ y, at0 (cutSide red q) = some y → tutteNext (ST1.representative M) y =
      .inl (bif red then seam (ST1.representative M) ((P1311.turn (ST1.representative M))^[j] t) else (P1311.turn (ST1.representative M))^[j] t) := by
  obtain ⟨a, b, w, D, E, e, H, rfl, -, -⟩ := cut_pr h
  obtain ⟨φ, hφ, h3, h4, h0, h1⟩ := strand_links H
  have hex : ∃ j, P1311.letter (ST1.representative M) ((P1311.turn (ST1.representative M))^[j] t) = !red := hN.imp fun _ h => h.2
  obtain ⟨j₀, hj₀, hj₁⟩ := hN
  refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hj₁) hj₀, fun y hy => ?_⟩
  have hw : ∀ i : Fin (a+b), w.val i = P1311.letter (ST1.representative M) ((P1311.turn (ST1.representative M))^[i.val] t) := fun i => by
    rw [← hφ.read i]; congr 1; rw [strand_iter hφ h0 i, h1]
  obtain ⟨G, -, -, hGw, -, hb, -, hn⟩ := glue_exists h0 w D E
  have key : ∀ i : Fin (a+b), i.val = Nat.find hex → ∀ x, ringBase w D E i = some (.inl x) → y = e.symm (.inl x) →
      tutteNext (ST1.representative M) y = e.symm (.inr (i, !red)) := by
    intro i hi x hx hy
    have h5 : e (tutteNext (ST1.representative M) y) = ringNext w D E (e y) := H.2.1 y
    have h6 : x = G.base i := by have := (hb i).symm.trans hx; exact (Sum.inl.inj (Option.some.inj this)).symm
    rw [Equiv.eq_symm_apply, h5, hy, e.apply_symm_apply, ← hn, h6, G.gNext_base, hGw, hw, hi, Nat.find_spec hex]
  have hrank : ∀ i : Fin (a+b), i.val = Nat.find hex → wordRank w i (!red) = 0 := by
    intro i hi
    unfold wordRank
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨h5, h6⟩
    rw [hw] at h6
    exact Nat.find_min hex (hi ▸ h5) h6
  have hlt : (∃ i, w.val i = !red) → Nat.find hex < a + b := fun ⟨i, hi⟩ => lt_of_le_of_lt (Nat.find_min' hex (by rw [← hw]; exact hi)) i.isLt
  cases red
  · obtain ⟨d, hd, hd'⟩ : ∃ d : DiskDart D, boundaryDart D 0 = some d ∧ e.symm (.inl (.inl d)) = y := Option.map_eq_some_iff.1 hy
    have ha : 0 < a := P490.pos_of_dart d
    let i : Fin (a+b) := ⟨Nat.find hex, hlt ((word_blue w).2 ha)⟩
    have hwi : w.val i = true := by rw [hw]; exact Nat.find_spec hex
    have hr : wordRank w i true = 0 := hrank i rfl
    have := key i rfl (.inl d) (by unfold ringBase; rw [hwi, hr, ite_eq_left rfl, hd]; rfl) hd'.symm
    rw [this]
    change e.symm (.inr (i, true)) = _
    rw [h3, strand_iter hφ h0 i, h1]; rfl
  · obtain ⟨d, hd, hd'⟩ : ∃ d : DiskDart E, boundaryDart E 0 = some d ∧ e.symm (.inl (.inr d)) = y := Option.map_eq_some_iff.1 hy
    have ha : 0 < b := P490.pos_of_dart d
    let i : Fin (a+b) := ⟨Nat.find hex, hlt ((word_red w).2 ha)⟩
    have hwi : w.val i = false := by rw [hw]; exact Nat.find_spec hex
    have hr : wordRank w i false = 0 := hrank i rfl
    have := key i rfl (.inr d) (by unfold ringBase; rw [hwi, hr, ite_eq_right (by decide), Nat.sub_zero, Nat.mod_self, hd]; rfl) hd'.symm
    rw [this]
    change e.symm (.inr (i, false)) = _
    rw [h4, strand_iter hφ h0 i, h1]; rfl

theorem turn_injective {n : ℕ+} (N : ST1.Decorated n) : Function.Injective (P1311.turn N) :=
  (P70.seam_involutive N).injective.comp (P70.across_involutive _ _).injective

/-- At most `K` starts have the same first slot at a distance below `K`. -/
theorem start_count (red : Bool) (K : ℕ) (y : TutteSide (ST1.representative M)) (S : Finset (ST1.Flag (ST4.size k)))
    (hS : ∀ t ∈ S, Near red K t M ∧ ∃ q, embeddedCut (ml M t) = some q ∧ at0 (cutSide red q) = some y) : S.card ≤ K := by
  have h1 : ∀ t : S, ∃ j < K, tutteNext (ST1.representative M) y =
      .inl (bif red then seam (ST1.representative M) ((P1311.turn (ST1.representative M))^[j] t) else (P1311.turn (ST1.representative M))^[j] t) := by
    rintro ⟨t, ht⟩
    obtain ⟨hN, q, hq, hy⟩ := hS t ht
    obtain ⟨j, hj, h⟩ := start_found red hN hq
    exact ⟨j, hj, h y hy⟩
  choose f hf hf' using h1
  have hi : Function.Injective fun t : S => (⟨f t, hf t⟩ : Fin K) := by
    intro t t' h
    have h2 : f t = f t' := congrArg Fin.val h
    have h3 := (hf' t).symm.trans (hf' t')
    rw [h2] at h3
    have h4 := Sum.inl.inj h3
    refine Subtype.ext ((turn_injective (ST1.representative M)).iterate (f t') ?_)
    cases red
    · exact h4
    · exact (P70.seam_involutive _).injective h4
  have := Fintype.card_le_of_injective _ hi
  simpa using this

end CriticalFK.P2065
