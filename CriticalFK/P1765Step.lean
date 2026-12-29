import CriticalFK.P1765Lift
import CriticalFK.P1765Raw
import CriticalFK.P659Scene

/-! P1765: one peeling step in two maps with the same outside, in both directions. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 I01 S08 S48 P490 P656 P1158 P659 F14

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}

abbrev St (x : PalmSample) := PeelState (ST1.representative x.2.1.1.1)
abbrev Ev (x : PalmSample) := PeelEvent (ST1.representative x.2.1.1.1)

/-- Corresponding states. -/
structure SL (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (φ : Equiv.Perm ℕ) (z : St x) (z' : St x') : Prop where
  v : z.Valid
  v' : z'.Valid
  l : Located z.disk
  l' : Located z'.disk
  disk : DiskLift D D' ρ z.disk z'.disk
  frame : z'.frame = frameMap φ z.frame

theorem nonempty (h : Outside x x' D D' ρ) : (rg D).Nonempty := ⟨_, slotDart D h.pos 0, rfl⟩

theorem lift_emp (_ : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E') :
    (Disjoint (rg E) (rg D) ∧ Disjoint (rg E') (rg D')) ∨ (rg D ⊆ rg E ∧ rg D' ⊆ rg E') := by
  rcases hE.cases with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

theorem frame_lift (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {z : St x} {z' : St x'} (S : SL D D' ρ φ z z') : FrameLift ρ z.frame z'.frame := by
  have key : ∀ v ∈ z.frame.slots, Lab ρ v (φ v) := by
    intro v hv
    obtain ⟨i, hi⟩ := S.v.2.2
    have h1 : v ∈ z.disk.boundary := by rw [← List.mem_rotate, ← hi]; exact List.mem_reverse.2 hv
    have h2 : ∀ {l l' : List ℕ}, List.Forall₂ (Lab ρ) l l' → v ∈ l → ∃ v', Lab ρ v v' := by
      intro l l' h
      induction h with
      | nil => intro h; cases h
      | cons h _ ih =>
        intro hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨_, h⟩
        · exact ih hv
    obtain ⟨v', h3⟩ := h2 S.disk.boundary h1
    exact hφ _ _ h3 ▸ h3
  have all : ∀ l : List ℕ, (∀ v ∈ l, v ∈ z.frame.slots) → List.Forall₂ (Lab ρ) l (l.map φ) := fun l hl => by
    rw [List.forall₂_map_right_iff]; exact List.forall₂_same.2 fun v hv => key v (hl v hv)
  rw [S.frame]
  exact ⟨key _ (by simp [SlotFrame.slots]), key _ (by simp [SlotFrame.slots]), all _ fun v hv => by simp [SlotFrame.slots, hv],
    all _ fun v hv => by simp [SlotFrame.slots, hv]⟩

theorem rg_atRoot (E : ED x) {F : Filling} (r : DiskDart F.2 ≃ DiskDart E.filling.2) : rg (atRoot E F r) = rg E :=
  r.surjective.range_comp E.dart

theorem reroot_slot_eq {E E₀ : Filling} {i : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2} (h : IsReroot E E₀ i r) {m : ℕ} {a}
    (ha : boundaryDart E.2 m = some a) : boundaryDart E₀.2 (m % E₀.1 + i) = some (r a) := by
  have hp := pos_of_dart a
  have h1 := h.2.2.2.2 (m % E.1) (Nat.mod_lt _ hp)
  rw [P160.boundary_mod, ha, P160.boundary_mod] at h1
  rw [show m % E₀.1 = m % E.1 by rw [h.1]]
  exact h1.symm

/-- The two disks, rooted at the active slot. -/
theorem rooted_pair (h : Outside x x' D D' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {z : St x} {z' : St x'} (S : SL D D' ρ φ z z')
    {F : Filling} {r} (hr : Rooted z F r) : ∃ F' r', Rooted z' F' r' ∧ Pre D D' ρ (atRoot z.disk F r) (atRoot z'.disk F' r') := by
  obtain ⟨⟨i, hi⟩, h0⟩ := hr
  obtain ⟨F', r', hi'⟩ := P480.rer_exists i z'.disk.filling
  refine ⟨F', r', ⟨⟨i, hi'⟩, ?_⟩, S.l.reroot hi, S.l'.reroot hi', S.v.1.comp r.injective, S.v'.1.comp r'.injective, ?_,
    hi'.1.trans (S.disk.per.trans hi.1.symm), fun m b b' hb hb' => ?_, fun a a' ha => ?_, fun h1 => ?_⟩
  · rw [atRoot_boundary _ hi'] 
    rw [atRoot_boundary _ hi] at h0
    rw [lab_map hφ S.disk.boundary, ← List.map_rotate, List.getElem?_map, h0, S.frame]
    rfl
  · have hl := List.length_pos_of_mem (List.mem_of_getElem? h0)
    rwa [boundary_length] at hl
  · have h1 := reroot_slot_eq hi hb
    have h2 := reroot_slot_eq hi' hb'
    rw [show m % z'.disk.filling.1 = m % z.disk.filling.1 by rw [S.disk.per]] at h2
    exact S.disk.slots _ _ _ h1 h2
  · rw [rg_atRoot, rg_atRoot]; exact S.disk.mem a a' ha
  · rw [rg_atRoot] at h1 ⊢
    rcases lift_emp h S.disk with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2
    · obtain ⟨y, hy⟩ := nonempty h
      exact (Set.disjoint_left.1 h1 (h2 hy) hy).elim

theorem side_coin (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {a a'} (h1 : ρ a a') : sideCoin x.2.1 a = sideCoin x'.2.1 a' := by
  rcases a with s | s
  · obtain ⟨s', rfl⟩ := (h.link _ _ h1).1 ⟨s, rfl⟩
    have h2 := ht.loops s s' h1
    have h3 : physicalDirection x.2.1 s = physicalDirection x'.2.1 s' := by
      unfold physicalDirection loopSign; rw [h2]
    simp only [sideCoin, h3]
  · rcases a' with s' | s'
    · obtain ⟨t, ht⟩ := (h.link _ _ h1).2 ⟨s', rfl⟩
      cases ht
    · rfl

/-- The coins beside the roots agree, if the root is not in the exchanged part. -/
theorem root_coin (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {T : ED x} {T' : ED x'} (p : Pre D D' ρ T T') {sh A B}
    (hD : Dec T.filling sh A B) (hS : Sep (ex D T) A B) : rootCoin x.2.1 T = rootCoin x'.2.1 T' := by
  have b := p.bis h
  obtain ⟨a, ha, h1, h2⟩ := hD.root p.pos
  obtain ⟨a', ha'⟩ := bd_exists T'.filling.2 b.pos' 0
  have h3 := b.next _ _ (b.flip _ _ (b.slots 0 a a' ha ha') (hS.out h1 h2))
  simp only [rootCoin, ha, ha', Option.map_some, Option.getD_some]
  exact side_coin h ht h3

theorem per_two {z : St x} (hz : z.Valid) {F : Filling} {r} (hr : Rooted z F r) : 2 ≤ F.1 := by
  rw [hr.per, valid_perimeter hz]; simp [SideLengths.perimeter]

theorem sep_of {T : ED x} {C R : ED x} {f g} (hf : ∀ b, T.dart (f b) = C.dart b) (hg : ∀ b, T.dart (g b) = R.dart b)
    (hi : Function.Injective T.dart) (hs : Disjoint (rg T) (rg D) ∨ rg D ⊆ rg C ∨ rg D ⊆ rg R) :
    Sep (ex D T) (⟨C.filling, f⟩ : Piece T.filling) ⟨R.filling, g⟩ := by
  rcases hs with h | h | h
  · exact .inl fun a ha => Set.disjoint_left.1 h ⟨a, rfl⟩ ha
  · refine .inr (.inl fun a ha => ?_)
    obtain ⟨b, hb⟩ := h ha
    exact ⟨b, hi ((hf b).trans hb)⟩
  · refine .inr (.inr fun a ha => ?_)
    obtain ⟨b, hb⟩ := h ha
    exact ⟨b, hi ((hg b).trans hb)⟩

/-- **A step of x is transported to x'**, if D lies in the child, in the survivor, or outside of the disk. -/
theorem step_forth (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {z : St x} {z' : St x'}
    (S : SL D D' ρ φ z z') {a : Ev x} (ha : IsPeelEvent x.2.1 z a)
    (hs : Disjoint (rg z.disk) (rg D) ∨ rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk) :
    (∃ a', IsPeelEvent x'.2.1 z' a') ∧ ∀ a', IsPeelEvent x'.2.1 z' a' → EventLift D D' ρ a a' ∧ SL D D' ρ φ a.after a'.after := by
  obtain ⟨F, r, hr⟩ := valid_rooted ha.1
  obtain ⟨F', r', hr', p⟩ := rooted_pair h hφ S hr
  obtain ⟨f, g, hraw, hf, hg⟩ := event_raw hr ha
  have h2 := per_two S.v hr
  have hS := sep_of (D := D) (T := atRoot z.disk F r) hf hg p.inj (by rwa [rg_atRoot])
  have hlen : z'.frame.lengths = z.frame.lengths := by rw [S.frame, frameMap_lengths]
  obtain ⟨C', R', hraw', H1, H2⟩ := raw_forth (p.bis h) h2 hraw hS
  have hcoin : rootCoin x.2.1 (atRoot z.disk F r) = rootCoin x'.2.1 (atRoot z'.disk F' r') := by
    rcases raw_dec h2 hraw with ⟨sh, h3, -⟩ | ⟨sh, h3, -⟩
    · exact root_coin h ht p h3 hS
    · exact root_coin h ht p h3 hS.symm
  have hfit := event_fits_root S.l hr ha
  rw [hcoin] at hfit
  have hla := ha.2.2.2.1
  refine ⟨raw_complete S.v' S.l'.toPlaced hr' hraw' hfit (by rw [hlen, hla]; simp), fun a' ha' => ?_⟩
  obtain ⟨f', g', hraw₁, hf', hg'⟩ := event_raw hr' ha'
  have hla' := ha'.2.2.2.1
  obtain ⟨e1, e2, e3⟩ := Raw.step_unique (hr'.per.trans (valid_perimeter S.v')) hraw' hraw₁ hfit (event_fits_root S.l' hr' ha')
    (by rw [hlen, hla]; simp) (by rw [hla']; simp)
  subst e2 e3
  obtain ⟨lC, lR⟩ := event_located S.l ha
  obtain ⟨lC', lR'⟩ := event_located S.l' ha'
  obtain ⟨b1, b2⟩ := event_colors ha
  obtain ⟨b1', b2'⟩ := event_colors ha'
  have hD : Disjoint (rg (atRoot z.disk F r)) (rg D) ∨ (rg D ⊆ rg (atRoot z.disk F r) ∧ rg D' ⊆ rg (atRoot z'.disk F' r')) := by
    rw [rg_atRoot, rg_atRoot]; exact (lift_emp h S.disk).imp_left (·.1)
  have L1 := half_lift h p hD H1 hf hf' lC lC' (by rw [b1', b1, ← e1, S.disk.blue])
  have L2 := half_lift h p hD H2 hg hg' lR lR' (by rw [b2', b2, S.disk.blue])
  have hfr : a'.after.frame = frameMap φ a.after.frame := by
    apply valid_frame_transport ha.2.1 ha'.2.1 φ (lab_map hφ L2.boundary)
    · rw [applySlot_target ha'.2.2.1, applySlot_target ha.2.2.1, S.frame]; rfl
    · rw [← e1, hlen, hla] at hla'
      exact (Option.some.inj hla').symm
  have S' : SL D D' ρ φ a.after a'.after := ⟨ha.2.1, ha'.2.1, lR, lR', L2, hfr⟩
  exact ⟨⟨e1, L1, L2, frame_lift hφ S'⟩, S'⟩

/-- **A step of x' is transported to x**, if the bridge or ring at the active slot of x misses D. -/
theorem step_back (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) {z : St x} {z' : St x'}
    (S : SL D D' ρ φ z z') {F : Filling} {r} (hr : Rooted z F r) {sh} {A B : Piece F} (hD : Dec F sh A B)
    (hS : Sep (ex D (atRoot z.disk F r)) A B) {a' : Ev x'} (ha' : IsPeelEvent x'.2.1 z' a') : ∃ a, IsPeelEvent x.2.1 z a := by
  obtain ⟨F', r', hr', p⟩ := rooted_pair h hφ S hr
  obtain ⟨f', g', hraw', -, -⟩ := event_raw hr' ha'
  have hlen : z'.frame.lengths = z.frame.lengths := by rw [S.frame, frameMap_lengths]
  obtain ⟨C, R, hraw⟩ := raw_back (p.bis h) (per_two S.v hr) hD hS hraw'
  have hfit := event_fits_root S.l' hr' ha'
  rw [← root_coin h ht p hD hS] at hfit
  exact raw_complete S.v S.l.toPlaced hr hraw hfit (by rw [← hlen, ha'.2.2.2.1]; simp)

end CriticalFK.P1765
