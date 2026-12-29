import CriticalFK.P1158Tree
import CriticalFK.P659CallerTrace
import CriticalFK.P487Weight
import CriticalFK.P487Unique

/-! P1615: two maps with the same outside. A disk apart from D has the same filling at the corresponding
place; if a disk is cut into two pieces and exposed darts, and the exposed darts and the slots of the
pieces correspond, then the pieces correspond. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1615
open I01 S03 S08 S48 P490 P656 P659 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- A partner of a dart outside D is outside D, and flips correspond. -/
theorem rel_flip (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : Located E) (hE' : Located E')
    {a a'} (hr : ρ (E.dart a) (E'.dart a')) (hD : E.dart a ∉ rg D) :
    ρ (E.dart (diskFlip _ a)) (E'.dart (diskFlip _ a')) := by
  rw [hE.flip, hE'.flip]; exact h.flip _ _ hr hD

theorem rel_next (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : Located E) (hE' : Located E')
    {a a'} (hr : ρ (E.dart a) (E'.dart a')) (ha : ¬ Slot E.filling.2 a) (ha' : ¬ Slot E'.filling.2 a') :
    ρ (E.dart (diskNext _ a)) (E'.dart (diskNext _ a')) := by
  rw [hE.next _ ha, hE'.next _ ha']; exact h.next _ _ hr

theorem rel_cross (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : Located E) (hE' : Located E')
    {a a'} (hr : ρ (E.dart a) (E'.dart a')) :
    diskCrossed E.filling.2 a ↔ diskCrossed E'.filling.2 a' := by
  rw [hE.cross, hE'.cross]; exact h.link _ _ hr

section slots
variable {E : ED x} {E' : ED x'} (hs : ∀ i b b', boundaryDart E.filling.2 i = some b →
  boundaryDart E'.filling.2 i = some b' → ρ (E.dart b) (E'.dart b'))
include hs

theorem slot_iff (h : Outside x x' D D' ρ) (hE : Function.Injective E.dart)
    (hE' : Function.Injective E'.dart) (_ : E'.filling.1 = E.filling.1) {a a'}
    (hr : ρ (E.dart a) (E'.dart a')) (i : ℕ) :
    boundaryDart E.filling.2 i = some a ↔ boundaryDart E'.filling.2 i = some a' := by
  have p1 := pos_of_dart a
  have p2 := pos_of_dart a'
  constructor
  · intro hi
    obtain ⟨b, hb⟩ := bd_exists E'.filling.2 p2 i
    rw [hb]; exact congrArg some (hE' ((h.one _ _ _ _ (hs i a b hi hb) hr).1 rfl))
  · intro hi
    obtain ⟨b, hb⟩ := bd_exists E.filling.2 p1 i
    rw [hb]; exact congrArg some (hE ((h.one _ _ _ _ (hs i b a' hb hi) hr).2 rfl))

/-- A disk apart from D is the same filling at the corresponding place. -/
theorem apart_rel (h : Outside x x' D D' ρ) (hE : Function.Injective E.dart)
    (hE' : Function.Injective E'.dart) (lE : Located E) (lE' : Located E')
    (hp : E'.filling.1 = E.filling.1) (hd : Disjoint (rg E) (rg D)) : DiskRel ρ E E' := by
  have hn : ∀ a, E.dart a ∉ rg D := fun a ha => disjoint_left.1 hd ⟨a, rfl⟩ ha
  have key : ∀ {a a'}, ρ (E.dart a) (E'.dart a') → (Slot E.filling.2 a ↔ Slot E'.filling.2 a') :=
    fun hr => exists_congr fun i => slot_iff hs h hE hE' hp hr i
  have next : ∀ {a a'}, ρ (E.dart a) (E'.dart a') →
      ρ (E.dart (diskNext _ a)) (E'.dart (diskNext _ a')) := by
    intro a a' hr
    by_cases ha : Slot E.filling.2 a
    · obtain ⟨i, hi⟩ := ha
      have hi' := (slot_iff hs h hE hE' hp hr i).1 hi
      exact hs (i+1) _ _ (bd_next _ hi) (bd_next _ hi')
    · exact rel_next h lE lE' hr ha (fun h' => ha ((key hr).2 h'))
  have flip : ∀ {a a'}, ρ (E.dart a) (E'.dart a') →
      ρ (E.dart (diskFlip _ a)) (E'.dart (diskFlip _ a')) := fun hr => rel_flip h lE lE' hr (hn _)
  have fwd : ∀ a, ∃ a', ρ (E.dart a) (E'.dart a') := by
    intro a
    refine connected E.filling.2 (S := fun a => ∃ a', ρ (E.dart a) (E'.dart a')) ?_ ?_ ?_ a
    · intro b hb
      obtain ⟨b', hb'⟩ := bd_exists E'.filling.2 (hp ▸ pos_of_dart b) 0
      exact ⟨b', hs 0 b b' hb hb'⟩
    · rintro b ⟨b', hb⟩; exact ⟨_, next hb⟩
    · rintro b ⟨b', hb⟩; exact ⟨_, flip hb⟩
  have bwd : ∀ a', ∃ a, ρ (E.dart a) (E'.dart a') := by
    intro a
    refine connected E'.filling.2 (S := fun a' => ∃ a, ρ (E.dart a) (E'.dart a')) ?_ ?_ ?_ a
    · intro b hb
      obtain ⟨b', hb'⟩ := bd_exists E.filling.2 (hp ▸ pos_of_dart b) 0
      exact ⟨b', hs 0 b' b hb' hb⟩
    · rintro b ⟨b', hb⟩; exact ⟨_, next hb⟩
    · rintro b ⟨b', hb⟩; exact ⟨_, flip hb⟩
  choose m hm using fwd
  have uniq : ∀ {a b'}, ρ (E.dart a) (E'.dart b') → b' = m a := fun hr =>
    hE' ((h.one _ _ _ _ hr (hm _)).1 rfl)
  have bij : Function.Bijective m := by
    refine ⟨fun a b hab => hE ((h.one _ _ _ _ (hm a) (hm b)).2 (congrArg _ hab)), fun a' => ?_⟩
    obtain ⟨a, ha⟩ := bwd a'
    exact ⟨a, (uniq ha).symm⟩
  let ψ := Equiv.ofBijective m bij
  have h1 : ∀ a, ψ (diskFlip _ a) = diskFlip _ (ψ a) := fun a => (uniq (flip (hm a))).symm
  have h2 : ∀ a, ψ (diskNext _ a) = diskNext _ (ψ a) := fun a => (uniq (next (hm a))).symm
  have h3 : ∀ a, diskCrossed _ a ↔ diskCrossed _ (ψ a) := fun a => rel_cross h lE lE' (hm a)
  have h4 : (boundaryDart E.filling.2 0).map ψ = boundaryDart E'.filling.2 0 := by
    rcases Nat.eq_zero_or_pos E.filling.1 with h0 | h0
    · rw [P487.bd_none _ h0, P487.bd_none _ (hp.trans h0)]; rfl
    · obtain ⟨b, hb⟩ := bd_exists E.filling.2 h0 0
      rw [hb, (slot_iff hs h hE hE' hp (hm b) 0).1 hb]; rfl
  have h5 : ∀ a, ρ (E.dart a) (E'.dart (ψ a)) := hm
  clear_value ψ
  clear bij uniq hm bwd flip next key hn hd hs lE lE' hE hE'
  rcases E with ⟨⟨p, K⟩, f, t, b⟩
  rcases E' with ⟨⟨p', K'⟩, f', t', b'⟩
  obtain rfl : p' = p := hp
  obtain rfl : K = K' := P487.rigid ψ h1 h2 h3 h4
  refine ⟨rfl, fun a => ?_⟩
  have := P487.auto_id K ψ h1 h2 h4 a
  have h6 := h5 a
  rw [this] at h6
  exact h6

end slots

/-- E contains D, and E' is E with D replaced by D'. -/
structure Big (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) (E : ED x) (E' : ED x') : Prop where
  per : E'.filling.1 = E.filling.1
  blue : E'.blue = E.blue
  slots : ∀ i b b', boundaryDart E.filling.2 i = some b →
    boundaryDart E'.filling.2 i = some b' → ρ (E.dart b) (E'.dart b')
  mem : ∀ a a', ρ a a' → (a ∈ rg E ↔ a' ∈ rg E')
  sub : rg D ⊆ rg E
  sub' : rg D' ⊆ rg E'
  vol : diskVolume E'.filling.2 + diskVolume D.filling.2 = diskVolume E.filling.2 + diskVolume D'.filling.2

theorem Big.lift {E : ED x} {E' : ED x'} (h : Big D D' ρ E E') : DiskLift D D' ρ E E' :=
  ⟨h.per, h.blue, h.slots, h.mem, .inr ⟨h.sub, h.sub', h.vol⟩⟩

theorem not_apart (h : Outside x x' D D' ρ) {S : Set (Sd x)} (hs : rg D ⊆ S) : ¬ Disjoint S (rg D) := by
  intro hd
  obtain ⟨b, -⟩ := bd_exists D.filling.2 h.pos 0
  exact disjoint_left.1 hd (hs ⟨b, rfl⟩) ⟨b, rfl⟩

theorem lift_big (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E')
    (hs : rg D ⊆ rg E) : Big D D' ρ E E' := by
  rcases hE.cases with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
  · exact (not_apart h hs h1).elim
  · exact ⟨hE.per, hE.blue, hE.slots, hE.mem, h1, h2, h3⟩

theorem lift_apart (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hE : DiskLift D D' ρ E E')
    (hs : Disjoint (rg E) (rg D)) : DiskRel ρ E E' := by
  rcases hE.cases with ⟨-, -, h1⟩ | ⟨h1, -⟩
  · exact h1
  · exact (not_apart h h1 hs).elim

theorem slot_cast {F G : Filling} (e : F = G) {i : ℕ} {b : DiskDart F.2} :
    boundaryDart G.2 i = some (castDart e b) ↔ boundaryDart F.2 i = some b := by
  subst e; exact Iff.rfl

theorem castDart_surj {F G : Filling} (e : F = G) (b : DiskDart G.2) : ∃ a, castDart e a = b := by
  subst e; exact ⟨b, rfl⟩

/-- Relatedness of a disk apart from D is a lift. -/
theorem rel_lift (h : Outside x x' D D' ρ) {E : ED x} {E' : ED x'} (hr : DiskRel ρ E E')
    (hb : E'.blue = E.blue) (hd : Disjoint (rg E) (rg D)) : DiskLift D D' ρ E E' := by
  obtain ⟨e, he⟩ := id hr
  refine ⟨(congrArg Sigma.fst e).symm, hb, ?_, ?_, .inl ⟨hd, ?_, hr⟩⟩
  · intro i b b' h1 h2
    have h3 := (slot_cast e).2 h1
    rw [h2] at h3
    rw [Option.some.inj h3]; exact he b
  · intro a a' h1
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨_, ((h.one _ _ _ _ h1 (he b)).1 rfl).symm⟩
    · rintro ⟨b', rfl⟩
      obtain ⟨b, rfl⟩ := castDart_surj e b'
      exact ⟨b, ((h.one _ _ _ _ h1 (he b)).2 rfl).symm⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨b', rfl⟩ h1
    obtain ⟨b, rfl⟩ := castDart_surj e b'
    exact disjoint_left.1 hd ⟨b, rfl⟩ ((h.mem (he b)).2 h1)

/-- T is cut into P, Q and the exposed darts X. -/
structure Parts {y : PalmSample} (T P Q : ED y) (X : Set (Sd y)) : Prop where
  inP : Function.Injective P.dart
  inQ : Function.Injective Q.dart
  locP : Located P
  locQ : Located Q
  mem : ∀ a, a ∈ rg T ↔ a ∈ rg P ∨ a ∈ rg Q ∨ a ∈ X
  pq : Disjoint (rg P) (rg Q)
  px : Disjoint (rg P) X
  qx : Disjoint (rg Q) X

theorem Parts.swap {y : PalmSample} {T P Q : ED y} {X} (h : Parts T P Q X) : Parts T Q P X :=
  ⟨h.inQ, h.inP, h.locQ, h.locP, fun a => (h.mem a).trans or_left_comm, h.pq.symm, h.qx, h.px⟩

theorem parts_lift (h : Outside x x' D D' ρ) {T P Q : ED x} {T' P' Q' : ED x'} {X X'}
    (hT : Big D D' ρ T T') (hp : Parts T P Q X) (hp' : Parts T' P' Q' X')
    (h1 : ∀ a ∈ X, ∃ a' ∈ X', ρ a a') (h2 : ∀ a' ∈ X', ∃ a ∈ X, ρ a a')
    (perP : P'.filling.1 = P.filling.1) (perQ : Q'.filling.1 = Q.filling.1)
    (bP : P'.blue = P.blue) (bQ : Q'.blue = Q.blue)
    (sP : ∀ i b b', boundaryDart P.filling.2 i = some b →
      boundaryDart P'.filling.2 i = some b' → ρ (P.dart b) (P'.dart b'))
    (sQ : ∀ i b b', boundaryDart Q.filling.2 i = some b →
      boundaryDart Q'.filling.2 i = some b' → ρ (Q.dart b) (Q'.dart b'))
    {N : ℕ} (v : diskVolume T.filling.2 = diskVolume P.filling.2 + diskVolume Q.filling.2 + N)
    (v' : diskVolume T'.filling.2 = diskVolume P'.filling.2 + diskVolume Q'.filling.2 + N)
    (hD : rg D ⊆ rg P) : DiskLift D D' ρ P P' ∧ DiskLift D D' ρ Q Q' := by
  have dQ : Disjoint (rg Q) (rg D) := (hp.pq.mono_left hD).symm
  have hr := apart_rel sQ h hp.inQ hp'.inQ hp.locQ hp'.locQ perQ dQ
  have lQ := rel_lift h hr bQ dQ
  have hX : ∀ a a', ρ a a' → (a ∈ X ↔ a' ∈ X') := by
    intro a a' ha
    constructor
    · intro hh
      obtain ⟨b, hb, hb'⟩ := h1 a hh
      rwa [(h.one _ _ _ _ ha hb').1 rfl]
    · intro hh
      obtain ⟨b, hb, hb'⟩ := h2 a' hh
      rwa [(h.one _ _ _ _ ha hb').2 rfl]
  have mP : ∀ {y : PalmSample} {T P Q : ED y} {X}, Parts T P Q X → ∀ a, a ∈ rg P ↔
      a ∈ rg T ∧ a ∉ rg Q ∧ a ∉ X := by
    intro y T P Q X hp a
    constructor
    · intro ha
      exact ⟨(hp.mem a).2 (.inl ha), disjoint_left.1 hp.pq ha, disjoint_left.1 hp.px ha⟩
    · rintro ⟨ha, hb, hc⟩
      exact ((hp.mem a).1 ha).resolve_right (by tauto)
  have dQ' : Disjoint (rg Q') (rg D') := by
    rcases lQ.cases with ⟨-, h3, -⟩ | ⟨h3, -⟩
    · exact h3
    · exact (not_apart h h3 dQ).elim
  have vQ : diskVolume Q'.filling.2 = diskVolume Q.filling.2 := by
    obtain ⟨e, -⟩ := hr; rw [e]
  refine ⟨Big.lift ⟨perP, bP, sP, fun a a' ha => ?_, hD, fun a' ha => ?_, ?_⟩, lQ⟩
  · rw [mP hp, mP hp', hT.mem a a' ha, lQ.mem a a' ha, hX a a' ha]
  · refine (mP hp' a').2 ⟨hT.sub' ha, disjoint_right.1 dQ' ha, fun hh => ?_⟩
    obtain ⟨a, hb, hb'⟩ := h2 a' hh
    exact disjoint_left.1 hp.px (hD ((h.mem hb').2 ha)) hb
  · have := hT.vol; omega

end CriticalFK.P1615
