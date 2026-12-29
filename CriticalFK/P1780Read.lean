import CriticalFK.P1780Same

/-! P1780: everything which is read in front of the loop is the same for two spheres with the same disk in front. -/
noncomputable section
open Set Function
open scoped Classical
namespace CriticalFK.P1780
open I01 S03 P490 P1335

variable {x x' : PalmSample} {k l l' : ℕ} {D : Disk k} {E : Disk l} {E' : Disk l'} {c : Bool} {L : Loop x} {L' : Loop x'}
  {j : DiskDart D → T x} {i : DiskDart E → T x} {j' : DiskDart D → T x'} {i' : DiskDart E' → T x'} {d : DiskDart D}

/-- The loop lies in the disk. -/
def Fr {k : ℕ} {D : Disk k} (j : DiskDart D → T x) (A : Loop x) : Prop := ∃ a t, j a = .inl t ∧ loopAt x t = A

/-- The same loop in both spheres. -/
def Rl (j : DiskDart D → T x) (j' : DiskDart D → T x') (A : Loop x) (A' : Loop x') : Prop :=
  ∃ a t t', j a = .inl t ∧ j' a = .inl t' ∧ loopAt x t = A ∧ loopAt x' t' = A'

theorem Rl.symm {A A'} (h : Rl j j' A A') : Rl j' j A' A := let ⟨a, t, t', h1, h2, h3, h4⟩ := h; ⟨a, t', t, h2, h1, h4, h3⟩
theorem Rl.fr {A A'} (h : Rl j j' A A') : Fr j A := let ⟨a, t, _, h1, _, h3, _⟩ := h; ⟨a, t, h1, h3⟩

theorem loop_flag (A : Loop x) : ∃ t, loopAt x t = A := A.exists_rep

theorem slot_some (D : Disk k) (d : DiskDart D) : ∃ r, Slot D r := let ⟨r, hr⟩ := bd_exists D (pos_of_dart d) 0; ⟨r, 0, hr⟩

namespace Split

theorem not_sep (S : Split x L D E c j i) (hd : j d = .inl x.2.2) {B} (hB : Fr j B) : ¬ Sep x L B := by
  obtain ⟨a, t, ha, rfl⟩ := hB
  intro h
  refine (sep_iff.1 h).2.2 ?_
  rw [← ha, ← hd]
  exact S.front.whole (fun _ _ hb => S.front.ne hb) _ _

theorem back_sep (S : Split x L D E c j i) (hd : j d = .inl x.2.2) {B} (hB : Fr i B) : Sep x L B := by
  obtain ⟨b, t, hb, rfl⟩ := hB
  refine sep_iff.2 ⟨(S.back.ne hb).symm, (S.front.ne hd).symm, fun h => ?_⟩
  obtain ⟨f, f1, f2, f3, f4, -⟩ := S.sep
  have := rc_const f f1 f2 h
  rw [← hb, ← hd, f3, f4] at this
  revert this; cases c <;> simp

theorem side (S : Split x L D E c j i) {B} (h : B ≠ L) : Fr j B ∨ Fr i B := by
  obtain ⟨t, rfl⟩ := loop_flag B
  exact (S.cover t h).imp (fun ⟨a, ha⟩ => ⟨a, t, ha, rfl⟩) fun ⟨a, ha⟩ => ⟨a, t, ha, rfl⟩

theorem apart (S : Split x L D E c j i) {B} (h : Fr j B) (h' : Fr i B) : False := by
  obtain ⟨a, t, ha, rfl⟩ := h
  obtain ⟨b, u, hb, hu⟩ := h'
  obtain ⟨b', hb'⟩ := S.back.stay hu ⟨b, hb⟩
  exact S.disj a b' (ha.trans hb'.symm)

theorem mem_front (S : Split x L D E c j i) (hd : j d = .inl x.2.2) {B} : B ∈ P1335.front x L ↔ Fr j B := by
  unfold P1335.front
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact (S.side h1).resolve_right fun h => h2 (S.back_sep hd h)
  · intro h
    refine ⟨Finset.mem_univ _, ?_, S.not_sep hd h⟩
    obtain ⟨a, t, ha, rfl⟩ := h
    exact S.front.ne ha

/-- What separates a loop in front lies in front. -/
theorem anc (S : Split x L D E c j i) (hd : j d = .inl x.2.2) {A B} (hB : Fr j B) (h : Sep x A B) : Fr j A := by
  by_cases hA : A = L
  · subst hA; exact absurd h (S.not_sep hd hB)
  refine (S.side hA).resolve_right fun hi => ?_
  obtain ⟨a, t, ha, rfl⟩ := hB
  refine (sep_iff.1 h).2.2 ?_
  rw [← ha, ← hd]
  exact S.front.whole (fun b u hb he => S.apart ⟨b, u, hb, he⟩ hi) _ _

theorem sep_loop (S : Split x L D E c j i) (hd : j d = .inl x.2.2) {A} (hA : Fr j A) {r} (hr : Slot D r) :
    Sep x A L ↔ A ≠ center x ∧ rc x A (j r) ≠ rc x A (j d) := by
  have hne : A ≠ L := by obtain ⟨a, t, ha, rfl⟩ := hA; exact S.front.ne ha
  obtain ⟨u, hu⟩ := loop_flag L
  rw [S.front.rim hne hr hu, hd]
  have := sep_iff (A := A) (t := u)
  rw [hu] at this
  rw [this]
  exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩

/-- What lies behind a loop in front, if `L` does not, lies in front. -/
theorem desc (S : Split x L D E c j i) {A B} (hA : Fr j A) (hL : ¬ Sep x A L) (h : Sep x A B) : Fr j B := by
  by_cases hB : B = L
  · subst hB; exact absurd h hL
  refine (S.side hB).resolve_right fun hi => ?_
  obtain ⟨b, t, hb, rfl⟩ := hi
  have hne : A ≠ L := by obtain ⟨a, t, ha, rfl⟩ := hA; exact S.front.ne ha
  obtain ⟨u, hu⟩ := loop_flag L
  obtain ⟨r, hr⟩ := slot_some E b
  have h1 := sep_iff (A := A) (t := u)
  rw [hu] at h1
  refine hL (h1.2 ⟨hne, h.2.1, fun he => (sep_iff.1 h).2.2 ?_⟩)
  rw [← he, ← hb, ← S.back.rim hne hr hu]
  exact S.back.whole (fun b' u' hb' he' => S.apart hA ⟨b', u', hb', he'⟩) _ _

theorem nearBlue (S : Split x L D E c j i) (hd : j d = .inl x.2.2) : NearBlue x L ↔ c = true := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨f, f1, f2, f3, -, f5⟩ := S.sep
    have := rc_const f f1 f2 (SimpleGraph.ConnectedComponent.sound h3)
    rw [f5 t h1, h2, ← hd, f3] at this
    exact this.symm
  · rintro rfl
    obtain ⟨r, hr⟩ := slot_some D d
    obtain ⟨t, h1, h2⟩ := S.front.out r hr
    refine ⟨t, h2, ?_, SimpleGraph.ConnectedComponent.exact ?_⟩
    · have h3 := P1253.color_end (M := P1177.sphere x) (j r)
      rw [h1, color_flip, S.front.color r hr, decide_eq_false fun ⟨t, ht⟩ => S.front.slot_base hr t ht] at h3
      change (!t.2) = true at h3
      simpa using h3
    · change rc x L (.inl t) = rc x L (.inl x.2.2)
      rw [← h1, rc_rot, rc_flip fun t ht => absurd ht (S.front.slot_base hr t), ← hd]
      exact S.front.whole (fun _ _ hb => S.front.ne hb) _ _

end Split

theorem Fr.rl (h : Half x D c L j) (h' : Half x' D c L' j') {A} (hA : Fr j A) : ∃ A', Rl j j' A A' := by
  obtain ⟨a, t, ha, rfl⟩ := hA
  obtain ⟨t', ht'⟩ := (h.crossed_iff h' a).1 ⟨t, ha⟩
  exact ⟨_, a, t, t', ha, ht', rfl, rfl⟩

theorem Rl.eq (h : Half x D c L j) (h' : Half x' D c L' j') {A B A' B'} (hA : Rl j j' A A') (hB : Rl j j' B B') (e : A = B) : A' = B' := by
  obtain ⟨a, t, t', h1, h2, rfl, rfl⟩ := hA
  obtain ⟨b, u, u', h3, h4, rfl, rfl⟩ := hB
  exact h.same_loop h' h1 h3 h2 h4 e

theorem Rl.center (hd : j d = .inl x.2.2) (hd' : j' d = .inl x'.2.2) : Rl j j' (center x) (center x') :=
  ⟨d, _, _, hd, hd', rfl, rfl⟩

theorem Rl.rc (h : Half x D c L j) (h' : Half x' D c L' j') {A A'} (hA : Rl j j' A A') {a b} (e : rc x A (j a) = rc x A (j b)) :
    rc x' A' (j' a) = rc x' A' (j' b) := by
  obtain ⟨a, t, t', h1, h2, rfl, rfl⟩ := hA
  exact h.same_rc h' h1 h2 e

theorem Rl.sep (h : Half x D c L j) (h' : Half x' D c L' j') (hd : j d = .inl x.2.2) (hd' : j' d = .inl x'.2.2) {A B A' B'}
    (hA : Rl j j' A A') (hB : Rl j j' B B') (e : Sep x A B) : Sep x' A' B' := by
  obtain ⟨b, u, u', h3, h4, rfl, rfl⟩ := id hB
  obtain ⟨e1, e2, e3⟩ := sep_iff.1 e
  refine sep_iff.2 ⟨fun he => e1 (Rl.eq h' h hA.symm hB.symm he), fun he => e2 (Rl.eq h' h hA.symm (Rl.center hd hd').symm he), fun he => e3 ?_⟩
  rw [← h3, ← hd]
  rw [← h4, ← hd'] at he
  exact Rl.rc h' h hA.symm he

theorem Rl.sepL (S : Split x L D E c j i) (S' : Split x' L' D E' c j' i') (hd : j d = .inl x.2.2) (hd' : j' d = .inl x'.2.2) {A A'}
    (hA : Rl j j' A A') (e : Sep x A L) : Sep x' A' L' := by
  obtain ⟨r, hr⟩ := slot_some D d
  obtain ⟨e2, e3⟩ := (S.sep_loop hd hA.fr hr).1 e
  exact (S'.sep_loop hd' hA.symm.fr hr).2 ⟨fun he => e2 (Rl.eq S'.front S.front hA.symm (Rl.center hd hd').symm he),
    fun he => e3 (Rl.rc S'.front S.front hA.symm he)⟩

/-- Two finite sets of loops in front which correspond to each other. -/
theorem rel_map (h : Half x D c L j) (h' : Half x' D c L' j') {s : Finset (Loop x)} {s' : Finset (Loop x')}
    (h1 : ∀ A ∈ s, Fr j A) (h2 : ∀ A' ∈ s', Fr j' A') (h3 : ∀ A A', Rl j j' A A' → (A ∈ s ↔ A' ∈ s'))
    {γ : Type} (f : Loop x → γ) (g : Loop x' → γ) (hf : ∀ A A', Rl j j' A A' → A ∈ s → f A = g A') : s.val.map f = s'.val.map g := by
  refine Multiset.map_eq_map_of_bij_of_nodup f g s.nodup s'.nodup (fun A hA => ((h1 A hA).rl h h').choose) (fun A hA => ?_)
    (fun A hA B hB he => ?_) (fun A' hA' => ?_) fun A hA => ?_
  · exact (h3 _ _ ((h1 A hA).rl h h').choose_spec).1 hA
  · exact Rl.eq h' h ((h1 A hA).rl h h').choose_spec.symm ((h1 B hB).rl h h').choose_spec.symm he
  · obtain ⟨A, hA⟩ := (h2 A' hA').rl h' h
    have hs := (h3 _ _ hA.symm).2 hA'
    exact ⟨A, hs, Rl.eq h h' ((h1 A hs).rl h h').choose_spec hA.symm rfl⟩
  · exact hf _ _ ((h1 A hA).rl h h').choose_spec hA

theorem Rl.blue (h : Half x D c L j) (h' : Half x' D c L' j') {A A'} (hA : Rl j j' A A') : blue x A = blue x' A' := by
  obtain ⟨a, t, t', h1, h2, rfl, rfl⟩ := hA; exact h.same_blue h' h1 h2
theorem Rl.red (h : Half x D c L j) (h' : Half x' D c L' j') {A A'} (hA : Rl j j' A A') : red x A = red x' A' := by
  obtain ⟨a, t, t', h1, h2, rfl, rfl⟩ := hA; exact h.same_red h' h1 h2

section pair
variable (S : Split x L D E c j i) (S' : Split x' L' D E' c j' i') (hd : j d = .inl x.2.2) (hd' : j' d = .inl x'.2.2)
include S S' hd hd'

theorem Rl.sep_iff {A B A' B'} (hA : Rl j j' A A') (hB : Rl j j' B B') : Sep x A B ↔ Sep x' A' B' :=
  ⟨Rl.sep S.front S'.front hd hd' hA hB, Rl.sep S'.front S.front hd' hd hA.symm hB.symm⟩

theorem Rl.sepL_iff {A A'} (hA : Rl j j' A A') : Sep x A L ↔ Sep x' A' L' := ⟨hA.sepL S S' hd hd', hA.symm.sepL S' S hd' hd⟩

theorem Rl.depth {B B'} (hB : Rl j j' B B') : depth x B = depth x' B' := by
  have := rel_map S.front S'.front (s := Finset.univ.filter fun A => Sep x A B) (s' := Finset.univ.filter fun A => Sep x' A B')
    (fun A hA => S.anc hd hB.fr (Finset.mem_filter.1 hA).2) (fun A hA => S'.anc hd' hB.symm.fr (Finset.mem_filter.1 hA).2)
    (fun A A' hA => by simpa using Rl.sep_iff S S' hd hd' hA hB) (fun _ => ()) (fun _ => ()) fun _ _ _ _ => rfl
  have := congrArg Multiset.card this
  rwa [Multiset.card_map, Multiset.card_map] at this

theorem Rl.vol {A A'} (hA : Rl j j' A A') (hL : ¬ Sep x A L) : vol x A = vol x' A' := by
  have hL' : ¬ Sep x' A' L' := fun h => hL ((hA.sepL_iff S S' hd hd').2 h)
  have := rel_map S.front S'.front (s := Finset.univ.filter fun B => Sep x A B) (s' := Finset.univ.filter fun B => Sep x' A' B)
    (fun B hB => S.desc hA.fr hL (Finset.mem_filter.1 hB).2) (fun B hB => S'.desc hA.symm.fr hL' (Finset.mem_filter.1 hB).2)
    (fun B B' hB => by simpa using Rl.sep_iff S S' hd hd' hA hB) (size x) (size x')
    fun B B' hB _ => congrArg₂ (· + ·) (hB.blue S.front S'.front) (hB.red S.front S'.front)
  exact congrArg Multiset.sum this

theorem Rl.entry {A A'} (hA : Rl j j' A A') : entry x L A = entry x' L' A' := by
  unfold P1335.entry
  rw [hA.blue S.front S'.front, hA.red S.front S'.front, hA.depth S S' hd hd']
  congr 2
  by_cases h : Sep x A L
  · rw [ite_eq_left h, ite_eq_left ((hA.sepL_iff S S' hd hd').1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hA.sepL_iff S S' hd hd').2 h'), hA.vol S S' hd hd' h]

theorem read_same (hn : near x L = near x' L') : (x.2.2.2, nearRead x L) = (x'.2.2.2, nearRead x' L') := by
  have h0 : x.2.2.2 = x'.2.2.2 := by
    have := S.front.same_color S'.front d
    rw [hd, hd'] at this
    exact Bool.not_inj this
  have hc := Rl.center hd hd'
  have hb : NearBlue x L ↔ NearBlue x' L' := (S.nearBlue hd).trans (S'.nearBlue hd').symm
  have hf : (front x L).val.map (P1335.entry x L) = (front x' L').val.map (P1335.entry x' L') :=
    rel_map S.front S'.front (fun A hA => (S.mem_front hd).1 hA) (fun A hA => (S'.mem_front hd').1 hA)
      (fun A A' hA => iff_of_true ((S.mem_front hd).2 hA.fr) ((S'.mem_front hd').2 hA.symm.fr)) _ _
      fun A A' hA _ => hA.entry S S' hd hd'
  unfold nearRead
  rw [h0, hn, hc.blue S.front S'.front, hc.red S.front S'.front, hf, decide_eq_decide.2 hb]

end pair

/-- The volume behind the loop is the one of the other disk. -/
theorem Split.volume (S : Split x L D E c j i) (hd : j d = .inl x.2.2) : vol x L = diskVolume E := by
  have hB : ∀ B, Sep x L B ↔ Fr i B := fun B =>
    ⟨fun h => (S.side h.1.symm).resolve_left fun h' => S.not_sep hd h' h, S.back_sep hd⟩
  have h1 : (Finset.univ.filter fun t => Sep x L (loopAt x t)).card = 2 * vol x L := by
    rw [Finset.card_eq_sum_card_fiberwise (f := loopAt x) (t := Finset.univ.filter fun B => Sep x L B)
      fun t ht => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2⟩)]
    unfold P1335.vol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    refine Eq.trans ?_ (P70.interface_flags_count (P1177.sphere x) B)
    congr 1
    ext t
    simp only [P70.interfaceFlags, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by rw [show loopAt x t = B from h]; exact (Finset.mem_filter.1 hB).2, h⟩⟩
  have h2 := Half.count S.back.inj (fun t => Sep x L (loopAt x t)) fun t ht => by
    obtain ⟨b, u, hb, hu⟩ := (hB _).1 ht
    exact S.back.stay hu ⟨b, hb⟩
  have h3 := P84.crossed_card E
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h3
  have h4 : (Finset.univ.filter fun b => ∃ t, i b = .inl t ∧ Sep x L (loopAt x t)).card = (Finset.univ.filter fun b => diskCrossed E b).card := by
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [S.back.cross]
    exact ⟨fun ⟨t, h, _⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨t, h, (hB _).2 ⟨b, t, h, rfl⟩⟩⟩
  omega

end CriticalFK.P1780
