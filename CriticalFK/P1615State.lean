import CriticalFK.P1615Step
import CriticalFK.P1615Open
import CriticalFK.P659Traces

/-! P1615: the steps of two corresponding states, whose disks contain D and D', correspond, and one state has a
step exactly if the other one has. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1615
open I01 S03 S08 S48 P490 P656 P659 P1158 F14

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}
  {φ : Equiv.Perm ℕ} {z : PeelState (ST1.representative x.2.1.1.1)}
  {z' : PeelState (ST1.representative x'.2.1.1.1)}

theorem frame_mem (hz : z.Valid) : ∀ v ∈ z.frame.slots, v ∈ z.disk.boundary := by
  intro v hv
  obtain ⟨-, -, i, hi⟩ := hz
  rw [← List.mem_reverse, hi, List.mem_rotate] at hv
  exact hv

theorem frame_lift (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hz : z.Valid) (hE : DiskLift D D' ρ z.disk z'.disk)
    (hf : z'.frame = frameMap φ z.frame) : FrameLift ρ z.frame z'.frame := by
  have key : ∀ {l l' : List ℕ}, List.Forall₂ (Lab ρ) l l' → ∀ v ∈ l, Lab ρ v (φ v) := by
    intro l l' h
    induction h with
    | nil => intro v hv; simp at hv
    | cons h _ ih =>
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [← hφ _ _ h]; exact h
      · exact ih v hv
  have hb : ∀ v ∈ z.frame.slots, Lab ρ v (φ v) := fun v hv => key hE.boundary v (frame_mem hz v hv)
  rw [hf]
  refine ⟨hb _ ?_, hb _ ?_, ?_, ?_⟩
  · simp [SlotFrame.slots]
  · simp [SlotFrame.slots]
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v hv => hb v (by simp [SlotFrame.slots, hv]))
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v hv => hb v (by simp [SlotFrame.slots, hv]))

theorem root_vol {y : PalmSample} (E : ED y) {F : Filling} (r : DiskDart F.2 ≃ DiskDart E.filling.2)
    (hp : F.1 = E.filling.1) : diskVolume F.2 = diskVolume E.filling.2 := by
  have h := Nat.card_congr r
  rw [P487.card_dart, P487.card_dart] at h
  omega

theorem root_big (_ : Outside x x' D D' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (hz : z.Valid) (hz' : z'.Valid)
    (hE : Big D D' ρ z.disk z'.disk) (hf : z'.frame = frameMap φ z.frame) {F F' r r'} (hr : Rooted z F r)
    (hr' : Rooted z' F' r') : Big D D' ρ (atRoot z.disk F r) (atRoot z'.disk F' r') := by
  have p1 : F.1 = z.disk.filling.1 := hr.per
  have p2 : F'.1 = z'.disk.filling.1 := hr'.per
  have p3 := hE.per
  refine ⟨by change F'.1 = F.1; omega, hE.blue, ?_, ?_, ?_, ?_, ?_⟩
  · intro i b b' hb hb'
    change DiskDart F.2 at b
    change DiskDart F'.2 at b'
    change boundaryDart F.2 i = some b at hb
    change boundaryDart F'.2 i = some b' at hb'
    change ρ (z.disk.dart (r b)) (z'.disk.dart (r' b'))
    have hF : 0 < F.1 := pos_of_dart b
    have hm := Nat.mod_lt i hF
    have h1 := boundary_get_eq (atRoot z.disk F r) hm (d := b) (by
      change boundaryDart F.2 (i % F.1) = _; rw [P160.boundary_mod]; exact hb)
    have h2 := boundary_get_eq (atRoot z'.disk F' r') (i := i % F.1) (by change _ < F'.1; omega) (d := b') (by
      change boundaryDart F'.2 (i % F.1) = _
      rw [show F.1 = F'.1 by omega, P160.boundary_mod]; exact hb')
    rw [hr.rim hz] at h1
    rw [hr'.rim hz', hf, frameMap_rim, List.getElem?_map, h1] at h2
    have h3 : φ (sideNumber (z.disk.dart (r b))) = sideNumber (z'.disk.dart (r' b')) := Option.some.inj h2
    obtain ⟨m, hs⟩ := (reroot_slot hr.1.choose_spec).2 ⟨i, hb⟩
    obtain ⟨c, hc⟩ := bd_exists z'.disk.filling.2 (by omega) m
    have h4 := hE.slots m _ _ hs hc
    rw [← hφ _ _ ⟨_, _, h4, rfl, rfl⟩] at h3
    rwa [← sideNumber_injective h3]
  · intro a a' ha
    rw [root_rg, root_rg]; exact hE.mem a a' ha
  · rw [root_rg]; exact hE.sub
  · rw [root_rg]; exact hE.sub'
  · have := root_vol z.disk r p1
    have := root_vol z'.disk r' p2
    have := hE.vol
    change diskVolume F'.2 + _ = diskVolume F.2 + _
    omega

theorem to_pieces {y : PalmSample} {D C R : ED y} (σ : Step) (h : rg D ⊆ rg C ∨ rg D ⊆ rg R) :
    rg D ⊆ rg (one σ C R) ∨ rg D ⊆ rg (two σ C R) := by
  rcases σ with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · exact h
  · exact h.symm
  · exact h

theorem step_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hl : Located z.disk) (hl' : Located z'.disk) (hE : Big D D' ρ z.disk z'.disk)
    (hf : z'.frame = frameMap φ z.frame) {a a'} (ha : IsPeelEvent x.2.1 z a) (ha' : IsPeelEvent x'.2.1 z' a')
    (hD : rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk) :
    EventLift D D' ρ a a' ∧ a'.after.frame = frameMap φ a.after.frame := by
  obtain ⟨F, r, hr⟩ := valid_rooted ha.1
  obtain ⟨F', r', hr'⟩ := valid_rooted ha'.1
  obtain ⟨hk, l1, l2⟩ := dc_lift h ht (root_good ha.1 hl hr) (root_good ha'.1 hl' hr')
    (root_big h hφ ha.1 ha'.1 hE hf hr hr') (event_dc hl hr ha) (event_dc hl' hr' ha') (to_pieces _ hD)
  have e1 := ha.2.2.2.1
  have e2 := ha'.2.2.2.1
  have e3 : z'.frame.lengths = z.frame.lengths := by rw [hf, frameMap_lengths]
  rw [e3] at e2
  have key : a.step = a'.step ∧ DiskLift D D' ρ a.child a'.child ∧ DiskLift D D' ρ a.after.disk a'.after.disk := by
    have p1 := event_child_per ha
    have p2 := event_child_per ha'
    have q1 := valid_perimeter ha.2.1
    have q2 := valid_perimeter ha'.2.1
    have n1 := P480.step_perimeter e1
    have n2 := P480.step_perimeter e2
    have hb : z.frame.lengths.perimeter = z.frame.lengths.get .left + z.frame.lengths.get .right + 2 := rfl
    clear e3 hr hr' hf hE hl hl' hD
    rcases a with ⟨σ, ins, C, Z⟩
    rcases a' with ⟨σ', ins', C', Z'⟩
    rcases σ with ⟨_ | _, j⟩ | ⟨s, runs⟩ <;> rcases σ' with ⟨_ | _, j'⟩ | ⟨s', runs'⟩ <;>
      dsimp only [one, two, kind, Step.child] at *
    · have := l1.per
      obtain rfl : j = j' := by omega
      exact ⟨rfl, l1, l2⟩
    · have := l1.per; have := l2.per; omega
    · cases hk
    · have := l1.per; have := l2.per; omega
    · have := l2.per
      obtain rfl : j = j' := by omega
      exact ⟨rfl, l2, l1⟩
    · cases hk
    · cases hk
    · cases hk
    · cases hk; exact ⟨rfl, l1, l2⟩
  obtain ⟨k1, k2, k3⟩ := key
  have hfr : a'.after.frame = frameMap φ a.after.frame := by
    refine valid_frame_transport ha.2.1 ha'.2.1 φ (lab_map hφ k3.boundary) ?_ ?_
    · rw [applySlot_target ha'.2.2.1, applySlot_target ha.2.2.1, hf]; rfl
    · rw [k1, e2] at e1; exact Option.some.inj e1
  exact ⟨⟨k1, k2, k3, frame_lift hφ ha.2.1 k3 hfr⟩, hfr⟩

theorem step_fwd (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hz' : z'.Valid) (hl : Located z.disk) (hl' : Located z'.disk) (hE : Big D D' ρ z.disk z'.disk)
    (hf : z'.frame = frameMap φ z.frame) {a} (ha : IsPeelEvent x.2.1 z a)
    (hD : rg D ⊆ rg a.child ∨ rg D ⊆ rg a.after.disk) : ∃ a', IsPeelEvent x'.2.1 z' a' := by
  obtain ⟨F, r, hr⟩ := valid_rooted ha.1
  obtain ⟨F', r', hr'⟩ := valid_rooted hz'
  have gT' := root_good hz' hl' hr'
  obtain ⟨A', B', τ, hd⟩ := dc_exists gT'
  obtain ⟨rfl, l1, l2⟩ := dc_lift h ht (root_good ha.1 hl hr) gT'
    (root_big h hφ ha.1 hz' hE hf hr hr') (event_dc hl hr ha) hd (to_pieces _ hD)
  refine event_of_dc hz' hl' hr' hd ?_ (by rw [hf, frameMap_lengths, ha.2.2.2.1]; simp)
  have p1 := event_child_per ha
  have q1 := l1.per
  have q2 := l2.per
  clear hd l1 l2 ha
  rcases a with ⟨⟨_ | _, j⟩ | ⟨s, runs⟩, ins, C, Z⟩
  · exact q1.trans p1
  · exact q2.trans p1
  · exact q1.trans p1

theorem step_bwd (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hz : z.Valid) (hl : Located z.disk) (hl' : Located z'.disk) (hE : Big D D' ρ z.disk z'.disk)
    (hf : z'.frame = frameMap φ z.frame) (ho : Opens D z) {a'} (ha' : IsPeelEvent x'.2.1 z' a') :
    ∃ a, IsPeelEvent x.2.1 z a := by
  obtain ⟨F, r, hr⟩ := valid_rooted hz
  obtain ⟨F', r', hr'⟩ := valid_rooted ha'.1
  have hB := root_big h hφ hz ha'.1 hE hf hr hr'
  have gT := root_good hz hl hr
  have hlen : lengthStep z.frame.lengths a'.step ≠ none := by
    have := ha'.2.2.2.1
    rw [hf, frameMap_lengths] at this
    simp [this]
  obtain ⟨⟨E, f⟩, a, ha, h1, h2, hD⟩ := ho
  obtain ⟨E₀, f₀⟩ := z
  dsimp only at h1 h2
  subst h1
  have hd := event_dc (z := ⟨E, f⟩) hl ⟨hr.1, hr.2.trans (congrArg some h2.symm)⟩ ha
  obtain ⟨hk, l1, l2⟩ := dc_lift h ht gT (root_good ha'.1 hl' hr') hB hd (event_dc hl' hr' ha') (to_pieces _ hD)
  rw [hk] at hd
  refine event_of_dc hz hl hr hd ?_ hlen
  have p1 := event_child_per ha'
  have q1 := l1.per
  have q2 := l2.per
  clear hd l1 l2 ha' hk hlen
  rcases a' with ⟨⟨_ | _, j⟩ | ⟨s, runs⟩, ins, C, Z⟩
  · exact q1.symm.trans p1
  · exact q2.symm.trans p1
  · exact q1.symm.trans p1

end CriticalFK.P1615
