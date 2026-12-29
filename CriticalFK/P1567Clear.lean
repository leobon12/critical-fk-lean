import CriticalFK.P1190Plan
import CriticalFK.P964Pool
import CriticalFK.P1726Core

/-! P1567: the inherited rim of an actual entry is always clear. A caller of a mosaic is reached through detached
disks only, so no target was removed before; an old slot in the interior is excluded by the cut itself. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1567
open I01 S03 S08 P1190 P964

section one
variable {k : ℕ} {x : FiniteSample k}

theorem clear_inherited {c : FanCaller (ST1.representative x.1.1)} (h : Clear x c) : InheritedClear c := by
  refine ⟨h.el, ?_⟩
  rintro t ht ⟨a, rfl⟩
  exact slot_boundary (h.rim a ht)

theorem reroot_mod {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (i : ℕ) :
    D.rerootAt i = D.rerootAt (i % D.filling.1) := by
  let F : Option (DiskDart D.filling.2) → EmbeddedDisk M := fun o =>
    if h : ∃ (E : S03.Disk D.filling.1) (e : S03.DiskDart E ≃ S03.DiskDart D.filling.2),
      ∃ r, o = some r ∧
      (∀ a, e (S03.diskFlip E a) = S03.diskFlip D.filling.2 (e a)) ∧
      (∀ a, e (S03.diskNext E a) = S03.diskNext D.filling.2 (e a)) ∧
      (∀ a, S03.diskCrossed E a ↔ S03.diskCrossed D.filling.2 (e a)) ∧
      ∀ j < D.filling.1, (S03.boundaryDart E j).map e = some ((S03.diskNext D.filling.2)^[j] r)
    then ⟨⟨D.filling.1,h.choose⟩, D.dart ∘ h.choose_spec.choose, D.anchor, D.blue⟩ else D
  exact congrArg F (P160.boundary_mod D.filling.2 i).symm

theorem reroot_mem {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (i t : ℕ) (hp : 0 < D.filling.1) :
    t ∈ (D.rerootAt i).boundary ↔ t ∈ D.boundary := by
  rw [reroot_mod, (P1726.reroot_data D (Nat.mod_lt i hp)).2.1, List.mem_rotate]

/-- The rim of a stopped caller. -/
theorem stop_clear {c : FanCaller (ST1.representative x.1.1)} (hc : Clear x c) {E : EmbeddedDisk (ST1.representative x.1.1)}
    (hE : Rimmed (x := x) c.originalRim E) (hs : range E.dart ⊆ range c.disk.dart) (hp : 0 < E.filling.1) (i : ℕ)
    (key : List ℕ) (s : ℕ) :
    InheritedClear (⟨E.rerootAt i, key, c.originalRim, c.eligible.filter (· ∈ (E.rerootAt i).boundary), s, false, false⟩ :
      FanCaller (ST1.representative x.1.1)) := by
  constructor
  · intro t
    simp only [List.mem_filter, decide_eq_true_eq, hc.el]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    obtain ⟨a, -, rfl⟩ := boundary_slot ((reroot_mem E i t hp).1 h.2)
    obtain ⟨b, hb⟩ := hs ⟨a, rfl⟩
    rw [← hb] at h ⊢
    exact slot_boundary (hc.rim b h.1)
  · rintro t ht ⟨a, rfl⟩
    dsimp only at a ht ⊢
    obtain ⟨b, hb⟩ : (E.rerootAt i).dart a ∈ range E.dart := by
      rw [← P1118.rerootAt_range E i]; exact ⟨a, rfl⟩
    refine (reroot_mem E i _ hp).2 ?_
    rw [← hb] at ht ⊢
    exact slot_boundary (hE b ht)

end one

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

/-- The state of a mosaic keeps the old rim on its boundary. -/
theorem state_rimmed {a : S12.Address} {c} (hc : mosaicCaller x a = some c) {l : ℕ} {z}
    (hz : mosaicState x a l = some z) :
    Rimmed (x := x.2.1) c.originalRim z.disk ∧ range z.disk.dart ⊆ range c.disk.dart := by
  have hC := clear_mosaic a hc
  rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz
  unfold P874.stateAt at hz
  split_ifs at hz
  · cases hz; exact ⟨hC.rim, subset_rfl⟩
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hz
    have key := P1374.after_keep (x := x.2.1)
      (Q := fun D => Rimmed (x := x.2.1) c.originalRim D ∧ range D.dart ⊆ range c.disk.dart)
      (fun z a h1 h2 => by
        obtain ⟨⟨f, -, e1⟩, ⟨g, -, e2⟩⟩ := P659.event_sub h2
        obtain ⟨r1, r2⟩ := rimmed_event _ z a h1.1 h2
        refine ⟨⟨r1, ?_⟩, ⟨r2, ?_⟩⟩
        · rintro _ ⟨b, rfl⟩; rw [e1]; exact h1.2 ⟨_, rfl⟩
        · rintro _ ⟨b, rfl⟩; rw [e2]; exact h1.2 ⟨_, rfl⟩)
      (c := c) ⟨hC.rim, subset_rfl⟩ (List.mem_of_getElem? he)
    exact key.2

theorem sweep_clear {p : MosaicPiece x} {j : ℕ} {a t u} (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u))
    {k : ℕ} {d} (hd : sweepEntry x p k = some d) : InheritedClear d := by
  unfold sweepEntry at hd
  obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain rfl := Option.some.inj hd
  have hc' : mosaicCaller x a = some c := by
    rw [hp, P562.readMosaicPiece_request] at hc; exact hc
  have h1 := P1118.sweep_event hp he
  rw [P874.requestTrace_eq hc'] at h1
  exact clear_inherited (clear_detached (clear_mosaic a hc') (List.mem_of_getElem? h1))

theorem terminal_safe {p : MosaicPiece x} {j : ℕ} {a t} (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.terminal a t))
    (hpos : ∃ z, p.after = some z ∧ 0 < z.disk.filling.1) {d} (hd : terminalEntry x p = some d) :
    0 < d.disk.filling.1 ∧ InheritedClear d := by
  obtain ⟨z, hz, hz0⟩ := hpos
  unfold terminalEntry at hd
  obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
  have hc' : mosaicCaller x a = some c := by
    rw [hp, P562.readMosaicPiece_request] at hc; exact hc
  have hs : ∃ l, mosaicState x a l = some z ∧ l = p.last := by
    rw [hp] at hz ⊢; exact ⟨_, hz, rfl⟩
  obtain ⟨l, hs, hl⟩ := hs
  obtain ⟨r1, r2⟩ := state_rimmed hc' hs
  obtain ⟨z', hz', hD⟩ := Option.map_eq_some_iff.1 hD
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  split_ifs at hd with h3
  · obtain rfl := Option.some.inj hd
    refine ⟨?_, clear_inherited (clear_mosaic a hc')⟩
    rw [hl, h3.1, P874.requestState_zero hc'] at hs
    cases hs
    exact hz0
  · obtain rfl := Option.some.inj hd
    rw [ite_eq_right (by rintro ⟨q1, q2⟩; exact h3 ⟨q1, by simpa [hc] using q2⟩)] at hD
    subst hD
    refine ⟨?_, stop_clear (clear_mosaic a hc') r1 r2 hz0 _ _ _⟩
    change 0 < (z.disk.rerootAt _).filling.1
    rw [P966.reroot_degree]; exact hz0

#print axioms terminal_safe
#print axioms sweep_clear
end CriticalFK.P1567
