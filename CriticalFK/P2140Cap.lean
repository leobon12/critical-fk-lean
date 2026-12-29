import CriticalFK.P2140Walk

/-! P2140: the finite statement for the cap of the disk of an entry: the slots near the labels are written into the tape of the cap. A side which gets a
ball lies in the disk, so nothing has to be said about the other sides of the cap. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2140
open I01 S03 S08 S48 P656 P659 P2046 P1291 P564
open P1193 (slotOf)

variable {k : ℕ} {x : FiniteSample k}

/-- The other flag of a triangle in a disk lies in the disk. -/
theorem seam_dart {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Located D) {a : DiskDart D.filling.2} {u} (ha : D.dart a = .inl u) :
    ∃ b, D.dart b = .inl (seam M u) := by
  have hs : ¬ P490.Slot D.filling.2 a := fun hh => hh.uncrossed ((h.cross a).2 ⟨u, ha⟩)
  have h1 := h.next a hs
  rw [ha] at h1
  rcases P84.next_cases M u with ⟨c1, -⟩ | ⟨c1, c2⟩
  · exact ⟨_, h1.trans c1⟩
  · refine ⟨_, (h.next _ fun hh => hs (P490.slot_of_next hh)).trans ?_⟩
    rw [h1, c1, c2]

theorem panel_dart {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} :
    ∀ i u, (facePanel x z e).flag i = some u → ∃ a, z.disk.dart a = .inl u := by
  obtain ⟨st, ins, C, Z⟩ := e
  cases st with
  | bridge s j => exact fun i => Fin.elim0 i
  | face s runs =>
    unfold facePanel
    dsimp only
    by_cases hx : ∃ e, FacePanelIdentification x z s runs C Z.disk e
    · rw [dite_eq_left hx]
      exact fun i u h => ⟨_, P2139.crossed_iff.1 h⟩
    · rw [dite_eq_right hx]
      exact fun i => Fin.elim0 i

theorem state_below {c : FanCaller (ST1.representative x.1.1)} {l : ℕ} {z} (h : stateAt x c l = some z) : P1589.Below z.disk c.disk := by
  unfold stateAt at h
  split_ifs at h with h0
  · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .refl _
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (P1589.event_below (List.mem_of_getElem? he)).2

theorem below_sides {C D : EmbeddedDisk (ST1.representative x.1.1)} (h : P1589.Below C D) {s} (hs : s ∈ C.sides) : s ∈ D.sides := by
  obtain ⟨b, rfl⟩ := P2139.mem_sides.1 hs
  obtain ⟨a, ha⟩ := h b
  exact ha ▸ side_mem D a

/-- **Only sides of the disk get a ball.** -/
theorem at_sides {T : Table} {n : ℕ} {c : FanCaller (ST1.representative x.1.1)} (hc : Located c.disk) {a s B} (h : At x T n c a s B) :
    s ∈ c.disk.sides := by
  cases n with
  | zero => exact h.elim
  | succ n =>
    obtain ⟨w, Bs, -, ⟨-, h1⟩ | ⟨l, -, -, h1, -⟩ | ⟨i, w', Bs', l, z, e, s', -, -, hz, he, h1, -⟩⟩ := h
    · exact (h1 0).1
    · exact h1.1
    · rcases h1 with ⟨-, h1⟩ | ⟨-, i, i', t, u, rfl, h2, h3, -⟩
      · exact below_sides (P1589.event_below (List.mem_of_getElem? he)).1 h1
      · obtain ⟨b, hb⟩ := panel_dart _ _ h2
        obtain ⟨b', hb'⟩ := state_below hz b
        rcases (P70.triangleOf_eq_iff _ u t).1 h3.symm with rfl | rfl
        · exact P2139.mem_sides.2 ⟨b', hb'.symm.trans hb⟩
        · exact P2139.mem_sides.2 (seam_dart hc (hb'.symm.trans hb))

variable {d : FanCaller (ST1.representative x.1.1)} {N : ℕ} {σ Q : ℕ → ℕ}

/-- The entry in the cap, with the slots Q as labels. -/
theorem copy_of (A : SideData d.disk) (hA : joinedDisk d.disk.filling.2 = some A.cap) (hp : 0 < d.disk.filling.1) {m : EntryMode}
    (hm : m.1 = false) (hQ : ∀ j < N, slotOf d.disk.filling.1 (m.2.2.1 j) = Q j)
    (hout : ∀ j, N ≤ j → slotOf d.disk.filling.1 (m.2.2.1 j) = d.disk.filling.1) :
    Copy (A.across _ (P1565.tape_copies (x := x) A hA m)) (!d.disk.blue) d (P564.entryCaller A.cap (P2139.modeTape x A m) m) N Q := by
  have hu := P1565.tape_copies (x := x) A hA m
  have hT := P1589.entry_targetAt A.cap (localizedDiskSeeds x d.disk A.cap) (P2139.modeTape x A m) hm
  have hE := P1589.entry_elig A.cap (localizedDiskSeeds x d.disk A.cap) (P2139.modeTape x A m) hm
  have he := P1589.entry_eq A.cap (P2139.modeTape x A m) hm
  change ∀ j, (P564.entryCaller A.cap (P2139.modeTape x A m) m).targetAt (A.cap.sample, P2139.modeTape x A m) j = _ at hT
  change ∀ t, t ∈ (P564.entryCaller A.cap (P2139.modeTape x A m) m).eligible ↔ _ ∧ ∃ j, (P564.entryCaller A.cap (P2139.modeTape x A m) m).targetAt
    (A.cap.sample, P2139.modeTape x A m) j = some t at hE
  change P564.entryCaller A.cap (P2139.modeTape x A m) m = _ at he
  have hD : DiskRel (A.across _ hu).rel d.disk A.cap.interior := P957.root_related A
  have hb := hD.boundary (A.across _ hu).number
  have lab : ∀ j < N, ∀ u, d.disk.boundary[Q j]? = some u →
      (P564.entryCaller A.cap (P2139.modeTape x A m) m).targetAt (A.cap.sample, P2139.modeTape x A m) j = some ((A.across _ hu).names u) := by
    intro j hj u hq
    have hlt := (List.getElem?_eq_some_iff.1 hq).1
    rw [boundary_length] at hlt
    rw [hT j, hQ j hj, P1589.rim_inside hlt, hb, List.getElem?_map, hq]; rfl
  refine ⟨by rw [he]; exact hD, by rw [he]; exact P1589.cap_blue A, P1589.entry_good hA hp _ m, by rw [he], by rw [he], lab, fun t => ?_⟩
  rw [hE]
  constructor
  · rintro ⟨h1, j, h2⟩
    rcases Nat.lt_or_ge j N with hj | hj
    · refine ⟨j, hj, ?_⟩
      have hle : slotOf d.disk.filling.1 (m.2.2.1 j) < d.disk.filling.1 := by
        refine lt_of_le_of_ne (P1589.slotOf_le _) fun h3 => ?_
        rw [hT j, h3, P1589.rim_outside] at h2
        exact (P1589.outside_off A.cap.interior).not_mem (Option.some.inj h2 ▸ h1)
      rw [hQ j hj] at hle
      have h4 : d.disk.boundary[Q j]? = some (d.disk.boundary[Q j]'(by rw [boundary_length]; exact hle)) := List.getElem?_eq_getElem _
      have h5 := lab j hj _ h4
      rw [h2] at h5
      rw [h4, (A.across _ hu).names.injective (Option.some.inj h5)]
    · rw [hT j, hout j hj, P1589.rim_outside] at h2
      exact absurd h1 (Option.some.inj h2 ▸ (P1589.outside_off A.cap.interior).not_mem)
  · rintro ⟨j, hj, h1⟩
    refine ⟨?_, j, lab j hj t h1⟩
    rw [hb]; exact List.mem_map_of_mem (List.mem_of_getElem? h1)

/-- **THE CAP WITH NEARBY SLOTS** gives the same balls as the cap with the labels. -/
theorem follows_old (hg : P1190.EntryGeometry x d) (hv : P1190.Visits x.2) (hc : P1190.InheritedClear d) (hp : 0 < d.disk.filling.1)
    {J : JoinedDisk d.disk.filling.1 d.disk.filling.2} (hJ : joinedDisk d.disk.filling.2 = some J) {T : Table} {m : EntryMode}
    (hm : m.1 = false) (hQ : ∀ j < N, slotOf d.disk.filling.1 (m.2.2.1 j) = Q j)
    (hout : ∀ j, N ≤ j → slotOf d.disk.filling.1 (m.2.2.1 j) = d.disk.filling.1) (A : Aim x d N σ Q) (R : Table' x T d N σ Q) (s B) :
    CapGives J (localizedDiskSeeds x d.disk J) m T s B ↔ CapGives J (localizedDiskSeeds x d.disk J) (callerMode x d) T s B := by
  obtain ⟨E, hE⟩ := P1565.sideData_exists hg.located hg.injective hp
  obtain rfl : E.cap = J := Option.some.inj (hE.symm.trans hJ)
  have key : ∀ α, CapGives E.cap (localizedDiskSeeds x d.disk E.cap) m T (E.cap.interior.dart α) B ↔
      CapGives E.cap (localizedDiskSeeds x d.disk E.cap) (callerMode x d) T (E.cap.interior.dart α) B := fun α => by
    rw [P2139.copies_of hg hv (fun _ => hc) hp hJ]
    exact (gives (P2139.fair_cap E _) (E.marked _ _) A (copy_of E hE hp hm hQ hout) R ⟨α, rfl, rfl⟩ B).symm
  have inside : ∀ m', CapGives E.cap (localizedDiskSeeds x d.disk E.cap) m' T s B → ∃ α, E.cap.interior.dart α = s := fun m' ⟨n, h⟩ => by
    have h1 := at_sides (P1589.entry_good hE hp _ m').2 h
    have h2 : (P564.entryCaller E.cap (entryTape E.cap (localizedDiskSeeds x d.disk E.cap) m') m').disk = E.cap.interior := by
      unfold P564.entryCaller; split_ifs <;> rfl
    rw [h2] at h1
    exact P2139.mem_sides.1 h1
  constructor
  · intro h
    obtain ⟨α, rfl⟩ := inside _ h
    exact (key α).1 h
  · intro h
    obtain ⟨α, rfl⟩ := inside _ h
    exact (key α).2 h

/-- Fresh entries: the labels are not read. -/
theorem follows_fresh {p : ℕ} {D : Disk p} (J : JoinedDisk p D) (u : Seeds) {m m' : EntryMode} (h : m.1 = true) (h' : m'.1 = true) (hs : m.2.1 = m'.2.1)
    (T : Table) (s B) : CapGives J u m T s B ↔ CapGives J u m' T s B := by
  have e1 : entryTape J u m = entryTape J u m' := by
    funext q; unfold entryTape; rw [hs, h, h']; simp
  have e2 : P564.entryCaller J (entryTape J u m') m = P564.entryCaller J (entryTape J u m') m' := by
    unfold P564.entryCaller; rw [ite_eq_left h, ite_eq_left h', hs]
  unfold CapGives
  rw [e1, e2]

end CriticalFK.P2140
#print axioms CriticalFK.P2140.follows_old
