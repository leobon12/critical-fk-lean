import CriticalFK.P874Flags

/-! P874: an exposed ring, and the central ring, contain every flag which is in
neither of the two disks beside them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

theorem count_run (l : List ℕ) :
    ((l.map (fun r => true :: List.replicate r false)).flatten).count true = l.length := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.map_cons, List.flatten_cons, List.count_append, ih]
    simp [List.count_replicate, Nat.add_comm]

theorem count_runWord (s : F14.Side) (runs : List ℕ) :
    (runWord s runs).count true = runs.length := by
  unfold runWord
  rw [count_run]
  split_ifs <;> simp

theorem count_ofFn {m : ℕ} (w : Fin m → Bool) :
    (List.ofFn w).count true = (Finset.univ.filter (fun i => w i = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Fin.card_filter_univ_succ]
    cases h : w 0 <;> simp [Function.comp_def, Nat.add_comm]

section slices
variable {n : ℕ+} {M : ST1.Decorated n}

theorem slice_subset (r : RingPanel M) (lo hi : ℕ) {t u : ST1.Flag n} (i : Fin r.length)
    (h1 : lo ≤ r.baseIndex i) (h2 : r.baseIndex i < hi) (h3 : r.flag i = some u)
    (h4 : triangleOf M t = triangleOf M u) :
    range (ST1.flagInclusion M.1.val t) ⊆ r.slice lo hi :=
  fun _ hp => mem_iUnion₂.mpr ⟨t, ⟨i, h1, h2, u, h3, h4⟩, hp⟩
end slices

/-- One valid step: every flag of the disk before is in the child, in the survivor or in the ring. -/
theorem event_cover {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {a}
    (hz : Good z.disk) (h : IsPeelEvent x z a) :
    Good a.child ∧ Good a.after.disk ∧ ∀ t, Has z.disk t → Has a.child t ∨ Has a.after.disk t ∨
      (∃ s runs, a.step = .face s runs) ∧
        range (ST1.flagInclusion (ST1.representative x.1.1).1.val t) ⊆
          (facePanel x z a).slice 0 (facePanel x z a).outer := by
  obtain ⟨-, -, -, -, h⟩ := h
  rcases a with ⟨st, ins, C, E⟩
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨-, -, -, hB, -⟩ := h
    split_ifs at hB with hs
    · obtain ⟨h1, h2, h3⟩ := bridge_step hz hB
      exact ⟨h1, h2, fun t ht => (h3 t ht).imp id Or.inl⟩
    · obtain ⟨h1, h2, h3⟩ := bridge_step hz hB
      exact ⟨h2, h1, fun t ht => (h3 t ht).elim (fun q => Or.inr (Or.inl q)) Or.inl⟩
  · obtain ⟨-, -, hF, -⟩ := h
    obtain ⟨hpos, -, -, e, hA, hD, hE, -⟩ := hF
    have hex : ∃ e, FacePanelIdentification x z s runs C E.disk e := ⟨e, hA, hD, hE⟩
    obtain ⟨h1, h2, h3⟩ := face_step hz hex.choose_spec
    refine ⟨h1, h2, fun t ht => ?_⟩
    rcases h3 t ht with h | h | ⟨i, u, hu, htu⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨⟨s, runs, rfl⟩, ?_⟩)
      simp only [facePanel, dif_pos hex]
      refine slice_subset _ _ _ i (Nat.zero_le _) ?_ ?_ htu
      · have hc : ((runWord s runs).take (i.val+1)).count true ≤ runs.length :=
          ((List.take_sublist _ _).count_le true).trans (count_runWord s runs).le
        dsimp only
        split_ifs <;> omega
      · exact congrArg crossedFlag hu

theorem ringBase_uncrossed {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {i : Fin (k+l)} {a : DiskDart D ⊕ DiskDart E} (h : ringBase w D E i = some (.inl a)) :
    ¬ ringCrossed D E (.inl a) := by
  unfold ringBase at h
  split_ifs at h
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.1 h
    cases he; exact boundary_uncrossed hb
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.1 h
    cases he; exact boundary_uncrossed hb

theorem ring_step {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l}
    {D : Disk k} {E : Disk l} {e} (h : RingInOriginal m w D E e)
    (A B : EmbeddedDisk (ST1.representative m.map))
    (hA : A = ⟨⟨k,D⟩, fun a => e.symm (.inl (.inl a)), m.start, true⟩)
    (hB : B = ⟨⟨l,E⟩, fun a => e.symm (.inl (.inr a)), m.start, false⟩) :
    Good A ∧ Good B ∧ ∀ t, Has A t ∨ Has B t ∨
      ∃ i u, e.symm (.inr (i, w.val i)) = .inl u ∧
        triangleOf (ST1.representative m.map) t = triangleOf (ST1.representative m.map) u := by
  subst hA hB
  obtain ⟨-, hn, hc, -⟩ := h
  have hn' : ∀ b, tutteNext (ST1.representative m.map) (e.symm b) = e.symm (ringNext w D E b) := by
    intro b
    rw [Equiv.eq_symm_apply, hn, Equiv.apply_symm_apply]
  have hc' : ∀ b, ringCrossed D E b ↔ ∃ t, e.symm b = .inl t := by
    intro b
    have := hc (e.symm b)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨⟨fun a => hc' (.inl (.inl a)), fun a ha => ?_⟩,
    ⟨fun a => hc' (.inl (.inr a)), fun a ha => ?_⟩, fun t => ?_⟩
  · have h1 : ringNext w D E (.inl (.inl a)) = .inl (.inl (diskNext D a)) :=
      dif_neg fun ⟨i, hi⟩ => ringBase_uncrossed hi ha
    exact ((hn' (.inl (.inl a))).trans (congrArg e.symm h1)).symm
  · have h1 : ringNext w D E (.inl (.inr a)) = .inl (.inr (diskNext E a)) :=
      dif_neg fun ⟨i, hi⟩ => ringBase_uncrossed hi ha
    exact ((hn' (.inl (.inr a))).trans (congrArg e.symm h1)).symm
  · obtain ⟨b, hb⟩ := e.symm.surjective (.inl t)
    rcases b with (d | d) | ⟨i, b⟩
    · exact Or.inl ⟨d, hb⟩
    · exact Or.inr (Or.inl ⟨d, hb⟩)
    · right; right
      by_cases hw : b = w.val i
      · exact ⟨i, t, hw ▸ hb, rfl⟩
      · have hw' : b = !(w.val i) := by
          revert hw; cases b <;> cases w.val i <;> simp
        obtain ⟨u, hu⟩ := (hc' (.inr (i, w.val i))).1 trivial
        refine ⟨i, u, hu, next_triangle ?_⟩
        have h1 : ringNext w D E (.inr (i, w.val i)) = .inr (i, !(w.val i)) := if_pos rfl
        rw [← hu, hn', h1, ← hw', hb]

theorem central_cover (x : PalmSample) (hk : 0 < palmBlue x) {pair}
    (h : embeddedCut (markedLoop x) = some pair) :
    Good pair.1 ∧ Good pair.2 ∧ ∀ t, Has pair.1 t ∨ Has pair.2 t ∨
      range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t) ⊆
        (centralPanel x).slice 0 (palmBlue x) := by
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [hq] at h
    simp only [bind, Option.bind] at h
    split at h
    · rename_i hex
      cases Option.some.inj h
      obtain ⟨h1, h2, h3⟩ := ring_step hex.choose_spec _ _ rfl rfl
      refine ⟨h1, h2, fun t => ?_⟩
      rcases h3 t with h | h | ⟨i, u, hu, htu⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right
        have hp : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
            (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
            (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
            (fun i => (ringBase q.1 q.2.1 q.2.2 i).map
              (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
          unfold centralPanel
          dsimp only
          split
          · rename_i hq'
            exact absurd (hq.symm.trans hq') (by simp)
          · rename_i q' hq'
            obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
            exact dif_pos hex
        rw [hp]
        refine slice_subset _ _ _ i (Nat.zero_le _) ?_ ?_ htu
        · have hc : ((List.ofFn q.1.val).take (i.val+1)).count true ≤ palmBlue x :=
            ((List.take_sublist _ _).count_le true).trans ((count_ofFn _).trans q.1.property).le
          dsimp only
          omega
        · exact congrArg crossedFlag hu
    · contradiction

end CriticalFK.P874
