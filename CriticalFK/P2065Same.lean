import CriticalFK.P659Traces
import CriticalFK.P659Loops

/-! P2065: a step of the peeling reads one sign; behind a ring the survivor does not read the sign of the ring again. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P2065
open I01 S03 S08 S48 P490 P656 P659 F14

section closed
variable {n : ℕ+} {M : ST1.Decorated n}

theorem seam_mem {A : EmbeddedDisk M} (h : Located A) {a : DiskDart A.filling.2} {t : ST1.Flag n} (ha : A.dart a = .inl t) :
    ∃ b, A.dart b = .inl (seam M t) := by
  have hc : diskCrossed A.filling.2 a := (h.cross a).2 ⟨t, ha⟩
  have hs : ¬ Slot A.filling.2 a := fun hh => hh.uncrossed hc
  have h1 := h.next a hs
  rw [ha] at h1
  rcases P84.next_cases M t with ⟨h2, -⟩ | ⟨h2, h3⟩
  · exact ⟨_, h1.trans h2⟩
  · refine ⟨diskNext _ (diskNext _ a), ?_⟩
    rw [h.next _ fun hh => hs (slot_of_next hh), h1, h2, h3]

theorem loop_closed {A : EmbeddedDisk M} (h : Located A) {a : DiskDart A.filling.2} {t u : ST1.Flag n} (ha : A.dart a = .inl t)
    (hk : physicalLoopKey M u = physicalLoopKey M t) : ∃ b, A.dart b = .inl u := by
  have h1 : (ST1.interfaceGraph M.1.val M.2).Reachable t u := SimpleGraph.ConnectedComponent.eq.1 ((loopKey_iff M u t).1 hk).symm
  obtain ⟨w⟩ := h1
  clear hk
  induction w generalizing a with
  | nil => exact ⟨a, ha⟩
  | @cons t v u hadj _ ih =>
    have key : ∃ b, A.dart b = .inl v := by
      obtain ⟨-, h2 | h2⟩ := hadj
      · rcases h2 with h2 | h2
        · exact ⟨diskFlip _ a, by rw [h.flip, ha, ← h2]; rfl⟩
        · obtain ⟨b, hb⟩ := seam_mem h ha
          exact ⟨b, by rw [hb, ← h2]; rfl⟩
      · rcases h2 with h2 | h2
        · refine ⟨diskFlip _ a, ?_⟩
          rw [h.flip, ha, ← h2]
          exact congrArg Sum.inl (P70.across_involutive _ _ _)
        · obtain ⟨b, hb⟩ := seam_mem h ha
          refine ⟨b, ?_⟩
          rw [hb, ← h2]
          exact congrArg Sum.inl (P70.seam_involutive M _)
    obtain ⟨b, hb⟩ := key
    exact ih hb

end closed

variable {k : ℕ} {M : ST1.F (ST4.size k)} {m : ST1.MarkTriple (ST1.representative M).1.val}

/-- The sample with map `M`, marks `m`, seeds `u`. -/
abbrev sam (m : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds) : FiniteSample k := (⟨M, m⟩, u)

/-- The steps of the peeling. -/
def wd (m : ST1.MarkTriple (ST1.representative M).1.val) (u : Seeds) (f : ℕ) (z : PeelState (ST1.representative M)) : List Step :=
  (peelTrace (sam m u) f z).map (·.step)

/-- Same darts, for two families of seeds with the same signs on a set. -/
def across (m : ST1.MarkTriple (ST1.representative M).1.val) (u u' : Seeds) : Across (sam m u) (sam m u') where
  rel a b := a = b ∧ sideCoin (sam m u) a = sideCoin (sam m u') b
  names := Equiv.refl _
  number a b h := by rw [h.1]; rfl
  coin a b h := h.2

theorem frame_refl (b : SlotFrame) : frameMap (Equiv.refl ℕ) b = b := by cases b; simp [frameMap]

theorem state_refl {u u' : Seeds} {z : PeelState (ST1.representative M)}
    (h : ∀ a, sideCoin (sam m u) (z.disk.dart a) = sideCoin (sam m u') (z.disk.dart a)) : StateRel (across m u u') z z :=
  ⟨⟨rfl, fun a => ⟨rfl, h a⟩⟩, (frame_refl _).symm⟩

theorem steps_eq {S : Across (sam (M := M) m u) (sam m u')} {t : Bool} {L L'} (h : List.Forall₂ (EventRel S t) L L') :
    L.map (·.step) = L'.map (·.step) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, h.1]

theorem wd_congr {u u' : Seeds} {f f' : ℕ} {z z' : PeelState (ST1.representative M)} (hz : z.Valid) (hz' : z'.Valid) (hl : Located z.disk)
    (hl' : Located z'.disk) (hf : Fintype.card (DiskDart z.disk.filling.2) < f) (hf' : Fintype.card (DiskDart z'.disk.filling.2) < f')
    (h : StateRel (across m u u') z z') (hb : z'.disk.blue = z.disk.blue) : wd m u f z = wd m u' f' z' :=
  steps_eq (traces_related (across m u u') f f' z z' hz hz' hl hl' h false (by simpa using hb) hf hf')

/-- Any event is the next one, for the word. -/
theorem wd_event {u : Seeds} {f : ℕ} {z : PeelState (ST1.representative M)} (hl : Located z.disk) {a} (ha : IsPeelEvent (sam m u) z a)
    (hf : Fintype.card (DiskDart z.disk.filling.2) < f + 1) : wd m u (f+1) z = a.step :: wd m u f a.after := by
  obtain ⟨b, hb⟩ : ∃ b, nextPeel (sam m u) z = some b := by
    cases hn : nextPeel (sam m u) z with
    | none => exact absurd ⟨a, ha⟩ (nextPeel_none hn)
    | some b => exact ⟨b, rfl⟩
  have hb' := nextPeel_some hb
  have h1 := events_related (across m u u) hl hl (state_refl fun _ => rfl) hb' ha
  have h2 : wd m u (f+1) z = b.step :: wd m u f b.after := by simp [wd, peelTrace, hb]
  rw [h2, h1.1]
  congr 1
  refine wd_congr hb'.2.1 ha.2.1 (event_located hl hb').2 (event_located hl ha).2 ?_ ?_ h1.2.2 ((event_colors ha).2.trans (event_colors hb').2.symm)
  · have := event_smaller hb'; dsimp only at *; omega
  · have := event_smaller ha; dsimp only at *; omega

theorem wd_none {u : Seeds} {f : ℕ} {z : PeelState (ST1.representative M)} (h : ¬ ∃ a, IsPeelEvent (sam m u) z a) : wd m u f z = [] := by
  cases f with
  | zero => rfl
  | succ f =>
    have : nextPeel (sam m u) z = none := by unfold nextPeel; exact dite_eq_right h
    simp [wd, peelTrace, this]

/-- The number of the loop behind the active edge. -/
def rk (D : EmbeddedDisk (ST1.representative M)) : ℕ :=
  ((boundaryDart D.filling.2 0).map fun a => sideLoop _ (D.dart (diskNext _ (diskFlip _ a)))).getD 0

/-- All links of the ring of a face step belong to the loop behind the active edge. -/
theorem ring_key {z : PeelState (ST1.representative M)} (hl : Located z.disk) (hv : z.Valid) {F : Filling}
    {r : DiskDart F.2 ≃ DiskDart z.disk.filling.2} (hr : Rooted z F r) {s : Side} {runs : List ℕ} {p q : ℕ} {C : Disk p} {E : Disk q}
    (hk : 0 < runs.length) (hp : p = runs.sum) (hq : q + 2 = z.disk.filling.1 + runs.length)
    {e : FaceDart C E (runWord s runs).length ≃ DiskDart z.disk.filling.2}
    (he : ActiveModel z (faceFlip C E) (faceNext C E (runWord s runs)) (faceCrossed C E) (.inl (.inr false)) e) :
    (∀ j c, sideLoop _ (z.disk.dart (e (.inr (j, c)))) = rk (atRoot z.disk F r)) ∧
      ∃ t, ∀ u, rootCoin (sam m u) (atRoot z.disk F r) = sideCoin (sam m u) (.inl t) ∧ physicalLoopKey (ST1.representative M) t = rk (atRoot z.disk F r) := by
  have hper := valid_perimeter hv
  have H := run_RW C E s hk hp (by dsimp [SlotFrame.lengths, SideLengths.perimeter] at hper; omega)
  obtain ⟨i, hi, -, hn⟩ := H.next_flipRoot
  have hJ := hr.join hv.1 he
  have h0 : 0 < F.1 := by rw [hr.per, hper]; simp [SideLengths.perimeter]
  have hb := hJ.2.2.2 0 h0
  have hf := hr.1.choose_spec.2.1
  have hn' := hr.1.choose_spec.2.2.1
  have key : z.disk.dart (r (diskNext F.2 (diskFlip F.2 (r.symm (e (.inl (.inr false))))))) = z.disk.dart (e (.inr (i, true))) := by
    rw [hn', hf, r.apply_symm_apply, ← he.1, ← he.2.1]
    exact congrArg (fun a => z.disk.dart (e a)) hn
  have hrk : rk (atRoot z.disk F r) = sideLoop _ (z.disk.dart (e (.inr (i, true)))) := by
    rw [← key]
    unfold rk
    change ((boundaryDart F.2 0).map _).getD 0 = _
    rw [hb]; rfl
  obtain ⟨t, ht⟩ := (hl.cross (e (.inr (i, true)))).1 ((he.2.2.1 _).1 trivial)
  refine ⟨fun j c => ?_, t, fun u => ⟨?_, ?_⟩⟩
  · rw [hrk]
    have hz : Located z.disk := hl
    exact face_ring_keys (x := sam m fun _ => 0) (z := z) hz he j c i true
  · have h1 := rootCoin_join (x := sam m u) (D := atRoot z.disk F r) h0 hJ
    rw [h1, ← ht, ← key]; rfl
  · rw [hrk, ht]; rfl

/-- An event reads only the sign behind the active edge. -/
theorem event_transfer {u u' : Seeds} {z : PeelState (ST1.representative M)} (hl : Located z.disk) {F : Filling}
    {r : DiskDart F.2 ≃ DiskDart z.disk.filling.2} (hr : Rooted z F r) {a : PeelEvent (ST1.representative M)} (ha : IsPeelEvent (sam m u) z a)
    (h : (∃ s j, a.step = .bridge s j) ∨ loopSign u (rk (atRoot z.disk F r)) = loopSign u' (rk (atRoot z.disk F r))) :
    IsPeelEvent (sam m u') z a := by
  rcases a with ⟨step, inst, C, Z⟩
  obtain ⟨h1, h2, h3, h4, hm⟩ := ha
  refine ⟨h1, h2, h3, h4, ?_⟩
  cases step with
  | bridge s j => cases inst with
    | bridge => exact hm
    | face => exact hm
  | face s runs => cases inst with
    | bridge => exact hm
    | face s' d l o =>
      obtain ⟨e1, e2, ⟨g1, g2, g3, e, he, g4, g5, g6, g7, j, t, hj, hs, g8⟩, e3⟩ := hm
      refine ⟨e1, e2, ⟨g1, g2, g3, e, he, g4, g5, g6, g7, j, t, hj, ?_, g8⟩, e3⟩
      have hk := (ring_key (m := m) hl h1 hr g1 g2.symm g3 he).1 j ((runWord s runs)[j])
      dsimp only at hj
      rw [hj] at hk
      have hh := h.resolve_left (by rintro ⟨_, _, h⟩; cases h)
      rw [hs]
      unfold physicalDirection
      change physicalLoopKey _ t = _ at hk
      dsimp only at hk ⊢
      rw [hk, hh]

/-- The survivor of a ring step has no link of the ring's loop. -/
theorem after_off {u : Seeds} {z : PeelState (ST1.representative M)} (hl : Located z.disk) {F : Filling}
    {r : DiskDart F.2 ≃ DiskDart z.disk.filling.2} (hr : Rooted z F r) {a : PeelEvent (ST1.representative M)} (ha : IsPeelEvent (sam m u) z a)
    {s runs} (hs : a.step = .face s runs) (b : DiskDart a.after.disk.filling.2) {t} (ht : a.after.disk.dart b = .inl t) :
    physicalLoopKey (ST1.representative M) t ≠ rk (atRoot z.disk F r) := by
  intro hc
  have hA := (event_located hl ha).2
  rcases a with ⟨step, inst, C, Z⟩
  obtain ⟨h1, h2, h3, h4, hm⟩ := ha
  dsimp only at hs hA
  subst hs
  cases inst with
  | bridge => exact hm
  | face s' d l o =>
    obtain ⟨e1, e2, ⟨g1, g2, g3, e, he, g4, g5, g6, g7, j, t', hj, -, g8⟩, e3⟩ := hm
    have hk := (ring_key (m := m) hl h1 hr g1 g2.symm g3 he).1 j ((runWord s runs)[j])
    dsimp only at hj
    rw [hj] at hk
    obtain ⟨b', hb'⟩ := loop_closed hA ht (u := t') (hk.trans hc.symm)
    rw [g5, ← hj] at hb'
    cases e.injective (h1.1 hb')

end CriticalFK.P2065
