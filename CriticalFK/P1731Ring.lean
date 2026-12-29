import CriticalFK.P1434Step
import CriticalFK.P1480

/-! P1731: the loop through the outer flag of the child of a face step is the ring of the step; its two perimeters are the numbers of outer
and of inner bases of the ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1731
open I01 S03 ST1

/-- The two perimeters of the loop around the child of a face step, in one of the two orders. -/
theorem face_perimeters {k : ℕ} {x : FiniteSample k} {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)}
    (hz : P872.Exact z.disk) (ha : IsPeelEvent x z a) {s : F14.Side} {runs : List ℕ} (hs : a.step = .face s runs)
    (hp : 0 < a.child.filling.1) :
    let L := (interfaceGraph (representative x.1.1).1.val (representative x.1.1).2).connectedComponentMk a.child.outerFlag
    (bluePerimeter (representative x.1.1) L = runs.length ∧ redPerimeter (representative x.1.1) L = a.child.filling.1) ∨
      (bluePerimeter (representative x.1.1) L = a.child.filling.1 ∧ redPerimeter (representative x.1.1) L = runs.length) := by
  obtain ⟨-, hsum, -, e, ⟨hf, hn, hc, -⟩, hD, -⟩ := P1172.event_face ha hs
  obtain ⟨m, h1, hfb, -⟩ := P1480.slot_letter ha hs hp hp
  have hcr : ∀ y, diskCrossed z.disk.filling.2 (e (.inr y)) := fun y => (hc _).1 trivial
  choose t ht using fun y => (hz.2.1 _).1 (hcr y)
  have key : ∀ i, tutteNext (representative x.1.1) (.inl (t (i, (runWord s runs)[i]))) = .inl (t (i, !(runWord s runs)[i])) := by
    intro i
    rw [← ht, ← hz.2.2 _ (hcr _), ← hn, ← ht]
    have : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (i, (runWord s runs)[i])) =
      .inr (i, !(runWord s runs)[i]) := ite_eq_left rfl
    rw [this]
  have hb : ∀ i, (t (i, (runWord s runs)[i])).2 = decide ((t (i, (runWord s runs)[i])).1.1 ∉ (representative x.1.1).2) := by
    intro i
    by_contra h
    have h2 := key i
    simp only [tutteNext, ite_eq_right h] at h2
    cases h2
  have R : P1434.RingFlags (representative x.1.1) (runWord s runs) t := by
    refine ⟨m.pos, ?_, ?_, ?_, hb⟩
    · intro u v h
      have h2 : z.disk.dart (e (.inr u)) = z.disk.dart (e (.inr v)) := by rw [ht, ht, h]
      exact Sum.inr.inj (e.injective (ha.1.1 h2))
    · intro i
      have h2 : z.disk.dart (e (.inr (cyclicNext i, false))) = tutteFlip _ (z.disk.dart (e (.inr (i, true)))) := by
        rw [← hz.1, ← hf]; rfl
      rw [ht, ht] at h2
      exact (Sum.inl.inj h2).symm
    · intro i
      have h2 := key i
      simp only [tutteNext, ite_eq_left (hb i)] at h2
      exact Sum.inl.inj h2
  -- the triangle at the slot 0
  have hsl := P656.slotDart_spec a.child hp 0
  set d := P656.slotDart a.child hp 0
  have hub : ¬ diskCrossed z.disk.filling.2 (e (.inl (.inl (.inl d)))) := by
    rw [← hc]; exact P490.Slot.uncrossed ⟨_, hsl⟩
  obtain ⟨q, hq⟩ := P872.uncrossed hz hub
  have ho : a.child.outerFlag = triangleFlag _ q := by
    unfold EmbeddedDisk.outerFlag
    rw [hsl]; dsimp only; rw [hD, hq]
  have n2 := hz.2.2 _ (hcr (m, true))
  have m2 : faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs) (.inr (m, true)) = .inl (.inl (.inl d)) := by
    refine (ite_eq_right ?_).trans (by rw [hfb]; rfl)
    rw [h1]; simp
  rw [← hn, m2, ht, hq] at n2
  have hvq : triangleOf (representative x.1.1) (t (m, true)) = q := by
    simp only [tutteNext] at n2
    split_ifs at n2
    exact (Sum.inr.inj n2).symm
  have hloop : (interfaceGraph (representative x.1.1).1.val (representative x.1.1).2).connectedComponentMk (triangleFlag _ q) =
      (interfaceGraph (representative x.1.1).1.val (representative x.1.1).2).connectedComponentMk (t (m, true)) := by
    rcases P872.triangle_pair (hvq.trans (P872.triangle_flag q).symm) with h | h
    · rw [h]
    · rw [h]; exact P70.seam_component _ _
  intro L
  have hL : L = (interfaceGraph (representative x.1.1).1.val (representative x.1.1).2).connectedComponentMk (t (m, true)) := by
    rw [← hloop, ← ho]
  rw [hL, ← hsum]
  obtain ⟨c, h2, h3⟩ := R.perimeters (m, true)
  cases c with
  | true => exact Or.inl ⟨h2.trans (P490.run_true s runs), h3.trans (P490.run_false s runs)⟩
  | false => exact Or.inr ⟨h2.trans (P490.run_false s runs), h3.trans (P490.run_true s runs)⟩

/-- A positive caller below a root is cut off by a face step of its parent. -/
theorem positive_child {k : ℕ} {x : FiniteSample k} {c d : FanCaller (representative x.1.1)} (h : d ∈ callerChildren x c)
    (hd : d.positive = true) : ∃ e ∈ callerTrace x c, ∃ s runs, e.step = .face s runs ∧ d.disk = e.child := by
  rw [callerChildren, List.mem_mergeSort, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    refine ⟨e, he, ?_⟩
    cases hs : e.step with
    | face s runs => exact ⟨s, runs, rfl, P505.detachedCaller_disk _ _ _⟩
    | bridge s j =>
      unfold detachedCaller at hd
      rw [hs] at hd
      dsimp only at hd
      split_ifs at hd; all_goals cases hd
  · rw [Option.mem_toList] at h
    unfold terminalCaller at h
    simp only [bind, Option.bind] at h
    split at h
    · contradiction
    dsimp only at h
    split_ifs at h
    cases Option.some.inj h
    cases hd

/-- State before an event of a caller. -/
theorem event_state {x : PalmSample} {A : S12.Address} {c} (hc : finiteCaller x A = some c) {e} (he : e ∈ requestTrace x A) :
    ∃ z, IsPeelEvent x.2.1 z e ∧ P872.Exact z.disk := by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨z, hz⟩ : ∃ z, requestState x A l = some z := by
    simp only [requestState, hc]
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0; exact ⟨_, rfl⟩
    · have h1 := (List.getElem?_eq_some_iff.mp hl).1
      rw [P1480.trace_eq hc] at h1
      have h2 : l - 1 < (callerTrace x.2.1 c).length := by omega
      exact ⟨((callerTrace x.2.1 c)[l-1]).after, by simp [h0.ne', List.getElem?_eq_getElem h2]⟩
  exact ⟨z, P872.request_step hz hl⟩

end CriticalFK.P1731
#print axioms CriticalFK.P1731.face_perimeters
