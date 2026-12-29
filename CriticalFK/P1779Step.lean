import CriticalFK.P1779Reach
import CriticalFK.P1779Count

/-! P1779: one step of a caller. No step separates the survivor from the marked flag; the child of a bridge step is not separated by a
new loop, the child of a face step by the exposed loop only. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1779
open I01 S03 P84 P490

variable {x : PalmSample} {z : PeelState (Sp x)} {S : Finset (P1335.Loop x)}

/-- The dart of the active slot. -/
theorem active_slot (hv : z.Valid) {a} (ha : sideNumber (z.disk.dart a) = z.frame.active) : Slot z.disk.filling.2 a := by
  obtain ⟨d, hd, h⟩ := P1312.mem_boundary.1 (P874.active_boundary hv)
  rwa [← hv.1 (P656.sideNumber_injective (h.trans ha.symm))]

theorem bridge_near (hz : P659.Located z.disk) (hv : z.Valid) (hn : Near x z.disk S) {D E : EmbeddedDisk (Sp x)}
    (hD : P659.Located D) (hE : P659.Located E) (h : EmbeddedBridge z D E) : Near x D S ∧ Near x E S := by
  obtain ⟨e, ⟨hf, hx, hc, ha⟩, h1, h2, -⟩ := h
  have hs := active_slot hv ha
  have e1 : diskFlip z.disk.filling.2 (e (.inr false)) = e (.inr true) := (hf (.inr false)).symm
  refine ⟨near_of hD fun A hA hc a h0 => ?_, near_of hE fun A hA hc a h0 => ?_⟩
  · refine Rch.trans ?_ (hn A hA hc _ hs)
    refine (rch_origin ?_).trans (rch_flip (free_of hz hs.uncrossed)).symm
    rw [h1, ← origin_next hz, ← hx]
    simp [bridgeNext, h0]
  · refine Rch.trans (rch_origin ?_) (hn A hA hc _ hs)
    have h3 := origin_next hz (e (.inr true))
    rw [← hx, ← hz.flip, ← hf] at h3
    rw [h2]
    simpa [bridgeNext, bridgeFlip, h0] using h3

/-- What a face step exposes: a loop `L` which carries the ring. -/
structure Exposes (x : PalmSample) (z : PeelState (Sp x)) (C R : EmbeddedDisk (Sp x)) (runs : List ℕ) (S : Finset (P1335.Loop x))
    (L : P1335.Loop x) : Prop where
  ex : ∃ t, comp (Sp x) t = L
  mem : ∀ t, comp (Sp x) t = L → (.inl t : TutteSide (Sp x)) ∈ Set.range z.disk.dart ∧
    (.inl t : TutteSide (Sp x)) ∉ Set.range C.dart ∧ (.inl t : TutteSide (Sp x)) ∉ Set.range R.dart
  size : (P1335.blue x L = runs.length ∧ P1335.red x L = runs.sum) ∨ (P1335.blue x L = runs.sum ∧ P1335.red x L = runs.length)
  joined : ∀ A, A ∉ S → A ≠ P1335.center x → A ≠ L → ∀ t, comp (Sp x) t = L → Rch x A (.inl t) (.inl x.2.2)
  child : Near x C (insert L S)
  after : Near x R S

theorem face_exposes (hz : P659.Located z.disk) (hv : z.Valid) (hn : Near x z.disk S) {s : F14.Side} {runs : List ℕ}
    {C R : EmbeddedDisk (Sp x)} (hC : P659.Located C) (hR : P659.Located R) (h : EmbeddedFace x.2.1 z s runs C R) :
    ∃ L, Exposes x z C R runs S L := by
  obtain ⟨hk, hsum, hper, e, hm, hD, hE, -, -, i, v, hi, -, -⟩ := h
  have H := P490.run_RW C.filling.2 R.filling.2 s hk hsum.symm (by
    have hp := P656.valid_perimeter hv
    dsimp [S08.SlotFrame.lengths, S08.SideLengths.perimeter] at hp
    omega)
  have hring := P659.face_ring_keys hz hm
  have hcr : ∀ i b, diskCrossed z.disk.filling.2 (e (.inr (i, b))) := fun i b => (hm.2.2.1 _).1 trivial
  have hcross : ∀ i b, ∃ t, z.disk.dart (e (.inr (i, b))) = .inl t := fun i b => (hz.cross _).1 (hcr i b)
  have hcomp : ∀ i' b t, z.disk.dart (e (.inr (i', b))) = .inl t → comp (Sp x) t = comp (Sp x) v := by
    intro i' b t ht
    have := hring i' b i ((runWord s runs)[i])
    rw [ht, hi] at this
    exact (P659.loopKey_iff _ t v).1 this
  have hs := active_slot hv hm.2.2.2
  have hall : ∀ t, comp (Sp x) t = comp (Sp x) v → ∃ q, z.disk.dart (e (.inr q)) = .inl t := by
    intro t ht
    refine P952.ring_complete (fun q => z.disk.dart (e (.inr q))) (fun i => (runWord s runs)[i]) hcross (fun i b => ?_)
      (fun i => ?_) hi ((P659.loopKey_iff _ v t).2 ht.symm)
    · have hf := hz.flip (e (.inr (i, b)))
      rw [← hm.1] at hf
      cases b
      · exact ⟨_, hf.symm⟩
      · exact ⟨_, hf.symm⟩
    · rw [← hz.next _ (fun h => h.uncrossed (hcr _ _)), ← hm.2.1, next_ring, ite_eq_left rfl]
  -- the next dart of a dart which leads into the ring
  have hinto : ∀ A, A ≠ comp (Sp x) v → ∀ a i b, faceNext C.filling.2 R.filling.2 (runWord s runs) a = .inr (i, b) →
      ¬ diskCrossed z.disk.filling.2 (e a) → tutteNext (Sp x) (z.disk.dart (e a)) = z.disk.dart (e (.inr (i, b))) →
      ∀ t, comp (Sp x) t = comp (Sp x) v → Rch x A (z.disk.dart (e a)) (.inl t) := by
    intro A hA a i b _ h2 h3 t ht
    obtain ⟨u, hu⟩ := hcross i b
    refine (rch_next (free_of hz h2)).trans ?_
    rw [h3, hu]
    exact rch_loop ((hcomp i b u hu).trans ht.symm) (by rw [hcomp i b u hu]; exact hA.symm)
  have hjoin : ∀ A, A ∉ S → A ≠ P1335.center x → A ≠ comp (Sp x) v → ∀ t, comp (Sp x) t = comp (Sp x) v →
      Rch x A (.inl t) (.inl x.2.2) := by
    intro A h1 h2 h3 t ht
    obtain ⟨j, -, -, h4⟩ := H.next_flipRoot
    have e1 : diskFlip z.disk.filling.2 (e (.inl (.inr false))) = e (.inl (.inr true)) := (hm.1 (.inl (.inr false))).symm
    have hu : ¬ diskCrossed z.disk.filling.2 (e (.inl (.inr true))) := fun h => ((hm.2.2.1 (.inl (.inr true))).2 h).elim
    have hns : ¬ Slot z.disk.filling.2 (e (.inl (.inr true))) := fun h => by
      have := h.next.uncrossed
      rw [← hm.2.1, h4] at this
      exact this (hcr _ _)
    refine (hinto A h3 _ _ _ h4 hu ?_ t ht).symm.trans ?_
    · rw [← hz.next _ hns, ← hm.2.1, h4]
    · rw [← e1, hz.flip]
      exact (rch_flip (free_of hz hs.uncrossed)).symm.trans (hn A h1 h2 _ hs)
  refine ⟨comp (Sp x) v, ⟨v, rfl⟩, fun t ht => ?_, ?_, hjoin, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hall t ht
    refine ⟨⟨_, hq⟩, ?_, ?_⟩
    · rintro ⟨a, ha⟩
      rw [hD] at ha
      cases e.injective (hv.1 (ha.trans hq.symm))
    · rintro ⟨a, ha⟩
      rw [hE] at ha
      cases e.injective (hv.1 (ha.trans hq.symm))
  · obtain ⟨φ, hφ, hφ'⟩ := P1311.strand_of (M := Sp x) (w := fun i : Fin (runWord s runs).length => (runWord s runs)[i])
      (f := fun y => z.disk.dart (e (.inr y))) (fun a b h => Sum.inr_injective (e.injective (hv.1 h))) hcross
      (fun i => by rw [← hz.flip, ← hm.1]; rfl)
      (fun i => by rw [← hz.next _ (fun h => h.uncrossed (hcr i _)), ← hm.2.1, next_ring, ite_eq_left rfl])
    have h1 := strand_perimeters hφ i
    rw [show comp (Sp x) (φ i) = comp (Sp x) v from hcomp i true _ (hφ' i), (P491.runWord_count s runs).1,
      (P491.runWord_count s runs).2] at h1
    exact h1
  · refine near_of hC fun A h1 h2 a ha => ?_
    replace h1 : A ≠ comp (Sp x) v ∧ A ∉ S := ⟨fun h => h1 (Finset.mem_insert.2 (.inl h)), fun h => h1 (Finset.mem_insert.2 (.inr h))⟩
    have hb : ∃ i, faceBase C.filling.2 R.filling.2 (runWord s runs) i = some (.inl (.inl (.inl a))) := H.inner_base ⟨0, ha⟩
    obtain ⟨j, h3, h4⟩ := next_base hb
    have hu : ¬ diskCrossed z.disk.filling.2 (e (.inl (.inl (.inl a)))) := fun h =>
      (Slot.uncrossed ⟨0, ha⟩) ((hm.2.2.1 (.inl (.inl (.inl a)))).2 h)
    have hns : ¬ Slot z.disk.filling.2 (e (.inl (.inl (.inl a)))) := fun h => by
      have := h.next.uncrossed
      rw [← hm.2.1, h4] at this
      exact this (hcr _ _)
    rw [hD]
    exact (hinto A h1.1 _ _ _ h4 hu (by rw [← hz.next _ hns, ← hm.2.1, h4]) v rfl).trans (hjoin A h1.2 h2 h1.1 v rfl)
  · refine near_of hR fun A h1 h2 a ha => ?_
    refine Rch.trans (rch_origin ?_) (hn A h1 h2 _ hs)
    rw [hE]
    refine root_inv (fun y => sideOrigin (Sp x) (z.disk.dart (e y))) H (fun y => ?_) ha
    have := hz.vertex (e y)
    dsimp only at this ⊢
    rw [hm.2.1, hm.1]; exact this

/-- One step, for the child and the survivor. -/
theorem step_near (hz : P659.Located z.disk) (hn : Near x z.disk S) {a : PeelEvent (Sp x)} (ha : IsPeelEvent x.2.1 z a) :
    Near x a.after.disk S ∧ ((∃ s j, a.step = .bridge s j ∧ Near x a.child S) ∨
      ∃ s runs L, a.step = .face s runs ∧ Exposes x z a.child a.after.disk runs S L) := by
  obtain ⟨hC, hR⟩ := P659.event_located hz ha
  obtain ⟨hv, -, -, -, hm⟩ := ha
  rcases a with ⟨step, inst, C, Z⟩
  dsimp only at hm hC hR ⊢
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p =>
      obtain ⟨-, -, -, h, -⟩ := hm
      split_ifs at h
      · obtain ⟨h1, h2⟩ := bridge_near hz hv hn hC hR h
        exact ⟨h2, .inl ⟨s, j, rfl, h1⟩⟩
      · obtain ⟨h1, h2⟩ := bridge_near hz hv hn hR hC h
        exact ⟨h1, .inl ⟨s, j, rfl, h2⟩⟩
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨L, hL⟩ := face_exposes hz hv hn hC hR hm.2.2.1
      exact ⟨hL.after, .inr ⟨s, runs, L, rfl, hL⟩⟩

end CriticalFK.P1779
