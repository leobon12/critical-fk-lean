import CriticalFK.P1761Cores
import CriticalFK.P1780Split
import CriticalFK.P1732Geo

/-! P1858: the disk of every positive caller, the two root disks included, is ringed by one interface loop; the limit of its cells is a closed side
of every limit of these loops; the direction of the caller is that of the loop. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1858
open I01 S03 S08 S48 ST1 P490 P84 P872 P659 P1587

variable {n : ℕ+}

/-- A base of the central ring leads into the marked loop. -/
theorem base_next {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {A : Disk k} {B : Disk l}
    {e : TutteSide (representative m.map) ≃ RingDart A B} (H : RingInOriginal m w A B e) {b}
    (hb : ∃ i, ringBase w A B i = some (.inl b)) :
    ∃ t, tutteNext _ (e.symm (.inl b)) = .inl t ∧ comp (representative m.map) t = m.loop := by
  obtain ⟨hf, hn, hcr, i, -, hi⟩ := H
  obtain ⟨⟨j, c⟩, hy⟩ : ∃ y, e (tutteNext _ (e.symm (.inl b))) = .inr y := by
    rw [hn, e.apply_symm_apply]
    unfold ringNext
    dsimp only
    rw [dite_eq_left hb]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := (hcr (tutteNext _ (e.symm (.inl b)))).2 (by rw [hy]; trivial)
  refine ⟨t, ht, ?_⟩
  have h1 := P659.ring_sideLoop (M := representative m.map) (fun y => e.symm (.inr y)) (fun i => w.val i)
    (fun i b => (hcr _).2 (by rw [e.apply_symm_apply]; trivial))
    (fun i => by rw [Equiv.symm_apply_eq, hf, e.apply_symm_apply]; rfl)
    (fun i => by
      rw [eq_comm, Equiv.symm_apply_eq, hn, e.apply_symm_apply]
      exact (ite_eq_left rfl).symm) j c i true
  rw [ht] at hy
  simp only [← hy, ← hi, e.symm_apply_apply] at h1
  exact ((P659.loopKey_iff _ t m.start).1 h1).trans m.onLoop

/-- **The root disks are ringed by the marked loop.** -/
theorem root_ringed {x : PalmSample} (hx : x.2.2.2 = false) (s : Bool) {c} (hc : finiteCaller x (sideAddress s []) = some c)
    (hp : 0 < c.disk.filling.1) : Ringed c.disk (markedLoop x).loop := by
  have hl := P1311.caller_located hx hc
  refine ⟨hl, hp, fun a t ht => central_off hc ht, ?_⟩
  obtain ⟨e, ⟨-, hkl, -, hcomp, H⟩, he⟩ := chosen_cut P660.ring_law x hx
  rw [finiteCaller_cut he] at hc
  cases Option.some.inj hc
  have H' : RingInOriginal (markedLoop x) (readCode x).2.1 (readCode x).2.2.1 (readCode x).2.2.2 e := H
  cases s
  · rintro a ⟨m, hm⟩
    exact base_next H' (P1780.slot_left hkl m hm)
  · rintro a ⟨m, hm⟩
    exact base_next H' (P1780.slot_right hkl m hm)

/-- **Every positive caller is ringed.** -/
theorem any_ringed {x : PalmSample} (hx : x.2.2.2 = false) (a : S12.Address) {c} (hc : finiteCaller x a = some c)
    (hs : c.positive = true) (hp : 0 < c.disk.filling.1) : ∃ L, Ringed c.disk L := by
  by_cases h1 : a = []
  · subst h1; exact ⟨_, root_ringed hx false hc hp⟩
  by_cases h2 : a = [0]
  · subst h2; exact ⟨_, root_ringed hx true hc hp⟩
  exact caller_ringed hx h1 h2 hc hs hp

/-- The flag in front of a ringed disk lies on the ring. -/
theorem outer_flag {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M} {L : Interface M.1.val M.2} (H : Ringed D L) : comp M D.outerFlag = L := by
  obtain ⟨d, hd⟩ := bd_exists D.filling.2 H.pos 0
  obtain ⟨t, h1, h2⟩ := H.near d ⟨0, hd⟩
  unfold EmbeddedDisk.outerFlag
  rw [hd]
  dsimp only
  cases hq : D.dart d with
  | inl u => exact absurd ⟨0, hd⟩ (H.crossed hq)
  | inr q =>
    dsimp only
    rw [hq] at h1
    rw [← h2]
    exact congrArg _ (Sum.inl.inj h1)

/-- Two rings of one disk are the same. -/
theorem ring_unique {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M} {L L' : Interface M.1.val M.2} (H : Ringed D L) (H' : Ringed D L') : L = L' :=
  (outer_flag H).symm.trans (outer_flag H')

/-- The direction of a positive caller is that of its ring. -/
theorem ring_direction {k : ℕ} {x : FiniteSample k} {c : FanCaller (representative x.1.1)} {L} (H : Ringed c.disk L) (hs : c.positive = true) :
    callerDirection x c = physicalDirection x L.out := by
  unfold callerDirection physicalDirection
  rw [hs, Bool.true_and]
  exact congrArg _ (physicalLoopKey_eq _ _ _ ((outer_flag H).trans L.out_eq.symm))

end CriticalFK.P1858
#print axioms CriticalFK.P1858.any_ringed
#print axioms CriticalFK.P1858.ring_direction
