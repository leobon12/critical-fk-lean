import CriticalFK.P482Side
import CriticalFK.P490Disk
import CriticalFK.P491CapTurn
import CriticalFK.P492NearMono
import CriticalFK.P114Shift
import CriticalFK.P482Frame
import CriticalFK.S48DefsFan

/-! P911: the capped disk of a rerooted filling, on the same sphere; a frame of the rerooted filling is a frame of the
original one. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P911
open S48 I01 S03 P482

variable {E E₀ : S08.Filling} {s : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2}

/-- The slot `i` of `E` is the slot `i + s` of `E₀`. -/
def slotTurn (hr : E.1 = E₀.1) (hk : 0 < E₀.1) (s : ℕ) : Fin (E.1 + 0) ≃ Fin (E₀.1 + 0) :=
  Equiv.ofBijective (fun i => idx hk ((i.val : ℤ) + s)) (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => ?_, by simp [hr]⟩
    have h1 := (idx_eq hk _ _).1 h
    have hi := i.isLt; have hj := j.isLt
    rw [show ((i.val : ℤ) + s) - (j.val + s) = i.val - j.val by ring] at h1
    obtain ⟨c, hc⟩ := h1
    have h0 : ((i.val : ℤ) - j.val) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd ⟨c, hc⟩ ?_
      rw [abs_lt]; constructor <;> omega
    exact Fin.ext (by omega))

theorem slotTurn_apply (hr : E.1 = E₀.1) (hk : 0 < E₀.1) (s : ℕ) (i) : slotTurn hr hk s i = idx hk ((i.val : ℤ) + s) := rfl

theorem slotTurn_val (hr : E.1 = E₀.1) (hk : 0 < E₀.1) (s : ℕ) (i) : (slotTurn hr hk s i).val = (i.val + s) % E₀.1 := by
  have h := idx_val hk ((i.val : ℤ) + s)
  rw [slotTurn_apply]
  exact_mod_cast h

theorem slotTurn_next (hr : E.1 = E₀.1) (hk : 0 < E₀.1) (s : ℕ) (i) :
    slotTurn hr hk s (cyclicNext i) = cyclicNext (slotTurn hr hk s i) := by
  apply Fin.ext
  change _ = ((slotTurn hr hk s i).val + 1) % (E₀.1 + 0)
  rw [slotTurn_val, slotTurn_val]
  change ((i.val + 1) % (E.1 + 0) + s) % E₀.1 = _
  generalize i.val = m
  rw [hr]
  simp only [Nat.add_zero, Nat.mod_add_mod]
  congr 1; omega

theorem next_prev {m : ℕ} (i : Fin m) : cyclicNext (cyclicPrev i) = i := by
  apply Fin.ext
  have := i.isLt
  change ((i.val + m - 1) % m + 1) % m = i.val
  rw [Nat.mod_add_mod, show i.val + m - 1 + 1 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt this]

theorem next_injective {m : ℕ} : Function.Injective (cyclicNext (m := m)) := by
  refine Finite.injective_iff_surjective.2 fun i => ⟨cyclicPrev i, next_prev i⟩

theorem slotTurn_prev (hr : E.1 = E₀.1) (hk : 0 < E₀.1) (s : ℕ) (i) :
    slotTurn hr hk s (cyclicPrev i) = cyclicPrev (slotTurn hr hk s i) := by
  apply next_injective
  rw [← slotTurn_next, next_prev, next_prev]

/-- The darts of the ring, turned. -/
def ringTurn (hr : E.1 = E₀.1) (hk : 0 < E₀.1) (s : ℕ) (r : DiskDart E.2 ≃ DiskDart E₀.2) :
    RingDart E.2 pointDisk ≃ RingDart E₀.2 pointDisk :=
  (r.sumCongr (Equiv.refl _)).sumCongr ((slotTurn hr hk s).prodCongr (Equiv.refl _))

theorem base_iff {k : ℕ} (A : Disk k) (i : Fin (k+0)) (a : DiskDart A) :
    ringBase (capWord k) A pointDisk i = some (.inl (.inl a)) ↔ boundaryDart A i.val = some a := by
  rw [P491.R.cap_base]
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.1 h
    rw [hb]; exact congrArg some (Sum.inl.inj (Sum.inl.inj he))
  · intro h; rw [h]; rfl

theorem next_slot {k : ℕ} (A : Disk k) (i : Fin (k+0)) (a : DiskDart A) (h : boundaryDart A i.val = some a) :
    ringNext (capWord k) A pointDisk (.inl (.inl a)) = .inr (i, true) := by
  have H : ∃ i, ringBase (capWord k) A pointDisk i = some (.inl (.inl a)) := ⟨i, (base_iff A i a).2 h⟩
  simp only [ringNext]
  rw [dite_eq_left H]
  have h1 := (base_iff A _ a).1 H.choose_spec
  have h2 : H.choose = i := Fin.ext (P490.bd_inj A H.choose.isLt i.isLt (h1.trans h.symm))
  rw [h2]; rfl

theorem next_noslot {k : ℕ} (A : Disk k) (a : DiskDart A) (h : ¬ P490.Slot A a) :
    ringNext (capWord k) A pointDisk (.inl (.inl a)) = .inl (.inl (diskNext A a)) := by
  have H : ¬ ∃ i, ringBase (capWord k) A pointDisk i = some (.inl (.inl a)) := fun ⟨i, hi⟩ => h ⟨i, (base_iff A i a).1 hi⟩
  simp only [ringNext]
  rw [dite_eq_right H]

theorem slot_turn (hr : IsReroot E E₀ s r) {i : ℕ} (hi : i < E.1) {a} (h : boundaryDart E.2 i = some a) :
    boundaryDart E₀.2 ((i + s) % E₀.1) = some (r a) := by
  have := hr.2.2.2.2 i hi
  rw [h] at this; exact this.symm

theorem ringTurn_next (hr : IsReroot E E₀ s r) (hk : 0 < E₀.1) (x : RingDart E.2 pointDisk) :
    ringTurn hr.1 hk s r (ringNext (capWord E.1) E.2 pointDisk x) =
      ringNext (capWord E₀.1) E₀.2 pointDisk (ringTurn hr.1 hk s r x) := by
  rcases x with (a | a) | ⟨i, b⟩
  · change _ = ringNext (capWord E₀.1) E₀.2 pointDisk (.inl (.inl (r a)))
    by_cases h : P490.Slot E.2 a
    · obtain ⟨m, hm, hb⟩ := h.lt
      have h1 : boundaryDart E₀.2 (slotTurn hr.1 hk s ⟨m, hm⟩).val = some (r a) := by
        rw [slotTurn_val]; exact slot_turn hr hm hb
      rw [next_slot E.2 ⟨m, hm⟩ a hb, next_slot E₀.2 _ _ h1]; rfl
    · have h1 : ¬ P490.Slot E₀.2 (r a) := by rwa [P490.reroot_slot hr]
      rw [next_noslot _ _ h, next_noslot _ _ h1, ← hr.2.2.1]; rfl
  · exact a.elim0
  · cases b
    · obtain ⟨a, ha⟩ := P490.bd_exists E.2 (hr.1 ▸ hk) i.val
      have h1 : boundaryDart E₀.2 (slotTurn hr.1 hk s i).val = some (r a) := by
        rw [slotTurn_val]; exact slot_turn hr i.isLt ha
      have e1 : ringNext (capWord E.1) E.2 pointDisk (.inr (i, false)) = .inl (.inl a) := by
        simp only [ringNext]
        rw [ite_eq_right (show ¬ false = (capWord E.1).val i from Bool.false_ne_true), (base_iff _ _ _).2 ha]; rfl
      have e2 : ringNext (capWord E₀.1) E₀.2 pointDisk (.inr (slotTurn hr.1 hk s i, false)) = .inl (.inl (r a)) := by
        simp only [ringNext]
        rw [ite_eq_right (show ¬ false = (capWord E₀.1).val _ from Bool.false_ne_true), (base_iff _ _ _).2 h1]; rfl
      rw [e1]; exact e2.symm
    · rfl

theorem ringTurn_flip (hr : IsReroot E E₀ s r) (hk : 0 < E₀.1) (x : RingDart E.2 pointDisk) :
    ringTurn hr.1 hk s r (ringFlip E.2 pointDisk x) = ringFlip E₀.2 pointDisk (ringTurn hr.1 hk s r x) := by
  rcases x with (a | a) | ⟨i, b⟩
  · change Sum.inl (Sum.inl (r (diskFlip E.2 a))) = Sum.inl (Sum.inl (diskFlip E₀.2 (r a)))
    rw [hr.2.1]
  · exact a.elim0
  · cases b
    · change Sum.inr (slotTurn hr.1 hk s (cyclicPrev i), true) = Sum.inr (cyclicPrev (slotTurn hr.1 hk s i), true)
      rw [slotTurn_prev]
    · change Sum.inr (slotTurn hr.1 hk s (cyclicNext i), false) = Sum.inr (cyclicNext (slotTurn hr.1 hk s i), false)
      rw [slotTurn_next]

theorem ringTurn_cross (hr : IsReroot E E₀ s r) (hk : 0 < E₀.1) (x : RingDart E.2 pointDisk) :
    ringCrossed E.2 pointDisk x ↔ ringCrossed E₀.2 pointDisk (ringTurn hr.1 hk s r x) := by
  rcases x with (a | a) | ⟨i, b⟩
  · exact hr.2.2.2.1 a
  · exact a.elim0
  · exact Iff.rfl

/-- The cap of the rerooted disk: the same sphere, read from the slot `s`. -/
def turnCap (hr : IsReroot E E₀ s r) (hk : 0 < E₀.1) (J : JoinedDisk E₀.1 E₀.2) : JoinedDisk E.1 E.2 :=
  ⟨J.index, J.sample, fl J hk s true, J.darts.trans (ringTurn hr.1 hk s r).symm⟩

variable (hr : IsReroot E E₀ s r) (hk : 0 < E₀.1) (J : JoinedDisk E₀.1 E₀.2)

theorem turnCap_darts (x) : (turnCap hr hk J).darts x = (ringTurn hr.1 hk s r).symm (J.darts x) := rfl

theorem turnCap_symm (x) : (turnCap hr hk J).darts.symm x = J.darts.symm (ringTurn hr.1 hk s r x) := rfl

theorem turnCap_exact (h : J.Exact) : (turnCap hr hk J).Exact := by
  refine ⟨fl_bit h hk _ _, fun a => ?_, fun a => ?_, fun a => ?_, ⟨0, hr.1 ▸ hk⟩, rfl, ?_⟩
  · rw [turnCap_darts, Equiv.symm_apply_eq, ringTurn_flip hr hk, turnCap_darts, Equiv.apply_symm_apply]; exact h.2.1 a
  · rw [turnCap_darts, Equiv.symm_apply_eq, ringTurn_next hr hk, turnCap_darts, Equiv.apply_symm_apply]; exact h.2.2.1 a
  · refine (h.2.2.2.1 a).trans ?_
    rw [ringTurn_cross hr hk, turnCap_darts, Equiv.apply_symm_apply]
  · rw [turnCap_darts, Equiv.symm_apply_eq]
    refine (fl_spec h hk s true).trans ?_
    change _ = Sum.inr (slotTurn hr.1 hk s _, true)
    rw [slotTurn_apply]; simp

theorem turnCap_loop (h : J.Exact) : capLoop (turnCap hr hk J) = capLoop J :=
  ((ringFlags h hk).comp _).2 ⟨s, true, rfl⟩

theorem turnCap_red (h : J.Exact) : redPoint (turnCap hr hk J) = redPoint J := by
  have R := ringFlags h hk
  have h2 : ∀ i, ST1.flagInclusion (lay J).1.val (fl J hk i false) (ST1.triangleCorner 2) =
      ST1.flagInclusion (lay J).1.val (fl J hk i true) (ST1.triangleCorner 2) := fun i => by
    rw [← R.zero]; exact P266.glue_step _ _ 2 0 (by decide)
  have h3 : ∀ i, ST1.flagInclusion (lay J).1.val (fl J hk (i + 1) true) (ST1.triangleCorner 2) =
      ST1.flagInclusion (lay J).1.val (fl J hk i true) (ST1.triangleCorner 2) := fun i => by
    rw [← h2, ← R.one]; exact P266.glue_step _ _ 2 1 (by decide)
  have h4 : ∀ i : ℤ, ST1.flagInclusion (lay J).1.val (fl J hk i true) (ST1.triangleCorner 2) = redPoint J := by
    intro i
    induction i using Int.induction_on with
    | zero => rw [redPoint, spot, R.anchor]
    | succ i ih => rw [h3, ih]
    | pred i ih => rw [← h3, sub_add_cancel, ih]
  exact h4 s

theorem turnCap_ring (i : ℕ) (b : Bool) (hi : i < E.1) :
    ringFlag (turnCap hr hk J) i b = ringFlag J ((i + s) % E₀.1) b := by
  have h1 : (i + s) % E₀.1 < E₀.1 + 0 := Nat.mod_lt _ hk
  unfold ringFlag
  rw [dite_eq_left (show i < E.1 + 0 from hi), dite_eq_left h1, turnCap_symm]
  have : ringTurn hr.1 hk s r (.inr (⟨i, hi⟩, b)) = .inr (⟨(i + s) % E₀.1, h1⟩, b) := by
    change Sum.inr (slotTurn hr.1 hk s _, b) = _
    rw [show slotTurn hr.1 hk s ⟨i, hi⟩ = ⟨(i + s) % E₀.1, h1⟩ from Fin.ext (slotTurn_val _ _ _ _)]
  rw [this]
  generalize J.darts.symm (.inr (⟨(i + s) % E₀.1, h1⟩, b)) = y
  cases y <;> rfl

theorem turnCap_cell (a : DiskDart E.2) : dartCell (turnCap hr hk J) a = dartCell J (r a) := by
  unfold dartCell
  rw [turnCap_symm, show ringTurn hr.1 hk s r (.inl (.inl a)) = .inl (.inl (r a)) from rfl]
  generalize J.darts.symm (.inl (.inl (r a))) = y
  cases y <;> rfl

/-- A frame of the rerooted disk with the turned cap is a frame of the disk. -/
def turnFrame (h : J.Exact) (H : Frame E) (hH : H.cap = turnCap hr hk J) :
    {F : Frame E₀ // F.cap = J} := by
  obtain ⟨cap, exact, place, tour, spec, seam, outer⟩ := H
  dsimp only at hH
  subst hH
  refine ⟨⟨J, h, place, tour, spec, ?_, ?_⟩, rfl⟩
  · rw [← turnCap_loop hr hk J h]; exact seam
  · rw [← turnCap_red hr hk J h]; exact outer

#print axioms turnCap_exact
#print axioms turnFrame
end CriticalFK.P911
