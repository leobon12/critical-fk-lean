import CriticalFK.S48DefsFinite
import CriticalFK.S09DefsBoundary
import CriticalFK.P73FaceCycles
import CriticalFK.P72Quot
import CriticalFK.P70
import CriticalFK.P266Flags

/-! The flags of the ring of a capped disk, numbered by integers modulo the perimeter, and the initial vertices of the
slots: if two of them agree on the capped sphere, the two occurrences agree in the disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P482
open ST1 S03 S48

variable {n : ℕ+}

/-- The ring as seen in the flags: `f i false`, `f i true` are the two halves of slot `i`. -/
structure RingFlags (M : Decorated n) (k : ℕ) (t₀ : Flag n) (f : ℤ → Bool → Flag n) : Prop where
  pos : 0 < k
  one : ∀ i, across M.1.val 1 (f i true) = f (i + 1) false
  zero : ∀ i, across M.1.val 0 (f i true) = f i false
  occ : ∀ i b, (f i b).1.1 ∈ M.2
  bit : ∀ i b, (f i b).2 = !b
  inj : ∀ i j b c, f i b = f j c ↔ (k : ℤ) ∣ i - j ∧ b = c
  anchor : t₀ = f 0 true
  comp : ∀ u, (interfaceGraph M.1.val M.2).connectedComponentMk u =
    (interfaceGraph M.1.val M.2).connectedComponentMk t₀ ↔ ∃ i b, u = f i b

section Tutte
variable (M : Decorated n)

/-- One or two turns around the vertex pass from a flag to the next one. -/
theorem turn_cases (d : Dart n) : tutteNext M (tutteFlip M (.inl (d, false))) = .inl (M.1.val d, false) ∨
    tutteNext M (tutteFlip M (tutteNext M (tutteFlip M (.inl (d, false))))) = .inl (M.1.val d, false) := by
  have h1 : tutteFlip M (.inl (d, false)) = .inl (M.1.val d, true) := by
    simp [tutteFlip, P70.across_one]
  rw [h1]
  by_cases h : (M.1.val d).1 ∈ M.2
  · right
    have h2 : tutteNext M (.inl (M.1.val d, true)) = .inr (triangleOf M (M.1.val d, true)) := by
      refine P70.tutteNext_second M _ ?_
      simp [P70.firstFlag, h]
    have hs : seam M (M.1.val d, true) = (edgeFlip n (M.1.val d), false) := by
      simp [seam, h, P70.across_zero]
    have h3 : triangleFlag M (triangleOf M (M.1.val d, true)) = (edgeFlip n (M.1.val d), false) := by
      rw [← P70.triangleOf_seam, hs]
      refine P70.triangleFlag_of_first M _ ?_
      simp [P70.firstFlag, P70.edgeFlip_apply, h]
    have h4 : tutteFlip M (.inr (triangleOf M (M.1.val d, true))) =
        .inr (triangleOf M (edgeFlip n (M.1.val d), true)) := by
      simp [tutteFlip, h3, P70.edgeFlip_apply, h, P70.across_two]
    rw [h2, h4]
    have hs' : seam M (edgeFlip n (M.1.val d), true) = (M.1.val d, false) := by
      simp [seam, h, P70.across_zero, P70.edgeFlip_apply]
    change Sum.inl (triangleFlag M _) = _
    rw [← P70.triangleOf_seam, hs', P70.triangleFlag_of_first]
    simp [P70.firstFlag, h]
  · left
    rw [P70.tutteNext_first M _ (by simp [P70.firstFlag, h])]
    simp [seam, h, P70.across_two]

/-- A function on the Tutte sides which is constant on turns is constant on the vertices. -/
theorem const_vertex {β : Type*} (W : TutteSide M → β) (hW : ∀ a, W (tutteNext M (tutteFlip M a)) = W a)
    {d e : Dart n} (h : (vertexGraph M.1.val).connectedComponentMk d = (vertexGraph M.1.val).connectedComponentMk e) :
    W (.inl (d, false)) = W (.inl (e, false)) := by
  have hs : ∀ d, W (.inl (M.1.val d, false)) = W (.inl (d, false)) := by
    intro d
    rcases turn_cases M d with h | h
    · rw [← h, hW]
    · rw [← h, hW, hW]
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
  clear h
  induction w with
  | nil => rfl
  | cons h' w ih =>
    rw [← ih]
    rcases h'.2 with h | h
    · rw [← h, hs]
    · rw [← h, hs]

end Tutte

section Disk
variable {k : ℕ} (D : Disk k)

theorem next_true (i : Fin (k+0)) : ringNext (I01.capWord k) D pointDisk (.inr (i, true)) = .inr (i, false) := by
  simp [ringNext, I01.capWord]

theorem wordRank_cap (i : Fin (k+0)) : wordRank (I01.capWord k) i true = i.val := by
  unfold wordRank I01.capWord
  have : (Finset.univ.filter fun j : Fin (k+0) => j.val < i.val ∧ true = true) = Finset.Iio i := by
    ext j
    simp only [and_true, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact Iff.rfl
  rw [this, Fin.card_Iio]

variable (T : PositiveDisk k)

/-- The boundary dart of slot `i`. -/
def bdart (i : ℕ) : Dart T.1 := (faceRotation (representative T.2.val).1.val)^[i] (root T.1)

def dvert (a : Dart T.1) : (vertexGraph (representative T.2.val).1.val).ConnectedComponent :=
  (vertexGraph (representative T.2.val).1.val).connectedComponentMk a

theorem dvert_turn (a : Dart T.1) :
    dvert T (faceRotation (representative T.2.val).1.val (edgeFlip T.1 a)) = dvert T a := by
  have h := P73.permGraph_step (representative T.2.val).1.val
    (faceRotation (representative T.2.val).1.val (edgeFlip T.1 a))
  rw [P72.rot_face, P70.edgeFlip_apply, P70.edgeFlip_apply] at h
  simp only [Bool.not_not] at h
  rw [P70.edgeFlip_apply]
  exact SimpleGraph.ConnectedComponent.sound h

theorem bdart_period (i : ℕ) : bdart T (i + k) = bdart T i := by
  have h := P73.boundary_period T.2.property
  unfold bdart
  rw [Function.iterate_add_apply]
  have h2 := Function.iterate_minimalPeriod (f := faceRotation (representative T.2.val).1.val) (x := root T.1)
  rw [h] at h2
  rw [h2]

theorem ringBase_eq (i : Fin (k+0)) :
    ringBase (I01.capWord k) (.inr T : Disk k) pointDisk i = some (.inl (.inl (bdart T i.val))) := by
  unfold ringBase
  rw [ite_eq_left (show (I01.capWord k).val i = true from rfl), wordRank_cap]; rfl

/-- The vertex of the disk at the beginning of a dart of the ring gluing; nothing for a dart from the red point. -/
def start : RingDart (.inr T : Disk k) pointDisk → Option (vertexGraph (representative T.2.val).1.val).ConnectedComponent
  | .inl (.inl a) => some (dvert T a)
  | .inl (.inr a) => Fin.elim0 a
  | .inr (i, true) => some (dvert T (bdart T (i.val + 1)))
  | .inr (_, false) => none

theorem bdart_next (i : Fin (k+0)) : bdart T (cyclicNext i).val = bdart T (i.val + 1) := by
  change bdart T ((i.val + 1) % (k + 0)) = _
  have hi := i.isLt
  rcases (show i.val + 1 < k + 0 ∨ i.val + 1 = k + 0 by omega) with h | h
  · rw [Nat.mod_eq_of_lt h]
  · rw [h, Nat.mod_self]
    have := bdart_period T 0
    rw [zero_add] at this; exact this.symm

theorem next_base {x : DiskDart (.inr T : Disk k) ⊕ DiskDart pointDisk}
    (H : ∃ i, ringBase (I01.capWord k) (.inr T : Disk k) pointDisk i = some (.inl x)) :
    ∃ i, ringBase (I01.capWord k) (.inr T : Disk k) pointDisk i = some (.inl x) ∧
      ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inl x) = .inr (i, true) :=
  ⟨H.choose, H.choose_spec, by simp only [ringNext]; rw [dite_eq_left H]; rfl⟩

theorem next_other {x : DiskDart (.inr T : Disk k)}
    (H : ¬ ∃ i, ringBase (I01.capWord k) (.inr T : Disk k) pointDisk i = some (.inl (.inl x))) :
    ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inl (.inl x)) =
      .inl (.inl (diskNext (.inr T : Disk k) x)) := by
  simp only [ringNext]; rw [dite_eq_right H]

theorem start_turn (a : RingDart (.inr T : Disk k) pointDisk) :
    start T (ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (ringFlip (.inr T : Disk k) pointDisk a)) =
      start T a := by
  rcases a with (a | a) | ⟨i, _ | _⟩
  · change start T (ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inl (.inl (edgeFlip T.1 a)))) = some (dvert T a)
    by_cases H : ∃ i, ringBase (I01.capWord k) (.inr T : Disk k) pointDisk i = some (.inl (.inl (edgeFlip T.1 a)))
    · obtain ⟨i, h2, h1⟩ := next_base T H
      rw [ringBase_eq] at h2
      have h3 : bdart T i.val = edgeFlip T.1 a := Sum.inl.inj (Sum.inl.inj (Option.some.inj h2))
      rw [h1]
      have h4 : bdart T (i.val + 1) = faceRotation (representative T.2.val).1.val (edgeFlip T.1 a) := by
        rw [← h3]; exact Function.iterate_succ_apply' _ _ _
      change some (dvert T (bdart T (i.val + 1))) = _
      rw [h4]; exact congrArg some (dvert_turn T a)
    · rw [next_other T H]; exact congrArg some (dvert_turn T a)
  · exact Fin.elim0 a
  · change start T (ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inr (cyclicPrev i, true))) = none
    rw [next_true]; rfl
  · have h1 : ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inr (cyclicNext i, false)) =
        .inl (.inl (bdart T (cyclicNext i).val)) := by
      have : ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inr (cyclicNext i, false)) =
        (ringBase (I01.capWord k) (.inr T : Disk k) pointDisk (cyclicNext i)).getD (.inr (cyclicNext i, false)) := rfl
      rw [this, ringBase_eq]; rfl
    change start T (ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inr (cyclicNext i, false))) = _
    rw [h1]
    change some (dvert T _) = some (dvert T _)
    rw [bdart_next]

end Disk

section Exact
variable {k : ℕ} {D : Disk k} {J : I01.JoinedDisk k D}

/-- Integers as slots. -/
def idx (hk : 0 < k) (i : ℤ) : Fin (k+0) := ⟨(i % k).toNat, by
  have := Int.emod_lt_of_pos i (show (0:ℤ) < k by exact_mod_cast hk)
  have := Int.emod_nonneg i (show (k:ℤ) ≠ 0 by exact_mod_cast hk.ne'); omega⟩

theorem idx_val (hk : 0 < k) (i : ℤ) : ((idx hk i).val : ℤ) = i % k :=
  Int.toNat_of_nonneg (Int.emod_nonneg i (show (k:ℤ) ≠ 0 by exact_mod_cast hk.ne'))

theorem idx_eq (hk : 0 < k) (i j : ℤ) : idx hk i = idx hk j ↔ (k : ℤ) ∣ i - j := by
  rw [Fin.ext_iff, ← Int.natCast_inj, idx_val, idx_val]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

theorem idx_succ (hk : 0 < k) (i : ℤ) : cyclicNext (idx hk i) = idx hk (i + 1) := by
  apply Fin.ext
  rw [← Int.natCast_inj, idx_val]
  change (((idx hk i).val + 1) % (k + 0) : ℕ) = (i + 1) % (k : ℤ)
  push_cast
  rw [idx_val, add_zero, Int.emod_add_emod]

theorem idx_coe (hk : 0 < k) (i : Fin (k+0)) : idx hk (i.val : ℤ) = i := by
  apply Fin.ext
  rw [← Int.natCast_inj, idx_val]
  exact Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)

/-- The flags of the ring. -/
def fl (J : I01.JoinedDisk k D) (hk : 0 < k) (i : ℤ) (b : Bool) : Flag (ST4.size J.index) :=
  match J.darts.symm (.inr (idx hk i, b)) with | .inl t => t | .inr _ => J.anchor

variable (h : J.Exact) (hk : 0 < k)
include h

theorem fl_symm (i : ℤ) (b : Bool) : J.darts.symm (.inr (idx hk i, b)) = .inl (fl J hk i b) := by
  obtain ⟨t, ht⟩ := (h.2.2.2.1 (J.darts.symm (.inr (idx hk i, b)))).mpr (by rw [Equiv.apply_symm_apply]; trivial)
  unfold fl; rw [ht]

theorem fl_spec (i : ℤ) (b : Bool) : J.darts (.inl (fl J hk i b)) = .inr (idx hk i, b) := by
  rw [← fl_symm h hk, Equiv.apply_symm_apply]

theorem fl_eq {u} {i : ℤ} {b : Bool} (hu : J.darts (.inl u) = .inr (idx hk i, b)) : u = fl J hk i b :=
  Sum.inl.inj (J.darts.injective (hu.trans (fl_spec h hk i b).symm))

theorem fl_one (i : ℤ) : across (representative J.sample.1).1.val 1 (fl J hk i true) = fl J hk (i + 1) false := by
  apply fl_eq h hk
  have := h.2.1 (.inl (fl J hk i true))
  rw [fl_spec h hk] at this
  rw [← idx_succ]; exact this

theorem fl_next (i : ℤ) : P70.firstFlag (representative J.sample.1) (fl J hk i true) ∧
    seam (representative J.sample.1) (fl J hk i true) = fl J hk i false := by
  have h1 := h.2.2.1 (.inl (fl J hk i true))
  rw [fl_spec h hk, next_true] at h1
  by_cases h2 : P70.firstFlag (representative J.sample.1) (fl J hk i true)
  · rw [P70.tutteNext_first _ _ h2] at h1
    exact ⟨h2, fl_eq h hk h1⟩
  · rw [P70.tutteNext_second _ _ h2] at h1
    obtain ⟨u, hu⟩ := (h.2.2.2.1 (.inr (triangleOf _ (fl J hk i true)))).mpr (by rw [h1]; trivial)
    cases hu

theorem fl_anchor : J.anchor = fl J hk 0 true := by
  obtain ⟨i, hi, hJ⟩ := h.2.2.2.2
  refine fl_eq h hk (hJ.trans ?_)
  rw [show i = idx hk 0 from Fin.ext (by rw [hi]; simp [idx])]

theorem fl_bit (i : ℤ) (b : Bool) : (fl J hk i b).2 = !b := by
  have h1 : ∀ i, (fl J hk i false).2 = !(fl J hk i true).2 := fun i => by
    rw [← (fl_next h hk i).2, P70.seam_bit]
  have h2 : ∀ i, (fl J hk (i + 1) true).2 = (fl J hk i true).2 := fun i => by
    have h4 : (fl J hk (i + 1) false).2 = !(fl J hk i true).2 := by rw [← fl_one h hk, P70.across_bit]
    rwa [h1, Bool.not_inj_iff] at h4
  have h0 : (fl J hk 0 true).2 = false := by rw [← fl_anchor h hk]; exact h.1
  have h3 : ∀ i, (fl J hk i true).2 = false := by
    intro i
    induction i using Int.induction_on with
    | zero => exact h0
    | succ i ih => rw [h2, ih]
    | pred i ih => rw [← h2, sub_add_cancel, ih]
  cases b
  · rw [h1, h3]
    try rfl
  · rw [h3]
    try rfl

/-- **The flags of the ring.** -/
theorem ringFlags : RingFlags (representative J.sample.1) k J.anchor (fl J hk) := by
  have hocc1 : ∀ i, (fl J hk i true).1.1 ∈ (representative J.sample.1).2 := by
    intro i
    have h1 := (fl_next h hk i).1
    unfold P70.firstFlag at h1
    rw [fl_bit h hk] at h1
    simpa using h1
  have hz : ∀ i, across (representative J.sample.1).1.val 0 (fl J hk i true) = fl J hk i false := by
    intro i
    have h1 := (fl_next h hk i).2
    unfold seam at h1
    rwa [ite_eq_left (hocc1 i)] at h1
  have hcomp : ∀ i b, (interfaceGraph (representative J.sample.1).1.val
      (representative J.sample.1).2).connectedComponentMk (fl J hk i b) =
      (interfaceGraph (representative J.sample.1).1.val (representative J.sample.1).2).connectedComponentMk J.anchor := by
    have h1 : ∀ i, (interfaceGraph (representative J.sample.1).1.val
        (representative J.sample.1).2).connectedComponentMk (fl J hk i false) =
        (interfaceGraph (representative J.sample.1).1.val
        (representative J.sample.1).2).connectedComponentMk (fl J hk i true) := fun i => by
      rw [← (fl_next h hk i).2]; exact P70.seam_component _ _
    have h2 : ∀ i, (interfaceGraph (representative J.sample.1).1.val
        (representative J.sample.1).2).connectedComponentMk (fl J hk (i + 1) true) =
        (interfaceGraph (representative J.sample.1).1.val
        (representative J.sample.1).2).connectedComponentMk (fl J hk i true) := fun i => by
      rw [← h1, ← fl_one h hk]
      exact SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ⟨P70.across_ne _ _ _, Or.inr (Or.inl rfl)⟩)
    have h3 : ∀ i, (interfaceGraph (representative J.sample.1).1.val
        (representative J.sample.1).2).connectedComponentMk (fl J hk i true) =
        (interfaceGraph (representative J.sample.1).1.val
        (representative J.sample.1).2).connectedComponentMk J.anchor := by
      intro i
      induction i using Int.induction_on with
      | zero => rw [← fl_anchor h hk]
      | succ i ih => rw [h2, ih]
      | pred i ih => rw [← h2, sub_add_cancel, ih]
    intro i b; cases b
    · rw [h1, h3]
    · exact h3 i
  refine ⟨hk, fl_one h hk, hz, fun i b => ?_, fl_bit h hk, fun i j b c => ?_, fl_anchor h hk, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · cases b
    · rw [← (fl_next h hk i).2, P70.seam_edge]; exact hocc1 i
    · exact hocc1 i
  · constructor
    · intro e
      have h1 := (fl_spec h hk i b).symm.trans ((congrArg (fun u => J.darts (.inl u)) e).trans (fl_spec h hk j c))
      have h2 := Prod.ext_iff.mp (Sum.inr.inj h1)
      exact ⟨(idx_eq hk i j).1 h2.1, h2.2⟩
    · rintro ⟨h1, rfl⟩
      refine fl_eq h hk ?_
      rw [fl_spec h hk, (idx_eq hk i j).2 h1]
  · have key : ∀ a a', (interfaceGraph (representative J.sample.1).1.val (representative J.sample.1).2).Adj a a' →
        (∃ i b, a = fl J hk i b) → ∃ i b, a' = fl J hk i b := by
      have k1 : ∀ a, (∃ i b, a = fl J hk i b) → ∃ i b, across (representative J.sample.1).1.val 1 a = fl J hk i b := by
        rintro _ ⟨i, b, rfl⟩
        cases b
        · refine ⟨i - 1, true, ?_⟩
          have := fl_one h hk (i - 1)
          rw [sub_add_cancel] at this
          rw [← this, P70.across_involutive]
        · exact ⟨_, _, fl_one h hk i⟩
      have k2 : ∀ a, (∃ i b, a = fl J hk i b) → ∃ i b, seam (representative J.sample.1) a = fl J hk i b := by
        rintro _ ⟨i, b, rfl⟩
        cases b
        · refine ⟨i, true, ?_⟩
          rw [← (fl_next h hk i).2, P70.seam_involutive]
        · exact ⟨_, _, (fl_next h hk i).2⟩
      intro a a' ha hf
      rcases ha.2 with (e | e) | (e | e)
      · rw [← e]; exact k1 a hf
      · rw [← e]; exact k2 a hf
      · have := k1 _ (e ▸ hf); rwa [P70.across_involutive] at this
      · have := k2 _ (show ∃ i b, seam (representative J.sample.1) a' = fl J hk i b from
          (show seam (representative J.sample.1) a' = a from e) ▸ hf)
        rwa [P70.seam_involutive] at this
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hu.symm
    have hw : ∀ {a a'} (w : (interfaceGraph (representative J.sample.1).1.val
        (representative J.sample.1).2).Walk a a'), (∃ i b, a = fl J hk i b) → ∃ i b, a' = fl J hk i b := by
      intro a a' w
      induction w with
      | nil => exact id
      | cons h' w ih => exact fun h1 => ih (key _ _ h' h1)
    exact hw w ⟨0, true, fl_anchor h hk⟩
  · rintro ⟨i, b, rfl⟩; exact hcomp i b

/-- The initial vertex of a slot on the capped sphere. -/
def corner (J : I01.JoinedDisk k D) (hk : 0 < k) (i : ℤ) : ST1.FlagSphere (representative J.sample.1).1.val :=
  flagInclusion (representative J.sample.1).1.val (fl J hk i false) (triangleCorner 0)

/-- **Equal initial vertices of slots belong to equal occurrences in the disk.** -/
theorem corner_eq {i j : ℤ} (e : corner J hk i = corner J hk j) :
    S09.boundaryEqual D (idx hk i).val (idx hk j).val := by
  obtain ⟨-⟩ | T := D
  · trivial
  have h1 := (P266.corner_eq_iff _ (fl J hk i false, 0) (fl J hk j false, 0)).1 e
  simp only [P266.label, ite_true, Sum.inl.injEq] at h1
  have h2 := const_vertex (representative J.sample.1) (fun a => start T (J.darts a))
    (fun a => by rw [h.2.2.1, h.2.1]; exact start_turn T _) h1
  have h3 : ∀ i, start T (J.darts (.inl ((fl J hk i false).1, false))) = some (dvert T (bdart T (idx hk i).val)) := by
    intro i
    have h4 := const_vertex (representative J.sample.1) (fun a => start T (J.darts a))
      (fun a => by rw [h.2.2.1, h.2.1]; exact start_turn T _)
      (d := (fl J hk (i - 1) true).1) (e := (fl J hk i false).1) (by
        have h5 := fl_one h hk (i - 1)
        rw [sub_add_cancel, P70.across_one, fl_bit h hk] at h5
        rw [← h5]
        exact SimpleGraph.ConnectedComponent.sound (P73.permGraph_step _ _))
    rw [show ((fl J hk (i - 1) true).1, false) = fl J hk (i - 1) true from Prod.ext rfl (fl_bit h hk (i - 1) true).symm] at h4
    rw [← h4, fl_spec h hk]
    change some (dvert T (bdart T _)) = _
    rw [← bdart_next, idx_succ, sub_add_cancel]
  rw [h3, h3] at h2
  have h4 := Option.some.inj h2
  unfold S09.boundaryEqual
  exact h4

omit h in
/-- The initial vertex of a slot is a cell of the disk. -/
theorem corner_cell (D : S08.Filling) (J : I01.JoinedDisk D.1 D.2) (h : J.Exact) (hk : 0 < D.1) :
    ∃ a, dartCell J a = {corner J hk 0} := by
  obtain ⟨k, ⟨-, hk0⟩ | T⟩ := D
  · exact absurd hk0 hk.ne'
  have h1 : tutteNext (representative J.sample.1) (.inl (fl J hk 0 false)) =
      .inr (triangleOf (representative J.sample.1) (fl J hk 0 false)) := by
    refine P70.tutteNext_second _ _ ?_
    rw [← (fl_next h hk 0).2, P70.firstFlag_seam, not_not]; exact (fl_next h hk 0).1
  have h2 := h.2.2.1 (.inl (fl J hk 0 false))
  rw [h1, fl_spec h hk] at h2
  have h3 : ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inr (idx hk 0, false)) =
      .inl (.inl (bdart T (idx hk 0).val)) := by
    have : ringNext (I01.capWord k) (.inr T : Disk k) pointDisk (.inr (idx hk 0, false)) =
      (ringBase (I01.capWord k) (.inr T : Disk k) pointDisk (idx hk 0)).getD (.inr (idx hk 0, false)) := rfl
    rw [this, ringBase_eq]; rfl
  refine ⟨bdart T (idx hk 0).val, ?_⟩
  have h4 : J.darts.symm (.inl (.inl (bdart T (idx hk 0).val))) =
      .inr (triangleOf (representative J.sample.1) (fl J hk 0 false)) := by
    rw [Equiv.symm_apply_eq, h2]; exact h3.symm
  have h5 : triangleFlag (representative J.sample.1)
      (triangleOf (representative J.sample.1) (fl J hk 0 false)) = fl J hk 0 true := by
    rw [← (fl_next h hk 0).2, P70.triangleOf_seam]
    exact P70.triangleFlag_of_first _ _ (fl_next h hk 0).1
  unfold dartCell
  dsimp only
  rw [h4]
  simp only [I01.sideOrigin, h5, (fl_next h hk 0).2, fl_bit h hk]
  rfl

#print axioms ringFlags
#print axioms corner_eq
#print axioms corner_cell
end Exact
end CriticalFK.P482
