import CriticalFK.S48DefsFinite
import CriticalFK.P84Region
import CriticalFK.P73Incidences
import CriticalFK.P70

/-! P481: the flags of the ring of a capped disk, read from an isomorphism with the all-blue ring gluing;
the colour of the start link is a parameter (`false`: the disk is blue). -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P481
open ST1 S03 P84 I01 RingData

variable {n : ℕ+} {M : Decorated n} {k : ℕ} {D : Disk k}

/-- `g` identifies the Tutte map of `M` with the capped disk. -/
abbrev IsCap (M : Decorated n) (D : Disk k) (g : TutteSide M ≃ RingDart D pointDisk) : Prop :=
  Iso (tutteFlip M) (tutteNext M) (linkSide M) (ringFlip D pointDisk) (ringNext (capWord k) D pointDisk)
    (ringCrossed D pointDisk) g

variable {g : TutteSide M ≃ RingDart D pointDisk}

theorem link_flag (h : IsCap M D g) (y : Fin (k+0) × Bool) : ∃ t, g (.inl t) = .inr y := by
  obtain ⟨t, ht⟩ := (h.cross (g.symm (.inr y))).mpr (by rw [Equiv.apply_symm_apply]; trivial)
  exact ⟨t, by rw [← ht, Equiv.apply_symm_apply]⟩

/-- The flags of the ring. -/
def tf (h : IsCap M D g) (i : Fin (k+0)) (b : Bool) : Flag n := (link_flag h (i, b)).choose

theorem tf_spec (h : IsCap M D g) (i : Fin (k+0)) (b : Bool) : g (.inl (tf h i b)) = .inr (i, b) :=
  (link_flag h (i, b)).choose_spec

theorem tf_eq (h : IsCap M D g) {u : Flag n} {i : Fin (k+0)} {b : Bool} (hu : g (.inl u) = .inr (i, b)) :
    u = tf h i b := Sum.inl.inj (g.injective (hu.trans (tf_spec h i b).symm))

theorem tf_inj (h : IsCap M D g) {i j : Fin (k+0)} {b c : Bool} (e : tf h i b = tf h j c) : i = j ∧ b = c := by
  have := (tf_spec h i b).symm.trans ((congrArg (fun u => g (.inl u)) e).trans (tf_spec h j c))
  exact Prod.ext_iff.mp (Sum.inr.inj this)

theorem tf_across (h : IsCap M D g) (i : Fin (k+0)) :
    across M.1.val 1 (tf h i true) = tf h (cyclicNext i) false := by
  apply tf_eq
  have := h.flip (.inl (tf h i true))
  rw [tf_spec] at this
  exact this

theorem next_true (i : Fin (k+0)) :
    ringNext (capWord k) D pointDisk (.inr (i, true)) = .inr (i, false) := by
  simp [ringNext, capWord]

theorem tf_next (h : IsCap M D g) (i : Fin (k+0)) :
    tutteNext M (.inl (tf h i true)) = .inl (seam M (tf h i true)) ∧
      seam M (tf h i true) = tf h i false := by
  have h1 := h.face (.inl (tf h i true))
  rw [tf_spec, next_true] at h1
  rcases next_cases M (tf h i true) with ⟨h2, -⟩ | ⟨h2, -⟩
  · exact ⟨h2, tf_eq h (by rw [← h2]; exact h1)⟩
  · rw [h2] at h1
    obtain ⟨u, hu⟩ := (h.cross (.inr (triangleOf M (tf h i true)))).mpr (by rw [h1]; trivial)
    cases hu

theorem tf_seam (h : IsCap M D g) (i : Fin (k+0)) (b : Bool) : seam M (tf h i b) = tf h i (!b) := by
  cases b
  · rw [← (tf_next h i).2, P70.seam_involutive]; rfl
  · exact (tf_next h i).2

theorem cyclic_ind {Q : Fin (k+0) → Prop} {i₀ : Fin (k+0)} (hi : i₀.val = 0) (h0 : Q i₀)
    (hs : ∀ i, Q i → Q (cyclicNext i)) (i : Fin (k+0)) : Q i := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact (Fin.ext hi : i₀ = ⟨0, hm⟩) ▸ h0
  | succ m ih =>
    have h1 := hs _ (ih (by omega))
    have : cyclicNext (⟨m, by omega⟩ : Fin (k+0)) = ⟨m+1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
    rwa [this] at h1

theorem tf_bit (h : IsCap M D g) {i₀ : Fin (k+0)} (hi : i₀.val = 0) (i : Fin (k+0)) (b : Bool) :
    (tf h i b).2 = ((tf h i₀ true).2 ^^ !b) := by
  have h1 : ∀ i, (tf h i false).2 = !(tf h i true).2 := by
    intro i; rw [← (tf_next h i).2, P70.seam_bit]
  have h2 : ∀ i, (tf h i true).2 = (tf h i₀ true).2 := by
    refine cyclic_ind hi rfl fun i h3 => ?_
    have h4 : (tf h (cyclicNext i) false).2 = !(tf h i true).2 := by rw [← tf_across, P70.across_bit]
    rw [h1, Bool.not_inj_iff] at h4
    rw [h4, h3]
  cases b
  · rw [h1, h2]; simp
  · rw [h2]; simp

theorem tf_occ (h : IsCap M D g) {i₀ : Fin (k+0)} (hi : i₀.val = 0) (i : Fin (k+0)) (b : Bool) :
    Occ M (tf h i b) ↔ (tf h i₀ true).2 = false := by
  have h1 : Occ M (tf h i true) ↔ (tf h i₀ true).2 = false := by
    rw [← show (tf h i true).2 = (tf h i₀ true).2 by simpa using tf_bit h hi i true]
    have h2 := (tf_next h i).1
    unfold tutteNext at h2
    simp only at h2
    split_ifs at h2 with h3
    rw [h3]; simp [Occ]
  cases b
  · rw [← h1, ← (tf_next h i).2]
    exact iff_of_eq (congrArg (· ∈ M.2) (P70.seam_edge M _))
  · exact h1

theorem tf_comp (h : IsCap M D g) {i₀ : Fin (k+0)} (hi : i₀.val = 0) (u : Flag n) :
    comp M u = comp M (tf h i₀ true) ↔ ∃ i b, u = tf h i b := by
  constructor
  · intro hu
    have h1 : ∀ u, (∃ i b, u = tf h i b) → ∃ i b, across M.1.val 1 u = tf h i b := by
      rintro _ ⟨i, b, rfl⟩
      cases b
      · have := h.flip (.inl (tf h i false))
        rw [tf_spec] at this
        exact ⟨_, _, tf_eq h (this.trans rfl)⟩
      · exact ⟨_, _, tf_across h i⟩
    have h2 : ∀ u, (∃ i b, u = tf h i b) → ∃ i b, seam M u = tf h i b := by
      rintro _ ⟨i, b, rfl⟩; exact ⟨_, _, tf_seam h i b⟩
    have k1 : ∀ a, (∃ i b, across M.1.val 1 a = tf h i b) = ∃ i b, a = tf h i b := fun a => propext
      ⟨fun hh => by have := h1 _ hh; rwa [P70.across_involutive] at this, h1 a⟩
    have k2 : ∀ a, (∃ i b, seam M a = tf h i b) = ∃ i b, a = tf h i b := fun a => propext
      ⟨fun hh => by have := h2 _ hh; rwa [P70.seam_involutive] at this, h2 a⟩
    have h3 := P70.reachable_invariant (interfaceGraph M.1.val M.2)
      (fun a => ∃ i b, a = tf h i b) (fun a b hab => ?_) (SimpleGraph.ConnectedComponent.exact hu)
    · rw [h3]; exact ⟨_, _, rfl⟩
    · rcases hab.2 with (hh | hh) | (hh | hh)
      · rw [← hh]; exact (k1 a).symm
      · rw [← hh]; exact (k2 a).symm
      · rw [← hh]; exact k1 b
      · rw [← hh]; exact k2 b
  · rintro ⟨i, b, rfl⟩
    have h1 : ∀ i, comp M (tf h i true) = comp M (tf h i₀ true) := by
      refine cyclic_ind hi rfl fun i h3 => ?_
      rw [← h3, ← comp_one M (tf h i true), tf_across, ← (tf_next h (cyclicNext i)).2]
      exact (P70.seam_component M _).symm
    cases b
    · rw [← (tf_next h i).2]; exact (P70.seam_component M _).trans (h1 i)
    · exact h1 i

/-- The two flags of a ring triangle have the side opposite to the ring point's far corner in common. -/
theorem tf_seam_side (h : IsCap M D g) {i₀ : Fin (k+0)} (hi : i₀.val = 0) (i : Fin (k+0)) :
    across M.1.val (if (tf h i₀ true).2 = false then 0 else 2) (tf h i true) = tf h i false := by
  have h1 := (tf_next h i).2
  unfold seam at h1
  rw [← h1]
  congr 1
  have h2 := tf_occ h hi i true
  by_cases h3 : (tf h i₀ true).2 = false
  · rw [ite_eq_left h3, ite_eq_left (h2.mpr h3)]
  · rw [ite_eq_right h3, ite_eq_right (mt h2.mp h3)]

/-- **The capped disk exists**, in both colourings. -/
theorem exists_cap (hk : 0 < k) (D : Disk k) (β : Bool) : ∃ (j : ℕ) (M : ST1.F (ST4.size j))
    (g : TutteSide (representative M) ≃ RingDart D pointDisk) (t : Flag (ST4.size j)),
    IsCap (representative M) D g ∧ t.2 = β ∧ ∃ i : Fin (k+0), i.val = 0 ∧ g (.inl t) = .inr (i, true) := by
  obtain ⟨al, ph, c, hal, hph, hc, hS⟩ := glue_sphere (show 0 < k + 0 from hk) (capWord k) D pointDisk
  let i₀ : Fin (k+0) := ⟨0, hk⟩
  have hal' : (al : RingDart D pointDisk → _) = ringFlip D pointDisk := funext hal
  have hph' : (ph : RingDart D pointDisk → _) = ringNext (capWord k) D pointDisk := funext hph
  have h0 := hS (.inr (i₀, true)) trivial (hc _ _)
  let r : RingDart D pointDisk := if β then al (.inr (i₀, true)) else .inr (i₀, true)
  have hr : ASphere al ph (ringCrossed D pointDisk) r (fun x => β ^^ c x) := by
    refine ⟨h0.invol, h0.ne, h0.conn, h0.euler, h0.col.xor β, h0.tri, ?_, ?_⟩
    · cases β
      · simpa [r] using h0.root_true
      · simpa [r] using h0.root_false
    · cases β
      · simpa [r] using h0.root_false
      · simpa [r, h0.invol] using h0.root_true
  obtain ⟨T, f, hf, hfr⟩ := realize_sphere hr
  rw [hal', hph'] at hf
  have hv := (sphere_counts (show 0 < k + 0 from hk) hf).1
  have hv0 : diskVolume pointDisk = 0 := rfl
  have hpar := P73.disk_volume_parity D
  rw [hv0] at hv
  let j := sphereVolume T / 2 - 1
  have hT : sphereVolume T = 2 * (ST4.size j : ℕ) := by
    change _ = 2 * (sphereVolume T / 2 - 1 + 1)
    omega
  obtain ⟨e, he⟩ := P70.U3_tutte_of.1 (ST4.size j)
  obtain ⟨N, hN⟩ : ∃ N, (e N).val = T := ⟨e.symm ⟨T, hT⟩, by rw [Equiv.apply_symm_apply]⟩
  have hrel := (he N).1
  rw [hN] at hrel
  obtain ⟨f', hf', hr'⟩ := relation_iso hrel
  let g : TutteSide (representative N) ≃ RingDart D pointDisk := f'.symm.trans f
  have hg : IsCap (representative N) D g := hf'.symm.trans hf
  have hgr : g (.inl (root _, false)) = r := by
    change f (f'.symm _) = r
    rw [← hr', Equiv.symm_apply_apply, hfr]
  cases β
  · exact ⟨j, N, g, _, hg, rfl, i₀, rfl, hgr⟩
  · refine ⟨j, N, g, across (representative N).1.val 1 (root _, false), hg, ?_, i₀, rfl, ?_⟩
    · rw [P70.across_bit]; rfl
    · have := hg.flip (.inl (root _, false))
      rw [hgr, ← hal] at this
      refine this.trans ?_
      simp only [r, if_true]
      exact h0.invol _

#print axioms exists_cap
end CriticalFK.P481
