import CriticalFK.P480Attach
import CriticalFK.P651Finite
import CriticalFK.I01DefsActual10Ordinary

/-! P2065: one step of the peeling (`S48.Attach` with `S08.lengthStep`) is one step of the targeted exploration (`I01.TargetSplit` with
`I01.slotDestination`); the target is the slot behind the left side. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P2065
open I01 S03 S48 F14 P480

theorem iso_iff {D : S08.Filling} (hD : 0 < D.1) {α : Type} (flip next : α → α) (crossed : α → Prop) (root : α) :
    DiskIsomorphism D.2 flip next crossed root ↔ ∃ e, IsJoin D flip next crossed root e := by
  constructor
  · rintro ⟨e, h1, h2, h3, h4, h5⟩
    refine ⟨e.symm, fun a => ?_, fun a => ?_, fun a => ?_, fun i hi => ?_⟩
    · rw [Equiv.symm_apply_eq, h1, e.apply_symm_apply]
    · rw [Equiv.symm_apply_eq, h2, e.apply_symm_apply]
    · rw [h3, e.apply_symm_apply]
    · have := h5 i hi
      cases h : boundaryDart D.2 i with
      | none => rw [h] at this; cases this
      | some a =>
        rw [h] at this
        rw [← Option.some.inj this, e.symm_apply_apply]
  · rintro ⟨e, h1, h2, h3, h4⟩
    have h5 : ∀ i < D.1, (boundaryDart D.2 i).map e.symm = some (next^[i] root) := fun i hi => by
      rw [h4 i hi, Option.map_some, e.symm_apply_apply]
    refine ⟨e.symm, fun a => ?_, fun a => ?_, fun a => ?_, h5 0 hD, h5⟩
    · rw [Equiv.symm_apply_eq, h1, e.apply_symm_apply]
    · rw [Equiv.symm_apply_eq, h2, e.apply_symm_apply]
    · rw [h3, e.apply_symm_apply]

theorem bridge_iff {D C E : S08.Filling} (h : D.1 = C.1 + E.1 + 2) : BridgeAssembly C.2 E.2 (h ▸ D.2) ↔ BrJ D C E := by
  obtain ⟨p, D⟩ := D
  dsimp only at h
  subst h
  exact iso_iff (D := ⟨_, D⟩) (Nat.succ_pos _) _ _ _ _

theorem rer_refl (E : S08.Filling) : Rer 0 E E := ⟨Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun m hm => by
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hm]; simp⟩

theorem rer_zero {E E₀ : S08.Filling} (h : Rer 0 E E₀) : E = E₀ := by
  obtain ⟨q, E⟩ := E; obtain ⟨p, E₀⟩ := E₀
  obtain rfl : q = p := h.per
  have h1 : Rer 0 (⟨q, E₀⟩ : S08.Filling) ⟨q, E₀⟩ := rer_refl _
  exact h.left_unique h1

/-- The side of a coin. -/
def sd (b : Bool) : Side := if b then .right else .left

theorem dest_of {b c : S08.SideLengths} {g : Step} (hc : S08.lengthStep b g = some c) {p : ℕ} (hp : p = b.perimeter) :
    slotDestination p (b.left + 1) [g] = some (1, c.left + 1) := by
  obtain ⟨l, r⟩ := b
  replace hp : p = l + r + 2 := hp
  rcases g with ⟨_ | _, j⟩ | ⟨_ | _, runs⟩ <;>
    simp only [S08.lengthStep] at hc <;> split_ifs at hc with h <;> cases hc <;>
    simp only [S08.SideLengths.set, S08.SideLengths.get] at h ⊢ <;> simp only [slotDestination]
  · rw [ite_eq_right (by omega), show l + 1 - (j + 2) = (l - j - 2) + 1 by omega]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  · rw [show l + 1 + runs.length - 2 = (l + runs.length - 2) + 1 by omega]; rfl
  · rw [Nat.mod_eq_of_lt (by omega)]; rfl

theorem split_of {T C N : S08.Filling} {b c : S08.SideLengths} {g : Step} {s : Bool} (hT : T.1 = b.perimeter) (h : FAttach T g C N)
    (hs : Fits (sd s) g) (hc : S08.lengthStep b g = some c) :
    TargetSplit T s (b.left + 1) g C N ∧ slotDestination T.1 (b.left + 1) [g] = some (1, c.left + 1) := by
  refine ⟨?_, dest_of hc hT⟩
  have hp := step_perimeter hc
  have hb : b.perimeter = b.get .left + b.get .right + 2 := rfl
  have hl : b.get .left = b.left := rfl
  rcases g with ⟨_ | _, j⟩ | ⟨t, runs⟩ <;> dsimp only at hp
  · obtain ⟨h1, E₀, h2, h3, h4⟩ := (fatt_left T C N j).mp h
    obtain rfl := rer_zero h2
    exact ⟨h3.symm, (bridge_iff _).2 h4, by rw [h1], by omega, by omega⟩
  · obtain ⟨h1, ⟨q, E₀⟩, h2, h3, h4⟩ := (fatt_right T C N j).mp h
    obtain rfl : N.1 = q := h2.per
    exact ⟨E₀, h3.symm, (bridge_iff (C := ⟨N.1, E₀⟩) _).2 h4, (P651.isReroot_iff _ _).2 h2, by rw [h1], by omega, by dsimp only at h3; omega⟩
  · obtain ⟨h0, h1, ⟨q, E₀⟩, h2, h3, h4⟩ := (fatt_face T C N t runs).mp h
    obtain rfl : N.1 = q := h2.per
    exact ⟨hs, by omega, by omega, E₀, ⟨h0, h1.symm, h3, (iso_iff (by omega) _ _ _ _).2 h4⟩, (P651.isReroot_iff _ _).2 (by
      cases t <;> exact h2)⟩

theorem attach_of {T C N : S08.Filling} {b : S08.SideLengths} {g : Step} {s : Bool} {y : ℕ} (hT : T.1 = b.perimeter)
    (h : TargetSplit T s (b.left + 1) g C N) (hy : slotDestination T.1 (b.left + 1) [g] = some (1, y)) :
    FAttach T g C N ∧ Fits (sd s) g ∧ ∃ c, S08.lengthStep b g = some c := by
  obtain ⟨l, r⟩ := b
  rw [S08.SideLengths.perimeter] at hT
  dsimp only at hT h hy
  rcases g with ⟨_ | _, j⟩ | ⟨t, runs⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain rfl : j = C.1 := by cases h3; rfl
    refine ⟨(fatt_left _ _ _ _).2 ⟨rfl, N, ?_, h1.symm, (bridge_iff _).1 h2⟩, trivial, ⟨_, ite_eq_left ?_⟩⟩
    · exact rer_refl N
    · dsimp only [S08.SideLengths.get]
      by_contra hc
      obtain rfl : l = C.1 + 1 := by omega
      simp [slotDestination] at hy
  · obtain ⟨E₀, h1, h2, h3, h4, h5, h6⟩ := h
    obtain rfl : j = C.1 := by cases h4; rfl
    refine ⟨(fatt_right _ _ _ _).2 ⟨rfl, ⟨N.1, E₀⟩, (P651.isReroot_iff _ _).1 h3, h1.symm, (bridge_iff (C := ⟨N.1, E₀⟩) _).1 h2⟩, trivial, ⟨_, ite_eq_left ?_⟩⟩
    dsimp only [S08.SideLengths.get]
    by_contra hc
    have h7 : N.1 = l + 1 := by omega
    simp only [slotDestination] at hy
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show T.1 - (C.1 + 2) = l + 1 by omega, Nat.mod_self] at hy
    simp [slotDestination] at hy
  · obtain ⟨h1, h2, h3, E₀, ⟨h4, h5, h6, h7⟩, h8⟩ := h
    refine ⟨(fatt_face _ _ _ _ _).2 ⟨h4, h5.symm, ⟨N.1, E₀⟩, ?_, h6, (iso_iff (by omega) _ _ _ _).1 h7⟩, h1, ⟨_, ite_eq_left ⟨h4, ?_⟩⟩⟩
    · have := (P651.isReroot_iff _ _).1 h8
      cases t <;> exact this
    · by_contra hc
      cases t <;> simp only [S08.SideLengths.get] at hc <;> simp only [slotDestination] at hy
      · rw [show l + 1 + runs.length - 2 = 0 by omega] at hy; simp [slotDestination] at hy
      · rw [show T.1 + runs.length - 2 = l + 1 by omega, Nat.mod_self] at hy; simp [slotDestination] at hy

end CriticalFK.P2065
