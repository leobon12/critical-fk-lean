import CriticalFK.P1504Slots
import CriticalFK.P1502Record

/-! The view of the sample whose lost disk is explored from a slot near the label, and its record. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1504
open CriticalFK.I01 CriticalFK.P578 CriticalFK.P1502

/-- The charge of a sample whose lost disk `J` is explored from `s'`; the label has slot `y`. -/
def lostCharge (s y s' : ℕ) (J : S08.Filling) (T' : SegmentTrace) (tail : List S08.RawMove) :
    Charge :=
  ⟨⟨.negative, s⟩, y, initialPolygons J, ⟨[],J,s',T'⟩, tail, y⟩

theorem near_bounds {e : PassageCase} {d : ℕ} (he : e.Valid d) {P : ℝ} (hP : 1 ≤ P) :
    (e.regime.v : ℝ) * P ≤ seamNear e P ∧ (seamNear e P : ℝ) ≤ (e.regime.v : ℝ) * P + 1 ∧
    0 < (sourceWidth e : ℝ) * P ∧
    (sourceWidth e : ℝ) * P = ((e.regime.v : ℝ) * P / 10 - (e.regime.inset : ℝ) * P) / 100 := by
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have e2 : (sourceWidth e : ℝ) * P =
      ((e.regime.v : ℝ) * P / 10 - (e.regime.inset : ℝ) * P) / 100 := by
    simp [sourceWidth]; ring
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le, by rw [e2]; linarith, e2⟩

section Sample
variable {e : PassageCase} {d : ℕ} {r P : ℝ} {R : PassageRecord} {y : TargetedSample}
  {s j : ℕ} {J : S08.Filling} {z₀ : ℤ}

theorem aperture_view (he : e.Valid d) (hk : e.kind = .negative) (hP : 1 ≤ P)
    (F : Facts e r P R y.trace y.base s j J z₀) :
    y.aperture e r = ⟨.negative, s⟩ ∧ y.offspring e r = J := by
  have hf : e.half.forward = true := he.2.2.2.2.2 hk
  have h1 : y.aperture e r = ⟨.negative, s⟩ := by
    unfold TargetedSample.aperture
    simp only [hk, reduceCtorEq, ite_false, hf, ite_true, Bool.not_true]
    exact F.aperture he hP
  exact ⟨h1, by unfold TargetedSample.offspring; rw [h1]; exact F.filling⟩

theorem view_eq (he : e.Valid d) (hk : e.kind = .negative) (hP : 1 ≤ P)
    (F : Facts e r P R y.trace y.base s j J z₀) (hJ : J.1 = j) (hsJ : y.source < J.1) {E : S03.Disk J.1}
    (hE : reroot J.2 y.source = some E) :
    targetedView e r y = ⟨y.trace, y.base, ⟨.negative, s⟩,
      some (lostCharge s (lossSlot e r R z₀ j).toNat y.source J
        (targetedTrace ⟨J.1,E⟩ y.innerTarget y.innerCoins) y.tail)⟩ := by
  obtain ⟨h1,h2⟩ := aperture_view he hk hP F
  obtain ⟨b1,b2⟩ := F.slot_bounds he hP
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have c1 : 0 < lossSlot e r R z₀ j := by
    have : (0 : ℝ) < lossSlot e r R z₀ j := by linarith
    exact_mod_cast this
  have c2 : lossSlot e r R z₀ j < j := by
    have : (lossSlot e r R z₀ j : ℝ) < (j : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have h3 := F.slot 0 (by omega) (by omega)
  rw [add_zero, sub_zero] at h3
  have hJ0 : ¬ J.1 ≤ y.source := not_le.2 hsJ
  unfold targetedView
  rw [h1, h2]
  simp [h3, hE, hJ0, lostCharge]

/-- Distance along the lost disk from the source to an anchor. -/
theorem anchor_eq (he : e.Valid d) (hP : 1 ≤ P) (hv : 1 ≤ (e.regime.v : ℝ) * P)
    (F : Facts e r P R y.trace y.base s j J z₀) (hJ : J.1 = j) {s' : ℕ} {T' : SegmentTrace}
    {tail : List S08.RawMove}
    (hs : |((s' : ℤ) - lossSlot e r R z₀ j : ℝ)| ≤ (sourceWidth e : ℝ) * P) :
    ((lostCharge s (lossSlot e r R z₀ j).toNat s' J T' tail).anchorDistance y.trace
      (y.trace.label y.base e.half.coordinate + -(seamNear e P : ℤ)) true : ℤ) =
        lossSlot e r R z₀ j + seamNear e P - s' ∧
    ((lostCharge s (lossSlot e r R z₀ j).toNat s' J T' tail).anchorDistance y.trace
      (y.trace.label y.base e.half.coordinate + (seamNear e P : ℤ)) false : ℤ) =
        s' - lossSlot e r R z₀ j + seamNear e P := by
  obtain ⟨b1,b2⟩ := F.slot_bounds he hP
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  obtain ⟨n1,n2,n3,n4⟩ := near_bounds he hP
  have hs' := abs_le.1 hs
  have hl := F.loss
  push_cast at hs'
  generalize hY : lossSlot e r R z₀ j = Y at *
  generalize hN : seamNear e P = N at *
  have i1 : (N : ℤ) < Y := by
    have : (N : ℝ) < Y := by linarith
    exact_mod_cast this
  have i2 : Y + N < j := by
    have : (Y : ℝ) + N < j := by linarith
    exact_mod_cast this
  have i3 : (s' : ℤ) < Y + N := by
    have : (s' : ℝ) < Y + N := by linarith [hs'.2]
    exact_mod_cast this
  have i4 : Y - N < s' := by
    have : (Y : ℝ) - N < s' := by linarith [hs'.1]
    exact_mod_cast this
  have i5 : 2 * (N : ℤ) < j := by
    have : 2 * (N : ℝ) < j := by linarith
    exact_mod_cast this
  have h1 := F.slot (-(N : ℤ)) (by omega) (by omega)
  have h2 := F.slot (N : ℤ) (by omega) (by omega)
  rw [hY] at h1 h2
  have h1' : (Y - -(N : ℤ)).toNat < J.1 := by omega
  have h2' : (Y - (N : ℤ)).toNat < J.1 := by omega
  constructor
  · unfold Charge.anchorDistance lostCharge
    simp only [h1, initialPolygons, Option.bind_some, h1', ite_true]
    rw [show (Y - -(N : ℤ)).toNat + J.1 - s' = (Y + N - s').toNat + J.1 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · unfold Charge.anchorDistance lostCharge
    simp only [h2, initialPolygons, Option.bind_some, h2', ite_true, Bool.false_eq_true, ite_false]
    rw [show s' + J.1 - (Y - (N : ℤ)).toNat = (s' - Y + N).toNat + J.1 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The label lies close to the source. -/
theorem offset_small (he : e.Valid d) (hP : 1 ≤ P)
    (F : Facts e r P R y.trace y.base s j J z₀) (hJ : J.1 = j) {s' : ℕ} {T' : SegmentTrace}
    {tail : List S08.RawMove}
    (hs : |((s' : ℤ) - lossSlot e r R z₀ j : ℝ)| ≤ (sourceWidth e : ℝ) * P) :
    (|(lostCharge s (lossSlot e r R z₀ j).toNat s' J T' tail).offset| : ℝ) ≤
      (sourceWidth e : ℝ) * P := by
  obtain ⟨b1,b2⟩ := F.slot_bounds he hP
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  obtain ⟨n1,n2,n3,n4⟩ := near_bounds he hP
  have hs' := abs_le.1 hs
  have hl := F.loss
  push_cast at hs'
  generalize hY : lossSlot e r R z₀ j = Y at *
  have i1 : 0 < Y := by
    have : (0 : ℝ) < Y := by linarith
    exact_mod_cast this
  have i2 : Y < j := by
    have : (Y : ℝ) < (j : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have i3 : (s' : ℤ) < j := by
    have : (s' : ℝ) < j := by linarith [hs'.2]
    exact_mod_cast this
  have i4 : 2 * (Y - s') < j := by
    have : 2 * ((Y : ℝ) - s') < j := by linarith [hs'.1]
    exact_mod_cast this
  have i5 : 2 * (s' - Y) < j := by
    have : 2 * ((s' : ℝ) - Y) < j := by linarith [hs'.2]
    exact_mod_cast this
  have key : (lostCharge s Y.toNat s' J T' tail).offset = Y - s' := by
    have m1 : ∀ n : ℕ, n < J.1 → n % J.1 = n := fun n h => Nat.mod_eq_of_lt h
    unfold Charge.offset Charge.leftDepth Charge.rightDepth lostCharge
    dsimp only
    rcases lt_trichotomy Y s' with h | h | h
    · rw [m1 (Y.toNat + J.1 - s') (by omega),
        show s' + J.1 - Y.toNat = (s' - Y).toNat + J.1 by omega, Nat.add_mod_right,
        m1 _ (by omega)]
      split_ifs <;> omega
    · rw [show Y.toNat + J.1 - s' = J.1 by omega, show s' + J.1 - Y.toNat = J.1 by omega]
      simp; omega
    · rw [m1 (s' + J.1 - Y.toNat) (by omega),
        show Y.toNat + J.1 - s' = (Y - s').toNat + J.1 by omega, Nat.add_mod_right,
        m1 _ (by omega)]
      split_ifs <;> omega
  rw [key, abs_le]; push_cast
  constructor <;> linarith [hs'.1, hs'.2]

end Sample
end CriticalFK.P1504
