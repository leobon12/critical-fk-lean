import CriticalFK.F14Definitions
import Lean.Elab.Tactic.Omega

namespace CriticalFK.F14

theorem bridge_partition {L j h : ℕ} (hj : j + 2 ≤ L) (hh : h ≤ L) :
    h ≤ L - j - 2 ∨ h = L - j - 1 ∨ L - j ≤ h := by omega

theorem bridge_survival_iff {L R j : ℕ} (hj : j + 2 ≤ L)
    (o : Occurrence) :
    bridgeTrack L R j o ≠ none ↔ o.side = .right ∨ o.height < L - j := by
  rcases o with ⟨side, h⟩
  cases side with
  | right => simp [bridgeTrack]
  | left =>
    simp only [bridgeTrack, reduceCtorEq, false_or]
    split_ifs <;> simp_all <;> omega

theorem bridge_track_valid {L R j : ℕ} (hj : j + 2 ≤ L)
    {o o' : Occurrence} (ho : o.Valid L R)
    (ht : bridgeTrack L R j o = some o') :
    o'.Valid (L - j - 2) R := by
  rcases o with ⟨side, h⟩
  cases side with
  | right =>
    simp only [bridgeTrack, Option.some.injEq] at ht
    subst o'
    exact ho
  | left =>
    simp only [bridgeTrack] at ht
    split_ifs at ht with hkeep hswitch
    · cases Option.some.inj ht
      exact hkeep
    · cases Option.some.inj ht
      exact le_rfl

theorem bridge_switch {L R j : ℕ} (hj : j + 2 ≤ L) :
    bridgeTrack L R j ⟨.left, L - j - 1⟩ = some ⟨.right, R⟩ := by
  simp [bridgeTrack, show ¬ L - j - 1 ≤ L - j - 2 by omega]

theorem detached_cannot_survive {A B : Type*} (a : A) (b : B) :
    (Sum.inl a : BridgeVertices A B) ≠ Sum.inr b := by
  intro h
  cases h

end CriticalFK.F14
