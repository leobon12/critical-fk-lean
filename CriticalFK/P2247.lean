import CriticalFK.P2247Base
import CriticalFK.P2052Plan

/-! P2247: **`P2052.Gap4`**: if all slots near Z₁ are filled alike, then every place near Z₁ has the same neighbours. The seam: `P2046.flag_half`; the crossed side: `crossed_same`; the base: `base_same`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 S03 P1856 P2051 P2052
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ}

/-- The other half of a place. -/
theorem half (R : Scene) {a : Spot} {v : Fl R} (h : R.flag a = some v) : R.flag (a.1,a.2.1,!a.2.2) = some (S03.seam R.map v) := by
  have e1 := P2046.flag_half R a.1 a.2.1 a.2.2
  have e2 := P2046.flag_half R a.1 a.2.1 (!a.2.2)
  rw [show (a.1,a.2.1,a.2.2) = a from rfl, h] at e1
  cases h0 : R.flag (a.1,a.2.1,false) with
  | none => rw [h0] at e1; simp at e1
  | some w =>
    rw [h0] at e1 e2
    rw [e2]
    cases hb : a.2.2
    · simp [hb] at e1 ⊢; rw [e1]
    · simp [hb] at e1 ⊢; rw [e1, P70.seam_involutive R.map w]

/-- **One common neighbour over every side.** -/
theorem neighbour (hη : 0 ≤ η) (P : Pair S S' η Z N) (hC : Closed S Z) {Z₁ : Set ℂ} (hZ : ∀ x, ∀ z ∈ IGBlueprint.pt '' Z₁, dist x z ≤ 40 * η → x ∈ IGBlueprint.pt '' Z)
    (hS : ∀ k y n a, (Fill S k y n a ∨ Fill S' k y n a) → (∃ x ∈ S.spot a, ∃ z ∈ IGBlueprint.pt '' Z₁, dist x z ≤ 20 * η) → Same S S' k y n)
    {a : Spot} {t : Fl S} (ha : S.flag a = some t) {x z} (hx : x ∈ S.tile t) (hz : z ∈ IGBlueprint.pt '' Z₁) (hd : dist x z ≤ 2 * η) (i : Fin 3) : ∃ c, To S a i c ∧ To S' a i c := by
  have T := P.twins
  obtain ⟨q, q1, q2⟩ := tile_across S t i
  have q3 : dist q z ≤ 3 * η := by linarith [dist_triangle q x z, T.fine t q q1 x hx]
  obtain ⟨c, hc⟩ := T.cover.seen Z T.covers _ ⟨q, q2, hZ q z hz (by linarith)⟩
  refine ⟨c, ⟨t, ha, hc⟩, ?_⟩
  by_cases h1 : i = 1
  · subst h1; exact crossed_same P hC ⟨t, ha, hc⟩
  by_cases h2 : i = side S t
  · subst h2
    refine base_same P hC ha hc ⟨x, hx, hZ x z hz (by linarith)⟩ (fun k y n h => hS k y n a (.inl ⟨t, ha, h⟩) ⟨x, by rwa [spot_eq ha], z, hz, by linarith⟩)
      fun k y n h => hS k y n c (.inl ⟨_, hc, h⟩) ⟨q, by rwa [spot_eq hc], z, hz, by linarith⟩
  · obtain ⟨t', ha', -, h3⟩ := T.shape a ha
    refine ⟨t', ha', ?_⟩
    rw [P2129.other_seam t h1 h2] at hc
    rw [P2129.other_seam t' h1 (h3 ▸ h2), ← half S' ha']
    exact (T.same _ _).1 (hc.trans (half S ha).symm)

/-- **From slots to contacts.** -/
theorem fromSlots_of (hη : 0 ≤ η) (P : Pair S S' η Z N) (hC : Closed S Z) : FromSlots S S' η Z := by
  intro Z₁ hZ hS a hnear
  have T := P.twins
  refine ⟨T.isSome a, fun c => ⟨T.isSome c, T.same a c, fun i => ?_⟩⟩
  cases ha : S.flag a with
  | none =>
    have ha' : S'.flag a = none := by have := T.isSome a; rw [ha] at this; simpa using this.symm
    have h1 := T.same a c
    rw [ha, ha'] at h1
    rw [ha']; exact h1
  | some t =>
    obtain ⟨t', ha', -⟩ := T.shape a ha
    obtain ⟨x, hx, z, hz, hd⟩ : ∃ x ∈ S.tile t, ∃ z ∈ IGBlueprint.pt '' Z₁, dist x z ≤ 2 * η := by
      rcases hnear with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
      · exact ⟨x, by rwa [spot_eq ha] at h1, x, h2, by rw [dist_self]; linarith⟩
      · rw [spot_eq ha'] at h1
        obtain ⟨y, hy⟩ := tile_nonempty S t
        exact ⟨y, hy, x, h2, T.drawn.close a t t' ha ha' (.inr ⟨x, h1, hZ x x h2 (by rw [dist_self]; linarith)⟩) y hy x h1⟩
    obtain ⟨c₀, ⟨t₁, h1, h2⟩, t₁', h1', h2'⟩ := neighbour hη P hC hZ hS ha hx hz hd i
    obtain rfl := Option.some.inj (ha.symm.trans h1)
    obtain rfl := Option.some.inj (ha'.symm.trans h1')
    rw [ha', Option.map_some, Option.map_some, ← h2, ← h2']
    exact T.same c₀ c

theorem Gap4_of : CriticalFK.P2052.Gap4 := fun _ _ _ _ _ _ hη P hC _ => fromSlots_of hη P hC
end CriticalFK.P2247
#print axioms CriticalFK.P2247.Gap4_of
