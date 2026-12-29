import CriticalFK.P469Clock

/-! Counting raw births through an independently supplied path of nested
lengths. The times in `q` need not be the recovered times of the offspring.
Thus the count comparison does not assume the clock it identifies. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

lemma enum_window_bij (v : CornerPath) (t : ℝ≥0) (b ε : ℝ) :
    BijOn (fun n => (jumpEnumeration v n).getD (0, .left))
      {n | n ∈ enumBefore v t ∧ b * enumJump v n ∈ Ioc ε (2 * ε)}
      {j | IsJump v j ∧ j.1 ≤ t ∧ b * sideJump v j.2 j.1 ∈ Ioc ε (2 * ε)} := by
  have he := P142.isJumpEnumeration.2 v
  refine ⟨?_, ?_, ?_⟩
  · rintro n ⟨⟨j, hn, ht⟩, hs⟩
    simp only [hn, Option.getD_some]
    exact ⟨(he.1 j).2 ⟨n, hn⟩, ht, by simpa [enumJump, hn] using hs⟩
  · rintro n ⟨⟨j, hn, -⟩, -⟩ m ⟨⟨k, hm, -⟩, -⟩ h
    simp only [hn, hm, Option.getD_some] at h
    subst k
    exact he.2 n m j hn hm
  · rintro j ⟨hj, ht, hs⟩
    obtain ⟨n, hn⟩ := (he.1 j).1 hj
    exact ⟨n, ⟨⟨j, hn, ht⟩, by simpa [enumJump, hn] using hs⟩,
      by simp only [hn, Option.getD_some]⟩

/-- Exact equality of the finite-window counts. The geometric work is
explicit in the three hypotheses: identified births, uniqueness, and
exhaustion of jumps. -/
theorem raw_count_eq {D : Type} {c : S05.Offspring D} {v : CornerPath}
    {q : ℕ → ℝ≥0 × Side} {s t : ℝ≥0} {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε)
    (hforward : ∀ n ch, c n = some ch → IsJump v (q n) ∧
      ch.perimeter = b * |sideJump v (q n).2 (q n).1| ∧
      (ch.positive = true ↔ 0 < sideJump v (q n).2 (q n).1) ∧
      (ch.time ∈ Ioc 0 s ↔ (q n).1 ≤ t))
    (hunique : ∀ n m ch ch', c n = some ch → c m = some ch' → q n = q m → n = m)
    (hcover : ∀ j, IsJump v j → j.1 ≤ t → ∃ n ch, c n = some ch ∧ q n = j) :
    S05.positiveCount c 0 s ε = P230.cnt (fun n => b * enumJump v n) (enumBefore v t) ε := by
  let A : Set ℕ := {n | ∃ ch, c n = some ch ∧ ch.positive = true ∧
    S05.InWindow 0 s ε (2 * ε) ch}
  let B : Set (ℝ≥0 × Side) := {j | IsJump v j ∧ j.1 ≤ t ∧
    b * sideJump v j.2 j.1 ∈ Ioc ε (2 * ε)}
  have hbij : BijOn q A B := by
    refine ⟨?_, ?_, ?_⟩
    · rintro n ⟨ch, hc, hp, ht, hs⟩
      obtain ⟨hj, hl, hsign, hord⟩ := hforward n ch hc
      refine ⟨hj, hord.1 ht, ?_⟩
      rwa [hl, abs_of_pos (hsign.1 hp)] at hs
    · rintro n ⟨ch, hc, -⟩ m ⟨ch', hc', -⟩ h
      exact hunique n m ch ch' hc hc' h
    · rintro j ⟨hj, ht, hs⟩
      obtain ⟨n, ch, hc, he⟩ := hcover j hj ht
      obtain ⟨-, hl, hsign, hord⟩ := hforward n ch hc
      have hp : 0 < sideJump v j.2 j.1 := (mul_pos_iff_of_pos_left hb).1 (hε.trans hs.1)
      refine ⟨n, ⟨ch, hc, hsign.2 (he ▸ hp), hord.2 (he ▸ ht), ?_⟩, he⟩
      simpa only [hl, he, abs_of_pos hp] using hs
  exact congrArg Nat.cast (hbij.ncard_eq.trans (enum_window_bij v t b ε).ncard_eq.symm)

/-- The all-threshold Cauchy law identifies the raw clock at a given raw
time. All input correspondences use the independent path `v`, not the
offspring's recovered clock. -/
theorem raw_recovered_eq {D : Type} {c : S05.Offspring D} {v : CornerPath}
    {q : ℕ → ℝ≥0 × Side} {s t : ℝ≥0} {b : ℝ}
    (hb : 0 < b) (ht : (t : ℝ≥0∞) < v.1)
    (hC : ∀ a, P229.SideClock (sidePath v a) t)
    (hforward : ∀ n ch, c n = some ch → IsJump v (q n) ∧
      ch.perimeter = b * |sideJump v (q n).2 (q n).1| ∧
      (ch.positive = true ↔ 0 < sideJump v (q n).2 (q n).1) ∧
      (ch.time ∈ Ioc 0 s ↔ (q n).1 ≤ t))
    (hunique : ∀ n m ch ch', c n = some ch → c m = some ch' → q n = q m → n = m)
    (hcover : ∀ j, IsJump v j → j.1 ≤ t → ∃ n ch, c n = some ch ∧ q n = j) :
    S05.recoveredClock 2 c 0 s = b * t := by
  have he : S05.recoveredClock 2 c 0 s =
      P230.recov (fun n => b * enumJump v n) (enumBefore v t) := by
    unfold S05.recoveredClock P230.recov
    congr 1
    funext n
    rw [raw_count_eq hb (by positivity) hforward hunique hcover]
  rw [he]
  exact enum_recovered_scaled ht hC hb

end CriticalFK.P469

#print axioms CriticalFK.P469.raw_count_eq
#print axioms CriticalFK.P469.raw_recovered_eq
