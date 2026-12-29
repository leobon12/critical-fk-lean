import CriticalFK.P1765Raw
import CriticalFK.P1734Halt

/-! P1765: two rooted disks with the same profile (a bridge at one place, or a ring of degree 1) allow the same steps. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 I01 S08 S48 P490 P659 F14 P1734

theorem word_one (s : Side) (r : ℕ) : runWord s [r] = runWord .left [r] := by cases s <;> rfl

theorem prof_bridge {F : Filling} {i : ℕ} (h : F ∈ Prof (some i)) : ∃ A B, Dec F (.inl i) A B := by
  obtain ⟨C, E, h1, h2, e, he⟩ := h
  exact ⟨⟨C, fun a => e (.inl (.inl a))⟩, ⟨E, fun a => e (.inl (.inr a))⟩, h1, h2, e, he, fun _ => rfl, fun _ => rfl⟩

theorem prof_ring {F : Filling} (h : F ∈ Prof none) (s : Side) : ∃ r A B, Raw F (.face s [r]) A B := by
  obtain ⟨C, E, h1, h2⟩ := h
  rw [← word_one s] at h2
  obtain ⟨e, he⟩ := h2
  refine ⟨C.1, ⟨C, fun a => e (.inl (.inl (.inl a)))⟩, ⟨E, fun a => e (.inl (.inl (.inr a)))⟩, by simp, by simp, ?_, e, he,
    fun _ => rfl, fun _ => rfl⟩
  simp only [List.length_singleton]; omega

/-- A step of F' gives a step of F: the same one at a bridge, a ring of degree 1 with the same side at such a ring. -/
theorem prof_back {F F' : Filling} {τ : Option ℕ} (h2 : 2 ≤ F.1) (per : F'.1 = F.1) (hF : F ∈ Prof τ) (hF' : F' ∈ Prof τ)
    {a : Step} {C' R' : Piece F'} (h : Raw F' a C' R') : ∃ a₁ C R, Raw F a₁ C R ∧
      ((a₁ = a ∧ ∃ s j, a = .bridge s j) ∨ (τ = none ∧ ∃ s r r', a = .face s [r'] ∧ a₁ = .face s [r])) := by
  have h2' : 2 ≤ F'.1 := by omega
  cases τ with
  | some i =>
    obtain ⟨A, B, hD⟩ := prof_bridge hF
    obtain ⟨A', B', hD'⟩ := prof_bridge hF'
    have hb : ∃ s j, a = .bridge s j := by
      rcases a with ⟨s, j⟩ | ⟨s, runs⟩
      · exact ⟨s, j, rfl⟩
      · have := dec_shape (by omega) hD' (ring_dec h2' h)
        cases this
    rcases raw_dec h2' h with ⟨sh, h3, h4⟩ | ⟨sh, h3, h4⟩ <;> obtain rfl := dec_shape (by omega) hD' h3
    · exact ⟨a, _, _, h4 F per.symm _ _ hD, .inl ⟨rfl, hb⟩⟩
    · exact ⟨a, _, _, h4 F per.symm _ _ hD, .inl ⟨rfl, hb⟩⟩
  | none =>
    obtain ⟨r', A', B', hR'⟩ := prof_ring hF' .left
    have hD' := ring_dec h2' hR'
    rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
    · obtain ⟨hj, hp, e, he, hC, hR⟩ := h
      have := dec_shape (sh' := .inl j) (by omega) hD' ⟨hj, hp, e, he, hC, hR⟩
      cases this
    · obtain ⟨hj, hp, e, he, hC, hR⟩ := h
      have := dec_shape (sh' := .inl R'.filling.1) (by omega) hD' ⟨rfl, hp, e, he, hR, hC⟩
      cases this
    · have h5 := Sum.inr.inj (dec_shape (by omega) hD' (ring_dec h2' h))
      have h6 := run_true s runs
      rw [← h5, run_true] at h6
      obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 h6.symm
      obtain ⟨r₁, A, B, hR⟩ := prof_ring hF s
      exact ⟨_, _, _, hR, .inr ⟨rfl, s, r₁, r, rfl, rfl⟩⟩

theorem length_one (b : SideLengths) (s : Side) (r r' : ℕ) : lengthStep b (.face s [r]) = lengthStep b (.face s [r']) := rfl

end CriticalFK.P1765
