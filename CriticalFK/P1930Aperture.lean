import CriticalFK.I01DefsActual10Ordinary

/-! P1930: what the aperture of a followed label says, to the past and to the future. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01

theorem past_facts {T : SegmentTrace} {H : ℤ} {u : ℕ} (h : (T.aperture H true u).kind = .positive) :
    (T.aperture H true u).step + 1 ≤ u ∧ u ≤ T.steps.length ∧ ¬ T.Inside H (T.aperture H true u).step ∧
      ∀ v, (T.aperture H true u).step < v → v ≤ u → T.Inside H v := by
  unfold SegmentTrace.aperture at h ⊢
  by_cases h0 : ¬ T.Inside H u ∨ T.steps.length < u
  · rw [ite_eq_left h0] at h; cases h
  simp only [h0, ite_false, ite_true] at h ⊢
  split_ifs at h ⊢ with h1
  dsimp only
  push Not at h0
  have h2 := Finset.max'_mem _ h1
  simp only [Finset.mem_filter, Finset.mem_range] at h2
  refine ⟨h2.1, h0.2, h2.2, fun v h3 h4 => ?_⟩
  rcases h4.lt_or_eq with h5 | rfl
  · by_contra h6
    exact absurd (Finset.le_max' _ v (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨h5, h6⟩)) (not_le.2 h3)
  · exact h0.1

theorem future_facts {T : SegmentTrace} {H : ℤ} {u : ℕ}
    (h : (T.aperture H false u).kind = .negative ∨ (T.aperture H false u).kind = .survivor) :
    u ≤ (T.aperture H false u).step ∧ (T.aperture H false u).step ≤ T.steps.length ∧
      (∀ v, u ≤ v → v ≤ (T.aperture H false u).step → T.Inside H v) ∧
      ((T.aperture H false u).kind = .survivor → (T.aperture H false u).step = T.steps.length) ∧
      ((T.aperture H false u).step < T.steps.length → ¬ T.Inside H ((T.aperture H false u).step + 1)) := by
  unfold SegmentTrace.aperture at h ⊢
  by_cases h0 : ¬ T.Inside H u ∨ T.steps.length < u
  · rw [ite_eq_left h0] at h; rcases h with h | h <;> cases h
  simp only [h0, ite_false, Bool.false_eq_true] at h ⊢
  push Not at h0
  split_ifs at h ⊢ with h1
  · dsimp only
    have h2 := Finset.min'_mem _ h1
    simp only [Finset.mem_filter, Finset.mem_Ioc] at h2
    have hm : ∀ v, (u < v ∧ v ≤ T.steps.length) ∧ ¬ T.Inside H v →
        Finset.min' ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v) h1 ≤ v :=
      fun v hv => Finset.min'_le _ v (by simpa only [Finset.mem_filter, Finset.mem_Ioc] using hv)
    generalize Finset.min' _ h1 = m at h2 hm
    refine ⟨by omega, by omega, fun v h3 h4 => ?_, by simp, fun _ => by rw [Nat.sub_add_cancel (by omega)]; exact h2.2⟩
    rcases h3.lt_or_eq with h5 | rfl
    · by_contra h6
      have := hm v ⟨⟨h5, by omega⟩, h6⟩
      omega
    · exact h0.1
  · dsimp only
    refine ⟨h0.2, le_rfl, fun v h3 h4 => ?_, fun _ => rfl, fun h => absurd h (lt_irrefl _)⟩
    rcases h3.lt_or_eq with h5 | rfl
    · by_contra h6
      exact h1 ⟨v, by simp only [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨h5, h4⟩, h6⟩⟩
    · exact h0.1

end CriticalFK.P1930
