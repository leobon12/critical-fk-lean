import CriticalFK.P187Jump

/-! The common-state comparison at every limiting copy, and across times. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

variable {U : Ultrafilter ℕ} {P : ℕ → ℝ} {b : ℕ → SideLengths}
  {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {D : Type} {β : S07.Branch D} {r : ℕ → OccurrenceReadout}

/-- The last state before the limiting time `t`. -/
lemma last_state (F : FR U P b r β H l) {i : ℕ → ℕ} {t : ℝ≥0} (hi : At U P H l i t false) :
    ∃ I, At U P H l I t false ∧ At U P H l (fun n => I n + 1) t true ∧ ∀ᶠ n in U, i n ≤ I n := by
  have ht := hi.pos rfl
  let J : ℕ → ℕ := fun n => ⌈(l n t) / Real.toNNReal (1 / F05.peelingTime (P n))⌉₊
  have hJ : ∀ n m, clock (l n) (P n) m < t ↔ m < J n := by
    intro n m
    simp only [J]
    rw [Nat.lt_ceil, lt_div_iff₀ (mesh_pos' (F.one n)), clock, OrderIso.symm_apply_lt]; rfl
  have hlt : ∀ᶠ n in U, clock (l n) (P n) (i n) < t := by
    rcases hi.2.2 with ⟨h, _⟩ | ⟨_, h⟩
    · cases h
    · exact h
  have hle : ∀ᶠ n in U, i n ≤ J n - 1 := hlt.mono fun n hn => by have := (hJ n _).1 hn; omega
  have hlt' : ∀ᶠ n in U, clock (l n) (P n) (J n - 1) < t := hlt.mono fun n hn =>
    (hJ n _).2 (by have := (hJ n _).1 hn; omega)
  have hlim : Tendsto (fun n => clock (l n) (P n) (J n - 1)) U (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hi.2.1 tendsto_const_nhds
      (hle.mono fun n hn => clock_mono hn) (hlt'.mono fun n hn => hn.le)
  refine ⟨fun n => J n - 1, ⟨hi.1, hlim, Or.inr ⟨rfl, hlt'⟩⟩,
    ⟨hi.1, next_time F hi.1 hlim, Or.inl ⟨rfl, ?_⟩⟩, hle⟩
  filter_upwards [hlt] with n hn
  have h1 := (hJ n _).1 hn
  exact not_lt.1 fun h => by have := (hJ n _).1 h; omega

/-- An occurrence inside the aperture of a negative jump, approached before the jump. -/
lemma same_drop (G : Hyp U P b r β H l) {i : ℕ → ℕ} {o o' : ℕ → F14.Occurrence}
    {t : ℝ≥0} {a a' : F14.Side} {h h' : ℝ} (L : Loc U P b r H l i o t false a h)
    (L' : Loc U P b r H l i o' t false a' h')
    (hv : ∀ᶠ n in U, (r n).vertex (i n) (o n) = (r n).vertex (i n) (o' n))
    (h1 : h < S07.sideLeft (S07.branchPath β) (cs a) t)
    (h2 : S07.sidePath (S07.branchPath β) (cs a) t ≤ h) :
    Bstate β (cs a) t false h = Bstate β (cs a') t false h' := by
  have F := G.F
  have hP : ∀ n, 0 < P n := fun n => zero_lt_one.trans (F.one n)
  obtain ⟨I, hI, hJ, hij⟩ := last_state F L.1
  have hkeep : ∀ᶠ n in U, ∀ m, i n ≤ m → m ≤ I n →
      ((o n).height : ℤ) ≤ ht (b n) (r n).word a m := by
    refine forall_between fun m hm => ?_
    obtain ⟨t₁, p₁, A1, B1⟩ := exists_at_le hI (hm.mono fun n hn => hn.2.1)
    have B0 := at_before L.1 A1 (hm.mono fun n hn => hn.1)
    obtain ⟨rfl, rfl⟩ : t₁ = t ∧ p₁ = false := by
      rcases B1 with B1 | ⟨rfl, B1⟩
      · rcases B0 with B0 | ⟨B0, _⟩
        · exact absurd (B0.trans B1) (lt_irrefl _)
        · exact absurd B1 (B0 ▸ lt_irrefl _)
      · refine ⟨rfl, ?_⟩
        by_contra h; have := B1 (by simpa using h); simp at this
    have hle : stateHeight (S07.branchPath β) (cs a) t₁ false ≤ h := by
      refine le_of_tendsto_of_tendsto (F.at_limit A1 a) L.2.2 ?_
      filter_upwards [hm] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast (not_le.1 hn.2.2).le) (hP n).le
    simp only [stateHeight, Bool.false_eq_true, ite_false] at hle
    exact absurd h1 (not_lt.2 hle)
  obtain ⟨H', e1, e2⟩ := exists_between hI.1
  refine same_later G L L' hv hI hij ?_ fun M M' hv => same_jump G hJ (h2.trans_lt h1) M M' hv
  filter_upwards [hkeep, hij, L.2.1, G.hal H' e2, hI.2.1.eventually (gt_mem_nhds e1)]
    with n h3 h4 h5 h6 h7
  exact ⟨o n, keep (G.hr n) h4 (h6 _ h7.le) (by rw [h5.2]; exact h3)⟩

/-- Two occurrences of one vertex at a common state. -/
theorem same_state (G : Hyp U P b r β H l) {i : ℕ → ℕ} {o o' : ℕ → F14.Occurrence}
    {t : ℝ≥0} {p : Bool} {a a' : F14.Side} {h h' : ℝ} (L : Loc U P b r H l i o t p a h)
    (L' : Loc U P b r H l i o' t p a' h')
    (hv : ∀ᶠ n in U, (r n).vertex (i n) (o n) = (r n).vertex (i n) (o' n)) :
    Bstate β (cs a) t p h = Bstate β (cs a') t p h' := by
  have half : ∀ {o o' a a' h h'}, Loc U P b r H l i o t p a h → Loc U P b r H l i o' t p a' h' →
      (∀ᶠ n in U, (r n).vertex (i n) (o n) = (r n).vertex (i n) (o' n)) →
      h < stateHeight (S07.branchPath β) (cs a) t p →
      Bstate β (cs a) t p h = Bstate β (cs a') t p h' := by
    intro o o' a a' h h' L L' hv h1
    rcases lt_or_ge h (S07.sidePath (S07.branchPath β) (cs a) t) with h2 | h2
    · exact same_persist G L L' hv h1 h2
    · cases p with
      | true => simp [stateHeight] at h1; exact absurd h1 (not_lt.2 h2)
      | false =>
        simp only [stateHeight, Bool.false_eq_true, ite_false] at h1
        exact same_drop G L L' hv h1 h2
  rcases lt_or_eq_of_le (L.range G.F).2 with h1 | h1
  · exact half L L' hv h1
  rcases lt_or_eq_of_le (L'.range G.F).2 with h2 | h2
  · exact (half L' L (hv.mono fun n hn => hn.symm) h2).symm
  · rw [h1, h2, tip G.F G.hb L.1, tip G.F G.hb L.1]

/-- Occurrences of one vertex at two states. -/
theorem same_times (G : Hyp U P b r β H l) {i j : ℕ → ℕ} {o o' : ℕ → F14.Occurrence}
    {t s : ℝ≥0} {p q : Bool} {a a' : F14.Side} {h h' : ℝ} (L : Loc U P b r H l i o t p a h)
    (L' : Loc U P b r H l j o' s q a' h') (hij : ∀ᶠ n in U, i n ≤ j n)
    (hv : ∀ᶠ n in U, (r n).vertex (i n) (o n) = (r n).vertex (j n) (o' n)) :
    Bstate β (cs a) t p h = Bstate β (cs a') s q h' := by
  obtain ⟨o₁, a₁, h₁, L₁, v₁, e₁⟩ := follow G.F G.hb G.hr G.hS L L'.1 hij (by
    filter_upwards [hv, L'.2.1] with n h1 h2 using ⟨o' n, h2.1, h1.symm⟩)
  rw [e₁]
  exact same_state G L₁ L' (by filter_upwards [v₁, hv] with n h1 h2 using h1.trans h2)

end CriticalFK.P187
