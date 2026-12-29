import CriticalFK.P1153Cuts

/-! P1153: a fixed list of cuts reaches every time below the lifetime. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08 I01
open P872 (Cut InteriorSeeds CutsGood)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address}
  {g : ℝ≥0 → ℝ} {K : ℝ≥0} {κ : ℚ} {J : Finset ℝ≥0} {ε₀ s σ : ℝ} {cuts : List Cut} {α β : ℝ}

/-- What stands in the list. -/
def Listed (g : ℝ≥0 → ℝ) (J : Finset ℝ≥0) (cuts : List Cut) : Prop :=
  ∀ c ∈ cuts, (∀ lo hi, c = .time lo hi → 0 ≤ lo ∧ lo < hi) ∧
    ∀ f r, c = .jump f r → ∃ τ ∈ J, f = decide (0 < g τ) ∧ r = rk g J τ

theorem Listed.snoc (h : Listed g J cuts) {c : Cut}
    (hc : (∀ lo hi, c = .time lo hi → 0 ≤ lo ∧ lo < hi) ∧
      ∀ f r, c = .jump f r → ∃ τ ∈ J, f = decide (0 < g τ) ∧ r = rk g J τ) :
    Listed g J (cuts ++ [c]) := by
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · exact h d hd
  · rw [List.mem_singleton.mp hd]; exact hc

/-- Invariant of the construction. -/
structure Good (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (g : ℝ≥0 → ℝ) (κ : ℚ)
    (J : Finset ℝ≥0) (s σ : ℝ) (cuts : List Cut) (α β : ℝ) : Prop where
  at_ : At p ω a κ s cuts α β α
  nonneg : 0 ≤ α
  le : α ≤ β
  lt : β < α + σ
  free : ∀ τ ∈ J, ¬ (α ≤ τ ∧ (τ : ℝ) ≤ β)
  listed : Listed g J cuts

theorem Good.next (C : Ctx p ω a g K κ J ε₀) (hσ : 0 < σ) (hσs : 4 * σ ≤ s)
    (hsep : ∀ τ ∈ J, ∀ τ' ∈ J, τ < τ' → 4 * σ < (τ' : ℝ) - τ)
    (H : Good p ω a g κ J s σ cuts α β) :
    ∃ cuts' α' β', ∃ lo hi : ℚ, Good p ω a g κ J s σ cuts' α' β' ∧ α + σ ≤ α' ∧ β' ≤ α + 4 * σ ∧
      cuts'.getLast? = some (.time lo hi) ∧ α' < lo := by
  by_cases hex : ∃ τ ∈ J, α ≤ τ ∧ (τ : ℝ) ≤ α + 2 * σ
  · obtain ⟨τ, hτ, h1, h2⟩ := hex
    have hβτ : β < τ := by
      by_contra h
      exact H.free τ hτ ⟨h1, not_lt.mp h⟩
    have H1 := H.at_.jump C hτ (α' := τ - σ / 8) (β' := τ + σ / 8) (ρ' := τ + σ / 8) hβτ
      (fun σ' hσ' h => by
        by_contra hn
        have h3 := hsep σ' hσ' τ hτ (not_le.mp hn)
        linarith) (by linarith) (by linarith) (by linarith)
      (fun σ' hσ' h => by linarith [hsep τ hτ σ' hσ' h])
    set m := max (τ : ℝ) (α + σ) with hm
    have m1 : (τ : ℝ) ≤ m := le_max_left _ _
    have m2 : α + σ ≤ m := le_max_right _ _
    have m3 : m ≤ α + 2 * σ := max_le h2 (by linarith)
    obtain ⟨lo, l1, l2⟩ := exists_rat_btwn (show m + σ / 4 < m + 3 * σ / 8 by linarith)
    obtain ⟨hi, l3, l4⟩ := exists_rat_btwn (show m + 3 * σ / 8 < m + σ / 2 by linarith)
    have hlh : lo < hi := by exact_mod_cast l2.trans l3
    have hfree : ∀ τ' ∈ J, ¬ (τ + σ / 8 ≤ τ' ∧ (τ' : ℝ) ≤ hi) := by
      rintro τ' hτ' ⟨h3, h4⟩
      have h5 : τ < τ' := by
        have : (τ : ℝ) < τ' := by linarith
        exact_mod_cast this
      linarith [hsep τ hτ τ' hτ' h5]
    have H2 := H1.time C (lo := lo) (hi := hi) (lo' := m + σ / 4) (by linarith) hlh
      (by linarith) hfree l1
    have h0 := H.nonneg
    refine ⟨_, _, _, lo, hi, ⟨H2, by linarith, by linarith, by linarith,
      fun τ' hτ' h => hfree τ' hτ' ⟨by linarith [h.1], h.2⟩,
      (H.listed.snoc ⟨by simp, ?_⟩).snoc ⟨?_, by simp⟩⟩, by linarith, by linarith,
      List.getLast?_concat, l1⟩
    · rintro f r h
      cases h
      exact ⟨τ, hτ, rfl, rfl⟩
    · rintro lo' hi' h
      cases h
      refine ⟨?_, hlh⟩
      have : (0 : ℝ) ≤ lo := by linarith
      exact_mod_cast this
  · push Not at hex
    obtain ⟨lo, l1, l2⟩ := exists_rat_btwn (show α + σ < α + 5 * σ / 4 by linarith)
    obtain ⟨hi, l3, l4⟩ := exists_rat_btwn (show α + 5 * σ / 4 < α + 3 * σ / 2 by linarith)
    have hlh : lo < hi := by exact_mod_cast l2.trans l3
    have hfree : ∀ τ' ∈ J, ¬ (α ≤ τ' ∧ (τ' : ℝ) ≤ hi) := by
      rintro τ' hτ' ⟨h3, h4⟩
      linarith [hex τ' hτ' h3]
    have H2 := H.at_.time C (lo := lo) (hi := hi) (lo' := α + σ) (H.lt.trans l1) hlh
      (by linarith) hfree l1
    have h0 := H.nonneg
    refine ⟨_, _, _, lo, hi, ⟨H2, by linarith, by linarith, by linarith,
      fun τ' hτ' h => hfree τ' hτ' ⟨by linarith [h.1], h.2⟩,
      H.listed.snoc ⟨?_, by simp⟩⟩, le_rfl, by linarith, List.getLast?_concat, l1⟩
    rintro lo' hi' h
    cases h
    refine ⟨?_, hlh⟩
    have : (0 : ℝ) ≤ lo := by linarith
    exact_mod_cast this

theorem good_nil (C : Ctx p ω a g K κ J ε₀) (hσ : 0 < σ) (h0 : ∀ τ ∈ J, 0 < τ) :
    Good p ω a g κ J s σ [] 0 0 where
  at_ u _ := by
    obtain ⟨ε, h1, h1'⟩ := margin J fun τ => τ
    filter_upwards [C.match_ev h1] with j ⟨hP, hT, R, M, S, hnear, hbig⟩
    refine ⟨fun _ => 0, fun _ => 0, ⟨rfl, by simp⟩, by simp, by simp, fun i ev _ he hb => ?_⟩
    obtain ⟨τ, hτ, hR⟩ := hbig i ev he hb
    have h2 := h1' τ hτ (by exact_mod_cast h0 τ hτ)
    rw [zero_mul]
    exact (mul_pos (by linarith) hT).trans_le (hnear i τ hR).1
  nonneg := le_rfl
  le := le_rfl
  lt := by linarith
  free τ hτ h := by
    have : (0 : ℝ) < τ := by exact_mod_cast h0 τ hτ
    linarith [h.2]
  listed := by simp [Listed]

/-- **The list.** -/
theorem cuts_exist (C : Ctx p ω a g K κ J ε₀) (hσ : 0 < σ) (hσs : 4 * σ ≤ s)
    (hsep : ∀ τ ∈ J, ∀ τ' ∈ J, τ < τ' → 4 * σ < (τ' : ℝ) - τ) (h0 : ∀ τ ∈ J, 0 < τ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ cuts α β, ∃ lo hi : ℚ, At p ω a κ s cuts α β α ∧ Listed g J cuts ∧
      cuts.getLast? = some (.time lo hi) ∧ t < lo ∧ β ≤ t + 4 * σ := by
  by_contra hno
  have key : ∀ N : ℕ, ∃ cuts α β, Good p ω a g κ J s σ cuts α β ∧ N * σ ≤ α ∧ α ≤ t := by
    intro N
    induction N with
    | zero => exact ⟨[], 0, 0, good_nil C hσ h0, by simp, ht⟩
    | succ N ih =>
      obtain ⟨cuts, α, β, H, h1, h2⟩ := ih
      obtain ⟨cuts', α', β', lo, hi, H', h3, h4, h5, h6⟩ := H.next C hσ hσs hsep
      refine ⟨cuts', α', β', H', by push_cast; linarith, ?_⟩
      by_contra h7
      exact hno ⟨cuts', α', β', lo, hi, H'.at_, H'.listed, h5, by linarith, by linarith⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (t / σ)
  obtain ⟨_, α, _, _, h1, h2⟩ := key N
  rw [div_lt_iff₀ hσ] at hN
  linarith

/-- The list is good, as long as the route has not ended. -/
theorem At.cutsGood {β' : ℝ} (H : At p ω a κ s cuts α β β') {Λ : ℝ} (hβ : β < Λ)
    (hT : ∀ᶠ j in atTop, 0 < F05.peelingTime (p.scale j))
    (hlen : Tendsto (fun j => ((requestTrace (p.finite j ω) a).length : ℝ) /
      F05.peelingTime (p.scale j)) atTop (𝓝 Λ)) (u : Seeds) (hu : InteriorSeeds u) :
    ∀ᶠ j in atTop, CutsGood (p.finite j ω) a (p.scale j) κ s u cuts := by
  filter_upwards [H u hu, hlen.eventually_const_lt hβ, hT] with j ⟨b, e, h1, _, h2, _⟩ h3 h4
  refine ⟨b, e, h1.1, ?_, h1.2⟩
  rw [lt_div_iff₀ h4] at h3
  exact_mod_cast h2.trans_lt h3

end CriticalFK.P1153
