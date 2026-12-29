import CriticalFK.P457Above

/-! A jump cannot lie strictly inside beads at every depth. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S42

theorem no_jump_of_all_levels {N : Nest} {x : ℝ → ℝ} {t : ℝ}
    (hF : Fills N) (hS : Shrinks N) (hT : Traces N x)
    (hR : ContinuousWithinAt x (Ici t) t)
    (hL : Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)))
    (hI : ∀ n : ℕ, ∃ σ p, σ.length = n ∧ N σ = some p ∧
      t ∈ Ioc (N.start σ) (N.start σ + p.2.2)) :
    x t = Function.leftLim x t := by
  choose ρ p hlen hp ht using hI
  have hstep : ∀ n, ∃ k, ρ (n + 1) = k :: ρ n := by
    intro n
    have hmax : max (N.start (ρ n)) (N.start (ρ (n + 1))) < t :=
      max_lt (ht n).1 (ht (n + 1)).1
    obtain ⟨τ, hτ⟩ := P457.nested hF (by rw [hlen, hlen]; omega)
      (hp n) (hp (n + 1)) ⟨le_max_left _ _, hmax.trans_le (ht n).2⟩
      ⟨le_max_right _ _, hmax.trans_le (ht (n + 1)).2⟩
    have hl : τ.length = 1 := by
      have := congrArg List.length hτ
      simp only [List.length_append, hlen] at this
      omega
    cases τ with
    | nil => simp at hl
    | cons k τ =>
      have he : τ = [] := by cases τ <;> simp_all
      subst τ
      exact ⟨k, hτ⟩
  choose κ hρ using hstep
  let s : ℕ → ℝ := fun n => N.start (ρ n)
  let e : ℕ → ℝ := fun n => N.start (ρ n) + (p n).2.2
  let b : ℕ → ℝ := fun n => N.base (ρ n)
  have hbm : Monotone b := monotone_nat_of_le_succ fun n => by
    have h1 := hp (n + 1)
    rw [hρ] at h1
    have h2 := P457.child_base hF h1
    have h3 := (hF.pos _ _ h1).1
    dsimp [b]
    rw [hρ]
    linarith
  have hsv : ∀ n, Even n → x (s (n + 1)) = b (n + 1) := by
    intro n hn
    have h1 := hp (n + 1)
    rw [hρ] at h1
    have h2 := P457.start_value hT h1
    rw [ite_eq_left (by rwa [hlen]), add_zero] at h2
    simpa only [s, b, hρ] using h2
  have hev : ∀ n, ¬ Even n → x (e (n + 1)) = b (n + 1) := by
    intro n hn
    have h1 := hp (n + 1)
    rw [hρ] at h1
    have h2 := hT (κ n) (ρ n) _ _ _ h1
    dsimp only at h2
    rw [ite_eq_right (by rwa [hlen])] at h2
    simpa only [e, b, hρ] using h2.2.2
  have hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (p n).2.2 < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := hS ε hε
    exact eventually_atTop.2 ⟨n, fun m hm => (hn _ (by rwa [hlen]) _ (hp m)).2⟩
  have hsl : Tendsto s atTop (𝓝 t) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [hsmall (t - a) (sub_pos.2 ha)] with n hn
      dsimp [s]
      linarith [(ht n).2]
    · intro a ha
      exact .of_forall fun n => (ht n).1.trans ha
  have hel : Tendsto e atTop (𝓝 t) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      exact .of_forall fun n => ha.trans_le (ht n).2
    · intro a ha
      filter_upwards [hsmall (a - t) (sub_pos.2 ha)] with n hn
      dsimp [e]
      linarith [(ht n).1]
  have t1 : Tendsto (fun n => b (2 * n + 1)) atTop (𝓝 (Function.leftLim x t)) := by
    have h1 : Tendsto (fun n : ℕ => s (2 * n + 1)) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.2
        ⟨hsl.comp (tendsto_atTop_mono (fun n => by dsimp only [id]; omega) tendsto_id),
          .of_forall fun n => (ht _).1⟩
    exact (hL.comp h1).congr fun n => hsv (2 * n) (by simp)
  have t2 : Tendsto (fun n => b (2 * n + 1 + 1)) atTop (𝓝 (x t)) := by
    have h1 : Tendsto (fun n : ℕ => e (2 * n + 1 + 1)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_iff.2
        ⟨hel.comp (tendsto_atTop_mono (fun n => by dsimp only [id]; omega) tendsto_id),
          .of_forall fun n => (ht _).2⟩
    exact (hR.tendsto.comp h1).congr fun n => hev (2 * n + 1) (by simp [parity_simps])
  have t3 : Tendsto (fun n => b (2 * (n + 1) + 1)) atTop
      (𝓝 (Function.leftLim x t)) := t1.comp (tendsto_add_atTop_nat 1)
  exact le_antisymm (le_of_tendsto_of_tendsto' t2 t3 fun n => hbm (by omega))
    (le_of_tendsto_of_tendsto' t1 t2 fun n => hbm (by omega))

theorem jump_has_terminal_row {N : Nest} {x : ℝ → ℝ} {t : ℝ}
    {p0 : ℝ × (ℝ × ℝ)} (h0 : N [] = some p0)
    (ht : t ∈ Ioc 0 p0.2.2) (hF : Fills N) (hS : Shrinks N) (hT : Traces N x)
    (hR : ContinuousWithinAt x (Ici t) t)
    (hL : Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)))
    (hJ : x t ≠ Function.leftLim x t) :
    ∃ σ p, N σ = some p ∧ t ∈ Ioc (N.start σ) (N.start σ + p.2.2) ∧
      ∀ k q, N (k :: σ) = some q →
        t ∉ Ioc (N.start (k :: σ)) (N.start (k :: σ) + q.2.2) := by
  have hn : ∃ n : ℕ, ¬ ∃ σ p, σ.length = n ∧ N σ = some p ∧
      t ∈ Ioc (N.start σ) (N.start σ + p.2.2) := by
    by_contra! h
    exact hJ (no_jump_of_all_levels hF hS hT hR hL h)
  have hn0 : Nat.find hn ≠ 0 := by
    intro he
    have h := Nat.find_spec hn
    rw [he] at h
    exact h ⟨[], p0, rfl, h0, by simpa [Nest.start] using ht⟩
  have hm : ∃ σ p, σ.length = Nat.find hn - 1 ∧ N σ = some p ∧
      t ∈ Ioc (N.start σ) (N.start σ + p.2.2) := by
    by_contra h
    have := Nat.find_min' hn h
    omega
  obtain ⟨σ, p, hl, hp, ht⟩ := hm
  refine ⟨σ, p, hp, ht, fun k q hq ht' => ?_⟩
  exact Nat.find_spec hn ⟨k :: σ, q, by simp only [List.length_cons, hl]; omega, hq, ht'⟩

end CriticalFK.P469

#print axioms CriticalFK.P469.jump_has_terminal_row
