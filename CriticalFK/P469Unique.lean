import CriticalFK.P469Jumps

/-! Distinct cells on one side have distinct discovery times. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469

lemma foundAt_eq_jt (N : S42.Nest) {σ : List ℕ} (hσ : σ ≠ []) :
    S44.foundAt N σ = P457.jt N σ := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons k σ =>
    simp only [S44.foundAt, P457.jt, List.length_cons, Nat.even_add_one]
    split_ifs <;> rfl

/-- Filling and the endpoint trace identities already exclude two nodes
with the same discovery time; shrinking is unnecessary for uniqueness. -/
theorem foundAt_injective {N : S42.Nest} {x : ℝ → ℝ}
    (hF : S42.Fills N) (hT : S42.Traces N x)
    {σ τ : List ℕ} (hσ : σ ≠ []) (hτ : τ ≠ [])
    {p q : ℝ × (ℝ × ℝ)} (hp : N σ = some p) (hq : N τ = some q)
    (ht : S44.foundAt N σ = S44.foundAt N τ) : σ = τ := by
  have hl : σ.length = τ.length := by
    have hj := ht
    rw [foundAt_eq_jt N hσ, foundAt_eq_jt N hτ] at hj
    cases σ with
    | nil => exact (hσ rfl).elim
    | cons j σ =>
      cases τ with
      | nil => exact (hτ rfl).elim
      | cons k τ =>
        have h1 := P457.jt_level hF hT hp hq hj
        have h2 := P457.jt_level hF hT hq hp hj.symm
        simp only [List.length_cons]
        omega
  have hp0 := (hF.pos σ p hp).2
  have hq0 := (hF.pos τ q hq).2
  by_cases he : Even σ.length
  · have he' : Even τ.length := hl ▸ he
    simp only [S44.foundAt, he, he', ↓reduceIte] at ht
    exact P457.same_level hF hl hp hq (u := N.start σ)
      ⟨le_rfl, by linarith⟩ ⟨ht.ge, by linarith⟩
  · have he' : ¬ Even τ.length := hl ▸ he
    simp only [S44.foundAt, he, he', ↓reduceIte, hp, hq,
      Option.map_some, Option.getD_some] at ht
    exact P457.same_level hF hl hp hq (u := max (N.start σ) (N.start τ))
      ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
      ⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩

theorem identified_children_unique {d : S05.MarkedD} {b : S07.CriticalBranch}
    {s : IGBlueprint.Side} {x : S44.Duo} {σ τ : List ℕ} {j k : ℕ}
    {ch ch' : S05.PinchDisk S05.D}
    (hj : S44.IsChildOf d b s x σ j) (hk : S44.IsChildOf d b s x τ k)
    (hF : S42.Fills (S44.nestLens s x))
    (hT : S42.Traces (S44.nestLens s x) (S42.trunkPath (S07.branchPath b) (S44.side7 s)))
    (hjt : (ch.time : ℝ) = 2 / Real.pi * S44.foundAt (S44.nestLens s x) σ)
    (hkt : (ch'.time : ℝ) = 2 / Real.pi * S44.foundAt (S44.nestLens s x) τ)
    (hu : ∃! i, S44.IsChildOf d b s x σ i)
    (ht : ch.time = ch'.time) : j = k := by
  have hj0 := hj
  have hk0 := hk
  obtain ⟨v, -, hv, -⟩ := hj0
  obtain ⟨v', -, hv', -⟩ := hk0
  obtain ⟨p, hp⟩ := cell_nest_some hv
  obtain ⟨q, hq⟩ := cell_nest_some hv'
  have he : S44.foundAt (S44.nestLens s x) σ = S44.foundAt (S44.nestLens s x) τ := by
    apply mul_left_cancel₀ clockFactor_pos.ne'
    rw [← hjt, ← hkt, ht]
  have hστ := foundAt_injective hF hT (cell_nonempty_address hv)
    (cell_nonempty_address hv') hp hq he
  subst τ
  exact hu.unique hj hk

end CriticalFK.P469

#print axioms CriticalFK.P469.foundAt_injective
#print axioms CriticalFK.P469.identified_children_unique
