import CriticalFK.P458Tree

/-! P458, part 6: measurability of the renumbering. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42

theorem meas_row (σ : List ℕ) : Measurable fun N : Nest => N.row σ :=
  measurable_pi_iff.2 fun k => measurable_pi_apply (X := fun _ : List ℕ => Option (ℝ × (ℝ × ℝ))) (k :: σ)

theorem meas_node (σ : List ℕ) : Measurable fun N : Nest => N σ :=
  measurable_pi_apply (X := fun _ : List ℕ => Option (ℝ × (ℝ × ℝ))) σ

theorem meas_upLevel (n : ℕ) : Measurable (Nest.upToLevel n) := by
  refine measurable_pi_iff.2 fun σ => ?_
  unfold Nest.upToLevel
  split_ifs
  · exact meas_node σ
  · exact measurable_const

theorem meas_adr (σ : List ℕ) : ∀ o, MeasurableSet {N : Nest | adr N σ = o} := by
  have red : ∀ σ : List ℕ, (∀ τ, MeasurableSet {N : Nest | adr N σ = some τ}) → ∀ o, MeasurableSet {N : Nest | adr N σ = o} := by
    intro σ h o
    cases o with
    | some n => exact h n
    | none =>
      have : {N : Nest | adr N σ = none} = (⋃ n, {N | adr N σ = some n})ᶜ := by
        ext N; simp [Option.eq_none_iff_forall_ne_some]
      rw [this]
      exact (MeasurableSet.iUnion h).compl
  induction σ with
  | nil => exact fun o => by simp only [adr]; exact MeasurableSet.const _
  | cons k σ ih =>
    refine red _ fun τ => ?_
    cases τ with
    | nil =>
      convert MeasurableSet.empty
      ext N
      simp only [mem_ofPred_eq, adr_cons, mem_empty_iff_false, iff_false]
      rintro ⟨ρ, n, -, -, h⟩; cases h
    | cons n ρ =>
      have : {N : Nest | adr N (k :: σ) = some (n :: ρ)} = {N | adr N σ = some ρ} ∩ (fun N : Nest => N.row ρ) ⁻¹' {r | pick r k = some n} := by
        ext N
        simp only [mem_ofPred_eq, adr_cons, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨ρ', n', h1, h2, h3⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj h3
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨ρ, n, h1, h2, rfl⟩
      rw [this]
      exact (ih _).inter (meas_row ρ (meas_pick k _))

theorem meas_ren : Measurable ren := by
  refine measurable_pi_iff.2 fun σ => ?_
  cases σ with
  | nil => exact meas_node []
  | cons k σ =>
    refine meas_countable (fun N : Nest => adr N σ) (meas_adr σ) (fun o N => o.bind fun τ => srt (N.row τ) k) fun o => ?_
    cases o with
    | none => exact measurable_const
    | some τ => exact (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × (ℝ × ℝ))) k).comp (meas_srt.comp (meas_row τ))

end CriticalFK.P458
