import CriticalFK.P469RowTrace
import CriticalFK.P469Branch
import CriticalFK.S44DefsNest

/-! Every jump of a cadlag path tracing a shrinking nest is a discovery. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S42

theorem leftLim_tendsto_right {x : ℝ → ℝ} {t : ℝ}
    (hR : ContinuousWithinAt x (Ici t) t)
    (hL : ∀ u, Tendsto x (𝓝[<] u) (𝓝 (Function.leftLim x u))) :
    Tendsto (Function.leftLim x) (𝓝[>] t) (𝓝 (x t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (hR.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (Metric.closedBall_mem_nhds _ (half_pos hε))
  obtain ⟨a, ha, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT ha] with u hu
  have h2 : Function.leftLim x u ∈ Metric.closedBall (x t) (ε / 2) := by
    refine Metric.isClosed_closedBall.mem_of_tendsto (hL u) ?_
    filter_upwards [Ioo_mem_nhdsLT hu.1] with w hw
    exact h1 ⟨hw.1, hw.2.trans hu.2⟩
  exact (Metric.mem_closedBall.1 h2).trans_lt (half_lt_self hε)

theorem rowProfile_right_value {N : Nest} {x : ℝ → ℝ} (hF : Fills N) (hT : Traces N x)
    {σ : List ℕ} {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) {t : ℝ}
    (ht : t ∈ Ioo (N.start σ) (N.start σ + p.2.2))
    (hno : ∀ k q, N (k :: σ) = some q →
      t ∉ Ioc (N.start (k :: σ)) (N.start (k :: σ) + q.2.2))
    (hstart : ¬ Even σ.length → ∀ k q, N (k :: σ) = some q → N.start (k :: σ) ≠ t)
    (hR : ContinuousWithinAt x (Ici t) t)
    (hL : ∀ u, Tendsto x (𝓝[<] u) (𝓝 (Function.leftLim x u))) :
    x t = rowProfile N σ t := by
  by_cases hs : ∃ k q, N (k :: σ) = some q ∧ N.start (k :: σ) = t
  · obtain ⟨k, q, hq, he⟩ := hs
    have hp : Even σ.length := by
      by_contra hn
      exact hstart hn k q hq he
    simpa only [hp, ite_true, he] using rowProfile_start hF hT hq
  push Not at hs
  let y := if Even σ.length then x else Function.leftLim x
  have hy : Tendsto y (𝓝[>] t) (𝓝 (x t)) := by
    dsimp [y]
    split_ifs
    · exact hR.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    · exact leftLim_tendsto_right hR hL
  have he : ∃ᶠ v in 𝓝[>] t, y v = rowProfile N σ v := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨a, ha, hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
    obtain ⟨k, q, hq, hv⟩ := child_start_after hF hp ht hno ha
    refine ⟨_, hU ⟨lt_of_le_of_ne hv.1 (Ne.symm (hs k q hq)), hv.2⟩, ?_⟩
    by_cases hpar : Even σ.length <;>
      simpa only [y, hpar, ite_true, ite_false] using rowProfile_start hF hT hq
  have hl := hy.sub ((rowProfile_continuous hF hp hno).tendsto.mono_left nhdsWithin_le_nhds)
  by_contra h
  obtain ⟨v, hv, hn⟩ := (he.and_eventually (hl.eventually_ne (sub_ne_zero.mpr h))).exists
  exact hn (sub_eq_zero.mpr hv)

theorem rowProfile_even_end {N : Nest} {x : ℝ → ℝ} (hF : Fills N) (hT : Traces N x)
    {σ : List ℕ} (hσ : σ ≠ []) (he : Even σ.length)
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) :
    x (N.start σ + p.2.2) = rowProfile N σ (N.start σ + p.2.2) := by
  rw [rowProfile, ite_eq_left he, rowPast_at_parent_end hF hp, add_sub_cancel_right]
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons k τ =>
    have hn : ¬ Even τ.length := by simpa only [List.length_cons, Nat.even_add_one] using he
    have ht := hT k τ p.1 p.2.1 p.2.2 hp
    simp only [hn, ite_false] at ht
    exact ht.2.2

theorem jump_is_discovery {N : Nest} {x : ℝ → ℝ}
    {p0 : ℝ × (ℝ × ℝ)} (h0 : N [] = some p0)
    (hF : Fills N) (hS : Shrinks N) (hT : Traces N x)
    (hR : ∀ t, ContinuousWithinAt x (Ici t) t)
    (hL : ∀ t, Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)))
    {t : ℝ} (ht : t ∈ Ioo 0 p0.2.2) (hJ : x t ≠ Function.leftLim x t) :
    ∃ σ p, σ ≠ [] ∧ N σ = some p ∧ S44.foundAt N σ = t := by
  obtain ⟨σ, p, hp, htp, hno⟩ := jump_has_terminal_row h0 ⟨ht.1, ht.2.le⟩
    hF hS hT (hR t) (hL t) hJ
  have hleft := rowProfile_left_value hF hT hp htp hno (hL t)
  by_cases he : t = N.start σ + p.2.2
  · have hσ : σ ≠ [] := by
      intro h
      subst σ
      have hep : p = p0 := Option.some.inj (hp.symm.trans h0)
      subst p
      simp only [Nest.start, zero_add] at he
      exact ht.2.ne he
    by_cases ho : Even σ.length
    · apply False.elim
      apply hJ
      rw [he, rowProfile_even_end hF hT hσ ho hp]
      exact (he ▸ hleft).symm
    · refine ⟨σ, p, hσ, hp, ?_⟩
      simpa only [S44.foundAt, ho, ite_false, hp, Option.map_some, Option.getD_some] using he.symm
  have hti : t ∈ Ioo (N.start σ) (N.start σ + p.2.2) := ⟨htp.1, lt_of_le_of_ne htp.2 he⟩
  by_cases hs : ¬ Even σ.length ∧ ∃ k q, N (k :: σ) = some q ∧ N.start (k :: σ) = t
  · obtain ⟨ho, k, q, hq, he⟩ := hs
    refine ⟨k :: σ, q, List.cons_ne_nil _ _, hq, ?_⟩
    have heven : Even (k :: σ).length := by simpa only [List.length_cons, Nat.even_add_one] using ho
    simpa only [S44.foundAt, heven, ite_true] using he
  have hstart : ¬ Even σ.length → ∀ k q, N (k :: σ) = some q → N.start (k :: σ) ≠ t := by
    intro ho k q hq he
    exact hs ⟨ho, k, q, hq, he⟩
  exact (hJ ((rowProfile_right_value hF hT hp hti hno hstart (hR t) hL).trans hleft.symm)).elim

end CriticalFK.P469

#print axioms CriticalFK.P469.jump_is_discovery
