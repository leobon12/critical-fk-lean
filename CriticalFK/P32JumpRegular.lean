import CriticalFK.P32JumpStops

/-! Immediate oscillation after every jump, without a restriction on its sign. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.LevyRegularity
open MoT.Lev MoT.Pf.S27_F1 MoT.Pf.S27_F3
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

def oscillatesSet : Set (ℝ≥0 → ℝ) :=
  fallsSet ∩ (fun x t => -x t) ⁻¹' fallsSet

lemma measurableSet_oscillatesSet : MeasurableSet oscillatesSet :=
  measurableSet_fallsSet.inter (measurableSet_fallsSet.preimage
    (Measurable.of_eval fun t => (measurable_pi_apply t).neg))

lemma mem_oscillatesSet {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (h : ∀ ε : ℝ≥0, 0 < ε → (∃ t ≤ ε, x t < 0) ∧ (∃ t ≤ ε, 0 < x t)) :
    x ∈ oscillatesSet := by
  refine ⟨mem_fallsSet hx (fun ε hε => (h ε hε).1),
    mem_fallsSet (hx.continuous_comp continuous_neg) ?_⟩
  intro ε hε
  obtain ⟨t, ht, hv⟩ := (h ε hε).2
  exact ⟨t, ht, neg_lt_zero.2 hv⟩

lemma oscillates_at_stopping (hX : IsLevy X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (S : Ω → ℝ≥0)
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0))
    (hreg : ∀ᵐ ω ∂P, path X ω ∈ oscillatesSet) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      (∃ t ≤ ε, X (S ω + t) ω < X (S ω) ω) ∧
      (∃ t ≤ ε, X (S ω) ω < X (S ω + t) ω) := by
  have hh := (F04.Markov.strong_markov_path hX h𝓕 S hS).1.symm.ae_mem_snd
    measurableSet_oscillatesSet hreg
  filter_upwards [hh] with ω h ε hε
  obtain ⟨t, ht, hv⟩ := exists_of_fallsSet h.1 ε hε
  obtain ⟨u, hu, hw⟩ := exists_of_fallsSet h.2 ε hε
  exact ⟨⟨t, ht, sub_neg.1 hv⟩, ⟨u, hu, sub_pos.1 (neg_lt_zero.1 hw)⟩⟩

lemma oscillates_after_positive_jumps (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hreg : ∀ᵐ ω ∂P, path X ω ∈ oscillatesSet) :
    ∀ᵐ ω ∂P, ∀ r, 0 < jump (path X ω) r → ∀ ε : ℝ≥0, 0 < ε →
      (∃ t ≤ ε, X (r + t) ω < X r ω) ∧ (∃ t ≤ ε, X r ω < X (r + t) ω) := by
  have h𝓕 := F04.Markov.natural_increment_filtration hX hm
  have hh : ∀ j n N : ℕ, ∀ᵐ ω ∂P,
      ((n + 1 : ℕ) : ℕ∞) ≤ cnt (lev j) N (path X ω) → ∀ ε : ℝ≥0, 0 < ε →
      (∃ t ≤ ε, X (tm (lev j) n (path X ω) + t) ω < X (tm (lev j) n (path X ω)) ω) ∧
      (∃ t ≤ ε, X (tm (lev j) n (path X ω)) ω < X (tm (lev j) n (path X ω) + t) ω) := by
    intro j n N
    obtain ⟨S, hS, he⟩ := bounded_jump_stop hX h𝓕 (lev_pos j) n N
    filter_upwards [he, oscillates_at_stopping hX h𝓕 S hS hreg] with ω he hs hn
    rwa [he hn] at hs
  filter_upwards [hX.cadlag, ae_all_iff.2 fun j => ae_all_iff.2 fun n =>
    ae_all_iff.2 fun N => hh j n N] with ω hx hh r hr
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  obtain ⟨n, hn, he⟩ := jump_time_index hx (lev_pos j) hj
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have h := hh j n N (hn.trans (count_mono hx (lev_pos j) hN))
  rwa [he] at h

lemma jump_neg {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (r : ℝ≥0) :
    jump (fun t => -x t) r = -jump x r := by
  by_cases hr : r = 0
  · subst r
    rw [jump_zero, jump_zero, neg_zero]
  have hl : Function.leftLim (fun t => -x t) r = -Function.leftLim x r := by
    haveI : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hr⟩
    exact tendsto_nhds_unique
      ((hx.continuous_comp continuous_neg).tendsto_nhdsLT_leftLim r)
      (hx.tendsto_nhdsLT_leftLim r).neg
  simp only [jump, hl]
  ring

end CriticalFK.P32.LevyRegularity

namespace CriticalFK.P32.CauchyRegularity
open MoT.Lev LevyRegularity
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma ae_oscillatesSet (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, path X ω ∈ oscillatesSet := by
  filter_upwards [hX.cadlag, ae_both_signs hX hm hLaw] with ω hx hh
  exact mem_oscillatesSet hx hh

lemma oscillates_after_jumps (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, ∀ r, jump (path X ω) r ≠ 0 → ∀ ε : ℝ≥0, 0 < ε →
      (∃ t ≤ ε, X (r + t) ω < X r ω) ∧ (∃ t ≤ ε, X r ω < X (r + t) ω) := by
  have hneg : IsLevy (fun t ω => -X t ω) P := by
    simpa only [neg_one_mul] using F04.Transfer.levy_scale hX (-1)
  have hmneg := fun t => (hm t).neg
  filter_upwards [hX.cadlag,
    oscillates_after_positive_jumps hX hm (ae_oscillatesSet hX hm hLaw),
    oscillates_after_positive_jumps hneg hmneg
      (ae_oscillatesSet hneg hmneg (fun t => neg_law (hLaw t)))] with ω hx hp hn r hr ε hε
  rcases lt_or_gt_of_ne hr with h | h
  · have h' : 0 < jump (fun t => -X t ω) r := by
      change 0 < jump (fun t => -path X ω t) r
      rw [jump_neg hx]
      exact neg_pos.2 h
    obtain ⟨⟨t, ht, hv⟩, ⟨u, hu, hw⟩⟩ := hn r h' ε hε
    exact ⟨⟨u, hu, neg_lt_neg_iff.1 hw⟩, ⟨t, ht, neg_lt_neg_iff.1 hv⟩⟩
  · exact hp r h ε hε

#print axioms oscillates_after_jumps
end CriticalFK.P32.CauchyRegularity
