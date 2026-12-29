import CriticalFK.P32Definitions
import MoT.Pf.S01_E5b

/-! Brownian record avoidance, on the underlying sample space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.BrownianRecords

open MoT.Pf.S01_E5

lemma record_iff_Q {x : ℝ≥0 → ℝ} (hx : Continuous x) (L t : ℝ≥0) :
    (∀ u ≤ t, x t ≤ x u) ↔ Q L false x t = 0 := by
  simp only [Q, Bool.cond_false, uIcc_of_le (zero_le (a := t)), sub_eq_zero]
  have hb : BddBelow (x '' Icc 0 t) := (isCompact_Icc.image hx).bddBelow
  constructor
  · intro h
    apply le_antisymm
    · exact le_csInf ⟨x t, t, ⟨zero_le, le_rfl⟩, rfl⟩
        (by rintro _ ⟨u, hu, rfl⟩; exact h u hu.2)
    · exact csInf_le hb ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  · intro h u hu
    rw [h]
    exact csInf_le hb ⟨u, ⟨zero_le, hu⟩, rfl⟩

lemma isClosed_records {x : ℝ≥0 → ℝ} (hx : Continuous x) :
    IsClosed {t | ∀ u ≤ t, x t ≤ x u} := by
  have he : {t | ∀ u ≤ t, x t ≤ x u} =
      {t | x t - MoT.Pf.S01_E4.infTo x t = 0} := by
    ext t
    simpa only [Q, Bool.cond_false, uIcc_of_le (zero_le (a := t)),
      MoT.Pf.S01_E4.infTo, mem_setOf_eq] using record_iff_Q hx 0 t
  rw [he]
  exact isClosed_eq (continuous_Rp hx) continuous_const

lemma mem_recordTimes {x : ℝ≥0 → ℝ} (hx : Continuous x) (t : ℝ≥0) :
    t ∈ recordTimes x ↔ ∀ u ≤ t, x t ≤ x u := by
  rw [recordTimes, (isClosed_records hx).closure_eq]
  rfl

lemma zero_mem_recordTimes (x : ℝ≥0 → ℝ) : 0 ∈ recordTimes x := by
  apply subset_closure
  intro u hu
  have : u = 0 := le_antisymm hu zero_le
  simp [this]

/-- Two independent Brownian descending record sets only share their origin. -/
theorem ae_recordTimes_intersection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ} (h : BMPair B₁ B₂ P) :
    ∀ᵐ ω ∂P, recordTimes (B₁ · ω) ∩ recordTimes (B₂ · ω) = {0} := by
  have ha : ∀ᵐ ω ∂P, ∀ n m : ℕ,
      ∀ t ∈ Icc ((n + 1 : ℝ≥0)⁻¹) (m + 1),
        ¬ (Q (m + 2) false (B₁ · ω) t = 0 ∧
          Q (m + 2) false (B₂ · ω) t = 0) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    apply ae_not_both_Q h (by positivity) ?_ (by exact_mod_cast Nat.lt_succ_self (m + 1))
    calc (n + 1 : ℝ≥0)⁻¹ ≤ 1 := inv_le_one₀ (by positivity) |>.2 le_add_self
         _ ≤ m + 1 := le_add_self
  filter_upwards [ha] with ω hω
  apply subset_antisymm
  · rintro t ⟨ht₁, ht₂⟩
    rw [mem_singleton_iff]
    by_contra ht
    have ht0 : 0 < t := pos_iff_ne_zero.2 ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
    obtain ⟨m, hm⟩ := exists_nat_ge t
    apply hω n m t ⟨by simpa only [one_div] using hn.le, hm.trans le_self_add⟩
    exact ⟨(record_iff_Q (h.cont₁ ω) _ t).1 ((mem_recordTimes (h.cont₁ ω) t).1 ht₁),
      (record_iff_Q (h.cont₂ ω) _ t).1 ((mem_recordTimes (h.cont₂ ω) t).1 ht₂)⟩
  · rintro t rfl
    exact ⟨zero_mem_recordTimes _, zero_mem_recordTimes _⟩

#print axioms ae_recordTimes_intersection

end CriticalFK.P32.BrownianRecords
