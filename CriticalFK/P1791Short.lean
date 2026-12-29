import CriticalFK.P560Reach
import CriticalFK.P1513

/-! P1791: almost every limit tree of an extraction, of random or of exact size, has sources which are at most 1. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1791
open I01 P560

/-- Sources are at most 1. To be added to `P1695.Run'` as a field `short : ∀ a, sourceOf (t a) ≤ 1`. -/
def Short (t : S12.PrimaryInput) : Prop := ∀ a, sourceOf (t a) ≤ 1

theorem source_continuous : Continuous sourceOf := by
  refine Continuous.sumElim continuous_const ?_
  fun_prop

theorem short_closed : IsClosed {t : S12.PrimaryInput | Short t} := by
  have e : {t : S12.PrimaryInput | Short t} = ⋂ a, {t | sourceOf (t a) ≤ 1} := by ext t; simp [Short]
  rw [e]
  exact isClosed_iInter fun a => isClosed_le (source_continuous.comp (continuous_apply a)) continuous_const

theorem short_measurable : MeasurableSet {t : S12.PrimaryInput | Short t} := by
  have := (P591.input_nice).borel
  exact short_closed.measurableSet

theorem source_finite {x : PalmSample} (h : ∀ q, x.2.1.2 q ∈ Ioo (0 : ℝ) 1) (P U : ℝ) : Short (finitePrimary x P U) := by
  intro a
  cases hc : finiteCaller x a with
  | none => simp only [finitePrimary, hc, sourceOf, Sum.elim_inl]; exact zero_le_one
  | some d =>
    simp only [finitePrimary, hc, sourceOf, Sum.elim_inr, callerNode]
    split_ifs
    · exact (h _).2.le
    · exact zero_le_one

/-- The seeds of all samples lie between 0 and 1. -/
theorem seeds_unit {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (h : Kind p) :
    ∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1 := by
  have mf := h.basic.2.2.2.1
  rcases h with ⟨h, -⟩ | ⟨n, h⟩
  · refine P1513.seeds_ae mf fun j => ?_
    rw [(h.2.1 j).2.2]
    exact P562.pairLaw_tape_ac _
  · refine P1513.seeds_ae mf fun j => ?_
    have hP : 0 < p.scale j := by
      rw [h.2.1]
      exact lt_of_lt_of_le two_pos (le_max_left (2 : ℝ) _)
    rw [(h.2.2.1 j).2]
    exact ((P1164.exact_ac_pair (n j) hP).map P562.palmTape_measurable).trans (P562.pairLaw_tape_ac _)

/-- **Typical limit trees have sources which are at most 1.** -/
theorem short_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (h : Kind p) : ∀ᵐ ω ∂p.law, Short (p.limit ω).tree := by
  filter_upwards [seeds_unit h, h.basic.2.2.2.2.1] with ω h1 h2
  exact short_closed.mem_of_tendsto (tendsto_pi_nhds.2 fun a => (h2 a).2.2.2) (.of_forall fun j => source_finite (h1 j) _ _)

end CriticalFK.P1791
#print axioms CriticalFK.P1791.short_ae
