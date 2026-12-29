import CriticalFK.P954First

/-! P954: atoms and first marginal of the split-and-word law. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P954
open I01 S48 P798

/-- The law of the split. -/
def splitLaw (k : ℕ) : Measure S08.SideLengths := (volume : Measure unitInterval).map (splitOf k)

theorem splitLaw_apply (k : ℕ) (C : Set S08.SideLengths) :
    splitLaw k C = (volume : Measure unitInterval) {u | splitOf k u ∈ C} :=
  Measure.map_apply (splitOf_measurable k) .of_discrete

theorem wordLaw_apply (k : ℕ) (C : Set (S08.SideLengths × List F14.Step)) :
    wordLaw k C = ∫⁻ b, P480.stopLaw b {l | (b,l) ∈ C} ∂splitLaw k := by
  have hC : MeasurableSet C := (Set.to_countable C).measurableSet
  rw [wordLaw,Measure.bind_apply hC (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun b => ?_
  rw [Measure.map_apply (measurable_const.prodMk P480.stopWord_measurable) hC,P480.stopLaw,
    Measure.map_apply P480.stopWord_measurable .of_discrete]
  rfl

theorem wordLaw_atom (k : ℕ) (b : S08.SideLengths) (l : List F14.Step) :
    wordLaw k {(b,l)} = splitLaw k {b} * P480.stopLaw b {l} := by
  have h : (fun c => P480.stopLaw c {m | (c,m) ∈ ({(b,l)} : Set (S08.SideLengths × List F14.Step))}) =
      ({b} : Set S08.SideLengths).indicator fun _ => P480.stopLaw b {l} := by
    funext c
    by_cases hc : c = b
    · subst hc
      rw [Set.indicator_of_mem (Set.mem_singleton c)]
      congr 1
      ext m
      simp
    · rw [Set.indicator_of_notMem (by simpa using hc)]
      simp [hc]
  rw [wordLaw_apply,h,lintegral_indicator_const (measurableSet_singleton b),mul_comm]

theorem wordLaw_fst (k : ℕ) (C : Set S08.SideLengths) :
    wordLaw k {q | q.1 ∈ C} = splitLaw k C := by
  have h : (fun c => P480.stopLaw c {m | (c,m) ∈ ({q | q.1 ∈ C} : Set (S08.SideLengths × List F14.Step))}) =
      C.indicator fun _ => 1 := by
    funext c
    by_cases hc : c ∈ C
    · rw [Set.indicator_of_mem hc]
      simp [hc]
    · rw [Set.indicator_of_notMem hc]
      simp [hc]
  rw [wordLaw_apply,h,lintegral_indicator_const .of_discrete,one_mul]

end CriticalFK.P954
