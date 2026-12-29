import CriticalFK.P2027Std
import CriticalFK.P1990Flags

/-! P2027, part 7: with Borel flags the readings are Borel (`seeX_measurable`, `seeY_measurable`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990 P1998 P2085
open P1897 (bk af)

section Readings
variable {g : ℕ → Keep × Keep → ℕ} {β : ℕ → Keep × Keep → Bool} {β₀ : Keep × Keep → Bool} (hg : ∀ k, Measurable (g k)) (hβ : ∀ k, Measurable (β k)) (hβ₀ : Measurable β₀)
  {V : Set Sph} (hV : MeasurableSet V)
include hg hβ hβ₀ hV

theorem seeX_measurable : Measurable fun p : (Keep × Keep) × Ends => seeX V (fun k => dec (g k p.1)) (fun k => β k p.1) (β₀ p.1) p.1.1.2 p.2 := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) ?_
  · have h : Measurable fun q : (ℕ × Bool) × ((Keep × Keep) × Ends) => (dec q.1.1).elim blank fun _ => read pole V q.1.2 0 (put q.2.1.1.2 k (q.2.2.1 k)) := by
      refine measurable_from_prod_countable_right fun i => ?_
      obtain ⟨i,c⟩ := i
      cases h : dec i with
      | none => simp only [h, Option.elim_none]; exact measurable_const
      | some b =>
        simp only [h, Option.elim_some]
        exact (read_measurable pole hV _ _).comp ((put_measurable k).comp (measurable_fst.fst.snd.prodMk ((measurable_pi_apply k).comp measurable_snd.fst)))
    exact h.comp ((((hg k).comp measurable_fst).prodMk ((hβ k).comp measurable_fst)).prodMk measurable_id)
  · have h : Measurable fun q : Bool × Sph => spotX V q.1 q.2 := measurable_from_prod_countable_right fun i => readSource_measurable pole hV (if i = true then 1 else 0)
    exact h.comp ((hβ₀.comp measurable_fst).prodMk measurable_snd.snd)

theorem seeY_measurable {z a : ℂ} (ha : a ≠ 0) : Measurable fun p : (Keep × Keep) × Ends => seeY z a V (fun k => dec (g k p.1)) (fun k => β k p.1) (β₀ p.1) p.1.2.2 p.2 := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) ?_
  · have h : Measurable fun q : (ℕ × Bool) × ((Keep × Keep) × Ends) => (dec q.1.1).elim blank fun b => read pole V q.1.2 0 (carry z a (put q.2.1.2.2 b (q.2.2.1 b))) := by
      refine measurable_from_prod_countable_right fun i => ?_
      obtain ⟨i,c⟩ := i
      cases h : dec i with
      | none => simp only [h, Option.elim_none]; exact measurable_const
      | some b =>
        simp only [h, Option.elim_some]
        exact (read_measurable pole hV _ _).comp ((carry_measurable ha).comp ((put_measurable b).comp (measurable_fst.snd.snd.prodMk ((measurable_pi_apply b).comp measurable_snd.fst))))
    exact h.comp ((((hg k).comp measurable_fst).prodMk ((hβ k).comp measurable_fst)).prodMk measurable_id)
  · have h : Measurable fun q : Bool × Sph => spotX V q.1 q.2 := measurable_from_prod_countable_right fun i => readSource_measurable pole hV (if i = true then 1 else 0)
    exact h.comp ((hβ₀.comp measurable_fst).prodMk ((aff_measurable ha).comp measurable_snd.snd))

end Readings
end CriticalFK.P2027
