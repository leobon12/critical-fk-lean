import CriticalFK.P1191Defs
import CriticalFK.P1300Plan

/-! P1191: two independent spatial Markov questions for the corrected readers.
The averaging, product-law identification and intersection of supported sets are proved.
There is no installation hypothesis: the assembly concludes the corrected target. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1191
open I01 P564

/-- PRIVATE UNIFORMS. Keep all actual disk fillings and the header fixed; resample only
the private tapes. Use `P1118.diskIndex_injective`, `diskIndex_separate` (P1118Keys),
`P1118.At.disjoint` (P1118Pieces), and `P562.reindexedTape_law` (P562Reindexed).
The essential extra step is that the exposed key, repaired ports and modes read no
private indices: deterministic injectivity alone does NOT prove this conditional law.
Control zero-perimeter and survivor exceptions along supported scales. -/
def Gap1 : Prop := Supported P1300.At.fixed (Tapes P1300.At.fixed)

/-- UNEXPLORED FILLINGS. No tape is tested. Given the raw key and the entry header,
resample nuisance fillings with the critical disk laws at their perimeters. Iterate
the exact peeling weights `S03.L3_2`, `S03.E3_3`, `S08.E5_1`; sum unlabelled fillings
and marks. Use P564DiskCode for the countable filling reader and P81DiskLaw for
normalization. Keep inherited modes in the conditioning; exclude exhausted entries
on a vanishing set. This does not require Gap1. -/
def Gap2 : Prop := Supported P1300.At.fixed (Fillings P1300.At.fixed)

/-- A formal separation of the two sources of randomness; no Markov fact is assumed here. -/
theorem fresh_of_tapes_fillings (R : P1300.At.Rules) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}
    (hT : Tapes R p c bound s) (hD : Fillings R p c bound s) : Fresh R p c bound s := by
  intro a ha I Φ B hΦ hB
  have h1 := hT a ha I Φ B hΦ hB
  have h2 := hD a ha I (fun j => tapeMean c I (Φ j)) B
    (fun j => tapeMean_measurable c I (hΦ j))
    (fun j e => tapeMean_bound c I (hB j) e)
  have he : ∀ j,
      (∫ z, ∫ d, tapeMean c I (Φ j) (entryHeader R p c j z,d)
          ∂fillingsLaw I (entryHeader R p c j z).2
          ∂conditional R p c bound j (a j)) =
      ∫ z, (∫ w, ∫ v, Φ j (w,entryHeader R p c j z,v)
          ∂freshDisks I (entryHeader R p c j z).2
          ∂blockTapesLaw c) ∂conditional R p c bound j (a j) := by
    intro j
    exact integral_congr_ae (.of_forall fun z =>
      tapeMean_fillings c I (hΦ j) (hB j) (entryHeader R p c j z))
  have hsum := h1.add h2
  simp only [zero_add] at hsum
  convert hsum using 1
  ext j
  rw [he]
  ring

/-- Intersect the two independently obtained full-measure sets of limiting scales. -/
theorem supported_fresh (R : P1300.At.Rules)
    (hT : Supported R (Tapes R)) (hD : Supported R (Fillings R)) : FreshStatement R := by
  intro Ω _ p F L hp c hc bound
  obtain ⟨A,hA,hT⟩ := hT Ω p F L hp c hc bound
  obtain ⟨B,hB,hD⟩ := hD Ω p F L hp c hc bound
  exact ⟨A ∩ B,hA.and hB,fun s hs => fresh_of_tapes_fillings R (hT s hs.1) (hD s hs.2)⟩

theorem Gap3_repaired_plan (h1 : Gap1) (h2 : Gap2) : FreshTapesRepaired :=
  supported_fresh P1300.At.fixed h1 h2

/-- The corrected readers of P1300 are installed in `I01`, so the corrected target is `P564.Gap3` itself. -/
theorem rules_same : CriticalFK.P1300.At.fixed = currentRules := by
  rw [CriticalFK.P1300.installed]; rfl

/-- THE PLAN. -/
theorem Gap3_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P564.Gap3 :=
  fresh_current (rules_same ▸ Gap3_repaired_plan h1 h2)

#print axioms Gap3_plan
#print axioms fresh_of_tapes_fillings
#print axioms Gap3_repaired_plan
end CriticalFK.P1191
