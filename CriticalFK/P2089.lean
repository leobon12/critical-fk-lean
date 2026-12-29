import CriticalFK.P2089Loose
import CriticalFK.P2089Drawn
import CriticalFK.P1987Plan

/-! P2089. **The chart draws itself** (`P1987.Gap2`): along a `Duel` the blueprint read off a chart is legal for large i, since then every
caller finds a target, and it is drawn with the key of the chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2089
open I01 P1402 P1893 P1987
open P1302 (callers readsTarget)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

/-- One chart whose loose callers may take a slot. -/
theorem own_all (hs : c.Separable) (D : Draft c P m x) (hx : codeAt c P m x = c) (h : ∀ a ∈ callers c, poolBirth x a ≠ a → ∃ v, P1988.May x a v) :
    ∃ B W, Legal c B W ∧ Drawn c P m x P (keyOf c P m x) B ∧ Aims c x B W ∧ ∀ a ∈ callers c, W.birth a = poolBirth x a := by
  have W := D.whole hx
  have hA : ∀ a ∈ callers c, H22.Shows c a (poolBirth x a) → ∃ j, targetPoolIndex x a = some j := by
    intro a ha hs
    rcases hs with hs | hs
    · exact P1988.reader_index D hs
    · obtain ⟨v, d, hd, h1, h2⟩ := h a ha (Ne.symm hs)
      exact Option.isSome_iff_exists.1 (D.2.2.2.2.2.2.1 a ha d hd ⟨v, h1, h2⟩)
  exact ⟨own c P m x, P1984.views x, own_legal W D.2.2.2.2.1 hA, own_drawn hs D hx, own_aims W hA, fun _ _ => rfl⟩

theorem Gap2_of : CriticalFK.P1987.Gap2 := by
  intro c hc bound P h1 hP ok _ s hs J M X J' K D
  have H : P1986.Run c (fun i => P (J i)) M X s := ⟨hc, hP.comp D.chart.late, fun j => h1 _, fun j => (D.chart.good j).2.1, D.kind,
    fun j => (D.chart.good j).2.2.1.2, hs, D.chart.near⟩
  have h2 : ∀ᶠ i in atTop, ∀ a ∈ (callers c).toFinset, poolBirth (X 0) a ≠ a → ∃ v, P1988.May (X i) a v := by
    refine (eventually_all_finset _).2 fun a ha => ?_
    by_cases hf : poolBirth (X 0) a = a
    · exact .of_forall fun _ h => absurd hf h
    · exact (may_ev H (List.mem_toFinset.1 ha) hf).mono fun _ h _ => h
  filter_upwards [h2] with i h2
  exact own_all hc (D.chart.good i).2.1 (D.code i) fun a ha hf => h2 a (List.mem_toFinset.2 ha) (by rw [← (D.kind 0 i).birth a ha]; exact hf)

end CriticalFK.P2089

#print axioms CriticalFK.P2089.Gap2_of
