import CriticalFK.P746Recover
import CriticalFK.P495Plan

/-! P746: Gap5 of the plan of P495 (`RecoveryFacts`): measurability of the numerical test, its
validity along near pairs, and the recovery of `SidesNear` from a successful round test. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P746
open P495 S48 S09 S08 ST3

theorem planNumeric_measurable (ε : ℝ) :
    MeasurableSet {q : FiniteMarked × CutRecord | planNumeric ε q.1 q.2} := by
  have hF (side : Bool) : Measurable (fun x : FiniteMarked => markedFillingArea x side) :=
    P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl
  have hk : Measurable (fun x : FiniteMarked =>
      (S03.bluePerimeter (ST1.representative x.1.2.1) x.2.1 : ℝ) / S03.B x.1.1) :=
    P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl
  have hl : Measurable (fun x : FiniteMarked =>
      (S03.redPerimeter (ST1.representative x.1.2.1) x.2.1 : ℝ) / S03.B x.1.1) :=
    P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl
  have ha : Measurable (fun r : CutRecord => r.2.1.1.2) := measurable_snd.fst.fst.snd
  have hp : Measurable (fun r : CutRecord => r.2.1.1.1) := measurable_snd.fst.fst.fst
  have hA (side : Bool) : Measurable
      (fun r : CutRecord => if side then 1 - r.2.1.1.2 else r.2.1.1.2) := by
    cases side
    · exact ha
    · exact measurable_const.sub ha
  have hlt {f : FiniteMarked → ℝ} {g : CutRecord → ℝ} (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {q : FiniteMarked × CutRecord | |f q.1 - g q.2| < ε} :=
    measurableSet_lt ((hf.comp measurable_fst).sub (hg.comp measurable_snd)).abs measurable_const
  have h₀ : MeasurableSet {q : FiniteMarked × CutRecord | ∀ side : Bool,
      |markedFillingArea q.1 side - (if side then 1 - q.2.2.1.1.2 else q.2.2.1.1.2)| < ε} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun side => hlt (hF side) (hA side)
  exact h₀.inter ((hlt hk hp).inter (hlt hl hp))

theorem planNumeric_along {r : CutRecord} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x : ℕ → FiniteMarked} {c : ℕ → P191.CutCode}
    (hc : ∀ j, FiniteCut (x j) (c j)) (hs : ∀ j, ((x j).1.1 : ℕ) = n j)
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, planNumeric ε (x j) r := by
  filter_upwards [(Metric.tendsto_nhds.1 (fillingArea_limit hn hc hs hnear false)) ε hε,
    (Metric.tendsto_nhds.1 (fillingArea_limit hn hc hs hnear true)) ε hε,
    (Metric.tendsto_nhds.1 (pair_perimeter_limit hnear false)) ε hε,
    (Metric.tendsto_nhds.1 (pair_perimeter_limit hnear true)) ε hε] with j ha hb hk hl
  obtain ⟨t, e, he⟩ := hc j
  have hp₀ := congrArg Prod.fst he.2.2.1
  have hp₁ := congrArg Prod.snd he.2.2.1
  dsimp only at hp₀ hp₁
  refine ⟨fun side => ?_, ?_, ?_⟩
  · cases side
    · exact ha
    · exact hb
  · rw [hs j, ← hp₀]
    exact hk
  · rw [hs j, ← hp₁]
    exact hl

theorem numbersNear_of_planNumeric {r : CutRecord} (hr : RecordGood r) {ε : ℝ}
    {x : FiniteMarked} (h : planNumeric ε x r) (p : Fin 3 → Sphere) :
    P191.NumbersNear ε x (recordSphere r p x.2.2) := by
  obtain ⟨hA, hk, hl⟩ := h
  have ha := hA false
  have hb := hA true
  rw [← hr.side_area false] at ha
  rw [← hr.side_area true] at hb
  refine ⟨?_, ?_, ?_⟩
  · intro flip
    cases flip <;> cases hx : x.2.2 <;> cases hh : r.1.2.2.2 <;>
      simp only [recordSphere, recordSide, hh, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.not_true] at ha hb ⊢ <;> assumption
  · change |_ - intrinsicLength r.1.1 r.1.2.2.1| < ε
    rw [hr.length]
    exact hk
  · change |_ - intrinsicLength r.1.1 r.1.2.2.1| < ε
    rw [hr.length]
    exact hl

theorem Gap5_of : CriticalFK.P495.Gap5 := by
  refine ⟨planNumeric_measurable,
    fun r _ n hn x c hc hs hnear ε hε => planNumeric_along hn hc hs hnear hε, ?_⟩
  intro L ε hε hsmall x r hr hL p ht m y hdist hnum
  obtain ⟨G₀, G₁, η₀, η₁, hg, hpt⟩ := roundFullTest_witness hr hL p hε hsmall ht
  have hnum' : planNumeric (20 * ε) (remark x m) r := hnum
  exact Seamed.with_marks hr (hg.remark m) y
    (fun i => (hpt (m.val i) (y i) (hdist i)).1)
    (fun i => (hpt (m.val i) (y i) (hdist i)).2)
    (numbersNear_of_planNumeric hr hnum' y)

#print axioms Gap5_of
end CriticalFK.P746
