import CriticalFK.P495RecordCharts
import CriticalFK.P495PairLimits

/-! P495: the numerical comparison, including the fair-side convention. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

def recordSphere (r : CutRecord) (p : Fin 3 → Sphere) (side : Bool) : SphereMarked :=
  (((r.1.1, r.1.2.1), p), r.1.2.2.1, recordSide r side)

theorem RecordGood.side_area {r : CutRecord} (hr : RecordGood r) (side : Bool) :
    ((r.1.1.2 : Measure Sphere) (sideDomain r.1.2.2.1 (recordSide r side))).toReal =
      if side then 1 - r.2.1.1.2 else r.2.1.1.2 := by
  have htwo := sideDomains_twoSides hr.central_simple hr.central_planar
  have hsum : ((r.1.1.2 : Measure Sphere) (sideDomain r.1.2.2.1 false)).toReal +
      ((r.1.1.2 : Measure Sphere) (sideDomain r.1.2.2.1 true)).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union htwo.disj htwo.openB.measurableSet, htwo.union,
      measure_compl (P170.trace_isClosed _).measurableSet (measure_ne_top _ _),
      hr.central_null, measure_univ, tsub_zero, ENNReal.toReal_one]
  have hv : r.2.1.1.2 =
      ((r.1.1.2 : Measure Sphere) (sideDomain r.1.2.2.1 r.1.2.2.2)).toReal := hr.valid.1.2.2.2.2.1
  cases side
  · exact hv.symm
  · cases hb : r.1.2.2.2 <;> simp only [recordSide, ↓reduceIte, hb, Bool.not_false, Bool.not_true] <;>
      rw [hb] at hv <;> linarith

theorem numbers_along {r : CutRecord} (hr : RecordGood r)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x : ℕ → FiniteMarked} {c : ℕ → P191.CutCode}
    (hc : ∀ j, FiniteCut (x j) (c j)) (hs : ∀ j, (x j).1.1 = n j)
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r))
    (p : Fin 3 → Sphere) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, P191.NumbersNear ε (x j) (recordSphere r p (x j).2.2) := by
  have harea : ∀ side : Bool, ∀ᶠ j in atTop,
      |markedFillingArea (x j) side -
        ((r.1.1.2 : Measure Sphere) (sideDomain r.1.2.2.1 (recordSide r side))).toReal| < ε := by
    intro side
    rw [hr.side_area side]
    exact (Metric.tendsto_nhds.1 (fillingArea_limit hn hc hs hnear side)) ε hε
  filter_upwards [harea false, harea true,
    (Metric.tendsto_nhds.1 (pair_perimeter_limit hnear false)) ε hε,
    (Metric.tendsto_nhds.1 (pair_perimeter_limit hnear true)) ε hε] with j ha hb hk hl
  obtain ⟨t, e, he⟩ := hc j
  have hp := he.2.2.1
  have hp₀ := congrArg Prod.fst hp
  have hp₁ := congrArg Prod.snd hp
  dsimp only at hp₀ hp₁
  refine ⟨?_, ?_, ?_⟩
  · intro flip
    cases flip <;> cases hx : (x j).2.2 <;> cases hh : r.1.2.2.2 <;>
      simp only [recordSphere, recordSide, hx, hh, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.not_true] at ha hb ⊢ <;> assumption
  · change |(S03.bluePerimeter _ _ : ℝ) / S03.B (x j).1.1 - intrinsicLength r.1.1 r.1.2.2.1| < ε
    rw [hr.length, hs j, ← hp₀]
    exact hk
  · change |(S03.redPerimeter _ _ : ℝ) / S03.B (x j).1.1 - intrinsicLength r.1.1 r.1.2.2.1| < ε
    rw [hr.length, hs j, ← hp₁]
    exact hl

#print axioms numbers_along
end CriticalFK.P495
