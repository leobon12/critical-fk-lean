import CriticalFK.P495CollarArea
import CriticalFK.P495PairLimits

/-! P495: collar areas converge in the sphere normalization, uniformly over closed tests. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem scaled_measure_bound {p q : ℝ≥0∞} (hp : p ≤ 1) (hq : q ≤ 1)
    {C D δ R ε : ℝ} (hC : 0 < C) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (he : |C - D| + δ + R ≤ C * ε)
    (h : ENNReal.ofReal C * p ≤ ENNReal.ofReal D * q + ENNReal.ofReal δ + ENNReal.ofReal R) :
    p ≤ q + ENNReal.ofReal ε := by
  have hpfin : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have hqfin : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hdq : ENNReal.ofReal D * q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqfin
  have hh := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hdq ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC.le, ENNReal.toReal_ofReal hD,
    ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal hR] at hh
  have hq1 : q.toReal ≤ 1 := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hq
  have hq0 : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  have hab := le_abs_self (D - C)
  rw [abs_sub_comm] at hab
  have hh' : (D - C) * q.toReal ≤ |C - D| :=
    (mul_le_mul_of_nonneg_right hab hq0).trans
      (by nlinarith [abs_nonneg (C - D)])
  apply (ENNReal.toReal_le_toReal hpfin (by finiteness)).mp
  rw [ENNReal.toReal_add hqfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
  nlinarith

theorem pair_ring_unit_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c : ℕ → P191.CutCode} {z : PairSample} (hs : 0 < z.1.1.1)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) z) (side : Bool) :
    Tendsto (fun j => (((c j).1.1 + (c j).1.2 : ℕ) : ℝ) * areaUnit (codeDisk (c j) side).1)
      atTop (𝓝 0) := by
  have hh := (pair_ring_negligible hn h).mul (pair_area_unit_limit hn hs h side)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  have hnj : (n j : ℝ) ≠ 0 := by exact_mod_cast (show n j ≠ 0 by omega)
  field_simp

theorem area_tolerance_along {r : CutRecord} (hr : RecordGood r) (side : Bool)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x : ℕ → FiniteMarked}
    (hsize : ∀ j, (x j).1.1 = n j) {c : ℕ → P191.CutCode}
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r))
    (H : Sphere ≃ₜ Sphere)
    (he : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension (r.2.2.1 side) z)
    {S : Set Sphere} (hS : H '' closedDisc = S)
    (hsub : sideDomain r.1.2.2.1 (recordSide r side) ⊆ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ j in atTop, ∀ (u : ℝ) (e) (F : Frame (codeDisk (c j) side))
      (G : Source (x j).1 ≃ₜ Sphere) (η : SourceLoop (x j).1 → ParametrizedLoop),
      Collar (x j) (c j) e side F G η → FlagsNear δ ∅ F → AreaNear δ ∅ F (sideDisk (recordPair r) side u) →
      ∀ A : Set Sphere, IsClosed A → placedArea (x j).1 (G.trans H) (A ∩ S) ≤
        (r.1.1.2 : Measure Sphere) (Metric.thickening ε A ∩ S) + ENNReal.ofReal ε := by
  have hs : 0 < r.2.1.1.1 := hr.valid.1.1
  let D : ℝ := (r.2.1.1.1 ^ 2)⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨a, ha, hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) ε hε
  let δ := min (a / 4) (D * ε / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδe : δ < D * ε := (min_le_right _ _).trans_lt (by nlinarith)
  have hunit := pair_area_unit_limit hn hs hnear side
  change Tendsto _ atTop (𝓝 D) at hunit
  have hring := pair_ring_unit_limit hn hs hnear side
  have hdiff : Tendsto (fun j =>
      |2 * (n j : ℝ) * areaUnit (codeDisk (c j) side).1 - D| + δ +
        (((c j).1.1 + (c j).1.2 : ℕ) : ℝ) * areaUnit (codeDisk (c j) side).1 -
        2 * (n j : ℝ) * areaUnit (codeDisk (c j) side).1 * ε)
      atTop (𝓝 (δ - D * ε)) := by
    simpa only [sub_self, abs_zero, zero_add, add_zero] using
      ((((hunit.sub_const D).abs).add_const δ).add hring).sub (hunit.mul_const ε)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hdiff.eventually (gt_mem_nhds (sub_neg.mpr hδe)),
    hunit.eventually (lt_mem_nhds hD)] with j hj hC u e F G η hc hf harea A hA
  refine scaled_measure_bound
    (R := (((c j).1.1 + (c j).1.2 : ℕ) : ℝ) * areaUnit (codeDisk (c j) side).1) ?_ ?_ hC hD.le hδ.le
    (mul_nonneg (Nat.cast_nonneg _) (areaUnit_nonneg _)) hε.le (by linarith) ?_
  · exact prob_le_one
  · exact prob_le_one
  · have hh := collar_chart_area_bound hr side H he hS hsub hc hδ hf harea
      (fun v w hvw => hm (hvw.trans (by have hd := min_le_left (a / 4) (D * ε / 4); dsimp [δ] at *; linarith))) A hA
    simpa only [hsize j] using hh

#print axioms area_tolerance_along
end CriticalFK.P495
