import CriticalFK.P495Pairs
import CriticalFK.P495CutArea
import CriticalFK.P70Units
import CriticalFK.P188Limit

/-! P495: numerical limits extracted from almost sure exact-pair nearness. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S03

theorem pair_perimeter_limit {n : ℕ → ℕ} {c : ℕ → P191.CutCode} {z : PairSample}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) z) (side : Bool) :
    Tendsto (fun j => ((codeDisk (c j) side).1 : ℝ) / B (n j)) atTop (𝓝 z.1.1.1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [h ε hε] with j hj
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ := hj
  cases side
  · simpa only [codeDisk, Bool.false_eq_true, ↓reduceIte, Real.dist_eq] using h3
  · simpa only [codeDisk, ↓reduceIte, Real.dist_eq] using h4

theorem pair_area_limit {n : ℕ → ℕ} {c : ℕ → P191.CutCode} {z : PairSample}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) z) (side : Bool) :
    Tendsto (fun j => (diskVolume (codeDisk (c j) side).2 : ℝ) / (2 * n j))
      atTop (𝓝 (if side then 1 - z.1.1.2 else z.1.1.2)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [h ε hε] with j hj
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7⟩ := hj
  cases side
  · change dist ((diskVolume (c j).2.2.1 : ℝ) / (2 * n j)) z.1.1.2 < ε
    rw [Real.dist_eq]; exact h5
  · change dist ((diskVolume (c j).2.2.2 : ℝ) / (2 * n j)) (1 - z.1.1.2) < ε
    rw [Real.dist_eq]; exact h6

theorem pair_ring_negligible {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c : ℕ → P191.CutCode} {z : PairSample}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) z) :
    Tendsto (fun j => ((c j).1.1 + (c j).1.2 : ℕ) / (2 * (n j : ℝ))) atTop (𝓝 0) := by
  have hsum := (pair_perimeter_limit h false).add (pair_perimeter_limit h true)
  have ht := (hsum.mul (P70.B_div_tendsto.comp hn)).div_const 2
  simp only [mul_zero, zero_div] at ht
  apply ht.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with j hj
  have hB := (P70.units_positive (n j) hj).1.ne'
  change ((↑(c j).1.1 / B (n j) + ↑(c j).1.2 / B (n j)) * (B (n j) / ↑(n j))) / 2 = _
  rw [Nat.cast_add, ← add_div]
  field_simp

/-- Both discrete perimeters diverge when the limiting perimeter is positive. -/
theorem pair_perimeter_top {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c : ℕ → P191.CutCode} {z : PairSample} (hs : 0 < z.1.1.1)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) z) (side : Bool) :
    Tendsto (fun j => (codeDisk (c j) side).1) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).1
  apply ((pair_perimeter_limit h side).pos_mul_atTop hs (P70.B_tendsto.comp hn)).congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with j hj
  exact div_mul_cancel₀ _ (P70.units_positive (n j) hj).1.ne'

/-- The normalization in the disk frame converges to the inverse square of the sphere perimeter. -/
theorem pair_area_unit_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {c : ℕ → P191.CutCode} {z : PairSample} (hs : 0 < z.1.1.1)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) z) (side : Bool) :
    Tendsto (fun j => 2 * (n j : ℝ) * areaUnit (codeDisk (c j) side).1)
      atTop (𝓝 (z.1.1.1 ^ 2)⁻¹) := by
  let k : ℕ → ℕ := fun j => (codeDisk (c j) side).1
  have hk : Tendsto k atTop atTop := pair_perimeter_top hn hs h side
  have hp := pair_perimeter_limit h side
  have hw : ∀ᶠ j in atTop, z.1.1.1 / 2 ≤ k j / B (n j) ∧ k j / B (n j) ≤ 2 * z.1.1.1 := by
    filter_upwards [hp.eventually (lt_mem_nhds (half_lt_self hs)),
      hp.eventually (gt_mem_nhds (show z.1.1.1 < 2 * z.1.1.1 by linarith))] with j h1 h2
    exact ⟨h1.le, h2.le⟩
  have hlog : Tendsto (fun j => 2 * Real.log (k j) / Real.log (n j)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hw, hn.eventually (P188.log_ratio (uhi := 2 * z.1.1.1) (half_pos hs) (half_pos hε))]
      with j hj hl
    exact (show |2 * Real.log (k j) / Real.log (n j) - 1| ≤ ε / 2 from hl _ hj.1 hj.2).trans_lt (half_lt_self hε)
  have ht := (hlog.pow 2).div (hp.pow 2) (pow_ne_zero 2 hs.ne')
  simp only [one_pow, one_div] at ht
  apply ht.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 2), hk.eventually (eventually_ge_atTop 2)] with j hnj hkj
  have hB := (P70.units_positive (n j) hnj).1
  have hL : 0 < Real.log (n j) := Real.log_pos (by exact_mod_cast (show 1 < n j by omega))
  have he := P188.unit_change hB hL hkj
  change (2 * Real.log (k j) / Real.log (n j)) ^ 2 / ((k j : ℝ) / B (n j)) ^ 2 =
    2 * (n j : ℝ) * (8 / Real.pi ^ 2 * S03.v (k j))
  calc
    _ = (8 / Real.pi ^ 2) * (2 * (n j : ℝ) * S03.v (k j)) := by
      rw [he]; field_simp
    _ = _ := by ring

/-- The fixed-root area readings in `SidesNear` inherit the exact-pair volume limits. -/
theorem fillingArea_limit {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x : ℕ → FiniteMarked} {c : ℕ → P191.CutCode} {z : PairSample}
    (hcut : ∀ j, FiniteCut (x j) (c j)) (hsize : ∀ j, (x j).1.1 = n j)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) z) (side : Bool) :
    Tendsto (fun j => markedFillingArea (x j) side) atTop
      (𝓝 (if side then 1 - z.1.1.2 else z.1.1.2)) := by
  have hd : Tendsto (fun j => markedFillingArea (x j) side -
      (diskVolume (codeDisk (c j) side).2 : ℝ) / (2 * n j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (Filter.Eventually.of_forall fun j => ?_) (pair_ring_negligible hn h)
    simpa only [Real.norm_eq_abs, hsize j] using cut_fillingArea (hcut j) side
  simpa only [zero_add, sub_add_cancel] using hd.add (pair_area_limit h side)

#print axioms pair_area_unit_limit
#print axioms fillingArea_limit
end CriticalFK.P495
