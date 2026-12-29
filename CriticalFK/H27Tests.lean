import CriticalFK.H27Closed
import CriticalFK.P472Curve
import CriticalFK.S44Glue
import CriticalFK.P208Assembly
import CriticalFK.P1628
import CriticalFK.P202Loops

/-! H27 (reader): tests of meaning on the closed theorems of `H27Closed`. No hypothesis anywhere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.H27
open S07 S44

/-- P5.3 at EVERY split, from the closed chain. -/
theorem p53 : S44.P5_3 :=
  S44.P5_3_of readM law (S44.P5_3_mixed_of clock (P472.Q16_curve_of crit trunk loops meet dense clock readM law)
    (P472.Q16_exact_of crit trunk loops meet dense clock readM law))

/-- Proposition 6.1, all five parts. -/
theorem p61 : S10.P6_1 := P208.P6_1_of u61b u61h local61 geometry61

/-- U6.1c (loops), U6.1f without Lemmas 6.2 to 6.4. -/
theorem u61c : S10.U6_1c_loops := P202.U6_1c_loops_of u61a u61b
theorem u61f : S10.U6_1f := P1628.U6_1f_of u61b u61c
theorem u61fm : S10.U6_1f_measurability := P1628.U6_1f_measurability_of u61b

/-- The samples have mass one, the start is the prescribed split, the end is positive and finite, the path is positive before the end and 0 after it, and never
jumps on both sides at once. -/
theorem test_path (s u : ℝ) (hs : 0 < s) (h0 : 0 < u) (h1 : u < 1) :
    IsProbabilityMeasure (cutLaw (s * u, s * (1 - u))) ∧ ∀ᵐ p ∂cutLaw (s * u, s * (1 - u)),
      let v := branchPath (cutReadout 2 p)
      v.2.val 0 = (s * u, s * (1 - u)) ∧ 0 < v.1 ∧ v.1 < ⊤ ∧ (∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → 0 < (v.2.val t).1 ∧ 0 < (v.2.val t).2) ∧
        (∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0) ∧ ∀ t, sideJump v .left t = 0 ∨ sideJump v .right t = 0 := by
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant := ⟨mul_pos hs h0, mul_pos hs (sub_pos.2 h1)⟩
  obtain ⟨hR, ⟨hP, hl, -⟩, -⟩ := p53 s u hs h0 h1
  refine ⟨hP, ?_⟩
  have hm := measurable_branchPath.comp_aemeasurable hR.1
  have a := P766.corner_start hz
  have b := (P149.L5_1_of.2 _ hz).2.1
  rw [← hl] at a b
  filter_upwards [ae_of_ae_map hm a, ae_of_ae_map hm b] with p a b
  exact ⟨a.2, b.1, b.2.1, b.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2⟩

/-- Every cut disk has positive perimeter, a positive time before the end, the side and the sign of its jump. -/
theorem test_cuts (s u : ℝ) (hs : 0 < s) (h0 : 0 < u) (h1 : u < 1) : ∀ᵐ p ∂cutLaw (s * u, s * (1 - u)),
    let b := cutReadout 2 p
    ∀ n c, b.exploration.offspring n = some c → 0 < c.perimeter ∧ 0 < c.time ∧ (c.time : ℝ≥0∞) < (branchPath b).1 ∧
      ∃ a, toBool a = c.side ∧ (if c.positive then c.perimeter else -c.perimeter) = sideJump (branchPath b) a c.time := by
  filter_upwards [(p53 s u hs h0 h1).2.2] with p hp b n c hc
  obtain ⟨a, a1, a2, a3, a4⟩ := hp.2.2.2.2.1.1 n c hc
  refine ⟨by rw [a3]; exact abs_pos.2 a2.2.2, a2.1, a2.2.1, a, a1, ?_⟩
  by_cases h : c.positive = true
  · rw [ite_eq_left h, a3, abs_of_pos (a4.1 h)]
  · rw [ite_eq_right h, a3, abs_of_nonpos (not_lt.1 (mt a4.2 h)), neg_neg]

/-- There are positive cuts on both sides before every positive time (so the clock is no quotient of junk). -/
theorem test_clock (s u : ℝ) (hs : 0 < s) (h0 : 0 < u) (h1 : u < 1) : ∀ᵐ p ∂cutLaw (s * u, s * (1 - u)),
    let v := branchPath (cutReadout 2 p)
    ∀ H : ℝ≥0, 0 < H → (H : ℝ≥0∞) < v.1 → ∀ a, ∃ t ≤ H, 0 < sideJump v a t := by
  filter_upwards [(p53 s u hs h0 h1).2.2] with p hp v H hH hv a
  by_contra hc
  push Not at hc
  obtain ⟨n, hn⟩ := ((hp.2.2.2.2.2 H hv a).2 (H : ℝ) hH).exists
  have h := hn H le_rfl
  have e : positiveCount (branchPath (cutReadout 2 p)) a ((1 / 2 : ℝ) ^ n) H = 0 := by
    unfold positiveCount
    rw [show {m | ∃ j, jumpEnumeration (branchPath (cutReadout 2 p)) m = some j ∧ j.2 = a ∧ j.1 ≤ H ∧
      (1 / 2 : ℝ) ^ n < sideJump (branchPath (cutReadout 2 p)) a j.1} = ∅ from ?_]
    · simp
    · ext m
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨j, -, -, h2, h3⟩
      exact absurd (hc j.1 h2) (not_le.2 ((by positivity : (0 : ℝ) < (1 / 2) ^ n).trans h3))
  rw [e, mul_zero, zero_sub, abs_neg, abs_of_pos (show (0 : ℝ) < H from hH)] at h
  exact lt_irrefl _ h

/-- The stored path is not the fallback: at almost every time it is the split of the remaining disk in its own boundary measure, first the arc which runs
counterclockwise from the tip to the target; and it is the path of the cut disks. -/
theorem test_raw : ForSplits fun z => ∀ᵐ p ∂cutLaw z, (∀ᵐ t : ℝ, 0 < t → (S05.lengthReadout 2 p.1 p.2).val t.toNNReal = S05.rawSplit 2 p.1 p.2 t.toNNReal) ∧
    S05.lengthReadout 2 p.1 p.2 = P766.jumpReadout 2 p.1 p.2 := by
  intro s hs
  filter_upwards [P766.J.raw_cut hyp s hs, P766.length_cut hyp s hs] with u h1 h2
  filter_upwards [h1, h2] with p a b
  exact ⟨by rw [b]; exact a, b⟩

/-- Rates at the critical value: jump density `du/(2u²)` for both signs, and the count of the positive jumps of both sides in `(ε, 2ε]` is `1/(2ε)`. -/
theorem test_rates (b : Bool) (ε : ℝ) (hε : 0 < ε) : S05.jumpCoefficient 2 b = 1 / 2 ∧ S05.countRate 2 ε = 1 / (2 * ε) := by
  have hk : S05.index 2 = 1 := by norm_num [S05.index, S05.kappa]
  refine ⟨by cases b <;> simp [S05.jumpCoefficient, hk], ?_⟩
  unfold S05.countRate
  rw [hk, mul_one, Real.cos_pi, Real.rpow_neg_one, Real.rpow_neg_one]
  field_simp; norm_num

end CriticalFK.H27

#print axioms CriticalFK.H27.p53
#print axioms CriticalFK.H27.p61
#print axioms CriticalFK.H27.u61f
#print axioms CriticalFK.H27.u61fm
#print axioms CriticalFK.H27.test_path
#print axioms CriticalFK.H27.test_cuts
#print axioms CriticalFK.H27.test_clock
#print axioms CriticalFK.H27.test_raw
#print axioms CriticalFK.H27.test_rates
