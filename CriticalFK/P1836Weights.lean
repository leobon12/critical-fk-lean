import CriticalFK.P1830Links
import CriticalFK.P1816Defs
import CriticalFK.P1702Size
import CriticalFK.P85Loops
import CriticalFK.P659Weights
import CriticalFK.P659Starts
import CriticalFK.P483Step

/-! P1836: the normalized weight `heft` of a finite loop, and its limit s^5 exp(-s-1/s) for a loop of length s in the unit P. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1836
open I01 P704 P1830

/-- Factor of the scale alone: 32 log² P / (π⁴ P⁵). -/
def unitOf (P : ℝ) : ℝ := 32 * Real.log P ^ 2 / (Real.pi ^ 4 * P ^ 5)

/-- The normalized weight of a loop with k blue and l red links. -/
def heft (P : ℝ) (k l : ℕ) : ℝ :=
  if 0 < k ∧ S03.centralWindow k l then
    unitOf P * ((k + l) * Real.exp (-((k : ℝ) / P) - P / k) / (S03.f k * S03.f l)) else 0

theorem unitOf_pos {P : ℝ} (hP : 1 < P) : 0 < unitOf P := by
  have h1 := Real.log_pos hP
  have h2 := Real.pi_pos
  have h3 : 0 < P := by linarith
  unfold unitOf; positivity

theorem heft_nonneg {P : ℝ} (hP : 0 ≤ P) (k l : ℕ) : 0 ≤ heft P k l := by
  unfold heft
  split_ifs
  · have h1 := P659.f_pos k
    have h2 := P659.f_pos l
    unfold unitOf; positivity
  · exact le_rfl

/-- The weight of the loop i of the bare map b. -/
def heftAt (P : ℝ) (b : Bare) (i : Loops b) : ℝ :=
  heft P (S03.bluePerimeter (ST1.representative b.2.1) i) (S03.redPerimeter (ST1.representative b.2.1) i)

/-- The factor which is common to all loops of a map with k + 1 edges. -/
def common (P : ℝ) (k : ℕ) : ℝ := S03.normalizedZ (k + 1) / (4 * (k + 1) * P * unitOf P)

theorem common_pos {P : ℝ} (hP : 1 < P) (k : ℕ) : 0 < common P k := by
  have h1 := P659.normalizedZ_pos (Nat.succ_pos k)
  have h2 := unitOf_pos hP
  have h3 : 0 < P := by linarith
  unfold common; positivity

theorem loop_mass {P : ℝ} (hP : 1 < P) (b : Bare) (i : Loops b) :
    ∑ t with loopThrough b t = i, weightAt P b t = ENNReal.ofReal (common P b.1 * heftAt P b i) := by
  have hP0 : 0 < P := by linarith
  set k := S03.bluePerimeter (ST1.representative b.2.1) i with hk
  set l := S03.redPerimeter (ST1.representative b.2.1) i with hl
  have h1 : ∑ t with loopThrough b t = i, weightAt P b t = ∑ t ∈ linksOf b i, P659.startWeight P (b.1 + 1) k l := by
    symm
    have h2 : linksOf b i ⊆ Finset.univ.filter fun t => loopThrough b t = i := fun t ht => by
      simp only [linksOf, Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.1⟩
    refine (Finset.sum_congr rfl fun t ht => ?_).trans (Finset.sum_subset h2 fun t ht hn => weight_side fun hf => hn ?_)
    · simp only [linksOf, Finset.mem_filter] at ht
      have e : weightAt P b t = if t.2 = false then P659.startWeight P (b.1 + 1)
          (S03.bluePerimeter (ST1.representative b.2.1) (loopThrough b t))
          (S03.redPerimeter (ST1.representative b.2.1) (loopThrough b t)) else 0 := P659.palmWeight_eq P (palmAt b t fun _ => 0)
      rw [e, ite_eq_left ht.2.2, ht.2.1]
    · simp only [linksOf, Finset.mem_filter] at ht ⊢; exact ⟨ht.1, ht.2, hf⟩
  have h3 : (linksOf b i).card = k + l := P85.starts_card (ST1.representative b.2.1) i
  rw [h1, Finset.sum_const, h3, nsmul_eq_mul]
  unfold heftAt heft P659.startWeight
  rw [← hk, ← hl]
  split_ifs with h
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have f1 := P659.f_pos k
    have f2 := P659.f_pos l
    have u := unitOf_pos hP
    rw [perimeterDensity, ite_eq_left ⟨hP0, h.1⟩, common]
    push_cast
    field_simp
  · simp

/-- **The chance of a loop is its share of the weights.** -/
theorem chance_share {P : ℝ} (hP : 1 < P) (b : Bare) (i : Loops b) :
    chanceAt P b i = heftAt P b i / ∑ i : Loops b, heftAt P b i := by
  have hc := common_pos hP b.1
  have h0 (i : Loops b) : 0 ≤ heftAt P b i := heft_nonneg (by linarith) _ _
  have h1 : massAt P b = ENNReal.ofReal (common P b.1 * ∑ i : Loops b, heftAt P b i) := by
    rw [massAt, ← Finset.sum_fiberwise (s := Finset.univ) (g := loopThrough b), Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hc.le (h0 i)]
    exact Finset.sum_congr rfl fun i _ => loop_mass hP b i
  rw [chanceAt, loop_mass hP b i, h1, ENNReal.toReal_div, ENNReal.toReal_ofReal (mul_nonneg hc.le (h0 i)),
    ENNReal.toReal_ofReal (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => h0 i)), mul_div_mul_left _ _ hc.ne']

theorem total_pos {P : ℝ} (hP : 1 < P) {b : Bare} (h : massAt P b ≠ 0) : 0 < ∑ i : Loops b, heftAt P b i := by
  have h0 (i : Loops b) : 0 ≤ heftAt P b i := heft_nonneg (by linarith) _ _
  refine (Finset.sum_nonneg fun i _ => h0 i).lt_of_ne fun h1 => h ?_
  rw [massAt, ← Finset.sum_fiberwise (s := Finset.univ) (g := loopThrough b)]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [loop_mass hP b i, (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).1 h1.symm i hi]
  simp

/-! The limit. -/

/-- f k k² / log P → 8/π² if k/P converges to a positive number. -/
theorem f_limit {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {k : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hk : Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 s)) :
    Tendsto (fun j => S03.f (k j) * (k j : ℝ) ^ 2 / Real.log (P j)) atTop (𝓝 (8 / Real.pi ^ 2)) := by
  have hl : Tendsto (fun j => Real.log (P j)) atTop atTop := Real.tendsto_log_atTop.comp hP
  have hkr : Tendsto (fun j => (k j : ℝ)) atTop atTop := by
    refine (hk.pos_mul_atTop hs hP).congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    field_simp
  have hkn : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.1 hkr
  have h1 := P483.disk_bounds.2.1.comp hkn
  have h2 : Tendsto (fun j => Real.log (k j) / Real.log (P j)) atTop (𝓝 1) := by
    have a1 : Tendsto (fun j => Real.log ((k j : ℝ) / P j) / Real.log (P j)) atTop (𝓝 0) :=
      ((Real.continuousAt_log hs.ne').tendsto.comp hk).div_atTop hl
    have a2 := a1.add_const 1
    rw [zero_add] at a2
    refine a2.congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0, hkr.eventually_gt_atTop 0, hl.eventually_gt_atTop 0] with j b1 b2 b3
    rw [Real.log_div b2.ne' b1.ne']; field_simp; ring
  have h3 := (h1.mul h2).mul_const (8 / Real.pi ^ 2)
  rw [one_mul, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hkr.eventually_gt_atTop 1, hl.eventually_gt_atTop 0] with j b2 b3
  have b4 := Real.log_pos b2
  have hpi := Real.pi_pos
  simp only [Function.comp]
  field_simp

/-- **The weight of a large loop.** -/
theorem heft_limit {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {k l : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hk : Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 s)) (hl : Tendsto (fun j => (l j : ℝ) / P j) atTop (𝓝 s))
    (hw : ∀ᶠ j in atTop, S03.centralWindow (k j) (l j)) :
    Tendsto (fun j => heft (P j) (k j) (l j)) atTop (𝓝 (P1816.shape.weight s)) := by
  have hpi := Real.pi_pos
  have hc : (0 : ℝ) < 8 / Real.pi ^ 2 := by positivity
  have h1 := f_limit hP hs hk
  have h2 := f_limit hP hs hl
  have h3 : Tendsto (fun j => Real.exp (-((k j : ℝ) / P j) - ((k j : ℝ) / P j)⁻¹)) atTop (𝓝 (Real.exp (-s - s⁻¹))) :=
    (Real.continuous_exp.tendsto _).comp (hk.neg.sub (hk.inv₀ hs.ne'))
  have h4 := (((((hk.add hl).mul (hk.pow 2)).mul (hl.pow 2)).mul h3).div (h1.mul h2) (by positivity)).const_mul (32 / Real.pi ^ 4)
  have e : 32 / Real.pi ^ 4 * ((s + s) * s ^ 2 * s ^ 2 * Real.exp (-s - s⁻¹) / (8 / Real.pi ^ 2 * (8 / Real.pi ^ 2))) =
      P1816.shape.weight s := by
    have e1 : s ^ (5 : ℝ) = s ^ 5 := by exact_mod_cast Real.rpow_natCast s 5
    simp only [P1758.Shape.weight, P1816.shape, one_mul, one_div, e1]
    field_simp; ring
  rw [e] at h4
  refine h4.congr' ?_
  have k0 := hk.eventually (lt_mem_nhds hs)
  have l0 := hl.eventually (lt_mem_nhds hs)
  filter_upwards [hw, hP.eventually_gt_atTop 1, k0, l0] with j b1 b2 b3 b4
  have b5 : 0 < P j := by linarith
  have b6 : 0 < (k j : ℝ) := by by_contra h; exact absurd b3 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) b5.le))
  have b7 : 0 < (l j : ℝ) := by by_contra h; exact absurd b4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) b5.le))
  have b8 := Real.log_pos b2
  have f1 := P659.f_pos (k j)
  have f2 := P659.f_pos (l j)
  rw [heft, ite_eq_left ⟨by exact_mod_cast b6, b1⟩, unitOf]
  simp only [Pi.div_apply, inv_div]
  field_simp

end CriticalFK.P1836
