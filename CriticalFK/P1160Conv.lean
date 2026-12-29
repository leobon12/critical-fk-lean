import CriticalFK.P1160Limit
import CriticalFK.P1153Node
import CriticalFK.P661
import CriticalFK.P1161Area

/-! P1160: the readings of one side converge to the node of the limit tree. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1160
open S48 I01 S03 P659

/-- Lifetime, area and path. -/
abbrev Part := ℝ≥0∞ × ℝ≥0∞ × S12.SidePath

def part (v : S12.PrimaryNode) : Part := (v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2.1)

theorem part_continuous : Continuous part := by unfold part; fun_prop

/-- Path of a caller from split and word. -/
def pathOf (P : ℝ) (b : S08.SideLengths) (l : List F14.Step) : S12.SidePath :=
  P661.sidesPath P fun i => (S08.runLengths b (l.take i)).getD b

theorem pathOf_caller {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (P : ℝ) :
    pathOf P (callerSplit x c) (callerSteps x c) = callerPath x c P := by
  rw [P661.callerPath_eq]
  unfold pathOf
  congr 1
  funext i
  rw [P661.callerSides_run]; rfl

/-- The numbers behind a reading. -/
def readPart (P : ℝ) (o : Obs) : ℝ × Part :=
  ((o.1 : ℝ) / P, match o.2 with
    | none => part (P661.nodePart (.inl ()))
    | some v => (ENNReal.ofReal (v.2.1.length / F05.peelingTime P), ENNReal.ofReal (pairAreaUnit P * (v.2.2 : ℝ)), pathOf P v.1 v.2.1))

theorem readPart_eq (P : ℝ) (s : Bool) (a : List ℕ) {x : PalmSample} (ht : x.2.2.2 = false) (hp : 0 < (codeDisk (readCode x) s).1) :
    readPart P (obs P660.ring_law s a x) =
      (((codeDisk (readCode x) s).1 : ℝ) / P, part (P661.nodePart (finitePrimary x P (pairAreaUnit P) (sideAddress s a)))) := by
  have h : obs P660.ring_law s a x = sideVal s a x := (sideVal_eq _ s a x ht).symm
  rw [h]
  unfold sideVal
  rw [ite_eq_left hp]
  unfold readPart finitePrimary
  dsimp only
  cases hc : finiteCaller x (sideAddress s a) with
  | none => rfl
  | some c =>
    simp only [Option.map_some, valOf, pathOf_caller]
    simp only [P661.nodePart, Sum.elim_inr, id, part, callerNode, callerSteps, List.length_map]

theorem window_of {P : ℝ} {x : PalmSample} (hx : palmWeight P x ≠ 0) (s : Bool) :
    |((codeDisk (readCode x) s).1 : ℝ) - palmBlue x| ≤ (palmBlue x : ℝ) ^ (3 / 4 : ℝ) := by
  have h := readCode_perimeters P660.ring_law hx
  cases s with
  | false =>
    change |(((readCode x).1.1 : ℕ) : ℝ) - _| ≤ _
    rw [h, sub_self, abs_zero]; positivity
  | true =>
    change |(((readCode x).1.2 : ℕ) : ℝ) - _| ≤ _
    rw [h]; exact (weight_support hx).2.2

/-- Both central perimeters have the same limit. -/
theorem side_limit {P : ℕ → ℝ} {x : ℕ → PalmSample} (hP : Tendsto P atTop atTop) (hx : ∀ j, palmWeight (P j) (x j) ≠ 0) {r : ℝ}
    (h : Tendsto (fun j => (palmBlue (x j) : ℝ) / P j) atTop (𝓝 r)) (s : Bool) :
    Tendsto (fun j => ((codeDisk (readCode (x j)) s).1 : ℝ) / P j) atTop (𝓝 r) := by
  have h1 : Tendsto (fun j => ((palmBlue (x j) : ℝ) / P j) ^ (3/4 : ℝ) * (P j) ^ (-(1/4) : ℝ)) atTop (𝓝 0) := by
    have h2 := (h.rpow_const (p := (3/4 : ℝ)) (.inr (by norm_num))).mul ((tendsto_rpow_neg_atTop (y := (1/4 : ℝ)) (by norm_num)).comp hP)
    rw [mul_zero] at h2; exact h2
  have h3 : Tendsto (fun j => ((codeDisk (readCode (x j)) s).1 : ℝ) / P j - (palmBlue (x j) : ℝ) / P j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hj, Real.div_rpow (Nat.cast_nonneg _) hj.le, div_mul_eq_mul_div, div_le_div_iff₀ hj (by positivity)]
    have h4 : (P j) ^ (-(1/4) : ℝ) * P j = (P j) ^ (3/4 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (P j)]
      rw [← Real.rpow_add hj]; norm_num
    rw [mul_assoc, h4]
    exact mul_le_mul_of_nonneg_right (window_of (hx j) s) (by positivity)
  have := h3.add h
  simpa using this

/-- **The readings converge.** -/
theorem read_tendsto {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (hP : Tendsto p.scale atTop atTop)
    (hx : ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0)
    (hn : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a)))
    (hr : 0 < (p.limit ω).perimeter []) (s : Bool) (a : List ℕ) :
    (∀ t, Tendsto (fun j => ((codeDisk (readCode (p.finite j ω)) t).1 : ℝ) / p.scale j) atTop (𝓝 ((p.limit ω).perimeter []))) ∧
    Tendsto (fun j => readPart (p.scale j) (obs P660.ring_law s a (p.finite j ω))) atTop
      (𝓝 ((p.limit ω).perimeter [], part (P661.nodePart ((p.limit ω).tree (sideAddress s a))))) := by
  have hv : ∃ v, (p.limit ω).tree [] = .inr v := by
    cases h : (p.limit ω).tree [] with
    | inl u => simp [PrimaryLimit.perimeter, PrimaryLimit.node, h] at hr
    | inr v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := hv
  have h1 := side_limit hP hx (P1153.blue_limit hP hv (hn []))
  refine ⟨h1, ?_⟩
  have h2 := (h1 s).prodMk_nhds ((part_continuous.tendsto _).comp ((P661.nodePart_continuous.tendsto _).comp (hn (sideAddress s a))))
  refine h2.congr' ?_
  filter_upwards [(h1 s).eventually (lt_mem_nhds hr), hP.eventually_gt_atTop 0] with j h3 h4
  have h5 : 0 < (codeDisk (readCode (p.finite j ω)) s).1 := by
    have := (div_pos_iff_of_pos_right h4).1 h3
    exact_mod_cast this
  exact (readPart_eq _ s a (weight_support (hx j)).1 h5).symm

theorem free_weight (P : ℝ) : ∀ᵐ x ∂pairLaw P, palmWeight P x ≠ 0 := by
  apply Measure.ae_smul_measure
  exact (ae_withDensity_iff (palmWeight_measurable P)).mpr (.of_forall fun x hx => hx)

theorem exact_weight (n : ℕ) (P : ℝ) : ∀ᵐ x ∂exactPalmLaw n P, palmWeight P x ≠ 0 := by
  apply Measure.ae_smul_measure
  exact (ae_withDensity_iff (palmWeight_measurable P)).mpr (.of_forall fun x hx => hx)

end CriticalFK.P1160
