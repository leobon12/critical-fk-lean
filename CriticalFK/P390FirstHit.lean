import CriticalFK.P390Lines

/-! P390: U10.6-firsthit. It uses only that the tree laws
are probability measures, that the volume kernel is substochastic, and that the
mean volumes are positive and finite. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P390
open S19 F14

/-- First crossing at the end of a list of perimeters. -/
def Cross (P : ℝ) (l : List ℕ) : Prop := P < (l.getLastD 0 : ℝ) ∧ ∀ q ∈ l.dropLast, (q : ℝ) ≤ P

theorem firstCrossing_iff (P : ℝ) (t : RecursionTree) (a : List ℕ) :
    FirstCrossing P t a ↔ nodeAt a t ≠ none ∧ Cross P (perims t a) := by
  rw [FirstCrossing, Cross, perims_split]
  simp

/-- The kernel crosses for the first time at most once. -/
theorem cross_le_one (hK : ∀ p, ∑' q : ℕ+, K p q ≤ 1) (P : ℝ) (N p : ℕ) :
    ∑ n ∈ Finset.range N, pathSum K n (fun l => if Cross P l then 1 else 0) p ≤ 1 := by
  induction N generalizing p with
  | zero => simp
  | succ N ih =>
    have hrow : ∑' q, K p q ≤ 1 := by rw [tsum_nat_pnat, K_zero, zero_add]; exact hK p
    rw [Finset.sum_range_succ']
    by_cases hp : P < (p : ℝ)
    · have : ∀ n, pathSum K (n + 1) (fun l => if Cross P l then 1 else 0) p = 0 := by
        intro n
        rw [pathSum, ENNReal.tsum_eq_zero]
        intro q
        rw [pathSum_congr K n (G := fun _ => 0), pathSum_zero, mul_zero]
        intro l
        rw [ite_eq_right]
        intro h
        exact absurd (h.2 p (by simp)) (not_le.2 hp)
      rw [Finset.sum_eq_zero fun n _ => this n, zero_add]
      change (if Cross P [p] then (1 : ℝ≥0∞) else 0) ≤ 1
      split_ifs <;> simp
    · have h0 : pathSum K 0 (fun l => if Cross P l then 1 else 0) p = 0 := by
        rw [pathSum, ite_eq_right]
        exact fun h => hp (by simpa using h.1)
      have h1 : ∀ n, pathSum K (n + 1) (fun l => if Cross P l then 1 else 0) p =
          ∑' q, K p q * pathSum K n (fun l => if Cross P l then 1 else 0) q := by
        intro n
        rw [pathSum]
        refine tsum_congr fun q => ?_
        congr 1
        refine pathSum_congr K n fun l => if_congr ?_ rfl rfl
        have : (p : ℝ) ≤ P := not_lt.1 hp
        simp [Cross, this]
      rw [h0, add_zero]
      simp only [h1]
      rw [← Summable.tsum_finsetSum fun n _ => ENNReal.summable]
      simp only [← Finset.mul_sum]
      calc _ ≤ ∑' q, K p q * 1 := ENNReal.tsum_le_tsum fun q => mul_le_mul_right (ih q) _
        _ ≤ 1 := by simpa using hrow

theorem U10_6_firsthit_of (h1 : CriticalFK.S19.U10_5_kernel) (h2 : CriticalFK.S19.U10_5_volume) :
    CriticalFK.S19.U10_6_firsthit := by
  obtain ⟨-, hsub, -, htree, -, -⟩ := h1
  obtain ⟨-, hV, -⟩ := h2
  intro p hp P hP
  have hmean : ∫⁻ t, weightedLine meanVolume t (FirstCrossing P t) ∂ treeLaw p ≤
      meanVolume p := by
    rw [mean_line (hone_of htree) hV p hp _ (Cross P) (firstCrossing_iff P)]
    refine mul_le_of_le_one_right zero_le ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => cross_le_one (fun p => (hsub p).2) P N p
  refine ⟨hmean, ?_⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inr (hV p hp).1.ne') (Or.inr (hV p hp).2.ne), mul_comm]
  refine le_trans ?_ hmean
  set s := {t : RecursionTree | ∃ a, FirstCrossing P t a}
  have hs : MeasurableSet s := trivial
  rw [← lintegral_indicator_const hs]
  refine lintegral_mono fun t => ?_
  by_cases ht : t ∈ s
  swap
  · rw [indicator_of_notMem ht]; exact zero_le
  rw [indicator_of_mem ht]
  obtain ⟨a, ha⟩ := ht
  calc _ ≤ meanVolume (nodePerimeter t a) :=
        iInf_le (fun q : {q : ℕ // P < (q : ℝ)} => meanVolume q.val) ⟨_, ha.2.1⟩
    _ = if FirstCrossing P t a then meanVolume (nodePerimeter t a) else 0 :=
        (ite_eq_left ha).symm
    _ ≤ _ := ENNReal.le_tsum
        (f := fun a => if FirstCrossing P t a then meanVolume (nodePerimeter t a) else 0) a

end CriticalFK.P390
