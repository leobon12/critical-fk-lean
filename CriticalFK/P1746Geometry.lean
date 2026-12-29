import CriticalFK.P546PlanDefs
import CriticalFK.P02InternalLocal
import CriticalFK.P02Exhaustion

/-! P1746: the deterministic part of the reference cutoffs. The metric of a big chart is compared with the metrics of two
annuli around one centre: every curve which goes the distance ρ r pays for a piece inside the annulus. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1746
open P02

variable {O : Window}

/-- The part of a curve up to the time s. -/
def upTo (p : C(unitInterval, O)) (s : unitInterval) : C(unitInterval, O) :=
  ⟨fun t => p (t * s), p.continuous.comp (continuous_id.mul continuous_const)⟩

theorem upTo_length (d : Distance O) (p : C(unitInterval, O)) (s : unitInterval) :
    curveLength d (upTo p s) ≤ curveLength d p := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 => ?_
  let t' : ℕ → unitInterval := fun i => if i ≤ n then t i * s else 1
  have hm : Monotone t' := by
    intro i j hij
    simp only [t']
    by_cases hj : j ≤ n
    · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
      exact mul_le_mul_left (ht hij) s
    · rw [ite_eq_right hj]; exact unitInterval.le_one' 
  have h2 : ∑ i ∈ Finset.range n, d (upTo p s (t i), upTo p s (t (i + 1))) ≤
      ∑ i ∈ Finset.range (n + 1), d (p (t' i), p (t' (i + 1))) := by
    rw [Finset.sum_range_succ]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) le_self_add
    have hi' := Finset.mem_range.1 hi
    simp only [t', ite_eq_left hi'.le, ite_eq_left (Nat.succ_le_of_lt hi')]
    rfl
  refine h2.trans ?_
  refine le_iSup_of_le (n + 1) (le_iSup_of_le t' (le_iSup_of_le hm (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))))
  · simp [t', h0]
  · simp [t']

/-- The distance from an intermediate point to the end is at most the length. -/
theorem dist_end_le (d : Distance O) (p : C(unitInterval, O)) (s : unitInterval) :
    d (p s, p 1) ≤ curveLength d p := by
  let t : ℕ → unitInterval := fun i => if i = 0 then 0 else if i = 1 then s else 1
  have hm : Monotone t := monotone_nat_of_le_succ fun i => by
    rcases i with _ | _ | i
    · simp [t]
    · simpa [t] using unitInterval.le_one'
    · simp [t]
  have h : d (p s, p 1) ≤ ∑ i ∈ Finset.range 2, d (p (t i), p (t (i + 1))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [t]
  exact h.trans (le_iSup_of_le 2 (le_iSup_of_le t (le_iSup_of_le hm (le_iSup_of_le (by simp [t])
    (le_iSup_of_le (by simp [t]) le_rfl)))))

/-- First arrival at the distance s from the start. -/
theorem first_arrival (p : C(unitInterval, O)) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ dist (p 1).1 (p 0).1) :
    ∃ t₀ : unitInterval, dist (p t₀).1 (p 0).1 = s ∧ ∀ t ≤ t₀, dist (p t).1 (p 0).1 ≤ s := by
  have hc : Continuous fun t : unitInterval => dist (p t).1 (p 0).1 :=
    (continuous_subtype_val.comp p.continuous).dist continuous_const
  have h0 : dist (p 0).1 (p 0).1 = 0 := dist_self _
  have hne : {t : unitInterval | dist (p t).1 (p 0).1 = s}.Nonempty := by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one (α := unitInterval)) hc.continuousOn
      (show s ∈ Icc (dist (p 0).1 (p 0).1) (dist (p 1).1 (p 0).1) from ⟨by rw [h0]; exact hs, h⟩)
    exact ⟨t, ht⟩
  obtain ⟨t₀, ht₀, hmin⟩ := (isClosed_eq hc continuous_const).isCompact.exists_isLeast hne
  refine ⟨t₀, ht₀, fun t ht => ?_⟩
  by_contra hlt
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ t from unitInterval.nonneg') hc.continuousOn
    (show s ∈ Icc (dist (p 0).1 (p 0).1) (dist (p t).1 (p 0).1) from ⟨by rw [h0]; exact hs, (not_le.1 hlt).le⟩)
  have h1 : t₀ ≤ u := hmin hu'
  have h2 : u = t := le_antisymm hu.2 (ht.trans h1)
  rw [← h2] at hlt
  exact hlt hu'.le

/-- A curve which goes the distance s from its start pays for a piece inside every set which contains the ball. -/
theorem crossing (d : Distance O) (hd : ∀ x y : O, internalDistance d univ x y = d (x, y)) (A : Set O)
    {s : ℝ} (hs : 0 ≤ s) {m : ℝ≥0∞} {x y : O} (hA : ∀ z : O, dist z.1 x.1 ≤ s → z ∈ A)
    (hm : ∀ z : O, dist z.1 x.1 = s → m ≤ internalDistance d A x z) (h : s ≤ dist y.1 x.1) : m ≤ d (x, y) := by
  rw [← hd]
  refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun _ => ?_
  obtain ⟨t₀, ht₀, hbef⟩ := first_arrival p hs (by rw [h0, h1]; exact h)
  rw [h0] at ht₀ hbef
  refine (hm _ ht₀).trans (le_trans ?_ (upTo_length d p t₀))
  refine iInf_le_of_le (upTo p t₀) (iInf_le_of_le ?_ (iInf_le_of_le ?_ (iInf_le_of_le (fun t => hA _ (hbef _ ?_)) le_rfl)))
  · simpa [upTo] using h0
  · simp [upTo]
  · exact Subtype.coe_le_coe.1 (mul_le_of_le_one_left t₀.2.1 t.2.2)

end CriticalFK.P1746
