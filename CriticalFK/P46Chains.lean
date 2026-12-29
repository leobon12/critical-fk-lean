import CriticalFK.P02InternalLocal
import CriticalFK.P02Restriction

/-! Deterministic finite-chain facts for the simultaneous pasting clause. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P46
open P02

theorem chainDistance_le_sum (M : MetricRule) {U : Window} (h : Fld U)
    (n : ℕ) (v : ℕ → U) (a : ℕ → ℝ≥0∞)
    (hs : ∀ i < n, LocalStep M h (v i) (v (i + 1)) (a i)) :
    chainDistance M h (v 0) (v n) ≤ ∑ i ∈ Finset.range n, a i :=
  iInf_le_of_le n <| iInf_le_of_le v <| iInf_le_of_le a <|
    iInf_le_of_le rfl <| iInf_le_of_le rfl <| iInf_le_of_le hs le_rfl

theorem chainDistance_self (M : MetricRule) {U : Window} (h : Fld U) (x : U) :
    chainDistance M h x x = 0 := by
  apply le_antisymm _ zero_le
  simpa using chainDistance_le_sum M h 0 (fun _ => x) (fun _ => 0)
    (fun i hi => (Nat.not_lt_zero i hi).elim)

theorem chainDistance_le_step (M : MetricRule) {U : Window} (h : Fld U)
    {x y : U} {a : ℝ≥0∞} (ha : LocalStep M h x y a) :
    chainDistance M h x y ≤ a := by
  let v : ℕ → U := fun i => if i = 0 then x else y
  have hs : ∀ i < 1, LocalStep M h (v i) (v (i + 1)) a := by
    intro i hi
    have : i = 0 := by omega
    simpa [v, this] using ha
  simpa [v] using chainDistance_le_sum M h 1 v (fun _ => a) hs

theorem chainDistance_triangle (M : MetricRule) {U : Window} (h : Fld U)
    (x y z : U) :
    chainDistance M h x z ≤ chainDistance M h x y + chainDistance M h y z := by
  simp only [chainDistance, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun m => le_iInf fun w => le_iInf fun b =>
    le_iInf fun hw0 => le_iInf fun hwm => le_iInf fun hws =>
    le_iInf fun n => le_iInf fun v => le_iInf fun a =>
    le_iInf fun hv0 => le_iInf fun hvn => le_iInf fun hvs => ?_
  let u : ℕ → U := fun i => if i ≤ n then v i else w (i - n)
  let c : ℕ → ℝ≥0∞ := fun i => if i < n then a i else b (i - n)
  have hu0 : u 0 = x := by simp [u, hv0]
  have hue (j : ℕ) : u (n + j) = w j := by
    by_cases hj : j = 0
    · simp [u, hj, hvn, hw0]
    · simp [u, show ¬ n + j ≤ n by omega]
  have hum : u (n + m) = z := by rw [hue, hwm]
  have hus : ∀ i < n + m, LocalStep M h (u i) (u (i + 1)) (c i) := by
    intro i hi
    by_cases hin : i < n
    · simpa [u, c, hin, hin.le, show i + 1 ≤ n by omega] using hvs i hin
    · have hie : i = n + (i - n) := by omega
      have hie' : i + 1 = n + ((i - n) + 1) := by omega
      rw [hie, hue, show n + (i - n) + 1 = n + ((i - n) + 1) by omega, hue]
      simpa [c, hin, ← hie] using hws (i - n) (by omega)
  have hc : (∑ i ∈ Finset.range (n + m), c i) =
      (∑ i ∈ Finset.range n, a i) + ∑ i ∈ Finset.range m, b i := by
    rw [Finset.sum_range_add]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [c, Finset.mem_range.mp hi]
    · exact Finset.sum_congr rfl fun i _ => by simp [c]
  have hh := chainDistance_le_sum M h (n + m) u c hus
  rw [hu0, hum, hc] at hh
  exact hh

theorem le_chainDistance (M : MetricRule) {U : Window} (h : Fld U)
    (d : U → U → ℝ≥0∞) (hd0 : ∀ x, d x x = 0)
    (hdtri : ∀ x y z, d x z ≤ d x y + d y z)
    (hstep : ∀ x y a, LocalStep M h x y a → d x y ≤ a) (x y : U) :
    d x y ≤ chainDistance M h x y := by
  refine le_iInf fun n => le_iInf fun v => le_iInf fun a =>
    le_iInf fun hv0 => le_iInf fun hvn => le_iInf fun hvs => ?_
  have hs : ∀ j ≤ n, d (v 0) (v j) ≤ ∑ i ∈ Finset.range j, a i := by
    intro j
    induction j with
    | zero => simp [hd0]
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ]
      exact (hdtri _ _ _).trans (add_le_add (ih (by omega))
        (hstep _ _ _ (hvs j (by omega))))
  simpa [hv0, hvn] using hs n le_rfl

end CriticalFK.P46
