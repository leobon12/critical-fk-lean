import CriticalFK.P201GreenB
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Additivity of the Dirichlet variance over a countable collection of
disjoint open components inside one bounded window. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38

theorem green_bot {U : Window} (hU : Bornology.IsBounded (points U)) (φ : Test U) :
    P201.gv (points (⊥ : Window)) φ = 0 := by
  have h := P201.gv_union hU (A := ⊥) (B := ⊥) (by simp) bot_le bot_le φ
  change P201.gv (∅ : Set ℂ) φ = 0
  simp only [TopologicalSpace.Opens.coe_bot, union_self] at h
  linarith

theorem green_finset {U : Window} (hU : Bornology.IsBounded (points U))
    {ι : Type*} {W : ι → Window} (hW : ∀ i, W i ≤ U)
    (hd : Pairwise fun i j => Disjoint (points (W i)) (points (W j)))
    (φ : Test U) (s : Finset ι) :
    P201.gv (points (s.sup W)) φ = ∑ i ∈ s, P201.gv (points (W i)) φ := by
  induction s using Finset.induction_on with
  | empty => simpa using green_bot hU φ
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have hsu : s.sup W ≤ U := Finset.sup_le fun j _ => hW j
    have hdi : Disjoint (points (W i)) (points (s.sup W)) := by
      simp only [Finset.sup_eq_iSup, points, TopologicalSpace.Opens.coe_iSup]
      exact disjoint_iUnion_right.2 fun j => disjoint_iUnion_right.2 fun hj =>
        hd (fun he => hi (he ▸ hj))
    change P201.gv (points (W i) ∪ points (s.sup W)) φ = _
    exact (P201.gv_union hU hdi (hW i) hsu φ).trans (congrArg (_ + ·) ih)

theorem green_hasSum {U : Window} (hU : Bornology.IsBounded (points U))
    {W : ℕ → Window} (hW : ∀ i, W i ≤ U)
    (hd : Pairwise fun i j => Disjoint (points (W i)) (points (W j)))
    (φ : Test U) :
    HasSum (fun i => P201.gv (points (W i)) φ)
      (P201.gv (⋃ i, points (W i)) φ) := by
  let V : ℕ → Window := fun n => (Finset.range n).sup W
  have hVU : ∀ n, V n ≤ U := fun n => Finset.sup_le fun i _ => hW i
  have hmono : Monotone V := fun _ _ h => Finset.sup_mono (Finset.range_mono h)
  have hsum (n : ℕ) : P201.gv (points (V n)) φ =
      ∑ i ∈ Finset.range n, P201.gv (points (W i)) φ := green_finset hU hW hd φ _
  have he : (⋃ n, points (V n)) = ⋃ i, points (W i) := by
    ext z
    simp only [V, Finset.sup_eq_iSup, points, TopologicalSpace.Opens.coe_iSup, mem_iUnion]
    constructor
    · rintro ⟨n, i, -, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i + 1, i, Finset.mem_range.2 (Nat.lt_succ_self i), hi⟩
  have hs : Summable (fun i => P201.gv (points (W i)) φ) := by
    apply summable_of_sum_range_le (fun i => P201.gv_nonneg hU (hW i) φ)
      (c := P201.gv (points U) φ)
    intro n
    change (∑ i ∈ Finset.range n, P201.gv (points (W i)) φ) ≤ _
    rw [← hsum]
    exact P201.gv_mono hU (hVU n) le_rfl φ
  have ht : Tendsto (fun n => P201.gv (points (V n)) φ) atTop
      (𝓝 (P201.gv (⋃ n, points (V n)) φ)) := P201.gv_iSup hU hmono hVU φ
  simp only [he, hsum] at ht
  have eq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht
  rw [← eq]
  exact hs.hasSum

#print axioms green_hasSum

end CriticalFK.P38
