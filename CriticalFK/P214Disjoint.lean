import CriticalFK.P214Reach

/-! Active callers have disjoint interiors at each depth. Consequently their
areas sum to the active area, as required by the geometric union bound. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

theorem sweepNode_address_unique (U : Window) (c : ℝ) (h : Fld U)
    (a b : List ℕ) (hlen : a.length = b.length)
    (hpa : (sweepNode U c h a).present = true)
    (hpb : (sweepNode U c h b).present = true) (z : ℂ)
    (hza : z ∈ points (sweepNode U c h a).domain)
    (hzb : z ∈ points (sweepNode U c h b).domain) : a = b := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton a i ih =>
      cases b using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton b j =>
          rw [sweepNode_append_singleton] at hpa hpb
          have hpar : a = b := ih b
            (by simpa only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] using hlen)
            (nextHalf_present_parent c _ i hpa).1 (nextHalf_present_parent c _ j hpb).1
            ((sweepNode_domain_subset U c h a [i]) hza)
            ((sweepNode_domain_subset U c h b [j]) hzb)
          subst b
          have hij : i = j := by
            apply P202.cell_unique (V := (sweepNode U c h a).domain)
              (A := halfLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
                (sweepNode U c h a).field) (z := z)
            · simpa only [sweepNode_append_singleton, nextHalf] using hza
            · simpa only [sweepNode_append_singleton, nextHalf] using hzb
          exact congrArg (fun k => a ++ [k]) hij

def activeCaller (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) (a : List ℕ) : Set ℂ :=
  if a.length = n ∧ (sweepNode U c h a).present = true ∧
      (sweepNode U c h a).active = true then points (sweepNode U c h a).domain else ∅

theorem mem_activeCaller_iff (U : Window) (c : ℝ) (h : Fld U) (n : ℕ)
    (a : List ℕ) (z : ℂ) :
    z ∈ activeCaller U c h n a ↔
      (a.length = n ∧ (sweepNode U c h a).present = true ∧
        (sweepNode U c h a).active = true) ∧ z ∈ points (sweepNode U c h a).domain := by
  unfold activeCaller
  split_ifs <;> simp_all

theorem activeCaller_pairwise_disjoint (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    Pairwise (fun a b => Disjoint (activeCaller U c h n a) (activeCaller U c h n b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro z hza hzb
  simp only [mem_activeCaller_iff] at hza hzb
  exact hab (sweepNode_address_unique U c h a b (hza.1.1.trans hzb.1.1.symm)
    hza.1.2.1 hzb.1.2.1 z hza.2 hzb.2)

theorem activeCaller_isOpen (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) (a : List ℕ) :
    IsOpen (activeCaller U c h n a) := by
  unfold activeCaller
  split_ifs
  · exact (sweepNode U c h a).domain.isOpen
  · exact isOpen_empty

theorem iUnion_activeCaller (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    (⋃ a : List ℕ, activeCaller U c h n a) = activeAreaSet U c h n := by
  ext z
  simp only [mem_iUnion, mem_activeCaller_iff, mem_activeAreaSet_iff]
  constructor
  · rintro ⟨a, ⟨hlen, hp, ha⟩, hz⟩
    exact ⟨a, hlen, hp, ha, hz⟩
  · rintro ⟨a, hlen, hp, ha, hz⟩
    exact ⟨a, ⟨hlen, hp, ha⟩, hz⟩

theorem tsum_volume_activeCaller (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    (∑' a : List ℕ, volume (activeCaller U c h n a)) = volume (activeAreaSet U c h n) := by
  rw [← iUnion_activeCaller]
  exact (measure_iUnion (activeCaller_pairwise_disjoint U c h n)
    (fun a => (activeCaller_isOpen U c h n a).measurableSet)).symm

end CriticalFK.P214

#print axioms CriticalFK.P214.tsum_volume_activeCaller
