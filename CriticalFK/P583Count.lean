import CriticalFK.P583Tests

/-! P583: the number of tests is at most the number of occupied boxes (p.200). -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P583
open CriticalFK.I01

theorem node_pairs {n : ℕ} (F : S21.Leaves n) (s : S21.Scales) (J : ℕ)
    (S : Finset (Fin n × Fin (J+1))) (hS : ∀ z ∈ S, z.1 ∈ F.nodes (s.r z.2) z.2) :
    S.card ≤ ∑ j ∈ Finset.range (J+1), (F.nodes (s.r j) j).card := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => (F.nodes (s.r j) j).card) (J+1),
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (fun _ _ => by simp)]
  refine Finset.sum_le_sum fun j _ => ?_
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    have h3 := hS z h1
    rw [h2] at h3
    exact h3
  · intro z hz y hy h
    exact Prod.ext h ((Finset.mem_filter.1 hz).2.trans (Finset.mem_filter.1 hy).2.symm)

theorem pairs_total {n A B : ℕ} {F : S21.Leaves n} {s : S21.Scales} {U : ℝ}
    {c : S21.AddressCode s.R s.J n A B} (hT : 0 < s.T) (hR : 2 ≤ s.R) (hE : S21.Encodes c F s U)
    (S : Finset (Fin n × Fin (s.J+1))) (hS : ∀ z ∈ S, z.1 ∈ F.nodes (s.r z.2) z.2) :
    S.card ≤ c.total F.depth := by
  rw [P412.total_of_encodes s hT hR hE]
  exact (node_pairs F s s.J S hS).trans
    (Finset.sum_le_sum fun j _ => P404.nodes_card_le F s hT hR U j)

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

/-- Tests are at most the active boxes. -/
theorem tests_le {c : f.Code w} (q : f.Assignment w c) (hT : 0 < f.scales.T)
    (hR : 2 ≤ f.scales.R) (hq : q.Valid c (f.codeLayout w c) f.scales f.shift) :
    (AddressFrame.testSet (f := f) (AddressFrame.graphOf q)).card ≤ c.total w.depth :=
  pairs_total (c := c) (F := AddressFrame.leavesOf q) hT hR hq.2.2.2.2.2.2.1 _
    fun _ hz => (Finset.mem_filter.1 hz).2.1

end CriticalFK.P583
