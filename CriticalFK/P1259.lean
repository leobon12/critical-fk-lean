import CriticalFK.P1259Transfer
import CriticalFK.P1259Exists

/-! P1259: tight number of coarse trunks (`P508.Gap7`) for the recursion started at a central loop. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1259
open I01

/-- **`P508.Gap7` for the repaired `rootBalancedCodes`**. -/
theorem Gap7_repaired (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect)
    (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S08.P5_9) : CriticalFK.P1259.Gap7 :=
  Gap7_core (CentralExists_of h1 h2 h3 h4)

/-- The invariants of P1253 hold from the central start, for every sample. -/
theorem roots_good {n : ℕ} (x : FiniteSample n) :
    (rootBalancedCodes x).length = 2 ∧ ∀ z ∈ rootBalancedCodes x, P1253.Good z := by
  have hb := centralStart_false x
  obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law (markedLoop ⟨n, x, centralStart x⟩) hb
  obtain ⟨g1, g2⟩ := P1253.embeddedCut_geometry _ hb hp
  have he : rootBalancedCodes x = [(diskCode pair.1.filling.2 (tape true x.2), pair.1),
      (diskCode pair.2.filling.2 (tape false x.2), pair.2)] := by
    unfold rootBalancedCodes; dsimp only; rw [hp]; rfl
  rw [he]
  refine ⟨rfl, fun z hz => ?_⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · have h := P503.DiskEncoding_of.1 _ pair.1.filling.2 (tape true x.2)
    exact ⟨h.1, h.2.1, g1⟩
  · obtain rfl := List.mem_singleton.mp hz
    have h := P503.DiskEncoding_of.1 _ pair.2.filling.2 (tape false x.2)
    exact ⟨h.1, h.2.1, g2⟩

theorem sphere_good {n : ℕ} (x : FiniteSample n) :
    ∀ z ∈ sphereBalancedCodes x, P1253.Good z ∧ 0 < z.1.perimeter := by
  intro z hz
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨hz, hpos⟩ := List.mem_filter.mp hz
  have hpos : 0 < z.1.perimeter := of_decide_eq_true hpos
  have hg := (roots_good x).2 r hr
  rcases Nat.eq_zero_or_pos r.1.perimeter with h0 | h0
  · exact absurd (P1253.nodes_zero _ r hg.wf h0 z hz) (Nat.ne_of_gt hpos)
  · exact ⟨P1253.nodes_good _ r hg h0 z hz, hpos⟩

#print axioms Gap7_core
#print axioms CentralExists_of
#print axioms Gap7_repaired
#print axioms sphere_good
end CriticalFK.P1259
