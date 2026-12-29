import CriticalFK.P1491Rim
import CriticalFK.P1587Connected
import CriticalFK.P1487Rim

/-! P2063: neighbouring slots of a rim meet; so two rim points which are close in the chart are joined by a small connected part of the rim, if the
rim follows a simple closed curve. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P2063
open I01 S03 P1491

section Finite
variable {n : ℕ+} {M : ST1.Decorated n}

theorem slot_connected (E : EmbeddedDisk M) (i : ℕ) : IsPreconnected (E.slotTrace i) := by
  rcases Nat.eq_zero_or_pos E.filling.1 with h | h
  · rw [P1487.point_tip h]; exact isPreconnected_singleton
  · obtain ⟨a, ha⟩ := P490.bd_exists E.filling.2 h i
    rw [P1487.slotTrace_some ha]; exact P1587.trace_connected _

/-- Neighbouring slots have a common point. -/
theorem slots_meet {E : EmbeddedDisk M} (hE : P506.DiskGeometry E) (i : ℕ) : (E.slotTrace i ∩ E.slotTrace (i+1)).Nonempty := by
  rcases Nat.eq_zero_or_pos E.filling.1 with h | h
  · rw [P1487.point_tip h, P1487.point_tip h, inter_self]; exact singleton_nonempty _
  · obtain ⟨a, ha⟩ := P490.bd_exists E.filling.2 h i
    have hb := P490.bd_next _ ha
    rw [P1487.slotTrace_some ha, P1487.slotTrace_some hb]
    refine ⟨I01.sideOrigin M (E.dart (diskNext E.filling.2 a)), ?_, P506.sideOrigin_mem_trace M _⟩
    have h1 := hE.turn (diskFlip E.filling.2 a)
    rw [P160.disk_flip_flip] at h1
    rw [h1, ← P1487.trace_flip, ← hE.flip]
    exact P506.sideOrigin_mem_trace M _

theorem slot_add (E : EmbeddedDisk M) (i : ℕ) : E.slotTrace (i + E.filling.1) = E.slotTrace i := by
  rcases Nat.eq_zero_or_pos E.filling.1 with h | h
  · rw [P1487.point_tip h, P1487.point_tip h]
  · unfold EmbeddedDisk.slotTrace
    rw [P160.boundary_period]

/-- A run of slots. -/
def run (E : EmbeddedDisk M) (i l : ℕ) : Set (ST1.FlagSphere M.1.val) := ⋃ k ≤ l, E.slotTrace (i + k)

theorem run_connected {E : EmbeddedDisk M} (hE : P506.DiskGeometry E) (i l : ℕ) : IsPreconnected (run E i l) := by
  induction l with
  | zero =>
    have : run E i 0 = E.slotTrace i := by simp [run]
    rw [this]; exact slot_connected E i
  | succ l ih =>
    have : run E i (l+1) = run E i l ∪ E.slotTrace (i + (l+1)) := by
      ext p; simp only [run, mem_iUnion, mem_union, exists_prop]
      constructor
      · rintro ⟨k, hk, hp⟩
        rcases Nat.lt_or_ge l k with h | h
        · right; rwa [show k = l+1 by omega] at hp
        · exact .inl ⟨k, h, hp⟩
      · rintro (⟨k, hk, hp⟩ | hp)
        · exact ⟨k, by omega, hp⟩
        · exact ⟨l+1, le_rfl, hp⟩
    rw [this]
    obtain ⟨p, h1, h2⟩ := slots_meet hE (i + l)
    exact ih.union p (mem_iUnion₂.2 ⟨l, le_rfl, h1⟩) h2 (slot_connected E _)

theorem run_rim (E : EmbeddedDisk M) (i l : ℕ) : run E i l ⊆ P1487.rim E :=
  iUnion₂_subset fun k _ => subset_iUnion (fun i => E.slotTrace i) (i + k)

theorem rim_cell (E : EmbeddedDisk M) : P1487.rim E ⊆ E.cell := iUnion_subset fun i => P1487.slotTrace_cell E i

theorem rim_slot {E : EmbeddedDisk M} (h : 0 < E.filling.1) {p} (hp : p ∈ P1487.rim E) : ∃ i < E.filling.1, p ∈ E.slotTrace i := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  refine ⟨i % E.filling.1, Nat.mod_lt _ h, ?_⟩
  unfold EmbeddedDisk.slotTrace at hi ⊢
  rwa [P160.boundary_mod]

end Finite

section Limit
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {K : ∀ n, EmbeddedDisk (M n)} {g : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere}
  {γ : ℝ → ST1.Sphere}

/-- **Close rim points are joined by a small connected part of the rim.** -/
theorem rim_linked (hK : ∀ᶠ n in atTop, P506.DiskGeometry (K n)) (H : Follows K g γ) (h01 : γ 0 = γ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ P1487.rim (K n), ∀ q ∈ P1487.rim (K n), dist (g n p) (g n q) < δ →
      ∃ S ⊆ P1487.rim (K n), IsPreconnected S ∧ p ∈ S ∧ q ∈ S ∧ ∀ a ∈ S, dist (g n a) (g n p) < ε := by
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous H.cont) (ε/4) (by positivity)
  obtain ⟨δ, hδ, h1⟩ := H.apart (κ := min (η/2) (1/4)) (by positivity)
  have hκη : min (η/2) (1/4) < η := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hK, h1, H.near (ε/8) (by positivity), H.size.eventually_gt_atTop 0] with n hE h2 h3 h4
  have h4' : 0 < (K n).filling.1 := by exact_mod_cast h4
  -- the claim for ordered slots, with a common centre
  have main : ∀ i < (K n).filling.1, ∀ j < (K n).filling.1, i ≤ j → ∀ p ∈ (K n).slotTrace i, ∀ q ∈ (K n).slotTrace j,
      dist (g n p) (g n q) < δ → ∃ S ⊆ P1487.rim (K n), IsPreconnected S ∧ p ∈ S ∧ q ∈ S ∧ ∃ z, ∀ a ∈ S, dist (g n a) z < 3*ε/8 := by
    intro i hi j hj hij p hp q hq hd
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hnear : ∀ k < (K n).filling.1, ∀ t ∈ Icc (0:ℝ) 1, |(k:ℝ) / (K n).filling.1 - t| < η → ∀ a ∈ (K n).slotTrace k,
        dist (g n a) (γ t) < 3*ε/8 := fun k hk t ht hkt a ha => by
      have h5 := h3 k hk a ha
      have h6 := hu _ (frac_mem hk) t ht (by rw [Real.dist_eq]; exact hkt)
      linarith [dist_triangle (g n a) (γ ((k:ℝ) / (K n).filling.1)) (γ t)]
    by_cases c1 : |(i:ℝ) - j| < min (η/2) (1/4) * (K n).filling.1
    · refine ⟨run (K n) i (j-i), run_rim _ _ _, run_connected hE _ _, mem_iUnion₂.2 ⟨0, by omega, hp⟩,
        mem_iUnion₂.2 ⟨j-i, le_rfl, by rwa [show i + (j-i) = j by omega]⟩, γ (i / (K n).filling.1), fun a ha => ?_⟩
      obtain ⟨k, hk, ha⟩ := mem_iUnion₂.1 ha
      refine hnear (i+k) (by omega) _ (frac_mem hi) ?_ a ha
      have hk' : (k:ℝ) ≤ j - i := by rw [le_sub_iff_add_le']; exact_mod_cast (by omega : i + k ≤ j)
      rw [← sub_div, abs_div, abs_of_pos h4, div_lt_iff₀ h4]
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at c1
      nlinarith
    · by_cases c2 : |(i:ℝ) - j| ≤ (1 - min (η/2) (1/4)) * (K n).filling.1
      · exact absurd hd (not_lt.2 (h2 i hi j hj (not_lt.1 c1) c2 p hp q hq))
      · rw [abs_sub_comm, abs_of_nonneg (by linarith), not_le] at c2
        have hj' : (j:ℝ) < (K n).filling.1 := by exact_mod_cast hj
        have hi0 : (0:ℝ) ≤ i := by positivity
        refine ⟨run (K n) j (i + (K n).filling.1 - j), run_rim _ _ _, run_connected hE _ _,
          mem_iUnion₂.2 ⟨i + (K n).filling.1 - j, le_rfl, by rwa [show j + (i + (K n).filling.1 - j) = i + (K n).filling.1 by omega, slot_add]⟩,
          mem_iUnion₂.2 ⟨0, by omega, hq⟩, γ 0, fun a ha => ?_⟩
        obtain ⟨k, hk, ha⟩ := mem_iUnion₂.1 ha
        rcases Nat.lt_or_ge (j + k) (K n).filling.1 with h5 | h5
        · rw [h01]
          refine hnear (j+k) h5 1 ⟨zero_le_one, le_rfl⟩ ?_ a ha
          have h6 : ((j + k : ℕ):ℝ) ≤ (K n).filling.1 := by exact_mod_cast h5.le
          have h7 : (j:ℝ) ≤ ((j + k : ℕ):ℝ) := by exact_mod_cast Nat.le_add_right j k
          rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one h4]; exact h6), one_sub_div h4.ne', div_lt_iff₀ h4]
          nlinarith
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h5
          rw [hr, add_comm, slot_add] at ha
          refine hnear r (by omega) 0 ⟨le_rfl, zero_le_one⟩ ?_ a ha
          have h6 : (r:ℝ) ≤ i := by exact_mod_cast (by omega : r ≤ i)
          rw [sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ h4]
          nlinarith
  have fin : ∀ {S : Set (ST1.FlagSphere (M n).1.val)} {p z}, p ∈ S → (∀ a ∈ S, dist (g n a) z < 3*ε/8) → ∀ a ∈ S, dist (g n a) (g n p) < ε :=
    fun {S p z} hp h a ha => by
      have h5 := h a ha
      have h6 := h p hp
      rw [dist_comm] at h6
      linarith [dist_triangle (g n a) z (g n p)]
  intro p hp q hq hd
  obtain ⟨i, hi, hp⟩ := rim_slot h4' hp
  obtain ⟨j, hj, hq⟩ := rim_slot h4' hq
  rcases le_total i j with hij | hij
  · obtain ⟨S, a1, a2, a3, a4, z, a5⟩ := main i hi j hj hij p hp q hq hd
    exact ⟨S, a1, a2, a3, a4, fin a3 a5⟩
  · obtain ⟨S, a1, a2, a3, a4, z, a5⟩ := main j hj i hi hij q hq p hp (by rwa [dist_comm])
    exact ⟨S, a1, a2, a4, a3, fin a4 a5⟩
end Limit

end CriticalFK.P2063
#print axioms CriticalFK.P2063.rim_linked
