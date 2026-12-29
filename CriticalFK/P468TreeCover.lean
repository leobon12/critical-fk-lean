import CriticalFK.P468TreeRims
import CriticalFK.P25JoSec

/-! The alternating boundaries are covered by the trunk and the even disk rims. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def evenRims (ω : Om) : Set Sph := ⋃ (s : Side), ⋃ (σ : List ℕ), ⋃ (k : ℕ), ⋃ (_ : σ ≠ []), ⋃ (_ : Even σ.length),
  ⋃ (_ : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)),
    frontier (cuttingTree.cs ((s, k) :: beadAddress s σ) ω)

theorem mem_evenRims {ω : Om} {s : Side} {σ : List ℕ} {k : ℕ}
    (hσ : σ ≠ []) (he : Even σ.length)
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    frontier (cuttingTree.cs ((s, k) :: beadAddress s σ) ω) ⊆ evenRims ω := by
  intro z hz
  exact mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨σ, mem_iUnion.2 ⟨k,
    mem_iUnion.2 ⟨hσ, mem_iUnion.2 ⟨he, mem_iUnion.2 ⟨ho, hz⟩⟩⟩⟩⟩⟩

theorem exists_old_disk {s : Side} {σ : List ℕ} {ω : Om}
    (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    ∃ k, ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ) := by
  obtain ⟨p, hpc, hps⟩ := exists_side (hp s σ).1 (hg s σ).null s
  obtain ⟨k, hk, -⟩ := (hp s σ).2 s p hpc hps
  refine ⟨k, ho, ?_⟩
  rw [bead_split_ok]
  exact ⟨hk, (hp s σ).1⟩

theorem old_bank_in_evenRims {s : Side} {σ : List ℕ} (hσ : σ ≠ [])
    (he : Even σ.length) {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    cuttingTree.ch (beadAddress s σ) ω '' closure s.physicalRay ⊆ evenRims ω := by
  obtain ⟨k, hk⟩ := exists_old_disk hg hp ho
  apply Subset.trans _ (mem_evenRims hσ he hk)
  rw [old_disk_frontier hσ hg hk]
  exact image_mono subset_union_right

theorem bead_curve_in_evenRims {s : Side} {σ : List ℕ} (hσ : σ ≠ [])
    (he : Even σ.length) {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    cuttingTree.ch (beadAddress s σ) ω '' (ω (beadAddress s σ)).trace ⊆ evenRims ω := by
  obtain ⟨k, hk⟩ := exists_old_disk hg hp ho
  apply Subset.trans _ (mem_evenRims hσ he hk)
  rw [old_disk_frontier hσ hg hk]
  exact image_mono subset_union_left

theorem bead_curve_inner {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {ω : Om}
    (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) {z : Sph}
    (hz : z ∈ (ω (beadAddress s σ)).trace) (hzh : z ∈ half) :
    ∃ k, ω ∈ cuttingTree.ex (beadAddress s (k :: σ)) ∧
      cuttingTree.ch (beadAddress s σ) ω z ∈
        cuttingTree.ch (beadAddress s (k :: σ)) ω '' s.physicalRay := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨p, hpc, hps, hpt⟩ := N5_3Fin.interval_exists
    (σ := s.opp) ⟨(hg s σ).simple, (hg s σ).chord⟩ ht
    (fun h => S12G.shore_not_half h.2 hzh)
  obtain ⟨k, hk, hkp⟩ := (hp s σ).2 s.opp p hpc hps
  have hoks : ω (beadAddress s σ) ∈ oks (beadLeft s σ) (beadRight s σ) (s.opp, k) :=
    ⟨hk, (hp s σ).1⟩
  have htimes := (hg s σ).same _ _ hk.1 hpc hkp
  have hbank := hk.1.2.2.2.2.2.2.2.1
  have harc : ((pk (beadLeft s σ) (beadRight s σ) s.opp k (ω (beadAddress s σ))).arc
      (ω (beadAddress s σ))).openTrace =
        (ω (beadAddress s σ)).run '' Ioo p.first p.last := by
    rw [Pocket.arc, N15_1.openTrace_part' (hg s σ).simple hk.1.1 hk.1.2.1 hk.1.2.2.1,
      htimes.2.1, htimes.2.2]
  have hs : (s.opp).opp = s := by cases s <;> rfl
  simp only [bank, hk.2.1, hs] at hbank
  have hmem : (ω (beadAddress s σ)).run t ∈
      (pk (beadLeft s σ) (beadRight s σ) s.opp k (ω (beadAddress s σ))).chart '' s.physicalRay := by
    rw [hbank, harc]
    exact ⟨t, hpt, rfl⟩
  refine ⟨k, ?_, ?_⟩
  · change ω ∈ cuttingTree.ex ((if σ = [] then s else s.opp, k) :: beadAddress s σ)
    rw [ite_eq_right hσ]
    exact ⟨ho, by rw [bead_split_ok]; exact hoks⟩
  · rw [beadAddress, ite_eq_right hσ, bead_child_chart, kd_eq hoks, image_comp]
    exact mem_image_of_mem _ hmem

theorem bead_curve_outer {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {ω : Om}
    (hg : TreeGeometry ω) (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) {z : Sph}
    (hz : z ∈ (ω (beadAddress s σ)).trace) (hzh : z ∉ half) :
    cuttingTree.ch (beadAddress s σ) ω z ∈ (ω []).trace := by
  have hw : avoid 4 ≤ s.select (beadLeft s σ) (beadRight s σ) := by
    cases s <;> simp [P289.avoid4, beadLeft, beadRight, hσ, Side.select]
  have hno := ((hg s σ).one s hw).1
  have hc : z ∈ closure s.opp.physicalRay := by
    rcases cl_cases s ((hg s σ).chord.2.2 hz) with h | rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (hzh h).elim
    · exact ChartChoice.pole_mem_closure_ray _
    · exact ChartChoice.zero_mem_closure_ray _
    · exact (disjoint_left.1 hno hz ⟨x, hx, rfl⟩).elim
    · exact subset_closure ⟨x, hx, rfl⟩
  exact bead_closed_bank_trunk s hσ ho ⟨z, hc, rfl⟩

theorem odd_bead_curve {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (he : ¬ Even σ.length)
    {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω)
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    cuttingTree.ch (beadAddress s σ) ω '' (ω (beadAddress s σ)).trace ⊆
      (ω []).trace ∪ evenRims ω := by
  rintro _ ⟨z, hz, rfl⟩
  by_cases hzh : z ∈ half
  · obtain ⟨k, hk, hm⟩ := bead_curve_inner hσ hg hp ho hz hzh
    have hkEven : Even (k :: σ).length := by
      simpa only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd] using he
    exact Or.inr (old_bank_in_evenRims (by simp) hkEven hg hp hk (image_mono subset_closure hm))
  · exact Or.inl (bead_curve_outer hσ hg ho hz hzh)

end CriticalFK.P468

#print axioms CriticalFK.P468.odd_bead_curve
