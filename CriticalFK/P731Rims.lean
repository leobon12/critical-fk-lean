import CriticalFK.P468LoopRoot

/-! The rim of an odd-level disk: every loop on it is met before the last contact, and
loops on it are met arbitrarily late before the last contact. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P731
open P25 S44 P468

/-- The clause of `BankSegment` about the closed domain. -/
abbrev Seg (ω : Om) (s : Side) (σ : List ℕ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, (ω []).run t ∈ closure (cuttingTree.cs (beadAddress s σ) ω) ↔ t ∈ Icc a b

theorem even_contact {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ) (hg : TreeGeometry ω)
    (hp : TreePockets ω) {s : Side} {τ : List ℕ} (hτ : τ ≠ []) (he : Even τ.length)
    (ho : ω ∈ cuttingTree.ex (beadAddress s τ)) :
    ∃ n, Met ψ n ∧
      IGBlueprint.pt (trunkAt ψ (contact ψ n)) = cuttingTree.ch (beadAddress s τ) ω (IGBlueprint.pt 0) ∧
      ∀ z : ℂ, IGBlueprint.pt z ∈ cuttingTree.ch (beadAddress s τ) ω '' closure s.physicalRay →
        z ∈ ring ψ n := by
  obtain ⟨j, hj⟩ := exists_old_disk hg hp ho
  obtain ⟨n, hn, hd, -⟩ := even_old_met hm hg hp hτ he hj
  refine ⟨n, hn, (old_loop_contact hm hg hp hτ hj hd).trans (old_disk_marks hτ hg hj).1, ?_⟩
  intro z hz
  rw [ring, hd]
  apply (pt_frontier_cs _ _).1
  rw [old_disk_frontier hτ hg hj]
  exact image_mono subset_union_right hz

theorem sub_bead_mark {ω : Om} (hg : TreeGeometry ω) {s : Side} {σ : List ℕ} {a b : ℝ}
    (ht : Seg ω s σ a b) {k : ℕ} (ho : ω ∈ cuttingTree.ex (beadAddress s (k :: σ))) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ Seg ω s (k :: σ) a' b' ∧ 0 < a' ∧ b' < 1 ∧
      cuttingTree.ch (beadAddress s (k :: σ)) ω (IGBlueprint.pt 0) = (ω []).run a' := by
  obtain ⟨a', b', u, ha, hb, hu, h⟩ := bead_bank_segment hg s (List.cons_ne_nil k σ) ho
  have hlt := hu.2.1
  have hsub : closure (cuttingTree.cs (beadAddress s (k :: σ)) ω) ⊆
      closure (cuttingTree.cs (beadAddress s σ) ω) :=
    closure_mono (cuttingTree_ok.cs_append [(if σ = [] then s else s.opp, k)])
  have ha0 : a' ∈ Icc (0 : ℝ) 1 := ⟨ha.le, (hlt.trans hb).le⟩
  have hb0 : b' ∈ Icc (0 : ℝ) 1 := ⟨(ha.trans hlt).le, hb.le⟩
  exact ⟨a', b', ((ht a' ha0).1 (hsub ((h a' ha0).2 ⟨le_rfl, hlt.le⟩))).1, hlt,
    ((ht b' hb0).1 (hsub ((h b' hb0).2 ⟨hlt.le, le_rfl⟩))).2, h, ha, hb,
    (along_marks (cuttingTree_ok.gd _ _) hu).1⟩

theorem half_not_frontier {z : ℂ} (hz : z ∈ H) : IGBlueprint.pt z ∉ frontier half := fun h =>
  disjoint_left.1 (disjoint_frontier_iff_isOpen.2
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H)) h ⟨z, hz, rfl⟩

/-- The old bank of an odd bead is real, or it lies on a loop met before the bead begins. -/
theorem old_bank_before {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ) (hg : TreeGeometry ω)
    (hp : TreePockets ω) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (he : ¬ Even σ.length)
    (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) {a b : ℝ} (hab : a < b)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (ht : Seg ω s σ a b)
    {z : ℂ} (hzH : z ∈ H)
    (hz : IGBlueprint.pt z ∈ cuttingTree.ch (beadAddress s σ) ω '' closure s.physicalRay) :
    ∃ n, Met ψ n ∧ z ∈ ring ψ n ∧
      ∃ a' ∈ Icc (0 : ℝ) 1, a' < b ∧ (ω []).run a' = IGBlueprint.pt (trunkAt ψ (contact ψ n)) := by
  have hsub : closure s.physicalRay ⊆ closure half := closure_minimal ray_closure isClosed_closure
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons k τ =>
    have hc := ((cuttingTree_ok.gd (beadAddress s (k :: τ)) ω).cont.mono hsub).image_closure
    by_cases hτ : τ = []
    · subst τ
      exfalso
      have hk : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s []) := by
        simpa [beadAddress] using ho
      have hoks := bead_child_occupied hk
      have hb := hoks.1.1.2.2.2.2.2.1
      simp only [Pocket.base, bank, hoks.1.2.1] at hb
      have hbank : cuttingTree.ch (beadAddress s [k]) ω '' s.physicalRay ⊆ frontier half := by
        rw [beadAddress, ite_eq_left rfl, bead_child_chart, kd_eq hoks, image_comp]
        change id '' (_ '' _) ⊆ _
        rw [image_id]
        refine hb.trans ?_
        rintro _ ⟨x, -, rfl⟩
        exact ⟨(N4_5B.realPt_mem_frontier x).1, fun h => (N4_5B.realPt_mem_frontier x).2 (interior_subset h)⟩
      exact half_not_frontier hzH (closure_minimal hbank isClosed_frontier (hc hz))
    · have hk : ω ∈ cuttingTree.ex ((s.opp, k) :: beadAddress s τ) := by
        simpa only [beadAddress, ite_eq_right hτ] using ho
      have hoks := bead_child_occupied hk
      have hτEven : Even τ.length := by
        simpa only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd, not_not] using he
      obtain ⟨j, hj⟩ := exists_old_disk hg hp hk.1
      obtain ⟨n, hn, hd, -⟩ := even_old_met hm hg hp hτ hτEven hj
      have hbank : cuttingTree.ch (beadAddress s (k :: τ)) ω '' s.physicalRay ⊆
          frontier (cuttingTree.cs ((s, j) :: beadAddress s τ) ω) := by
        rw [beadAddress, ite_eq_right hτ, bead_child_chart, kd_eq hoks, image_comp,
          old_disk_frontier hτ hg hj]
        apply image_mono
        have hb := hoks.1.1.2.2.2.2.2.2.2.1
        have hs : s.opp.opp = s := by cases s <;> rfl
        simp only [bank, hoks.1.2.1, hs] at hb
        rw [hb]
        exact (N9_8.openTrace_part_subset _ _ _).trans subset_union_left
      refine ⟨n, hn, ?_, ?_⟩
      · rw [ring, hd]
        exact (pt_frontier_cs _ _).1 (closure_minimal hbank isClosed_frontier (hc hz))
      · obtain ⟨a₁, b₁, u₁, h0, h1, hu₁, ht₁⟩ := bead_bank_segment hg s hτ hk.1
        have hin : (ω []).run a ∈ closure (cuttingTree.cs (beadAddress s τ) ω) :=
          closure_mono (cuttingTree_ok.cs_append [(if τ = [] then s else s.opp, k)])
            ((ht a ⟨ha0, hab.le.trans hb1⟩).2 ⟨le_rfl, hab.le⟩)
        have hle : a₁ ≤ a := ((ht₁ a ⟨ha0, hab.le.trans hb1⟩).1 hin).1
        refine ⟨a₁, ⟨h0.le, (hu₁.2.1.trans h1).le⟩, hle.trans_lt hab, ?_⟩
        rw [old_loop_contact hm hg hp hτ hj hd, (old_disk_marks hτ hg hj).1]
        exact (along_marks (cuttingTree_ok.gd _ _) hu₁).1.symm

/-- **The cover of the rim, with times.** -/
theorem rim_before {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ) (hg : TreeGeometry ω)
    (hp : TreePockets ω) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (he : ¬ Even σ.length) {j : ℕ}
    (ho : ω ∈ cuttingTree.ex ((s, j) :: beadAddress s σ)) {a b : ℝ} (hab : a < b)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (ht : Seg ω s σ a b)
    {z : ℂ} (hzH : z ∈ H)
    (hz : IGBlueprint.pt z ∈ frontier (cuttingTree.cs ((s, j) :: beadAddress s σ) ω)) :
    (∃ t ∈ Icc a b, (ω []).run t = IGBlueprint.pt z) ∨ ∃ n, Met ψ n ∧ z ∈ ring ψ n ∧
      ∃ a' ∈ Icc (0 : ℝ) 1, a' < b ∧ (ω []).run a' = IGBlueprint.pt (trunkAt ψ (contact ψ n)) := by
  have hzc : IGBlueprint.pt z ∈ closure (cuttingTree.cs (beadAddress s σ) ω) :=
    closure_mono (cuttingTree_ok.cs_append [(s, j)]) (frontier_subset_closure hz)
  rw [old_disk_frontier hσ hg ho, image_union] at hz
  rcases hz with ⟨x, hx, hxz⟩ | hz
  · by_cases hxh : x ∈ half
    · obtain ⟨k, hk, hmem⟩ := bead_curve_inner hσ hg hp ho.1 hx hxh
      have hkE : Even (k :: σ).length := by
        simpa only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd] using he
      obtain ⟨n, hn, hc, hr⟩ := even_contact hm hg hp (List.cons_ne_nil k σ) hkE hk
      obtain ⟨a', b', h1, h2, h3, -, h4, h5, h6⟩ := sub_bead_mark hg ht hk
      exact Or.inr ⟨n, hn, hr z (hxz ▸ image_mono subset_closure hmem), a',
        ⟨h4.le, (h2.trans h5).le⟩, h2.trans_le h3, (hc.trans h6).symm⟩
    · obtain ⟨t, ht0, hte⟩ := bead_curve_outer hσ hg ho.1 hx hxh
      rw [hxz] at hte
      exact Or.inl ⟨t, (ht t ht0).1 (hte ▸ hzc), hte⟩
  · exact Or.inr (old_bank_before hm hg hp hσ he ho.1 hab ha0 hb1 ht hzH hz)

end CriticalFK.P731
#print axioms CriticalFK.P731.rim_before
