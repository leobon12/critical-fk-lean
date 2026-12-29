import CriticalFK.P731Rims
import CriticalFK.P731Late

/-! Loops on the rim of an odd-level disk, met arbitrarily late before its last contact. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P731
open P25 S44 P468

theorem rim_late {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ) (hg : TreeGeometry ω)
    (hp : TreePockets ω) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (he : ¬ Even σ.length) {j : ℕ}
    (ho : ω ∈ cuttingTree.ex ((s, j) :: beadAddress s σ)) {a b : ℝ} {u : ℝ → ℝ}
    (hu : RunsAlong (cuttingTree.ch (beadAddress s σ) ω) s.opp (ω []) a b u)
    {v : ℝ} (hv : v < b) :
    ∃ n z, Met ψ n ∧ z ∈ ring ψ n ∧ z ∈ H ∧
      IGBlueprint.pt z ∈ frontier (cuttingTree.cs ((s, j) :: beadAddress s σ) ω) ∧
      ∃ a' ∈ Ioo a b, v < a' ∧ (ω []).run a' = IGBlueprint.pt (trunkAt ψ (contact ψ n)) := by
  obtain ⟨-, hab, -, -, hmono, him, hrun⟩ := hu
  obtain ⟨v', hv1, hv2⟩ := exists_between (max_lt hab hv)
  obtain ⟨R, hR, rfl⟩ : v' ∈ u '' Ioi 0 := him ▸ ⟨(le_max_left _ _).trans_lt hv1, hv2⟩
  have hG := hg s σ
  have hopp : s.opp.opp = s := by cases s <;> rfl
  have hw : s.opp.select (beadLeft s σ) (beadRight s σ) < avoid 4 := by
    cases s <;> simp [P289.avoid4, beadLeft, beadRight, hσ, Side.select, Side.opp]
  have hw' : avoid 4 ≤ s.select (beadLeft s σ) (beadRight s σ) := by
    cases s <;> simp [P289.avoid4, beadLeft, beadRight, hσ, Side.select]
  obtain ⟨p, hpc, hps, X, hRX, hX, hf⟩ := far_pocket hG hw R
  obtain ⟨k, hk, hkp⟩ := (hp s σ).2 s.opp p hpc hps
  have hoks : ω (beadAddress s σ) ∈ oks (beadLeft s σ) (beadRight s σ) (s.opp, k) :=
    ⟨hk, (hp s σ).1⟩
  have hfirst := (hG.same _ _ hk.1 hpc hkp).2.1
  have hocc : ω ∈ cuttingTree.ex (beadAddress s (k :: σ)) := by
    change ω ∈ cuttingTree.ex ((if σ = [] then s else s.opp, k) :: beadAddress s σ)
    rw [ite_eq_right hσ]
    exact ⟨ho.1, by rw [bead_split_ok]; exact hoks⟩
  have hchart : cuttingTree.ch (beadAddress s (k :: σ)) ω = cuttingTree.ch (beadAddress s σ) ω ∘
      (pk (beadLeft s σ) (beadRight s σ) s.opp k (ω (beadAddress s σ))).chart := by
    rw [beadAddress, ite_eq_right hσ, bead_child_chart, kd_eq hoks]
  have hkE : Even (k :: σ).length := by
    simpa only [List.length_cons, Nat.even_add_one, ← Nat.not_even_iff_odd] using he
  obtain ⟨n, hn, hc, hr⟩ := even_contact hm hg hp (List.cons_ne_nil k σ) hkE hocc
  -- a point of the arc of the pocket
  have hbank := hk.1.2.2.2.2.2.2.2.1
  rw [hk.2.1, hopp, Pocket.arc,
    N15_1.openTrace_part' hG.simple hk.1.1 hk.1.2.1 hk.1.2.2.1] at hbank
  obtain ⟨t, ht1, ht2⟩ := exists_between hk.1.2.1
  have hin := arc_inside hG hw' hk.1 hk.2.1 ⟨ht1, ht2⟩
  have hmem : (ω (beadAddress s σ)).run t ∈
      (pk (beadLeft s σ) (beadRight s σ) s.opp k (ω (beadAddress s σ))).chart '' s.physicalRay := by
    change _ ∈ bank _ s
    rw [hbank]
    exact ⟨t, ⟨ht1, ht2⟩, rfl⟩
  obtain ⟨z, hz, hze⟩ := (cuttingTree_ok.gd (beadAddress s σ) ω).maps hin
  refine ⟨n, z, hn, hr z ?_, hz, ?_, u X, him ▸ mem_image_of_mem u hX,
    ((le_max_right _ _).trans_lt hv1).trans (hmono hR hX hRX), ?_⟩
  · change IGBlueprint.pt z = _ at hze
    rw [hze, hchart, image_comp]
    exact mem_image_of_mem _ (image_mono subset_closure hmem)
  · change IGBlueprint.pt z = _ at hze
    rw [hze, old_disk_frontier hσ hg ho]
    exact mem_image_of_mem _ (Or.inl ⟨t, ⟨hk.1.1.trans ht1.le, ht2.le.trans hk.1.2.2.1⟩, rfl⟩)
  · rw [hc, hchart, ← hrun X hX, ← hf, ← hfirst]
    exact congrArg _ hk.1.2.2.2.2.1.1.2.1.symm

end CriticalFK.P731
#print axioms CriticalFK.P731.rim_late
