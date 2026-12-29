import CriticalFK.P468BankPocket

/-! The first and last trunk contacts of each bead. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P468
open P25

theorem bead_bank_segment {ω : Om} (hg : TreeGeometry ω) (s : Side)
    {σ : List ℕ} (hσ : σ ≠ []) (ho : ω ∈ cuttingTree.ex (beadAddress s σ)) :
    BankSegment (cuttingTree.ch (beadAddress s σ) ω) s.opp (ω []) := by
  have hroot : (ω []).Simple := (hg s []).simple
  induction σ with
  | nil => exact (hσ rfl).elim
  | cons k σ ih =>
      by_cases he : σ = []
      · subst σ
        have hocc : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s []) := by
          simpa [beadAddress] using ho
        have hk := bead_child_occupied hocc
        let p := pk (beadLeft s []) (beadRight s []) s k (ω [])
        have hp : p.ofChord (ω []) := hk.1.1
        have hs : p.side = s := hk.1.2.1
        have hw : s.select (beadLeft s []) (beadRight s []) < avoid 4 := by
          cases s <;> simp [P289.avoid4, beadLeft, beadRight, Side.select]
        obtain ⟨h0, h1, -⟩ := (hg s []).many s hw |>.2.1 p hp hs
        have hchart : cuttingTree.ch (beadAddress s [k]) ω = p.chart := by
          rw [beadAddress, if_pos rfl, bead_child_chart, kd_eq hk]
          rfl
        rw [hchart]
        have hb : bank p.chart s.opp = (ω []).run '' Ioo p.first p.last := by
          rw [← hs, hp.2.2.2.2.2.2.2.1]
          exact N15_1.openTrace_part' hroot hp.1 hp.2.1 hp.2.2.1
        obtain ⟨u, hu⟩ := S28C1.runs_along hp.2.2.2.2.1 hroot hp.1 hp.2.1 hp.2.2.1 rfl hb
        refine ⟨p.first, p.last, u, h0, h1, hu, ?_⟩
        rw [N9_8.image_half hp]
        exact fun t ht => N6_6Region.run_mem hp hroot ht
      · have hocc : ω ∈ cuttingTree.ex ((s.opp, k) :: beadAddress s σ) := by
          simpa only [beadAddress, if_neg he] using ho
        have hk := bead_child_occupied hocc
        let p := pk (beadLeft s σ) (beadRight s σ) s.opp k (ω (beadAddress s σ))
        have hp : p.ofChord (ω (beadAddress s σ)) := hk.1.1
        have hs : p.side = s.opp := hk.1.2.1
        have hw : s.opp.select (beadLeft s σ) (beadRight s σ) < avoid 4 := by
          cases s <;> simp [P289.avoid4, beadLeft, beadRight, he, Side.select, Side.opp]
        obtain ⟨h0, h1, -⟩ := (hg s σ).many s.opp hw |>.2.1 p hp hs
        have hchart : cuttingTree.ch (beadAddress s (k :: σ)) ω =
            cuttingTree.ch (beadAddress s σ) ω ∘ p.chart := by
          rw [beadAddress, if_neg he, bead_child_chart, kd_eq hk]
        have hseg := ih he hocc.1
        rw [hchart, ← hs]
        exact bank_pocket_step (cuttingTree_ok.gd _ _) hroot
          ⟨(hg s σ).simple, (hg s σ).chord⟩ hp
          (hchart ▸ cuttingTree_ok.gd (beadAddress s (k :: σ)) ω) h0 h1
          (hs ▸ hseg)

theorem old_marks_ordered {ω : Om} (hg : TreeGeometry ω) {s : Side}
    {σ : List ℕ} (hσ : σ ≠ []) {k : ℕ}
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      cuttingTree.ch ((s, k) :: beadAddress s σ) ω (IGBlueprint.pt 0) = (ω []).run a ∧
      cuttingTree.ch ((s, k) :: beadAddress s σ) ω pole = (ω []).run b ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (ω []).run t ∈ closure (cuttingTree.cs ((s, k) :: beadAddress s σ) ω) → t ∈ Icc a b := by
  obtain ⟨a, b, u, ha, hb, hu, ht⟩ := bead_bank_segment hg s hσ ho.1
  have hm := along_marks (cuttingTree_ok.gd _ _) hu
  have he := old_disk_marks hσ hg ho
  refine ⟨a, b, ha, hu.2.1, hb, he.1.trans hm.1, he.2.trans hm.2, ?_⟩
  intro t ht0 htc
  apply (ht t ht0).1
  exact closure_mono (cuttingTree_ok.cs_append [(s, k)]) htc

end CriticalFK.P468

#print axioms CriticalFK.P468.old_marks_ordered
