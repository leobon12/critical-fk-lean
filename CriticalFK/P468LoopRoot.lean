import CriticalFK.P468TreeClock
import CriticalFK.P468PositiveSide

/-! The initial mark of an even-level disk is its first trunk contact. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical NNReal
namespace CriticalFK.P468
open P25 S44

theorem old_loop_contact {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ)
    (hg : TreeGeometry ω) (hp : TreePockets ω) {s : Side} {σ : List ℕ}
    (hσ : σ ≠ []) {k n : ℕ}
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ))
    (hd : filling ψ n = V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω)) :
    IGBlueprint.pt (trunkAt ψ (contact ψ n)) =
      cuttingTree.ch ((s, k) :: beadAddress s σ) ω (IGBlueprint.pt 0) := by
  obtain ⟨a, b, ha, hab, hb, hm0, -, ht⟩ := old_marks_ordered hg hσ ho
  have ha1 : a < 1 := hab.trans hb
  have hgood : N4_5I.Good (line ψ) := hm.1.symm ▸ (hp .left []).1
  let u : ℝ≥0 := ⟨a / (1 - a), div_nonneg ha.le (sub_pos.2 ha1).le⟩
  have hu : (u : ℝ) / (1 + u) = a := by
    change (a / (1 - a)) / (1 + a / (1 - a)) = a
    have hne : 1 - a ≠ 0 := ne_of_gt (sub_pos.2 ha1)
    field_simp
    <;> ring
  have hmark : IGBlueprint.pt (trunkAt ψ u) =
      cuttingTree.ch ((s, k) :: beadAddress s σ) ω (IGBlueprint.pt 0) := by
    rw [trunkAt_pt hgood, hu, hm.1, hm0]
  have huin : trunkAt ψ u ∈ ring ψ n := by
    rw [ring, hd]
    apply (pt_frontier_cs _ _).1
    rw [hmark]
    have hgd := cuttingTree_ok.gd ((s, k) :: beadAddress s σ) ω
    change cuttingTree.ch _ ω (IGBlueprint.pt 0) ∈ frontier (cuttingTree.ch _ ω '' half)
    rw [mapped_frontier hgd subset_rfl N1_2.isRegion_half.1 (cuttingTree_ok.cs_open _ _)]
    exact mem_image_of_mem _ S26B.ends_frontier.1
  have hleast : IsLeast {t | trunkAt ψ t ∈ ring ψ n} u := by
    refine ⟨huin, ?_⟩
    intro t htin
    have hf : IGBlueprint.pt (trunkAt ψ t) ∈
        frontier (cuttingTree.cs ((s, k) :: beadAddress s σ) ω) := by
      apply (pt_frontier_cs _ _).2
      simpa only [Set.mem_setOf_eq, ring, hd] using htin
    rw [trunkAt_pt hgood, hm.1] at hf
    have hpos : (0 : ℝ) < 1 + t := by positivity
    have hti : (t : ℝ) / (1 + t) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t.coe_nonneg hpos.le, (div_le_one hpos).2 (by linarith)⟩
    have hle := (ht _ hti (frontier_subset_closure hf)).1
    change a / (1 - a) ≤ (t : ℝ)
    apply (div_le_iff₀ (sub_pos.2 ha1)).2
    have hle' := (le_div_iff₀ hpos).1 hle
    nlinarith
  have he : contact ψ n = u := hleast.csInf_eq
  rwa [he]

theorem positive_birth_mark {d : S05.MarkedD} {ω : Om} {ψ : HField} {g : S05.Geometry}
    (hd : P112.Marks d) (hm : LoopMatch ω ψ) (hg : TreeGeometry ω)
    (hp : TreePockets ω) (hG : IsTour ψ g) (hdom : LoopDomains ψ) (hdis : DisjointRings ψ)
    {s : Side} {σ : List ℕ} {k : ℕ} (hσ : σ ≠ []) (heven : Even σ.length)
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) {q : ℂ}
    (B : P212.Born d g (P114.Ma d '' V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω))
      (S05.birthTime d g q).toNNReal) :
    IGBlueprint.pt (g.full (S05.birthTime d g q).toNNReal) =
      cuttingTree.ch ((s, k) :: beadAddress s σ) ω (IGBlueprint.pt 0) := by
  obtain ⟨n, hn, he, -⟩ := even_old_met hm hg hp hσ heven ho
  rw [← he] at B
  obtain ⟨j, ⟨a, b, hj, hh⟩, -⟩ := hG.all n hn
  obtain ⟨hloop, hpast, hrim⟩ := parent_tour hd hG hdis hj hn hh
  have hD := parent_loop_domain hd hdom hn.1
  have ht := loop_birth_time hd hG.fine.1 B hD.2.2.1 hloop hpast
    (hD.2.2.2.trans hrim.symm)
  rw [ht, ← hh.closed, tour_start hG hdis hj hn hh]
  exact old_loop_contact hm hg hp hσ ho he

end CriticalFK.P468

#print axioms CriticalFK.P468.positive_birth_mark
