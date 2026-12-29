import CriticalFK.P468LoopCells
import CriticalFK.P468OldComponents

/-! Exactly the even-level old-side disks are loops met by the trunk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open P25

theorem trunkAt_pt {ψ : HField} (hg : N4_5I.Good (S44.line ψ)) (u : ℝ≥0) :
    pt (S44.trunkAt ψ u) = (S44.line ψ).run ((u : ℝ) / (1 + u)) := by
  have hpos : (0 : ℝ) < 1 + u := by positivity
  have ht : (u : ℝ) / (1 + u) ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg u.coe_nonneg hpos.le, (div_lt_one hpos).2 (by linarith)⟩
  have hn : (S44.line ψ).run ((u : ℝ) / (1 + u)) ≠ pole := by
    intro he
    exact ht.2.ne (hg.1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩
      (he.trans hg.2.2.1.symm))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hn
  change pt z = _ at hz
  unfold S44.trunkAt
  rw [← hz]
  rfl

theorem finite_trunk_trace {ψ : HField} (hg : N4_5I.Good (S44.line ψ)) {z : ℂ} :
    pt z ∈ (S44.line ψ).trace ↔ ∃ u, S44.trunkAt ψ u = z := by
  constructor
  · rintro ⟨t, ht, he⟩
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
      intro ht1
      subst t
      exact OnePoint.coe_ne_infty z (he.symm.trans hg.2.2.1))
    let u : ℝ≥0 := ⟨t / (1 - t), div_nonneg ht.1 (by linarith)⟩
    have hu : (u : ℝ) / (1 + u) = t := by
      change (t / (1 - t)) / (1 + t / (1 - t)) = t
      have hne : 1 - t ≠ 0 := ne_of_gt (sub_pos.2 ht1)
      field_simp
      <;> ring
    refine ⟨u, ?_⟩
    unfold S44.trunkAt
    rw [hu, he]
    rfl
  · rintro ⟨u, rfl⟩
    rw [trunkAt_pt hg]
    exact N9_8.run_mem_trace _ _

theorem old_finite_contact {s : Side} {σ : List ℕ} (hσ : σ ≠ []) {k : ℕ} {ω : Om}
    (hg : TreeGeometry ω) (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    ∃ z : ℂ, pt z ∈ frontier (cuttingTree.cs ((s, k) :: beadAddress s σ) ω) ∧
      pt z ∈ (ω []).trace := by
  let ν := (s, k) :: beadAddress s σ
  have hgd := cuttingTree_ok.gd ν ω
  have hmarks := old_disk_touches_trunk hσ hg ho
  have hf : frontier (cuttingTree.cs ν ω) = cuttingTree.ch ν ω '' frontier half :=
    mapped_frontier hgd subset_rfl
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H)
      (cuttingTree_ok.cs_open ν ω)
  have hends := S26B.ends_frontier
  have hm : ∃ y ∈ frontier half, cuttingTree.ch ν ω y ≠ pole ∧
      cuttingTree.ch ν ω y ∈ (ω []).trace := by
    by_cases h0 : cuttingTree.ch ν ω (pt 0) = pole
    · refine ⟨pole, hends.2, ?_, hmarks.2⟩
      intro h1
      exact OnePoint.coe_ne_infty (0 : ℂ)
        (hgd.inj (frontier_subset_closure hends.1) (frontier_subset_closure hends.2)
          (h0.trans h1.symm))
    · exact ⟨pt 0, hends.1, h0, hmarks.1⟩
  obtain ⟨y, hy, hn, ht⟩ := hm
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hn
  change pt z = _ at hz
  refine ⟨z, ?_, hz.symm ▸ ht⟩
  rw [hf, hz]
  exact mem_image_of_mem _ hy

theorem even_old_met {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ)
    (hg : TreeGeometry ω) (hp : TreePockets ω)
    {s : Side} {σ : List ℕ} (hσ : σ ≠ []) (he : Even σ.length) {k : ℕ}
    (ho : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    ∃ n, S44.Met ψ n ∧
      S44.filling ψ n = V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω) ∧
      (S44.loopLayer ψ).label n = s.sign * (2 * lm4) := by
  obtain ⟨n, hn, hd, hl⟩ := even_old_loop hm hσ he ho
  obtain ⟨z, hz, ht⟩ := old_finite_contact hσ hg ho
  have hgood : N4_5I.Good (S44.line ψ) := hm.1.symm ▸ (hp .left []).1
  obtain ⟨u, hu⟩ := (finite_trunk_trace hgood).1 (hm.1.symm ▸ ht)
  refine ⟨n, ⟨hn, u, ?_⟩, hd, hl⟩
  rw [hu, S44.ring, hd]
  exact (pt_frontier_cs _ _).1 hz

theorem met_even_old {ω : Om} {ψ : HField} (hm : LoopMatch ω ψ)
    (hp : TreePockets ω)
    (hω : ∀ κ, cutState κ = .standard ⟨.P, 0⟩ → ∀ l,
      cuttingTree.bd (cuttingInterior 0) ω (l ++ κ) →
        MapsTo ((T0 p4).ch l (subtree κ ω)) (closure half) half)
    {n : ℕ} (hn : S44.Met ψ n) :
    ∃ s σ k, σ ≠ [] ∧ Even σ.length ∧
      ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ) ∧
      S44.filling ψ n = V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω) := by
  obtain ⟨ν, hν, hd⟩ := loop_cell_eq hm hn.1
  obtain ⟨u, hu⟩ := hn.2
  have hf : pt (S44.trunkAt ψ u) ∈ frontier (cuttingTree.cs ν ω) :=
    (pt_frontier_cs _ _).2 (by simpa only [S44.ring, hd] using hu)
  have hc : pt (S44.trunkAt ψ u) ∈ cuttingTree.ch ν ω '' closure half := by
    rw [← (cuttingTree_ok.gd ν ω).closure_image subset_closure]
    exact frontier_subset_closure hf
  obtain ⟨z, hz, hzu⟩ := hc
  have hgood : N4_5I.Good (S44.line ψ) := hm.1.symm ▸ (hp .left []).1
  have ht : cuttingTree.ch ν ω z ∈ (ω []).trace := by
    rw [hzu, ← hm.1, trunkAt_pt hgood]
    exact N9_8.run_mem_trace _ _
  obtain ⟨s, σ, k, hσ, he, rfl⟩ := odd_descendant_avoids_root hω hν ⟨z, hz, ht⟩
  exact ⟨s, σ, k, hσ, he, hν.2, hd⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.even_old_met
#print axioms CriticalFK.P468.met_even_old
