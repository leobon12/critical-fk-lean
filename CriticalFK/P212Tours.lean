import CriticalFK.S10StatementsCapture
import CriticalFK.P212Tame
import CriticalFK.P212Literature
import CriticalFK.P212Marks

/-! P212: the point sets under `S10.LoopTours`. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P212
open S10

/-- The set identity follows from the tours. -/
theorem trunkIdentity_of_tours {c : ℝ} {x y : ℂ} {J : Fld dWin} (hy : y ∈ S04.boundaryCircle)
    (H : LoopTours c x y J) : S10.TrunkIdentity c x y J := by
  obtain ⟨-, h1, h2, h3⟩ := H
  have hyf : pt y ∈ frontier (onSphere dWin) := by
    rw [frontier_onSphere]; exact ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  unfold S10.TrunkIdentity
  dsimp only at h1 h2 h3 ⊢
  apply Subset.antisymm
  · rintro z (⟨_, ⟨t, rfl⟩, rfl⟩ | hz)
    · by_cases ht : t ∈ inExcursion (S07.signedExploration (c * heightGap) x y J).geometry
      · obtain ⟨n, a, b, hn, hab⟩ := ht
        obtain ⟨-, -, k, hk, e⟩ := h2 n a b hn
        exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, hk, mem_image_of_mem _ (e ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab))⟩))
      · exact Or.inl (Or.inl (h1 ▸ Or.inr (mem_image_of_mem _ (mem_image_of_mem _ ht))))
    · exact Or.inr hz
  · rintro z ((hz | hz) | hz)
    · rw [h1] at hz
      rcases hz with rfl | ⟨_, ⟨t, -, rfl⟩, rfl⟩
      · exact Or.inr hyf
      · exact Or.inl ⟨_, mem_range_self t, rfl⟩
    · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨n, a, b, -, e⟩ := h3 k hk
      rw [e] at hz
      exact Or.inl (image_mono (image_subset_range _ _) hz)
    · exact Or.inr hz

/-- The first clause of `S10.P5_7_line` gives the identity of the point sets. -/
theorem levelLineTrunk_of (h : S10.P5_7_line) : LevelLineTrunk := by
  intro c ν hν hm
  have := prob_gff (c * heightGap)
  have h1 : ∀ᵐ w ∂ν.prod (gffLaw dWin (fun _ => c * heightGap)), w.1.2 ∈ S04.boundaryCircle :=
    Measure.quasiMeasurePreserving_fst.ae (hm.mono fun _ k => k.2.1)
  filter_upwards [h.1 c ν hν hm, h1] with w hw h2
  exact trunkIdentity_of_tours h2 hw

end CriticalFK.P212
