import CriticalFK.P73FaceRelation
import CriticalFK.P73BridgeStatistics
import CriticalFK.P73Decomposition

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {p : ℕ} (hp : 0 < p)

def positivePeelingEquiv : PositiveDisk p ≃ PeelingData p :=
  (Equiv.sumCompl (@IsBridgeDisk p)).symm.trans (sumCongr (bridgeEquiv p) (faceEquiv hp))

theorem positivePeelingEquiv_volume (D : PositiveDisk p) :
    diskVolume (.inr D) = peelingVolume (positivePeelingEquiv hp D) := by
  obtain ⟨D | D,rfl⟩ := (Equiv.sumCompl (@IsBridgeDisk p)).surjective D
  · simp only [positivePeelingEquiv, trans_apply, sumCompl_symm_apply_pos, sumCompl_symm_apply_neg, sumCongr_apply,
      Sum.map_inl, sumCompl_apply_inl, peelingVolume]
    exact bridgeEquiv_volume D
  · simp only [positivePeelingEquiv, trans_apply, sumCompl_symm_apply_pos, sumCompl_symm_apply_neg, sumCongr_apply,
      Sum.map_inr, sumCompl_apply_inr, peelingVolume]
    exact faceRel_volume hp (faceEquiv_spec hp D)

theorem positivePeelingEquiv_loops (D : PositiveDisk p) :
    diskLoops (.inr D) = peelingLoops (positivePeelingEquiv hp D) := by
  obtain ⟨D | D,rfl⟩ := (Equiv.sumCompl (@IsBridgeDisk p)).surjective D
  · simp only [positivePeelingEquiv, trans_apply, sumCompl_symm_apply_pos, sumCompl_symm_apply_neg, sumCongr_apply,
      Sum.map_inl, sumCompl_apply_inl, peelingLoops]
    exact bridgeEquiv_loops D
  · simp only [positivePeelingEquiv, trans_apply, sumCompl_symm_apply_pos, sumCompl_symm_apply_neg, sumCongr_apply,
      Sum.map_inr, sumCompl_apply_inr, peelingLoops]
    exact faceRel_loops hp (faceEquiv_spec hp D)

def positiveDiskEquiv : PositiveDisk p ≃ Disk p :=
  Equiv.ofBijective Sum.inr ⟨Sum.inr_injective,by
    rintro (⟨u,hz⟩ | D)
    · omega
    · exact ⟨D,rfl⟩⟩

def diskPeelingEquiv : Disk p ≃ PeelingData p :=
  (positiveDiskEquiv hp).symm.trans (positivePeelingEquiv hp)

theorem diskPeelingEquiv_volume (D : Disk p) :
    diskVolume D = peelingVolume (diskPeelingEquiv hp D) := by
  obtain ⟨E,rfl⟩ := (positiveDiskEquiv hp).surjective D
  simp only [diskPeelingEquiv,trans_apply,symm_apply_apply]
  exact positivePeelingEquiv_volume hp E

theorem diskPeelingEquiv_loops (D : Disk p) :
    diskLoops D = peelingLoops (diskPeelingEquiv hp D) := by
  obtain ⟨E,rfl⟩ := (positiveDiskEquiv hp).surjective D
  simp only [diskPeelingEquiv,trans_apply,symm_apply_apply]
  exact positivePeelingEquiv_loops hp E

/-- Root deletion on the actual occurrence-map quotient, preserving both statistics. -/
def diskDecomposition : DiskDecomposition where
  equiv _ hp := diskPeelingEquiv hp
  volume _ hp := diskPeelingEquiv_volume hp
  loops _ hp := diskPeelingEquiv_loops hp

#print axioms diskDecomposition
end CriticalFK.P73
