import CriticalFK.P492ResolvedArea
import CriticalFK.P492GoodEvent
import CriticalFK.P492Resolve

/-! Resolve all spatial and area clauses in the original frame. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem resolve_full (hcap : CapSphere) {N d : ℕ} {η ε : ℝ}
    (hη : 0 < η) (hδ : radius N < η) (hε : 4 * η < ε) (hd : d ≤ N)
    {x : FDisk} {ω : Ω} (hG : Her T N ω)
    (hk : N ≤ x.1.1) (hring : (x.1.1 : ℝ) * areaUnit x.1.1 < η)
    (hgood : ResolveGood T η N ω) (hnear : Near T N (radius N) x ω) : FullNear T d ε x ω := by
  obtain ⟨e, he, hsmall, J, hmass, hJ⟩ := hgood
  obtain ⟨F, hs, ht⟩ := hnear
  have hGe := her_mono he hG
  refine ⟨F, spatial_resolve (radius_pos N).le hη.le (by linarith) ?_ hs,
    resolved_area hcap hη (by linarith) (by linarith) F hGe hsmall hk hring
      (treeNear_depth he ht) J hmass hJ,
    treeNear_mono (by linarith) (her_mono hd hG) (treeNear_depth hd ht)⟩
  intro C hC u hu v hv
  obtain ⟨B, hB, hCB⟩ := cells_refine he hG C hC
  exact smallCells_dist hGe hsmall B hB u (hCB hu) v (hCB hv)

#print axioms resolve_full
end CriticalFK.P492
