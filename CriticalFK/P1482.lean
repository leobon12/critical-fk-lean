import CriticalFK.P1375Plan
import CriticalFK.P1374Good

/-! P1482: whole primary cells are Cauchy. The forward half is `P1179.seen_cell_near`; the reverse half is the density
of small descendant cells, `P1374.cell_dense`; both are packed in `P1374.net_of`. Compactness makes the reverse half uniform.
Cells are read as whole closed cells, so callers of perimeter zero need no separate case. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace CriticalFK.P1482
open S48 I01 P1375

theorem Gap1_of : CriticalFK.P1375.Gap1 := by
  intro hM Ω Z _ _ _ _ T Φ hΦ _
  filter_upwards [P1374.tame_ae hM hΦ] with q hq
  intro P x e H L hS a
  have hN := P1374.net_of hq hS
  exact cauchy_of_limit (K := L.cell a) fun ε hε =>
    (hN.near a ε hε).and (compact_reverse (hN.cpt a) (fun w hw δ hδ =>
      (hN.dens a w hw δ hδ).mono fun j ⟨z, hz, hd⟩ => ⟨z, hz, by rwa [dist_comm]⟩) ε hε)

end CriticalFK.P1482
#print axioms CriticalFK.P1482.Gap1_of
