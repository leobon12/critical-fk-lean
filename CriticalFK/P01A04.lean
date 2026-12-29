import PositiveQMetric.S03.NiceGeometry
import PositiveQMetric.S03.Routing

import SubcriticalLimit.A04Main
import CriticalFK.P01Routing

set_option autoImplicit false
noncomputable section
open Set Relation HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt latPt_apply cbox obox)
open HigherDimLQGMetric.DGZ
open PositiveQMetric (infCluster_mono)
open SubcriticalLimit.A04
namespace CriticalFK.P01.A04
variable {d : ℕ}
theorem main (hd : 2 ≤ d) {Tp T' Tp' : Set (Zd d)} (hf : T'ᶜ.Finite) (hsub : Tp' ⊆ T') (h : ∀ v ∈ Tp, ∀ u, WithinInf 2 u (2 • v) → u ∈ T') :
    (fun v : Zd d => 2 • v) '' infCluster Tp ⊆ infCluster T' ∧ infCluster Tp' ⊆ infCluster T' ∧
      IsOpenCluster T' (infCluster T') ∧ (infCluster T').Infinite ∧ ∀ K, IsOpenCluster T' K → K.Infinite → K = infCluster T' :=
  ⟨image_subset_iff.2 fun _ hv => two_smul_mem_infCluster h hv, infCluster_mono hsub, CriticalFK.P01.Routing.unique_infinite_good_component hd hf⟩


theorem trunc_main (hd : 2 ≤ d) (G : ℕ → Zd d → Prop) (ρ : ℝ) (z : Rd d) {s : ℕ → ℝ} (hpos : ∀ l, 0 < s l) (hs : ∀ l, s l = 2 * s (l + 1)) (l : ℕ) :
    (∀ v ∈ infCluster (Trunc (Plus G l) ρ z (s l)), 2 • v ∈ infCluster (Trunc (G (l + 1)) ρ z (s (l + 1)))) ∧
      infCluster (Trunc (Plus G (l + 1)) ρ z (s (l + 1))) ⊆ infCluster (Trunc (G (l + 1)) ρ z (s (l + 1))) ∧
      (∀ K, IsOpenCluster (Trunc (G (l + 1)) ρ z (s (l + 1))) K → K.Infinite → K = infCluster (Trunc (G (l + 1)) ρ z (s (l + 1)))) := by
  have h := main hd (trunc_compl_finite (G (l + 1)) ρ z (hpos (l + 1))) (trunc_plus_subset G (l + 1) ρ z (s (l + 1)))
    (trunc_step G l ρ z (hpos (l + 1)) (hs l))
  exact ⟨fun v hv => h.1 (mem_image_of_mem _ hv), h.2.1, h.2.2.2.2⟩


theorem route_down (hd : 2 ≤ d) {Tp T' Tp' : Set (Zd d)} (hf : T'ᶜ.Finite) (hsub : Tp' ⊆ T') (h : ∀ v ∈ Tp, ∀ u, WithinInf 2 u (2 • v) → u ∈ T')
    {D : ℕ} (hD : SmallClusters Tp' D) {s s' : ℝ} (hs' : 0 < s') (hs : s = 2 * s') {V : Set (Rd d)} (hV : IsOpen V) {v w : Zd d}
    (hv : v ∈ infCluster Tp) (hw : w ∈ infCluster Tp') (hj : JoinedIn V (latPt s v) (latPt s' w)) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some (2 • v) ∧ γ.getLast? = some w ∧
      ∀ y ∈ γ, y ∈ T' ∧ ∃ x ∈ V, latPt s' y ∈ obox x (((D : ℝ) + 2) * s') :=
  CriticalFK.P01.Routing.good_route_near hd hf (smallClusters_of_subset hD hsub) hs' hV (two_smul_mem_infCluster h hv) (infCluster_mono hsub hw)
    (by rwa [latPt_two_smul hs])

end CriticalFK.P01.A04
