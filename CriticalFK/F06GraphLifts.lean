import CriticalFK.F06CompletedGraph
import CriticalFK.F06DisjointBridges
import CriticalFK.F06LiftNeighborhood

/-! # Uniform lifting of a finite graph from separated target tubes -/

namespace CriticalFK.F06

open Set Metric Topology MoT.Top.Moore

theorem finite_family_lifts {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y E : Type*} [MetricSpace Y] [Finite E] (G : ∀ n, X n → Y)
    (hdense : DenseImages G) (hlift : UniformLifts G) (K U : E → Set Y)
    (hK : ∀ e, IsCompact (K e)) (hcK : ∀ e, IsConnected (K e))
    (hU : ∀ e, IsOpen (U e)) (hKU : ∀ e, K e ⊆ U e) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ e, ∀ x y : X n, G n x ∈ K e → G n y ∈ K e →
      JoinedIn (G n ⁻¹' U e) x y := by
  classical
  let := Fintype.ofFinite E
  choose N hN using fun e => compact_connected_lifts G hdense hlift (hK e) (hcK e) (hU e) (hKU e)
  refine ⟨Finset.univ.sup N, fun n hn e => hN e n ?_⟩
  exact (Finset.le_sup (f := N) (Finset.mem_univ e)).trans hn

/-- The simultaneous graph-lifting step. The hypotheses describe disjoint vertex disks
and edge tubes whose overlaps are absorbed by the disk interiors. These geometric data
are separate from the uniform lift hypothesis; the conclusion constructs the actual
embedded edges and proves their incidence and intersection properties. -/
theorem graph_lifts_from_disks_and_tubes {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y V E : Type*} [MetricSpace Y] [Finite E]
    (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y)
    (hdense : DenseImages G) (hlift : UniformLifts G)
    (s t : E → V) (hst : ∀ e, s e ≠ t e) (K U : E → Set Y)
    (hK : ∀ e, IsCompact (K e)) (hcK : ∀ e, IsConnected (K e))
    (hU : ∀ e, IsOpen (U e)) (hKU : ∀ e, K e ⊆ U e) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (ψ : V → ℂ → X n) (r : V → ℝ) (p : V → X n),
      (∀ v, IsOpenEmbedding (ψ v)) → (∀ v, 0 < r v) →
      Pairwise (fun v w => Disjoint (ψ v '' closedBall 0 (r v))
        (ψ w '' closedBall 0 (r w))) →
      (∀ v, p v ∈ ψ v '' closedBall 0 (r v)) →
      (∀ e, G n (p (s e)) ∈ K e ∧ G n (p (t e)) ∈ K e) →
      (∀ e v, v ≠ s e → v ≠ t e →
        Disjoint (G n ⁻¹' U e) (ψ v '' closedBall 0 (r v))) →
      (∀ e f, e ≠ f → (G n ⁻¹' U e) ∩ (G n ⁻¹' U f) ⊆
        ⋃ v, interior (ψ v '' closedBall 0 (r v))) →
      ∃ R : E → Set (X n),
        (∀ e, IsArc (R e) (ψ (s e) 0) (ψ (t e) 0) ∧
          R e ⊆ (ψ (s e) '' closedBall 0 (r (s e)) ∪ G n ⁻¹' U e) ∪
            ψ (t e) '' closedBall 0 (r (t e))) ∧
        (∀ e v, ψ v 0 ∈ R e ↔ v = s e ∨ v = t e) ∧
        (∀ e f, e ≠ f → R e ∩ R f ⊆ range (fun v => ψ v 0)) := by
  obtain ⟨N, hN⟩ := finite_family_lifts G hdense hlift K U hK hcK hU hKU
  refine ⟨N, fun n hn ψ r p hψ hr hd hp hpK hav hmeet => ?_⟩
  have hs := sphereLike_of_isTopSphere (hX n)
  have := hs.metrizable
  let := TopologicalSpace.metrizableSpaceMetric (X n)
  let D : V → Set (X n) := fun v => ψ v '' closedBall 0 (r v)
  have hD : ∀ v, IsClosed (D v) := fun v =>
    ((isCompact_closedBall _ _).image (hψ v).continuous).isClosed
  obtain ⟨C, a, b, hC, hoff, hCC⟩ := disjoint_arc_bridges D (fun e => G n ⁻¹' U e)
    s t p hD hp hd hst (fun e => hN n hn e _ _ (hpK e).1 (hpK e).2) hav hmeet
  obtain ⟨R, hR, hRv, hRR⟩ := complete_bridge_graph ψ r hψ hr hd s t hst C a b
    (fun e => (hC e).1) (fun e => (hC e).2.2.2.2.1) (fun e => (hC e).2.2.2.2.2)
    hoff hCC
  refine ⟨R, fun e => ⟨(hR e).1, ?_⟩, hRv, hRR⟩
  exact (hR e).2.trans (union_subset_union
    (union_subset_union subset_rfl (hC e).2.1) subset_rfl)

end CriticalFK.F06
