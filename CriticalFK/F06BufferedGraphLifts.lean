import CriticalFK.F06TargetTubes
import CriticalFK.F06FiniteDiskLifts
import CriticalFK.F06GraphLifts

/-! # Constructing a controlled source graph from target geometric buffers -/

namespace CriticalFK.F06

open Set Function Metric Topology MoT.Top.Moore

/-- All source disks, source anchors, disjoint bridges and radial stars are constructed
here. The input consists only of a target graph and its disjoint target vertex disks. -/
theorem buffered_graph_lifts {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y V E : Type*} [MetricSpace Y] [Finite V] [Finite E]
    (hY : IsTopSphere Y) (hX : ∀ n, IsTopSphere (X n))
    (G : ∀ n, X n → Y) (hG : ∀ n, Continuous (G n))
    (hdense : DenseImages G) (hlift : UniformLifts G)
    (ψ : V → ℂ → Y) (r : V → ℝ) (hψ : ∀ v, IsOpenEmbedding (ψ v)) (hr : ∀ v, 0 < r v)
    (hd : Pairwise (fun v w => Disjoint (ψ v '' closedBall 0 (r v))
      (ψ w '' closedBall 0 (r w))))
    (s t : E → V) (hst : ∀ e, s e ≠ t e) (A : E → Set Y)
    (hA : ∀ e, IsArc (A e) (ψ (s e) 0) (ψ (t e) 0))
    (hAA : ∀ e f, e ≠ f → A e ∩ A f ⊆ range (fun v => ψ v 0))
    (havoid : ∀ e v, v ≠ s e → v ≠ t e → Disjoint (A e) (ψ v '' closedBall 0 (r v)))
    (T : E → Set Y) (hT : ∀ e, IsOpen (T e)) (hAT : ∀ e, A e ⊆ T e)
    (hends : ∀ e, ψ (s e) '' closedBall 0 (r (s e)) ⊆ T e ∧
      ψ (t e) '' closedBall 0 (r (t e)) ⊆ T e) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (p : V → X n) (R : E → Set (X n)),
      Injective p ∧ (∀ v, G n (p v) ∈ ψ v '' ball 0 (r v)) ∧
      (∀ e, IsArc (R e) (p (s e)) (p (t e)) ∧ R e ⊆ G n ⁻¹' T e) ∧
      (∀ e v, p v ∈ R e ↔ v = s e ∨ v = t e) ∧
      (∀ e f, e ≠ f → R e ∩ R f ⊆ range p) := by
  classical
  have hsY := sphereLike_of_isTopSphere hY
  have := hsY.compact
  have := hsY.locPath
  obtain ⟨K,U,Q,hKU,hQ,hQK,havoidU,hUU⟩ :=
    buffered_edge_neighborhoods ψ r hψ hr s t A hA hAA havoid T hT hAT
  obtain ⟨N₁,hN₁⟩ := dense_hits_finite_opens G hdense Q
    (fun v => (hQ v).1) (fun v => ⟨ψ v 0,(hQ v).2.1⟩)
  obtain ⟨N₂,hN₂⟩ := finite_disk_lifts hY hX G hG hdense hlift ψ r hψ hr hd
  obtain ⟨N₃,hN₃⟩ := graph_lifts_from_disks_and_tubes hX G hdense hlift s t hst K U
    (fun e => (hKU e).1) (fun e => (hKU e).2.1)
    (fun e => (hKU e).2.2.1) (fun e => (hKU e).2.2.2.1)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn₁ := (le_max_left N₁ (max N₂ N₃)).trans hn
  have hn₂ := (le_max_left N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hn)
  have hn₃ := (le_max_right N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hn)
  choose a ha using hN₁ n hn₁
  have hinnerA : ∀ v, G n (a v) ∈ ψ v '' closedBall 0 (r v/4) := fun v => (hQ v).2.2 (ha v)
  obtain ⟨φ,ρ,hφ,hdd⟩ := hN₂ n hn₂ (fun v => ⟨a v,hinnerA v⟩)
  have hinner : ∀ v, G n ⁻¹' (ψ v '' closedBall 0 (r v/4)) ⊆
      interior (φ v '' closedBall 0 (ρ v)) := by
    intro v
    rw [interior_embedded_closedBall (hφ v).1 (hφ v).2.1]
    exact (hφ v).2.2.1
  obtain ⟨R,hR,hRv,hRR⟩ := hN₃ n hn₃ φ ρ a (fun v => (hφ v).1)
    (fun v => (hφ v).2.1) hdd
    (fun v => interior_subset (hinner v (hinnerA v)))
    (fun e => ⟨(hQK e).1 (ha (s e)),(hQK e).2 (ha (t e))⟩)
    (fun e v hvs hvt => disjoint_left.2 fun x hx hy =>
      disjoint_left.1 (havoidU e v hvs hvt) hx
        (image_mono ball_subset_closedBall ((hφ v).2.2.2 hy)))
    (fun e f hef x hx => by
      obtain ⟨v,hv⟩ := mem_iUnion.1 (hUU e f hef ⟨hx.1,hx.2⟩)
      exact mem_iUnion.2 ⟨v,hinner v hv⟩)
  have hc : ∀ v, G n (φ v 0) ∈ ψ v '' ball 0 (r v) := fun v =>
    (hφ v).2.2.2 (mem_image_of_mem _ (mem_closedBall_self (hφ v).2.1.le))
  refine ⟨fun v => φ v 0,R,disk_centers_injective φ ρ (fun v => (hφ v).2.1.le) hdd,
    hc,fun e => ⟨(hR e).1,?_⟩,hRv,hRR⟩
  intro x hx
  rcases (hR e).2 hx with (hx | hx) | hx
  · exact (hends e).1 (image_mono ball_subset_closedBall ((hφ (s e)).2.2.2 hx))
  · exact (hKU e).2.2.2.2 hx
  · exact (hends e).2 (image_mono ball_subset_closedBall ((hφ (t e)).2.2.2 hx))

end CriticalFK.F06
