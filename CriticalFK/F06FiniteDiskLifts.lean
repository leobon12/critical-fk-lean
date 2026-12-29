import CriticalFK.F06RoundDiskLifts
import CriticalFK.F06VertexStars

/-! # Simultaneous source disks for a finite set of target vertices -/

namespace CriticalFK.F06

open Set Metric Topology Function

theorem finite_disk_lifts {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y V : Type*} [MetricSpace Y] [Finite V] (hY : IsTopSphere Y)
    (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y) (hG : ∀ n, Continuous (G n))
    (hdense : DenseImages G) (hlift : UniformLifts G)
    (ψ : V → ℂ → Y) (r : V → ℝ) (hψ : ∀ v, IsOpenEmbedding (ψ v)) (hr : ∀ v, 0 < r v)
    (hd : Pairwise (fun v w => Disjoint (ψ v '' closedBall 0 (r v))
      (ψ w '' closedBall 0 (r w)))) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ v, (G n ⁻¹' (ψ v '' closedBall 0 (r v/4))).Nonempty) →
      ∃ (φ : V → ℂ → X n) (s : V → ℝ),
        (∀ v, IsOpenEmbedding (φ v) ∧ 0 < s v ∧
          G n ⁻¹' (ψ v '' closedBall 0 (r v/4)) ⊆ φ v '' ball 0 (s v) ∧
          φ v '' closedBall 0 (s v) ⊆ G n ⁻¹' (ψ v '' ball 0 (r v))) ∧
        Pairwise (fun v w => Disjoint (φ v '' closedBall 0 (s v))
          (φ w '' closedBall 0 (s w))) := by
  classical
  let := Fintype.ofFinite V
  choose N hN using fun v => disk_lifts_between_chart_balls hY hX G hG hdense hlift (hψ v) (hr v)
  refine ⟨Finset.univ.sup N, fun n hn hne => ?_⟩
  choose φ hφ s hs hinner houter using fun v =>
    hN v n ((Finset.le_sup (f := N) (Finset.mem_univ v)).trans hn) (hne v)
  refine ⟨φ,s,fun v => ⟨hφ v,hs v,hinner v,houter v⟩,?_⟩
  intro v w hvw
  apply disjoint_left.2
  intro x hx hy
  exact disjoint_left.1 (hd hvw)
    (image_mono ball_subset_closedBall (houter v hx))
    (image_mono ball_subset_closedBall (houter w hy))

end CriticalFK.F06
