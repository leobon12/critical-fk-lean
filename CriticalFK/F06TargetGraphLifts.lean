import CriticalFK.F06BufferedGraphLifts

/-! # Controlled graph lifting from open target neighborhoods alone -/

namespace CriticalFK.F06

open Set Function Metric Topology MoT.Top.Moore MoT.Pf.S01_M4

/-- A finite embedded target graph lifts to an embedded source graph with prescribed
vertex and edge control. All disk and tube choices are discharged in the proof. -/
theorem target_graph_lifts {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y V E : Type*} [MetricSpace Y] [Finite V] [Finite E]
    (hY : IsTopSphere Y) (hX : ∀ n, IsTopSphere (X n))
    (G : ∀ n, X n → Y) (hG : ∀ n, Continuous (G n))
    (hdense : DenseImages G) (hlift : UniformLifts G)
    (ψ : V → ℂ → Y) (hψ : ∀ v, IsOpenEmbedding (ψ v))
    (hp : Injective (fun v => ψ v 0))
    (s t : E → V) (hst : ∀ e, s e ≠ t e) (A : E → Set Y)
    (hA : ∀ e, IsArc (A e) (ψ (s e) 0) (ψ (t e) 0))
    (hAv : ∀ e v, ψ v 0 ∈ A e ↔ v = s e ∨ v = t e)
    (hAA : ∀ e f, e ≠ f → A e ∩ A f ⊆ range (fun v => ψ v 0))
    (O : V → Set Y) (hO : ∀ v, IsOpen (O v)) (hpO : ∀ v, ψ v 0 ∈ O v)
    (T : E → Set Y) (hT : ∀ e, IsOpen (T e)) (hAT : ∀ e, A e ⊆ T e)
    (hends : ∀ e, O (s e) ⊆ T e ∧ O (t e) ⊆ T e) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ (p : V → X n) (R : E → Set (X n)),
      Injective p ∧ (∀ v, G n (p v) ∈ O v) ∧
      (∀ e, IsArc (R e) (p (s e)) (p (t e)) ∧ R e ⊆ G n ⁻¹' T e) ∧
      (∀ e v, p v ∈ R e ↔ v = s e ∨ v = t e) ∧
      (∀ e f, e ≠ f → R e ∩ R f ⊆ range p) := by
  classical
  let P : V → Set Y := fun v => O v ∩ ⋂ e, ⋂ (_ : v ≠ s e), ⋂ (_ : v ≠ t e), (A e)ᶜ
  have hP : ∀ v, IsOpen (P v) := fun v => (hO v).inter
    (isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => (isClosed_of_isArc (hA e)).isOpen_compl)
  have hpP : ∀ v, ψ v 0 ∈ P v := fun v => ⟨hpO v,
    mem_iInter.2 fun e => mem_iInter.2 fun hvs => mem_iInter.2 fun hvt =>
      fun h => ((hAv e v).1 h).elim hvs hvt⟩
  obtain ⟨r,hr,hd⟩ := finite_chart_disks ψ (fun v => (hψ v).continuous) hp P hP hpP
  have havoid : ∀ e v, v ≠ s e → v ≠ t e →
      Disjoint (A e) (ψ v '' closedBall 0 (r v)) := by
    intro e v hvs hvt
    exact disjoint_left.2 fun x hx hy =>
      mem_iInter.1 (mem_iInter.1 (mem_iInter.1 ((hr v).2 hy).2 e) hvs) hvt hx
  obtain ⟨N,hN⟩ := buffered_graph_lifts hY hX G hG hdense hlift ψ r hψ (fun v => (hr v).1)
    hd s t hst A hA hAA havoid T hT hAT
    (fun e => ⟨((hr (s e)).2.trans inter_subset_left).trans (hends e).1,
      ((hr (t e)).2.trans inter_subset_left).trans (hends e).2⟩)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨p,R,hp,hpO',hR,hRv,hRR⟩ := hN n hn
  exact ⟨p,R,hp,fun v => ((hr v).2 (image_mono ball_subset_closedBall (hpO' v))).1,
    hR,hRv,hRR⟩

end CriticalFK.F06
