import CriticalFK.F06Tubes
import CriticalFK.F06EdgeNeighborhoods
import CriticalFK.F06EmbeddedDisk

/-! # Edge tubes and anchor neighborhoods from target vertex disks -/

namespace CriticalFK.F06

open Set Metric Topology MoT.Top.Moore MoT.Pf.S01_M4

theorem buffered_edge_neighborhoods {Y V E : Type*} [MetricSpace Y] [CompactSpace Y]
    [LocallyConnectedSpace Y] [Finite V] [Finite E]
    (ψ : V → ℂ → Y) (r : V → ℝ) (hψ : ∀ v, IsOpenEmbedding (ψ v)) (hr : ∀ v, 0 < r v)
    (s t : E → V) (A : E → Set Y)
    (hA : ∀ e, IsArc (A e) (ψ (s e) 0) (ψ (t e) 0))
    (hAA : ∀ e f, e ≠ f → A e ∩ A f ⊆ range (fun v => ψ v 0))
    (havoid : ∀ e v, v ≠ s e → v ≠ t e → Disjoint (A e) (ψ v '' closedBall 0 (r v)))
    (T : E → Set Y) (hT : ∀ e, IsOpen (T e)) (hAT : ∀ e, A e ⊆ T e) :
    ∃ (K U : E → Set Y) (Q : V → Set Y),
      (∀ e, IsCompact (K e) ∧ IsConnected (K e) ∧ IsOpen (U e) ∧ K e ⊆ U e ∧ U e ⊆ T e) ∧
      (∀ v, IsOpen (Q v) ∧ ψ v 0 ∈ Q v ∧ Q v ⊆ ψ v '' closedBall 0 (r v/4)) ∧
      (∀ e, Q (s e) ⊆ K e ∧ Q (t e) ⊆ K e) ∧
      (∀ e v, v ≠ s e → v ≠ t e → Disjoint (U e) (ψ v '' closedBall 0 (r v))) ∧
      (∀ e f, e ≠ f → U e ∩ U f ⊆ ⋃ v, ψ v '' closedBall 0 (r v/4)) := by
  classical
  let D : V → Set Y := fun v => ψ v '' closedBall 0 (r v)
  have hD : ∀ v, IsClosed (D v) := fun v =>
    ((isCompact_closedBall _ _).image (hψ v).continuous).isClosed
  let T' : E → Set Y := fun e => T e ∩ ⋂ v, ⋂ (_ : v ≠ s e), ⋂ (_ : v ≠ t e), (D v)ᶜ
  have hT' : ∀ e, IsOpen (T' e) := fun e => (hT e).inter
    (isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => (hD v).isOpen_compl)
  have hAT' : ∀ e, A e ⊆ T' e := by
    intro e x hx
    exact ⟨hAT e hx, mem_iInter.2 fun v => mem_iInter.2 fun hvs =>
      mem_iInter.2 fun hvt => disjoint_left.1 (havoid e v hvs hvt) hx⟩
  let O := ⋃ v, ψ v '' ball 0 (r v/4)
  have hO : IsOpen O := isOpen_iUnion fun v => (hψ v).isOpenMap _ isOpen_ball
  have hAO : ∀ e f, e ≠ f → A e ∩ A f ⊆ O := by
    intro e f hef x hx
    obtain ⟨v,rfl⟩ := hAA e f hef hx
    exact mem_iUnion.2 ⟨v,mem_image_of_mem (ψ v) (mem_ball_self (div_pos (hr v) (by norm_num)))⟩
  obtain ⟨U, hU, hUU⟩ := finite_open_tubes A T' (fun e => isClosed_of_isArc (hA e)) hT' hAT' hO hAO
  choose K hK hcK hAK hKU using fun e => compact_arc_neighborhood (hA e) (hU e).1 (hU e).2.1
  let Q : V → Set Y := fun v => ψ v '' ball 0 (r v/4) ∩
    ⋂ e, ⋂ (_ : v = s e ∨ v = t e), interior (K e)
  have hQ : ∀ v, IsOpen (Q v) := fun v => ((hψ v).isOpenMap _ isOpen_ball).inter
    (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_interior)
  have hpQ : ∀ v, ψ v 0 ∈ Q v := by
    intro v
    refine ⟨mem_image_of_mem _ (mem_ball_self (div_pos (hr v) (by norm_num))),mem_iInter.2 fun e => ?_⟩
    apply mem_iInter.2
    rintro (rfl | rfl)
    · exact hAK e (ends_mem_of_isArc (hA e)).1
    · exact hAK e (ends_mem_of_isArc (hA e)).2
  have hQK : ∀ e v, v = s e ∨ v = t e → Q v ⊆ K e :=
    fun e v hv _ hx => interior_subset (mem_iInter.1 (mem_iInter.1 hx.2 e) hv)
  refine ⟨K,U,Q,fun e => ⟨hK e,hcK e,(hU e).1,hKU e,
    (hU e).2.2.trans inter_subset_left⟩,
    fun v => ⟨hQ v,hpQ v,inter_subset_left.trans (image_mono ball_subset_closedBall)⟩,
    fun e => ⟨hQK e _ (Or.inl rfl),hQK e _ (Or.inr rfl)⟩,?_,?_⟩
  · intro e v hvs hvt
    exact disjoint_left.2 fun x hx =>
      mem_iInter.1 (mem_iInter.1 (mem_iInter.1 ((hU e).2.2 hx).2 v) hvs) hvt
  · intro e f hef x hx
    obtain ⟨v,hv⟩ := mem_iUnion.1 (hUU e f hef hx)
    exact mem_iUnion.2 ⟨v,image_mono ball_subset_closedBall hv⟩

end CriticalFK.F06
