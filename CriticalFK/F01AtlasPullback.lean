import CriticalFK.F01AtlasFunctions
import CriticalFK.F01Postcompose

/-! Pulling the coordinate of a uniformized auxiliary sphere back to an open
part of the original complex surface. -/
noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pt pole value)
open QLE.StatementC

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem IsHolomorphicOn.mobius_value {f : X → ℂ} {U : Set X}
    (hf : A.IsHolomorphicOn f U) (M : Sph ≃ₜ Sph) (hM : IsMobius M)
    (hfin : ∀ x ∈ U, M (pt (f x)) ≠ pole) :
    A.IsHolomorphicOn (fun x => value (M (pt (f x)))) U := by
  constructor
  · intro x hx
    have hm : ContinuousWithinAt (fun y => M (pt (f y))) U x :=
      (M.continuous.comp OnePoint.continuous_coe).continuousAt.comp_continuousWithinAt (hf.1 x hx)
    exact (MoT.S16C7.value_cont (hfin x hx)).comp_continuousWithinAt
      (f := fun y => M (pt (f y))) hm
  · intro b hb z hz hx
    exact (mobius_differentiable_value hM (hfin _ hx)).comp z (hf.2 b hb z hz hx)

theorem holomorphic_pullback_coordinate {ι : Type*}
    (T : X ≃ₜ Sph) (H N : Sph ≃ₜ Sph) (hN : IsMobius N)
    (c : ι → OpenPartialHomeomorph Sph ℂ) (W : ι → Set X) {U : Set X}
    (hW : ∀ i, IsOpen (W i)) (hcover : U ⊆ ⋃ i, W i)
    (hm : ∀ i, MapsTo T (W i) (c i).source)
    (hc : ∀ i, A.IsHolomorphicOn (fun x => c i (T x)) (W i))
    (hH : ∀ i, ∀ z ∈ (c i).target, DifferentiableAt ℂ
      (fun w => coordNear (H ((c i).symm z)) (H ((c i).symm w))) z)
    (hfin : ∀ x ∈ U, N (H (T x)) ≠ pole) :
    A.IsHolomorphicOn (fun x => value (N (H (T x)))) U := by
  constructor
  · intro x hx
    have ht : Continuous (fun y => N (H (T y))) := N.continuous.comp (H.continuous.comp T.continuous)
    exact ((MoT.S16C7.value_cont (hfin x hx)).comp
      (f := fun y => N (H (T y))) ht.continuousAt).continuousWithinAt
  · intro b hb z hz hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    have hsrc := hm i hi
    have ht := (c i).map_source hsrc
    have hcont : ContinuousAt (fun w => H ((c i).symm w)) (c i (T (b.symm z))) :=
      H.continuous.continuousAt.comp ((c i).continuousAt_symm ht)
    have hd := differentiable_coordNear_postcomp hcont (hH i _ ht) N hN
    have hfinite : N (H ((c i).symm (c i (T (b.symm z))))) ≠ pole := by
      rw [(c i).left_inv hsrc]
      exact hfin _ hx
    have hout : DifferentiableAt ℂ (fun w => value (N (H ((c i).symm w))))
        (c i (T (b.symm z))) := by
      simpa only [coordNear, if_neg hfinite] using hd
    have hinner := (hc i).2 b hb z hz hi
    apply (hout.comp z hinner).congr_of_eventuallyEq
    filter_upwards [(b.continuousAt_symm hz) ((hW i).mem_nhds hi)] with w hw
    change value (N (H (T (b.symm w)))) =
      value (N (H ((c i).symm (c i (T (b.symm w))))))
    rw [(c i).left_inv (hm i hw)]

theorem chart_of_uniformized_cover {ι : Type*}
    (T : X ≃ₜ Sph) (H : Sph ≃ₜ Sph)
    (c : ι → OpenPartialHomeomorph Sph ℂ) (W : ι → Set X) {U : Set X}
    (hU : IsOpen U) (q : X) (hq : q ∉ U)
    (hW : ∀ i, IsOpen (W i)) (hcover : U ⊆ ⋃ i, W i)
    (hm : ∀ i, MapsTo T (W i) (c i).source)
    (hc : ∀ i, A.IsHolomorphicOn (fun x => c i (T x)) (W i))
    (hH : ∀ i, ∀ z ∈ (c i).target, DifferentiableAt ℂ
      (fun w => coordNear (H ((c i).symm z)) (H ((c i).symm w))) z) :
    ∃ b : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart b ∧ b.source = U := by
  obtain ⟨N, hN, hNq⟩ := exists_mobius_to_pole (H (T q))
  have hfin : ∀ x ∈ U, N (H (T x)) ≠ pole := by
    intro x hx he
    have heq := T.injective (H.injective (N.injective (he.trans hNq.symm)))
    exact hq (heq ▸ hx)
  have hf := A.holomorphic_pullback_coordinate T H N hN c W hW hcover hm hc hH hfin
  have hi : InjOn (fun x => value (N (H (T x)))) U := by
    intro x hx y hy he
    apply T.injective
    apply H.injective
    apply N.injective
    exact (MoT.S16C7.pt_value (hfin x hx)).symm.trans
      ((congrArg pt he).trans (MoT.S16C7.pt_value (hfin y hy)))
  exact ⟨A.chartFromInjection T hU hf.1 hi,
    A.chartFromInjection_holomorphic T hU hf hi, rfl⟩

end CriticalFK.F01.ComplexAtlas
