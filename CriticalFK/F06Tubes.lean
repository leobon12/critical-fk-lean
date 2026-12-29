import CriticalFK.F06CompactNeighborhood
import Mathlib.Topology.Separation.Regular

/-! # Simultaneous open tubes preserving a finite graph's intersections -/

namespace CriticalFK.F06

open Set Topology

theorem open_tubes_pair {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {A B O : Set X} (hA : IsClosed A) (hB : IsClosed B) (hO : IsOpen O)
    (hAB : A ∩ B ⊆ O) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ U ∩ V ⊆ O := by
  have hd : Disjoint (A \ O) (B \ O) := disjoint_left.2 fun x hx hy => hx.2 (hAB ⟨hx.1,hy.1⟩)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation (hA.sdiff hO) (hB.sdiff hO) hd
  refine ⟨U ∪ O, V ∪ O, hU.union hO, hV.union hO, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxO : x ∈ O
    · exact Or.inr hxO
    · exact Or.inl (hAU ⟨hx,hxO⟩)
  · intro x hx
    by_cases hxO : x ∈ O
    · exact Or.inr hxO
    · exact Or.inl (hBV ⟨hx,hxO⟩)
  · rintro x ⟨hx | hx, hy | hy⟩
    · exact (disjoint_left.1 hUV hx hy).elim
    · exact hy
    · exact hx
    · exact hx

/-- Finitely many closed sets can be thickened within prescribed open sets without
creating intersections outside the prescribed common vertex neighborhoods. -/
theorem finite_open_tubes {X E : Type*} [TopologicalSpace X] [NormalSpace X] [Finite E]
    (A T : E → Set X) (hA : ∀ e, IsClosed (A e))
    (hT : ∀ e, IsOpen (T e)) (hAT : ∀ e, A e ⊆ T e)
    {O : Set X} (hO : IsOpen O) (hAA : ∀ e f, e ≠ f → A e ∩ A f ⊆ O) :
    ∃ U : E → Set X, (∀ e, IsOpen (U e) ∧ A e ⊆ U e ∧ U e ⊆ T e) ∧
      ∀ e f, e ≠ f → U e ∩ U f ⊆ O := by
  classical
  have hp : ∀ e f, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A e ⊆ U ∧ A f ⊆ V ∧
      (e ≠ f → U ∩ V ⊆ O) := by
    intro e f
    by_cases hef : e = f
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun h => (h hef).elim⟩
    · obtain ⟨U,V,hU,hV,hAU,hAV,hm⟩ := open_tubes_pair (hA e) (hA f) hO (hAA e f hef)
      exact ⟨U,V,hU,hV,hAU,hAV,fun _ => hm⟩
  choose L R hL hR hAL hAR hLR using hp
  let U : E → Set X := fun e => T e ∩ (⋂ f, L e f ∩ R f e)
  refine ⟨U, fun e => ⟨(hT e).inter (isOpen_iInter_of_finite fun f =>
    (hL e f).inter (hR f e)), ?_, inter_subset_left⟩, ?_⟩
  · intro x hx
    exact ⟨hAT e hx, mem_iInter.2 fun f => ⟨hAL e f hx,hAR f e hx⟩⟩
  · intro e f hef x hx
    exact hLR e f hef ⟨(mem_iInter.1 hx.1.2 f).1, (mem_iInter.1 hx.2.2 e).2⟩

end CriticalFK.F06
