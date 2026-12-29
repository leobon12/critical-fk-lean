import CriticalFK.P1139Topo

/-! P1139: the carpet of one side of a wall is a valid layer, connected with the outside, and its area
is that of the side without the holes. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1139
open S10 P202 P209

theorem pre_frontier (A : Set Sph) : frontier (pt ⁻¹' A) = pt ⁻¹' frontier A :=
  ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_frontier_eq_frontier_preimage hcoe.continuous A).symm

theorem closure_pre (A : Set Sph) : pt ⁻¹' closure A = closure (pt ⁻¹' A) :=
  (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_closure_eq_closure_preimage hcoe.continuous A

theorem pre_connected {A : Set Sph} (hA : IsPreconnected A) (hp : pole ∉ A) : IsPreconnected (pt ⁻¹' A) := by
  have hi : pt '' (pt ⁻¹' A) = A := by
    rw [P1086.image_preimage_pt]; exact sdiff_singleton_eq_self hp
  rw [← (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image]
  change IsPreconnected (pt '' (pt ⁻¹' A))
  rwa [hi]

theorem pre_nonempty {A : Set Sph} (hA : A.Nonempty) (hp : pole ∉ A) : (pt ⁻¹' A).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  cases x using OnePoint.rec with
  | infty => exact (hp hx).elim
  | coe w => exact ⟨w, hx⟩

variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
  {W : Wall} (hW : Occurs S W) (s : Side)
include hS hp hW

theorem hol_connected : IsPreconnected (pt ⁻¹' hol S W s)ᶜ := by
  let ι := {q : Wall × Side // DirectChild S W s q.1 ∧ q.1.side q.2 ⊆ W.side s}
  let D : ι → Set ℂ := fun q => pt ⁻¹' q.1.1.side q.1.2
  have hv : ∀ q : ι, q.1.1.Valid := fun q => valid_of hS q.2.1.1
  have hh : ∀ q : ι, q.1.1.side q.1.2 ⊆ hol S W s := fun q y hy =>
    ⟨q.1.1, q.1.2, inn_of_child hS hW q.2.1 q.2.2, hy⟩
  have he : pt ⁻¹' hol S W s = ⋃ q, D q := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨V, u, hV, hz⟩
      obtain ⟨X, v, hX, hXc, hs⟩ := exists_child hS hW hV
      exact ⟨⟨(X, v), hXc, hX.2.2⟩, hs hz⟩
    · rintro ⟨q, hq⟩; exact hh q hq
  have hf : ∀ q, frontier (D q) = pt ⁻¹' q.1.1.loop.trace := fun q => by
    rw [pre_frontier, (sides (hv q) q.1.2).frontierA]
  rw [he]
  refine compl_connected (fun q => (side_open (hv q) _).preimage hcoe.continuous) (fun q => ?_)
    (fun q r => ?_) fun q r hqr => ?_
  · rw [hf]; exact pre_connected (trace_connected (hv q)).isPreconnected (hp _ q.2.1.1)
  · rw [hf]
    exact ((child_off hS hW q.2.1).mono_right (hh r)).preimage pt
  · obtain ⟨z, hz1, hz2⟩ := hqr
    have h1 := P208.child_component hS hW q.2.1 q.2.2 hz1
    have h2 := P208.child_component hS hW r.2.1 r.2.2 hz2
    change pt ⁻¹' _ = pt ⁻¹' _
    rw [← h1, ← h2]

theorem layer_geometry {A : Layer} (hA : A.trace = pt ⁻¹' sideCarpet S W s) :
    ValidLayer (sideWindow W s) A ∧ IsConnected (A.trace ∪ (points (sideWindow W s))ᶜ) ∧
      A.trace ∩ points (sideWindow W s) = pt ⁻¹' (W.side s \ hol S W s) := by
  have hWv := valid_of hS hW
  have h := sides hWv s
  have hsub : W.loop.trace ⊆ sideCarpet S W s := by
    rw [sideCarpet_eq hS hW]
    exact fun x hx => ⟨h.clA hx, fun hh => (side_disj hWv s).le_bot ⟨hol_sub hh, hx⟩⟩
  have hU := P209.points_sideWindow hWv s
  have hle : A.trace ⊆ closure (points (sideWindow W s)) := by
    rw [hA, hU, ← closure_pre, sideCarpet_eq hS hW]
    exact preimage_mono sdiff_subset
  have hfr : frontier (points (sideWindow W s)) ⊆ A.trace := by
    rw [hA, hU, pre_frontier, h.frontierA]; exact preimage_mono hsub
  have he : A.trace ∪ (points (sideWindow W s))ᶜ = (pt ⁻¹' hol S W s)ᶜ := by
    rw [hA, hU, sideCarpet_eq hS hW]
    ext z
    simp only [mem_union, mem_preimage, Set.mem_sdiff, mem_compl_iff]
    constructor
    · rintro (h1 | h1)
      · exact h1.2
      · exact fun h2 => h1 (hol_sub h2)
    · intro h1
      by_cases h2 : pt z ∈ W.side s
      · exact Or.inl ⟨subset_closure h2, h1⟩
      · exact Or.inr h2
  refine ⟨P212.valid_of hfr hle, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := pre_nonempty (trace_connected hWv).nonempty (hp W hW)
    exact ⟨z, Or.inl (by rw [hA]; exact hsub hz)⟩
  · rw [he]; exact hol_connected hS hp hW s
  · rw [hA, hU, sideCarpet_eq hS hW]
    ext z
    simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff]
    exact ⟨fun h1 => ⟨h1.2, h1.1.2⟩, fun h1 => ⟨⟨subset_closure h1.1, h1.2⟩, h1.1⟩⟩

end CriticalFK.P1139
