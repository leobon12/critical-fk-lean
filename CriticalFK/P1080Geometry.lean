import CriticalFK.P1014Plan
import CriticalFK.P209Half

/-! Converting a contained addressed cell to a physical direct child.
The plane-coordinate test retains the spherical pole through openness. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1080
open S10 P801

theorem subset_of_plane_twoSides {A B C F : Set ST3.Sphere}
    (hA : IsOpen A) (hb : P209.TwoSides F B C)
    (hs : pt ⁻¹' A ⊆ pt ⁻¹' B) : A ⊆ B := by
  have hd : Disjoint A C := by
    by_contra hn
    have hm : (A ∩ C).Nonempty := by rwa [not_disjoint_iff] at hn
    obtain ⟨n, hn⟩ := P209.exists_rp (hA.inter hb.openB) hm
    exact hb.disj.le_bot ⟨hs hn.1, hn.2⟩
  intro x hx
  by_contra hn
  have hc : x ∈ closure C := by
    by_cases hf : x ∈ F
    · exact hb.clB hf
    · exact subset_closure ((hb.union ▸ hf : x ∈ B ∪ C).resolve_left hn)
  exact (hd.closure_right hA).le_bot ⟨hx, hc⟩

theorem image_side_subset_of_plane (f : ST3.Sphere ≃ₜ ST3.Sphere)
    {A : Set ST3.Sphere} {W : S10.Wall} (hA : IsOpen A)
    (hW : W.Valid) (s : Side)
    (hs : pt ⁻¹' (f '' A) ⊆ pt ⁻¹' (f '' W.side s)) : A ⊆ W.side s := by
  have hh := subset_of_plane_twoSides (f.isOpenMap A hA)
    ((P209.sides hW s).image f) hs
  intro x hx
  obtain ⟨y, hy, he⟩ := hh (mem_image_of_mem f hx)
  exact f.injective he ▸ hy

theorem side_subset_of_plane {A : Set ST3.Sphere} {W : S10.Wall}
    (hA : IsOpen A) (hW : W.Valid) (s : Side)
    (hs : pt ⁻¹' A ⊆ pt ⁻¹' W.side s) : A ⊆ W.side s := by
  apply (P209.sub_iff hW hA).2
  by_contra hn
  have hm : (A ∩ W.side s.opp).Nonempty := by
    rwa [not_disjoint_iff] at hn
  obtain ⟨n, hn⟩ := P209.exists_rp (hA.inter (P209.side_open hW _)) hm
  exact (P209.sides hW s).disj.le_bot ⟨hs hn.1, hn.2⟩

theorem side_subset_iff_plane {W V : S10.Wall}
    (hW : W.Valid) (hV : V.Valid) (s t : Side) :
    W.side s ⊆ V.side t ↔ pt ⁻¹' W.side s ⊆ pt ⁻¹' V.side t :=
  ⟨fun h => preimage_mono h,
    side_subset_of_plane (P209.side_open hW s) hV t⟩

theorem directChild_of_descendant {p : Bool} {S : WallSystem}
    (hv : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W)
    {s : Side} {h : PlaneField} {D : JordanHierarchy}
    (hd : SideTree h S W s D) {i : ℕ} (hi : D.tree.active [i])
    {A : Set ST3.Sphere} (hA : A ⊆ D.tree.domain [i]) :
    ∃ X u, DirectChild S W s X ∧ A ⊆ X.side u ∧ X.side u ⊆ W.side s := by
  obtain ⟨V, t, hV, ht, -⟩ := hd.2.2.1 [i] (by simp) hi
  have hcl : closure (V.side t) ⊆ W.side s := by
    rw [ht, ← hd.1]
    exact D.tree.child_closure i [] hi
  have hvV := (hv.1 V hV).1
  have hvW := (hv.1 W hW).1
  have hne : V.loop ≠ W.loop := by
    intro he
    obtain ⟨z, hz⟩ := (P202.trace_connected hvV).nonempty
    have hzW : z ∈ W.loop.trace := he ▸ hz
    exact (P209.sides hvW s).disjA.le_bot
      ⟨hcl ((P209.sides hvV t).clA hz), hzW⟩
  obtain ⟨X, u, hX, hc, hsub⟩ :=
    P209.exists_child hv hW (V := V) (u := t)
      ⟨hV, hne, subset_closure.trans hcl⟩
  exact ⟨X, u, hc, (hA.trans (by rw [← ht])).trans hsub, hX.2.2⟩

/-- No assertion that arbitrary plane open sets determine spherical open
sets is used: the destination is an actual Jordan wall side. -/
theorem physical_child_of_realized {p : Bool} {S : WallSystem}
    (hv : ValidSystem p S) {W : S10.Wall} (hW : Occurs S W)
    {s : Side} {h : PlaneField} {D : JordanHierarchy}
    (hd : SideTree h S W s D) {T : Hierarchy}
    (hr : RealizesHierarchy T D) {i : ℕ} (hi : T.active [i])
    {A : Set ST3.Sphere} (hA : IsOpen A)
    (hsub : pt ⁻¹' A ⊆ points (nodeWindow T [i])) :
    ∃ X u, DirectChild S W s X ∧ A ⊆ X.side u ∧ X.side u ⊆ W.side s := by
  have hai := (hr.1 [i]).2 hi
  obtain ⟨V, t, hV, ht, -⟩ := hd.2.2.1 [i] (by simp) hai
  apply directChild_of_descendant hv hW hd hai
  rw [← ht]
  apply side_subset_of_plane hA (hv.1 V hV).1 t
  rw [ht, ← hr.2.1 [i] hai]
  exact hsub

theorem directChild_of_closure {p : Bool} {S : WallSystem}
    (hv : ValidSystem p S) {W V : S10.Wall}
    (hW : Occurs S W) (hV : Occurs S V) (s t : Side)
    (hcl : closure (V.side t) ⊆ W.side s)
    {A : Set ST3.Sphere} (hA : A ⊆ V.side t) :
    ∃ X u, DirectChild S W s X ∧ A ⊆ X.side u ∧ X.side u ⊆ W.side s := by
  have hvV := (hv.1 V hV).1
  have hne : V.loop ≠ W.loop := by
    intro he
    obtain ⟨z, hz⟩ := (P202.trace_connected hvV).nonempty
    exact (P209.sides (hv.1 W hW).1 s).disjA.le_bot
      ⟨hcl ((P209.sides hvV t).clA hz), he ▸ hz⟩
  obtain ⟨X, u, hX, hc, hsub⟩ := P209.exists_child hv hW
    (V := V) (u := t) ⟨hV, hne, subset_closure.trans hcl⟩
  exact ⟨X, u, hc, hA.trans hsub, hX.2.2⟩

end CriticalFK.P1080
