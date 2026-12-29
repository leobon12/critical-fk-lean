import MoT.Pf.S01_M5a

/-! # Trimming lifted arcs at closed vertex disks -/

namespace CriticalFK.F06

open Set Topology MoT.Top.Moore MoT.Pf.S01_M4
open scoped unitInterval

/-- An arc meeting a closed set only at its initial endpoint meets it on its frontier. -/
theorem arc_endpoint_frontier {X : Type*} [TopologicalSpace X]
    {A M : Set X} {x y : X} (hA : IsArc A x y) (hM : IsClosed M)
    (hAM : A ∩ M = {x}) : x ∈ frontier M := by
  obtain ⟨γ, hc, hi, h0, -, hR⟩ := hA
  have hxM : x ∈ M := (show x ∈ A ∩ M by rw [hAM]; rfl).2
  have hsub : γ '' Ioi (0 : I) ⊆ Mᶜ := by
    rintro _ ⟨t, ht, rfl⟩ htM
    have htA : γ t ∈ A := hR ▸ mem_range_self t
    have he : γ t = x := mem_singleton_iff.1 (hAM ▸ ⟨htA, htM⟩)
    exact ht.ne' (hi (he.trans h0.symm))
  have hcl : γ 0 ∈ closure (γ '' Ioi (0 : I)) :=
    (hc.continuousAt (x := (0 : I))).continuousWithinAt.mem_closure_image (by
      rw [closure_Ioi' (show (Ioi (0 : I)).Nonempty from
        ⟨1, show (0 : I) < 1 from zero_lt_one⟩)]
      exact (show (0 : I) ≤ 0 from le_rfl))
  rw [frontier_eq_closure_inter_closure, hM.closure_eq]
  exact ⟨hxM, h0 ▸ closure_mono hsub hcl⟩

/-- A path between disjoint closed sets has an embedded subarc meeting each set at one
frontier point. All points of the subarc avoid both interiors. -/
theorem arc_bridge {X : Type*} [TopologicalSpace X] [T2Space X]
    {M J W : Set X} (hM : IsClosed M) (hJ : IsClosed J) (hd : Disjoint M J)
    {a b : X} (ha : a ∈ M) (hb : b ∈ J) (hj : JoinedIn W a b) :
    ∃ A x y, IsArc A x y ∧ A ⊆ W ∧ A ∩ M = {x} ∧ A ∩ J = {y} ∧
      x ∈ frontier M ∧ y ∈ frontier J ∧ A ⊆ (interior M ∪ interior J)ᶜ := by
  have hab : a ≠ b := fun e => disjoint_left.1 hd ha (e ▸ hb)
  obtain ⟨C, hC, hCW⟩ := MoT.Pf.S01_M3.exists_arc_of_path hab hj.somePath
  obtain ⟨A, x, y, hA, hAC, hMA, hAJ, -⟩ :=
    MoT.Pf.S01_M5.trim_arc hC hM hJ ha hb hd
  have hAM : A ∩ M = {x} := by rw [inter_comm, hMA]
  have hx := arc_endpoint_frontier hA hM hAM
  have hy := arc_endpoint_frontier (isArc_symm hA) hJ hAJ
  refine ⟨A, x, y, hA, hAC.trans (hCW.trans (range_subset_iff.2 hj.somePath_mem)),
    hAM, hAJ, hx, hy, ?_⟩
  intro z hz hzInt
  rcases hzInt with hzM | hzJ
  · have he : z = x := mem_singleton_iff.1 (hAM ▸ ⟨hz, interior_subset hzM⟩)
    exact hx.2 (he ▸ hzM)
  · have he : z = y := mem_singleton_iff.1 (hAJ ▸ ⟨hz, interior_subset hzJ⟩)
    exact hy.2 (he ▸ hzJ)

end CriticalFK.F06
