import CriticalFK.P221FiniteCutoffs
import CriticalFK.P221InternalComponents
import CriticalFK.P221Mesh
import CriticalFK.P214Disjoint

/-! The high-level cutoff in p. 101. A finite set of complete local active
histories transfers representative mesh cutoffs to arbitrary exterior
completions. The needed equality of active histories is an explicit premise. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221

theorem component_iUnion_subset {X I : Type*} [TopologicalSpace X]
    (P : I → Set X) (ho : ∀ i, IsOpen (P i))
    (hd : Pairwise (fun i j => Disjoint (P i) (P j))) {i : I} {x : X}
    (hx : x ∈ P i) : connectedComponentIn (⋃ j, P j) x ⊆ P i := by
  apply isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (ho i) (isOpen_iUnion (fun j => isOpen_iUnion (fun _ : j ≠ i => ho j)))
  · exact disjoint_iUnion_right.mpr (fun j => disjoint_iUnion_right.mpr
      (fun hji => hd hji.symm))
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (connectedComponentIn_subset _ _ hy)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, he, hj⟩)
  · exact ⟨x, mem_connectedComponentIn (mem_iUnion.mpr ⟨i, hx⟩), hx⟩

theorem activeArea_component_subset (U : Window) (c : ℝ) (h : Fld U)
    (n : ℕ) {x : ℂ} (hx : x ∈ S10.activeAreaSet U c h n) :
    ∃ a : List ℕ, a.length = n ∧ (S10.sweepNode U c h a).present = true ∧
      (S10.sweepNode U c h a).active = true ∧
      connectedComponentIn (S10.activeAreaSet U c h n) x ⊆
        points (S10.sweepNode U c h a).domain := by
  rw [← P214.iUnion_activeCaller] at hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  have hp := (P214.mem_activeCaller_iff U c h n a x).mp ha
  refine ⟨a, hp.1.1, hp.1.2.1, hp.1.2.2, ?_⟩
  rw [← P214.iUnion_activeCaller]
  exact (component_iUnion_subset _ (P214.activeCaller_isOpen U c h n)
    (P214.activeCaller_pairwise_disjoint U c h n) ha).trans
      (fun _ hy => ((P214.mem_activeCaller_iff U c h n a _).mp hy).2)

/-- Uniform mesh excludes all active components crossing a positive-width
buffer, not just the enumerated active cells individually. -/
theorem active_components_eventually_internal (U : Window) (c : ℝ) (h : Fld U)
    (hU : Bornology.IsBounded (points U)) (hm : S10.UniformActiveMesh U c h)
    (z : ℂ) (r R : ℝ) (hrR : r < R) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S10.activeAreaSet U c h n ∩ closedBall z r,
      closure (connectedComponentIn (S10.activeAreaSet U c h n) x) ⊆ ball z R := by
  obtain ⟨N, hN⟩ := hm (R - r) (sub_pos.mpr hrR)
  refine ⟨N, ?_⟩
  intro n hn x hx
  obtain ⟨a, hlen, hp, ha, hsub⟩ := activeArea_component_subset U c h n hx.1
  have hdiam := hN n hn a hlen hp ha
  have hbounded := (hU.subset (sweepNode_domain_subset U c h a)).closure
  intro y hy
  have hdy : dist y x ≤ diam (closure (points (S10.sweepNode U c h a).domain)) :=
    dist_le_diam_of_mem hbounded (closure_mono hsub hy)
      (subset_closure (hsub (mem_connectedComponentIn hx.1)))
  have hxz : dist x z ≤ r := hx.2
  have ht := dist_triangle y x z
  change dist y z < R
  linarith

/-- This is the finite-representative maximum followed by the internal
component argument. It preserves one cutoff for all compared copies. -/
theorem uniform_internal_of_finite_local_histories {X T : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X]
    (F : T → ℕ → Set X) (K O : Set X) (hKO : K ⊆ O)
    (ho : ∀ t n, IsOpen (F t n ∩ O))
    (hf : (range (fun t n => F t n ∩ O)).Finite)
    (hm : ∀ t, ∃ N, ∀ n ≥ N, ∀ x ∈ F t n ∩ K,
      closure (connectedComponentIn (F t n) x) ⊆ O) :
    ∃ N, ∀ t n, N ≤ n → ∀ x ∈ F t n ∩ K,
      closure (connectedComponentIn (F t n) x) ⊆ O := by
  let history (t : T) (n : ℕ) := F t n ∩ O
  let P (A : ℕ → Set X) (n : ℕ) := ∀ x ∈ A n ∩ K,
    closure (connectedComponentIn (A n) x) ⊆ O
  have hP : ∀ t, ∃ N, ∀ n ≥ N, P (history t) n := by
    intro t
    obtain ⟨N, hN⟩ := hm t
    refine ⟨N, ?_⟩
    intro n hn x hx
    exact (closure_mono (connectedComponentIn_mono x inter_subset_left)).trans
      (hN n hn x ⟨hx.1.1, hx.2⟩)
  obtain ⟨N, hN⟩ := uniform_cutoff_of_finite_histories history hf P hP
  refine ⟨N, ?_⟩
  intro t n hn x hx
  have hxA : x ∈ history t n := ⟨hx.1, hKO hx.2⟩
  have hc := hN t n hn x ⟨hxA, hx.2⟩
  rw [internal_component_eq (history t n) (F t n) O (ho t n) rfl hxA hc]
  exact hc

end CriticalFK.P221
