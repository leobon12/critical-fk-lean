import CriticalFK.P208Circle
import IGBlueprint.Lib.N66_1FinRSid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone

noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P208

/-- A compact injective parametrization carries relative components exactly. -/
theorem compact_image_component {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {K C : Set X} {f : X → Y}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K)
    (hC : C ⊆ K) {x : X} (hx : x ∈ C) :
    f '' connectedComponentIn C x = connectedComponentIn (f '' C) (f x) := by
  let g := Function.invFunOn f K
  have hg : ContinuousOn g (f '' K) := Lib.N66_1Fin.cont_inv hK hf hi
  have hgf : ∀ x ∈ K, g (f x) = x := hi.leftInvOn_invFunOn
  have him : g '' (f '' C) = C := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa only [hgf y (hC hy)] using hy
    · intro hz; exact ⟨f z, mem_image_of_mem _ hz, hgf z (hC hz)⟩
  refine (hf.mono hC |>.image_connectedComponentIn_subset hx).antisymm ?_
  intro y hy
  have hyim : y ∈ f '' C := connectedComponentIn_subset _ _ hy
  have hgy := (hg.mono (image_mono hC)).image_connectedComponentIn_subset
    (mem_image_of_mem f hx) (mem_image_of_mem g hy)
  rw [him, hgf x (hC hx)] at hgy
  refine ⟨g y, hgy, ?_⟩
  obtain ⟨z, hz, rfl⟩ := hyim
  rw [hgf z (hC hz)]

theorem open_component_closure {O : Set ℝ} (hO : IsOpen O) {x y : ℝ}
    (hy : y ∈ closure (connectedComponentIn O x)) (hyO : y ∈ O) :
    y ∈ connectedComponentIn O x := by
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hy _ hO.connectedComponentIn
    (mem_connectedComponentIn hyO)
  rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hyO

/-- Every bounded component of a real open set is an open interval with
both endpoints on that open set's frontier. -/
theorem bounded_open_component {O : Set ℝ} (hO : IsOpen O) {x : ℝ} (hx : x ∈ O)
    (hlo : BddBelow (connectedComponentIn O x))
    (hhi : BddAbove (connectedComponentIn O x)) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ connectedComponentIn O x = Ioo a b ∧
      a ∈ frontier O ∧ b ∈ frontier O := by
  let C := connectedComponentIn O x
  have hc : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hco : IsOpen C := hO.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hstrict : ∀ z ∈ C, sInf C < z ∧ z < sSup C := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hco z hz
    have hminus : z - ε / 2 ∈ C := hball (by
      rw [mem_ball, Real.dist_eq]; simp only [sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hε)]; linarith)
    have hplus : z + ε / 2 ∈ C := hball (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hlo hminus) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hhi hplus)⟩
  have he : C = Ioo (sInf C) (sSup C) :=
    Subset.antisymm hstrict (hc.Ioo_csInf_csSup_subset hlo hhi)
  have hfa : sInf C ∈ frontier O := by
    rw [hO.frontier_eq]
    have hcl := csInf_mem_closure hc.nonempty hlo
    exact ⟨closure_mono (connectedComponentIn_subset O x) hcl,
      fun h => (hstrict _ (open_component_closure hO hcl h)).1.false⟩
  have hfb : sSup C ∈ frontier O := by
    rw [hO.frontier_eq]
    have hcl := csSup_mem_closure hc.nonempty hhi
    exact ⟨closure_mono (connectedComponentIn_subset O x) hcl,
      fun h => (hstrict _ (open_component_closure hO hcl h)).2.false⟩
  exact ⟨sInf C, sSup C, (hstrict x hxC).1, (hstrict x hxC).2, he, hfa, hfb⟩

end CriticalFK.P208
