import CriticalFK.P37Defs
import MoT.Pf.S01_M2
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
open Set Topology
namespace CriticalFK.P37
namespace Separation

theorem disconnected_neighborhood {X : Type*} [TopologicalSpace X]
    [T2Space X] [RegularSpace X] {F : Set X} (hF : IsCompact F)
    (hdisc : ¬ IsPreconnected F) :
    ∃ U : Set X, IsOpen U ∧ (F ∩ U).Nonempty ∧
      (F ∩ (closure U)ᶜ).Nonempty ∧ Disjoint F (frontier U) := by
  rw [isPreconnected_closed_iff] at hdisc
  push Not at hdisc
  obtain ⟨A, B, hA, hB, hcover, hFA, hFB, hdisj⟩ := hdisc
  let P := F ∩ A
  let Q := F ∩ B
  have hP : IsCompact P := hF.inter_right hA
  have hQ : IsClosed Q := hF.isClosed.inter hB
  have hPQ : Disjoint P Q := by
    rw [disjoint_left]
    intro z hz hz'
    have : z ∈ F ∩ (A ∩ B) := ⟨hz.1, hz.2, hz'.2⟩
    rw [hdisj] at this
    exact this
  obtain ⟨U, hU, hPU, hUQ⟩ := hP.exists_isOpen_closure_subset
    (hQ.isOpen_compl.mem_nhdsSet.mpr hPQ.subset_compl_right)
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hFA
    exact ⟨x, hx.1, hPU hx⟩
  · obtain ⟨x, hx⟩ := hFB
    exact ⟨x, hx.1, fun h => hUQ h hx⟩
  · rw [disjoint_left]
    intro z hz hzfr
    rcases hcover hz with hzA | hzB
    · exact hzfr.2 (hU.interior_eq.symm ▸ hPU ⟨hz, hzA⟩)
    · exact hUQ (frontier_subset_closure hzfr) ⟨hz, hzB⟩

theorem third_point (a b : Sphere) : ∃ p : Sphere, p ≠ a ∧ p ≠ b := by
  obtain ⟨ψ, hψ, hr⟩ := MoT.Pf.S01_M2.exists_chart a
  have hpa (z : ℂ) : ψ z ≠ a := by
    have : ψ z ∈ ({a}ᶜ : Set Sphere) := hr ▸ mem_range_self z
    exact this
  by_cases h : ψ 0 = b
  · exact ⟨ψ 1, hpa _, fun h' => one_ne_zero (hψ.injective (h'.trans h.symm))⟩
  · exact ⟨ψ 0, hpa _, h⟩

theorem sphere_connected_neighborhood (y : Sphere) (O : Set Sphere)
    (hO : IsOpen O) (hy : y ∈ O) :
    ∃ V : Set Sphere, V ⊆ O ∧ IsOpen V ∧ y ∈ V ∧ IsConnected V := by
  obtain ⟨p, hpy, _⟩ := third_point y y
  obtain ⟨ψ, hψ, hr⟩ := MoT.Pf.S01_M2.exists_chart p
  obtain ⟨w, hw⟩ : y ∈ range ψ := by rw [hr]; exact Ne.symm hpy
  obtain ⟨r, hrpos, hb⟩ := Metric.isOpen_iff.mp (hO.preimage hψ.continuous)
    w (by simpa [hw] using hy)
  refine ⟨ψ '' Metric.ball w r, ?_, hψ.isOpenMap _ Metric.isOpen_ball,
    ⟨w, Metric.mem_ball_self hrpos, hw⟩,
    (convex_ball w r).isConnected (Metric.nonempty_ball.mpr hrpos) |>.image ψ hψ.continuous.continuousOn⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hb hz

end Separation
end CriticalFK.P37
