import CriticalFK.S07DefsEstimates
import CriticalFK.P149PhysicalCharts
import Mathlib.Topology.Order.IntermediateValue

/-! The non-plateau clause controls fibers on the entire closed trunk,
including its terminal point. Boundary-chart fibers were treated separately
in `P149PhysicalCharts`. -/

noncomputable section
open Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S07

theorem completedTrunk_fiber_totallyDisconnected {b : CriticalBranch}
    (hT : b.exploration.lifetime ≠ ⊤) (h : NoPlateau b) (p : ℂ) :
    IsTotallyDisconnected
      (Icc 0 b.exploration.lifetime.toNNReal ∩ completedTrunk b ⁻¹' {p}) := by
  intro C hC hconn x hx y hy
  suffices hle : ∀ x ∈ C, ∀ y ∈ C, x ≤ y → x = y by
    rcases le_total x y with hxy | hyx
    · exact hle x hx y hy hxy
    · exact (hle y hy x hx hyx).symm
  intro s hs t ht hst
  by_contra hne
  obtain ⟨r, hsr, hrt⟩ := exists_between (lt_of_le_of_ne hst hne)
  have hrl : (r : ℝ≥0∞) < b.exploration.lifetime := by
    rw [← ENNReal.coe_toNNReal hT]
    exact ENNReal.coe_lt_coe.mpr (hrt.trans_le (hC ht).1.2)
  obtain ⟨u, hu, hdiff⟩ := h s r hsr hrl
  have huC : u ∈ C := hconn.ordConnected.out hs ht
    ⟨hu.1, hu.2.trans hrt.le⟩
  have huL : (u : ℝ≥0∞) < b.exploration.lifetime :=
    (ENNReal.coe_le_coe.mpr hu.2).trans_lt hrl
  have hsL : (s : ℝ≥0∞) < b.exploration.lifetime :=
    (ENNReal.coe_le_coe.mpr hsr.le).trans_lt hrl
  have huEq : completedTrunk b u = p := (hC huC).2
  have hsEq : completedTrunk b s = p := (hC hs).2
  rw [completedTrunk_before b u huL] at huEq
  rw [completedTrunk_before b s hsL] at hsEq
  exact hdiff (huEq.trans hsEq.symm)

/-- Transport a closed-piece fiber to its embedded copy. The ambient map
may have other preimages; this statement only controls this piece. -/
theorem embedded_fiber_totallyDisconnected
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : IsEmbedding e) {f : Y → Z} {g : X → Z}
    {K : Set X} (hfg : ∀ x ∈ K, f (e x) = g x) (z : Z)
    (h : IsTotallyDisconnected (K ∩ g ⁻¹' {z})) :
    IsTotallyDisconnected (e '' K ∩ f ⁻¹' {z}) := by
  have hset : e '' K ∩ f ⁻¹' {z} = e '' (K ∩ g ⁻¹' {z}) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, (hfg x hx).symm.trans hz⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hz⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hfg x hx).trans hz⟩
  rw [hset]
  exact he.isTotallyDisconnected_image.mpr h

end CriticalFK.P149
