import CriticalFK.P37Defs
import MoT.Pf.S01_M2
import QuantumZipper.Proofs.Complex.TopoEilenberg
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
open Set Topology
namespace CriticalFK.P37.Hull

/-- Convexity is used only to lift zero-free functions through the exponential.
This includes all degenerate convex hulls. -/
theorem planar_complement (C : Set ℂ) (hne : C.Nonempty) (hC : IsCompact C)
    (hconv : Convex ℝ C) (e : C → ℂ) (he : IsEmbedding e) :
    IsPreconnected (range e)ᶜ := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  letI : ContractibleSpace C := hconv.contractibleSpace hne
  letI : LocallyPathConnectedSpace C := hconv.locallyPathConnectedSpace
  have hK : IsCompact (range e) := isCompact_range he.continuous
  have hlog (a b : ℂ) (ha : a ∉ range e) (hb : b ∉ range e) :
      QuantumZipper.CA.Topo.HasLogOn (fun z => (z - a) / (z - b)) (range e) := by
    let q : C(C, ℂ) := ⟨fun z => (e z - a) / (e z - b),
      (he.continuous.sub continuous_const).div (he.continuous.sub continuous_const)
        (fun z => sub_ne_zero.mpr (fun h => hb ⟨z, h⟩))⟩
    have hq (z : C) : q z ≠ 0 := div_ne_zero
      (sub_ne_zero.mpr (fun h => ha ⟨z, h⟩))
      (sub_ne_zero.mpr (fun h => hb ⟨z, h⟩))
    obtain ⟨G, hG⟩ := MoT.Pf.S01_M2.exists_log_lift q hq
    let k := he.toHomeomorph
    let L : range e → ℂ := G ∘ k.symm
    have hL : Continuous L := G.continuous.comp k.symm.continuous
    classical
    let L' : ℂ → ℂ := fun z => if hz : z ∈ range e then L ⟨z, hz⟩ else 0
    refine ⟨L', ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert hL using 1
      funext z
      exact dif_pos z.property
    · intro z hz
      simp only [L', dif_pos hz, L, Function.comp_apply]
      rw [hG]
      have hk : e (k.symm ⟨z, hz⟩) = z :=
        congrArg Subtype.val (k.apply_symm_apply ⟨z, hz⟩)
      change (e (k.symm ⟨z, hz⟩) - a) / (e (k.symm ⟨z, hz⟩) - b) = _
      rw [hk]
  rcases eq_empty_or_nonempty (range e)ᶜ with hempty | ⟨a, ha⟩
  · rw [hempty]; exact isPreconnected_empty
  · have hEq : (range e)ᶜ = connectedComponentIn (range e)ᶜ a := by
      apply subset_antisymm
      · intro b hb
        exact QuantumZipper.CA.Topo.not_separates_of_hasLogOn hK ha hb (hlog a b ha hb)
      · exact connectedComponentIn_subset _ _
    rw [hEq]
    exact isPreconnected_connectedComponentIn

end CriticalFK.P37.Hull
