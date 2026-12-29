import CriticalFK.P517Finite
import CriticalFK.P703Assemble
import CriticalFK.P1387Main
import CriticalFK.P1388

/-! P517: the coordinates of the exact maps are isotopic to the identity (pp. 148-150). The placement is in the
homotopy class of a conformal chart, the uniformization is another one, and a homeomorphism homotopic to the
identity is isotopic to it (P1387, P1388). -/
noncomputable section
open MeasureTheory Filter Set Topology
namespace CriticalFK.P517

variable {Ω : Type} [MeasurableSpace Ω]

theorem coordinate_homotopic (x : I01.SpatialData Ω) (ω : Ω) (j : ℕ)
    (h : S09.PositivePlacement (x.unmarked ω j) (x.placement ω j)) :
    ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere)
      ⟨x.coordinate ω j, (x.coordinate ω j).continuous⟩ := by
  obtain ⟨f, hf, hh⟩ := h
  have hs := (P418.uniformization_spec (ST1.representative (x.finite j ω).1.1).1 (x.finite j ω).1.2).1
  obtain ⟨g, hg⟩ := hs.1
  rw [← hg] at hs
  have h1 := P703.conformal_homotopic _ f g hf hs
  let H := x.placement ω j
  let M : C(ST1.Sphere, ST1.Sphere) := ⟨f.symm.trans g, (f.symm.trans g).continuous⟩
  have h2 : ContinuousMap.Homotopic
      ((M.comp ⟨f, f.continuous⟩).comp ⟨H.symm, H.symm.continuous⟩)
      ((M.comp ⟨H, H.continuous⟩).comp ⟨H.symm, H.symm.continuous⟩) :=
    ((ContinuousMap.Homotopic.refl M).comp hh).comp (ContinuousMap.Homotopic.refl _)
  have e1 : (M.comp ⟨f, f.continuous⟩).comp ⟨H.symm, H.symm.continuous⟩ =
      ⟨x.coordinate ω j, (x.coordinate ω j).continuous⟩ := by
    ext z
    change g (f.symm (f (H.symm z))) = x.coordinate ω j z
    exact (congrArg g (f.symm_apply_apply _)).trans (by rw [coordinate_spec, ← hg])
  have e2 : (M.comp ⟨H, H.continuous⟩).comp ⟨H.symm, H.symm.continuous⟩ = M := by
    ext z
    exact congrArg M (H.apply_symm_apply z)
  rw [e1, e2] at h2
  exact h1.trans h2.symm

theorem ExactMarksOrientation_of : CriticalFK.I01.ExactMarksOrientation := by
  intro Ω _ x T hx
  filter_upwards [exact_marks x T hx, hx.1.2.2.2.2.2] with ω h1 h2
  exact ⟨h1.1, h1.2.1, fun j => ⟨P703.isotopic_of_homotopic P1387.Gap6_of P1388.Gap7_of _
    (coordinate_homotopic x ω j (h2.1 j)), h1.2.2 j⟩⟩

end CriticalFK.P517

#print axioms CriticalFK.P517.ExactMarksOrientation_of
