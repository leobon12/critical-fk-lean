import CriticalFK.P615Plan
import CriticalFK.P626Plan
import CriticalFK.P720
import CriticalFK.P723Exact
import CriticalFK.P724
import CriticalFK.P725
import CriticalFK.P726Geometry

/-! P1053: `P615.Gap3` (the cut exists at every depth). The assembly of `P626.E2_hole_plan` with
`surroundsZero` in place of depth 0, and with the finished pieces of that plan filled in. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1053
open S49 ST3 P626

/-- The cut at every loop around 0, from inner regularity and equality of the two lengths. -/
theorem holeAll_of_lengths (marks : E1_marks) (hi : DiskAE InnerRegular) (he : DiskAE DiskLengthsEqual)
    (geo : ∀ᵐ Γ ∂nest, (∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) ∧
      ∀ i : Occurrence Γ, S08.surroundsZero (occurrenceLoop i) → (occurrenceLoop i).trace ⊆ pt '' points pWin) :
    P615.HoleAll := by
  intro l hl
  haveI := (marks l hl).1
  have hg := (Measure.quasiMeasurePreserving_fst (ν := nest)).ae (discLaw_good hl)
  have hf := (Measure.quasiMeasurePreserving_fst (ν := nest)).ae ((marks l hl).2.1)
  have hgeo := (Measure.quasiMeasurePreserving_snd (μ := discLaw 2 l)).ae geo
  filter_upwards [hi l hl, he l hl, hg, hf, hgeo] with x hix hex hgx hfx hΓ
  intro i h0 p hp
  have hs := hΓ.1 i
  have hsub := hΓ.2 i h0
  obtain ⟨q, a, b, ha, hlim, hb⟩ := disk_charts hs hsub h0 hp
  have hlen := hix i hs hsub h0 p b hb
  exact hole_of_boundary_measures hs hsub h0 hΓ.1 hgx hfx.2.2
    ha hb hlim ⟨hlen.2.1, hlen.2.2.1⟩ hlen.2.2.2
    (hex i hs hsub h0 p ‖q‖ a b ha hb)

/-- **`P615.Gap3` from the two open pieces of P626** (`P626.Gap1`: P719, `P626.Gap3`: P721) and named steps. -/
theorem Gap3_from (g1 : P626.Gap1) (g3 : P626.Gap3)
    (c1 : S41.C1) (c2 : S41.C2) (loops : E2_loops) (reach : E2_reach) (success : E2_success)
    (marks : E1_marks) (limit : E1_loops) (polar : E1_polar)
    (plane : S43.WholePlane) (mobius : S43.WholePlaneMobius) : P615.Gap3 := by
  have g7 := P725.Gap7_of plane
  have hi : DiskAE InnerRegular := by
    intro l hl
    filter_upwards [g1 c1 c2 loops reach success marks l hl] with x hx
    intro i hs hsub h0
    exact P720.Gap2_of x.1 (occurrenceLoop i) hs hsub h0 (hx i hs hsub h0)
  have hpi := P723.Gap4_of polar limit hi
  have hpo : PlaneAE PlaneOuterRegular := ae_outer_property_of_inner mobius g7 hpi
  have hpc := P723.Gap5_of polar limit hpo (g3 c1 c2 loops reach success marks)
  have hpe := plane_equal_of_contacts mobius g7 hpi hpo hpc
  exact holeAll_of_lengths marks hi (P724.Gap6_of P201.U6_1a_new polar limit hpi hpo hpe) (P726.Gap8_of loops)

end CriticalFK.P1053
#print axioms CriticalFK.P1053.Gap3_from
