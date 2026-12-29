import CriticalFK.P475Cover

/-! P475: **a station on a smaller event of its past** is a station. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked Node freshTreeUniforms RecursiveInput LaunchState cutReadout)
open S44 (levelLaw critLaw signedSample)

variable {pk : Pick} {μ : Measure S05.D} [IsFiniteMeasure μ] {c : ℝ} {v : Node}

/-- **A station on a smaller event of its past.** -/
def Stn.cut (S : Stn pk μ c v) {A : Set S.Ω} (mA : MeasurableSet A) : Stn pk μ c v :=
  have hle : (Lw μ c).restrict (S.E ∩ S.X ⁻¹' A) ≤ (Lw μ c).restrict S.E := Measure.restrict_mono inter_subset_left le_rfl
  { S with
    κ := S.κ.restrict A
    fin := inferInstance
    E := S.E ∩ S.X ⁻¹' A
    mE := S.mE.inter (S.law.measurable.fst mA)
    law := by
      have := level_prob S.b
      have h := S.law.restrict_preimage (mA.prod MeasurableSet.univ)
      rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict (S.law.measurable (mA.prod MeasurableSet.univ))] at h
      have e : (fun w => (S.X w, S.fld w, sh v w.2.2)) ⁻¹' (A ×ˢ univ) ∩ S.E = S.E ∩ S.X ⁻¹' A := by ext w; simp [and_comm]
      rw [e] at h; exact h
    near := by
      obtain ⟨ρ, h1, h2, h3⟩ := S.near
      have h : (S.κ.restrict A).map S.m ≤ S.κ.map S.m := Measure.map_mono Measure.restrict_le_self S.mm
      exact ⟨ρ, h1, h2, ae_mono h h3.form, fun F hF h0 => ae_mono h (h3.null F hF h0)⟩
    state := ae_mono hle S.state
    pull := ae_mono hle S.pull
    hist := fun i hi => by
      obtain ⟨G, mG, ⟨ρ1, μ1, i1, i2, i3, i4, i5⟩, hG⟩ := S.hist i hi
      exact ⟨G, mG, ⟨ρ1, μ1, i1, i2, i3, i4, ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map mG).trans i5⟩, ae_mono hle hG⟩ }

end CriticalFK.P475
