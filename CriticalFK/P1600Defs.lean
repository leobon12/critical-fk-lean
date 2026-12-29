import CriticalFK.P557Record
import CriticalFK.P1382Couple

/-! P1600: lower profile = upper profile, the clause of `I01.HasSurfaceLimits` which holds in every chart, also in the chart
`marks`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The name of the new text of `I01.HasSurfaceLimits` before it was installed (used by P1631). -/
abbrev HasReadingLimits (x : RawSurfaceData Ω) (T : CostUnits) : Prop := HasSurfaceLimits x T

theorem readingLimits_of {x : RawSurfaceData Ω} {T : CostUnits} (h : HasSurfaceLimits x T) : HasReadingLimits x T := h

/-- Lower and upper profile agree, for passages and for lengths. -/
def SameEnvelopes (v : SurfaceProfiles) : Prop := ∀ a q, (v a q).1.1 = (v a q).1.2 ∧ (v a q).2.1 = (v a q).2.2

theorem envelopes_of_tendsto {x : RawSurfaceData Ω} {T : CostUnits} {g : ReadChart} {ω : Ω} {v : StageValues}
    (hv : Tendsto (fun j => surfaceValues g x T j ω) atTop (𝓝 v)) : SameEnvelopes (surfaceProfiles g x T ω) := by
  have h : ∀ a q k, Tendsto (fun j => surfaceValues g x T j ω a q k) atTop (𝓝 (v a q k)) := fun a q k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hv a) q) k
  intro a q
  exact ⟨iSup_congr fun k => (h a q k).fst_nhds.liminf_eq.trans (h a q k).fst_nhds.limsup_eq.symm,
    iSup_congr fun k => (h a q k).snd_nhds.liminf_eq.trans (h a q k).snd_nhds.limsup_eq.symm⟩

end CriticalFK.P1600
