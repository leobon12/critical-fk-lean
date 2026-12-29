import CriticalFK.P204Kernels
import CriticalFK.P206Geometry

/-! Transfer the loop regularity and removal clauses to the component
counting measure. These are sample properties, with no measurability
assumption on the predicates themselves. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint

namespace CriticalFK.P204

/-- The parent sample is retained by the counting graph, so every parent
almost-sure property survives restriction and counting. -/
theorem arcCampbell_ae_of_wallCampbell {p : Bool} {B : Window}
    (hB : Measurable (S10.arcEnumeration B)) {P : S10.PalmSample → Prop}
    (hP : ∀ᵐ x ∂S10.wallCampbell (S10.preliminaryLaw p), P x) :
    ∀ᵐ x ∂S10.arcCampbell p B, P x.1 := by
  let := arcData_measurableEq
  rw [S10.arcCampbell, Measure.ae_sum_iff]
  intro n
  have hm : Measurable (fun x : S10.PalmSample => S10.arcAt B x.2 n) :=
    (measurable_arcAt hB n).comp measurable_snd
  rw [(measurableEmbedding_graph hm).ae_map_iff]
  exact ae_restrict_of_ae hP

/-- Only the loop clause of `U6_1c` and the validity clause of `U6_1b`
are used. Thinness passes to the observed arc, including its endpoints. -/
theorem arcCampbell_regularity_of (hB : S10.U6_1b) (hC : S10.U6_1c)
    (p : Bool) (B : Window)
    (hE : S10.ArcEnumerator B (S10.arcEnumeration B)) :
    ∀ᵐ x ∂S10.arcCampbell p B,
      S10.NegativeRegularity (S10.liftAtWall x.1.1.1 x.1.2) ∧
        S10.SmallCarpet ⊤ x.2.arc.finiteTrace := by
  filter_upwards [arcCampbell_supported_of hB p B hE,
    arcCampbell_ae_of_wallCampbell hE.1 (hC.2.1 p)] with x hx hr
  exact ⟨hr.1, P206.properArc_smallCarpet hx.2.1 hr.2⟩

/-- Agreement off the observed arc determines the full distribution.
The second use of `U6_1c` is its deterministic removal clause. -/
theorem arcCampbell_no_residual_of (hB : S10.U6_1b) (hC : S10.U6_1c)
    (p : Bool) (B : Window)
    (hE : S10.ArcEnumerator B (S10.arcEnumeration B)) :
    ∀ᵐ x ∂S10.arcCampbell p B, ∀ k : PlaneField,
      S10.NegativeRegularity k →
      S10.AgreeOff x.2.arc.finiteTrace (S10.liftAtWall x.1.1.1 x.1.2) k →
        S10.liftAtWall x.1.1.1 x.1.2 = k := by
  filter_upwards [arcCampbell_regularity_of hB hC p B hE] with x hx
  have hc : IsClosed x.2.arc.finiteTrace :=
    (isCompact_Icc.image (Lib.N17_2Window.continuous_run x.2.arc)).isClosed.preimage
      OnePoint.continuous_coe
  intro k hk h
  exact hC.2.2 ⊤ x.2.arc.finiteTrace hc hx.2 _ k hx.1 hk h

end CriticalFK.P204
