import CriticalFK.P980Fork
import CriticalFK.P980Samples
import CriticalFK.P980Labels

/-! The two independent boundary obligations remaining in P933.Gap1.
The capacity continuation, random-mark setup, and orientation algebra are proved
in the imported P980 modules. All exceptional events stay on signedInputLaw. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P980
open S07 P933

/-- Pull CornerRegular and the initial value from P149.L5_1_of through
P474.cuttingLaw and Q13_transport. Use P474.signed_good for ExactContacts.
P228.exists_label and aperture_image (P228Contour) give the occurrence inside
the negative jump. The first-crossing bound gives a DirectLink to the original
occurrence: use P142.completed_canon.param before the jump and P228.aperture_anti
inside it, as in P228.image_eq_point_iff (P228Original), reverse direction.
No chart injectivity or fork is needed. -/
def Gap1 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c a u, 0 < u → u < coordinate a z →
    ∀ᵐ w ∂signedInputLaw z c, ∀ t,
      Crossing (P474.inputPath c w) a u t → ∀ R : CrossingChild c a u w t,
        R.ch.image (u - sidePath (P474.inputPath c w) a t) =
          (parentComponent w.1).point (toBool a) u

/-- Use P228.ae_child (P228Circle) with P474.cuttingLaw to obtain CircleLength
of every child, then pull back through Q13_transport. P474.signed_good supplies
JordanJump, and P112.pinch_run puts the incoming mark on the circle.
P474.offspring_prime and P91.label_cdf_turn show that prime covers the circle;
periodicity moves the endpoint to zero. JordanJump's InjOn on Ico then gives
chart injectivity, exactly the elementary part of P228.child_jordan
(P228Common); do not assume its stronger Good hypothesis. -/
def Gap2 : Prop := S44.Q13_transport → S44.P5_3 →
  ∀ z ∈ F04.positiveQuadrant, ∀ c,
    ∀ᵐ w ∂signedInputLaw z c, ∀ n ch,
      (S44.branchInField w.1 c w.2).exploration.offspring n = some ch →
        InjOn ch.chart S04.boundaryCircle

/-- Conditional assembly, with no extra geometric or measurable-reader premise. -/
theorem Gap1_plan (h1 : Gap1) (h2 : Gap2) : P933.Gap1 := by
  intro hf ht h z hz c a u hu huz
  have := P474.marked_prob hz
  have := P474.field_prob c
  filter_upwards [h1 ht h z hz c a u hu huz, h2 ht h z hz c,
    ae_fork_setup hf ht h hz c a u hu huz,
    Measure.quasiMeasurePreserving_fst.ae (P228.ae_parent P474.disk_limit hz)]
      with w hcontact hinjective hsetup hparent
  intro t hc
  obtain ⟨R⟩ := crossingChild_exists hsetup.matched hc
  have hl := label_of_contact hparent R hc (hcontact t hc R)
  have hp := preimage_of_injective R hsetup hl (hinjective R.index R.ch R.offspring)
  obtain ⟨C⟩ := continuation_of R hsetup hl hp
  exact forkData_of_continuation R hl C

end CriticalFK.P980
