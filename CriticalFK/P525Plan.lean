import CriticalFK.P525Deterministic
import CriticalFK.ST4Continuum
import CriticalFK.S09StatementsTours
import CriticalFK.S09StatementsMass

/-! P525: the metric and planar arguments for small primal circuits. The chronological,
volume and spatial arguments for the trunks are in the files `P1434…`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P525

/-- Reference metric collars at every sphere point.
Specialize S02.C2_15_detours and P2_16_realization; P03JordanParam and
P03SeparatorEssential retain a short simple subloop and its inside.
Use finitely resampled area charts for the marked points and transfer
the normalized field law via P8_5. Continuity of the completed metric
shrinks the inside diameter. Avoid exactly jointExtraction.excluded. -/
def Gap4 : Prop :=
  I01.P8_5 → S02.C2_15 → S02.P2_16 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : I01.SpatialData Ω),
    I01.IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
      ST2.IsCriticalDG ξ D → ∀ c : ℝ≥0, ∀ᵐ ω ∂x.law,
        MetricCollars ((I01.jointExtraction x D c).metric ω)
          ((I01.jointExtraction x D c).excluded ω)

/-- Open-port upper comparisons produce finite primal barriers.
Use LocallyRigid's UpperAt on a countable relatively compact ordinary atlas.
Cut a reference collar into finitely many winding/transverse instructions,
then splice the original walks at their forced primal intersections.
P8_5 transfers the flag mesh; the finite union separates a fixed smaller
spherical ball. Choose the collar budget after the finite factor c is fixed.
P2_16 identifies the local and completed lengths along the collar pieces. -/
def Gap5 : Prop :=
  I01.P8_5 → S02.P2_16 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : I01.SpatialData Ω),
    I01.IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
      ST2.IsCriticalDG ξ D → ∀ c : ℝ≥0, 0 < c → I01.LocallyRigid x ξ D c →
        (∀ᵐ ω ∂x.law,
          MetricCollars ((I01.jointExtraction x D c).metric ω)
            ((I01.jointExtraction x D c).excluded ω)) →
        SmallBarriers (I01.jointExtraction x D c) x.law I01.b

/-- Finite planar surgery inside a spherical disk.
Use ST1's embedded flag graph and a minimal edge separator surrounding
the inner ball. Remove repeated vertices and unoriented edges; a bridge
cannot separate the ball from the exterior. Jordan separation gives the
open connected inside, with closure in the same outer ball and no cost
increase. The R<1 condition excludes annular and whole-sphere domains. -/
def Gap6 : Prop :=
  ∀ n (s : S19.FiniteSample n) (w : List (S19.FiniteDart n)) z r R,
    0 < r → r < R → R < 1 →
    Barrier s w z r {y | ST1.rho z y < R} →
    ∃ v : List (S19.FiniteDart n), ∃ O : Set ST1.Sphere,
      CircuitInside s v O z r {y | ST1.rho z y < R} ∧ v.length ≤ w.length

/- `U10_10_nonconstant` has a corrected text (size by size, in probability) and is proved in `P1434Nonconstant.lean`; the plan
for its first text is gone. -/

theorem U10_10_circuits_plan (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h8 : I01.P8_5) (hC : S02.C2_15) (hP : S02.P2_16) :
    I01.U10_10_circuits := by
  intro Ω _ x hx ξ D hD c hc hr
  have hm := h4 h8 hC hP Ω x hx ξ D hD c
  refine ⟨smallPrimalCircuits_of_barriers h6 _ _ _
    (h5 h8 hP Ω x hx ξ D hD c hc hr hm), ?_⟩
  filter_upwards [hm] with ω hω
  exact shortDetours_of_collars _ _ hω

end CriticalFK.P525
