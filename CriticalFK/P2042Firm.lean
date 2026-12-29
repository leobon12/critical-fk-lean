import CriticalFK.P2042Pair
import CriticalFK.P2005Law

/-! P2042, part 5: **all branches of the callers of almost every exploration are firm** (`firm_ae`): one critical cut has the facts almost surely, and `P229.exists_unit`, `P1860.callers_event` carry them to
every caller and every target, as in `P1860.branches_run`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2042
open S05 S07 S11 S44
open K13 (Data Input IsExploration alone depth)
open P1860 (markedAt unitAt peri)
open P230 (RunScaled)

/-- The named earlier statements which are used on one critical cut. -/
structure Inputs : Prop where
  cut : P1860.CutInputs
  meas : S44.CriticalReadout_measurable
  law : S44.Q17_law

/-- What does not see a constant added to the field. -/
structure Shape (B : S07.CriticalBranch) : Prop where
  reg : ∀ n c, B.exploration.offspring n = some c → Reg (c.chart '' Metric.ball 0 1)
  small : ∀ ε : ℝ, 0 < ε → {n | ∃ c, B.exploration.offspring n = some c ∧ ∃ z ∈ c.chart '' Metric.ball 0 1, ∃ v ∈ c.chart '' Metric.ball 0 1, ε < dist z v}.Finite

theorem Shape.scaled {b : ℝ≥0} {B B' : S07.CriticalBranch} (h : Shape B) (r : RunScaled b B B') : Shape B' := by
  refine ⟨fun n c hc => ?_, fun ε hε => (h.small ε hε).subset ?_⟩
  · obtain ⟨c₀, h1, -, -, -, h2⟩ := r.offspring' n c hc
    rw [h2]; exact h.reg n c₀ h1
  · rintro n ⟨c, hc, h3⟩
    obtain ⟨c₀, h1, -, -, -, h2⟩ := r.offspring' n c hc
    exact ⟨c₀, h1, by rw [← h2]; exact h3⟩

theorem shape_of {h : HField} {d : MarkedD} {g : Geometry} (E : P472.Full4 h d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) : Shape (cutReadout 2 (d, g)) := by
  refine ⟨fun n c hc => reg_child E hP hc, fun ε hε => (E.env.smp.crit.regions_small E.env.smp.marks hε).subset ?_⟩
  rintro n ⟨c, hc, h3⟩
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g n).map (pinchChild 2 d g) = some c from hc)
  refine ⟨⟨x, hx⟩, ?_⟩
  have e : (pinchChild 2 d g x).chart '' Metric.ball 0 1 = bornRegion d g (rationalPoint n) := by
    obtain ⟨a, -, rfl⟩ := P100.raw_iff.1 hx
    exact (a.chart E.env.smp.marks E.env.smp.crit.fair |>.bij).image_eq
  rwa [e] at h3

theorem shape_ae (H : Inputs) : ∀ᵐ p ∂P229.splitParent.prod critLaw, Shape (cutReadout 2 p) := by
  rw [P1860.split_mix]
  have q2 := P460.Q13_loops_of P201.U6_1a_new
  filter_upwards [P472.ae_full4 (P474.critMap_exists_of H.cut.h53') P460.Q13_trunk_of q2 (P460.Q13_meet_of P201.U6_1a_new) H.cut.dense H.cut.clock H.meas H.law P1860.unitSplit_law,
    H.cut.clock _ P1860.unitSplit_law] with p ⟨h, g, hs, E⟩ hc
  have e : cutReadout 2 p = cutReadout 2 (p.1, g) := P472.same_run hs
  have hP := hc.2.1
  rw [e] at hP ⊢
  exact shape_of E hP

variable {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data}

/-- **Every branch of every caller.** -/
theorem firm_ae (H : Inputs) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n j, K13.Met r.2.1 n → Firm (K13.branchOf r.2.1 n j) := by
  have h44 := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt
  have h57 := H.cut.h57
  have hE : P229.GeometryLaw := fun c x y hx hy hxy => (h57.2.2.1 c x y hx hy hxy).2.1
  obtain ⟨⟨hQ, hQ1, -⟩, -⟩ := h57.2.1 1 0 one_pos
  have hR := shape_ae H
  have hR' : ∀ᵐ w ∂S07.recursiveCoupling 1 0, Shape (cutReadout 2 (P229.rootSample w)) := by
    rw [← P229.root_law h44 hE hQ1] at hR
    exact ae_of_ae_map P229.measurable_rootSample.aemeasurable hR
  obtain ⟨G, hG, hf, hr⟩ := P229.exists_unit H.cut.h53 h57 h44 (P474.critMap_exists_of H.cut.h53') P149.L5_1_of (Φ := P229.Paths) P229.ae_paths
    (R := fun p => Shape (cutReadout 2 p)) hR'
  filter_upwards [P1860.callers_event h44 hE hG hf hq, P1860.nice_ae H.cut hq] with r hw hN n j hs
  obtain ⟨g', ⟨h1, h2⟩, h3⟩ := hr _ (hw n j hs)
  have hsh : P230.Shifted (Real.log (peri r.2.1 n)) (unitAt r.2.1 n j) (markedAt r.2.1 n j) := by
    refine ⟨?_, rfl, rfl⟩
    show _ = IGBlueprint.shift (IGBlueprint.shift _ _) _
    rw [P130.shift_shift]
    have : -Real.log (((alone r.2.1).1.quantum 0 n).disk.2.2 univ).toReal + Real.log (peri r.2.1 n) = 0 := neg_add_cancel _
    exact ((congrArg _ this).trans (P130.shift_zero _)).symm
  have e : K13.branchOf r.2.1 n j = cutReadout 2 (markedAt r.2.1 n j, g') := h3 (markedAt r.2.1 n j)
  have R := h1.good.run hsh
  have hb := P230.fac_pos (Real.log (peri r.2.1 n))
  have S : Shape (cutReadout 2 (unitAt r.2.1 n j, g')) := h2
  have S' := S.scaled R
  have N := (hN n hs).run j
  rw [e] at N ⊢
  exact ⟨⟨P229.rescaled_clock hb R.path h1.path.clock, P229.rescaled_recovery hb R.path h1.path.recovery, S'.reg⟩, N, S'.small⟩

end CriticalFK.P2042
#print axioms CriticalFK.P2042.firm_ae
