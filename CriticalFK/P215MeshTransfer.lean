import CriticalFK.P215MeasNodes
import CriticalFK.S10StatementsEnergy

/-! The uniform mesh event on wall-selected domains. The extra `U6_1a` input is
explicit: its jointly measurable family clause is needed for Palm transfer. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

/-- A countable description of shrinking active domains, using rational balls. -/
def MeshCover (N : HalfNode) : Prop := ∀ k : ℕ, ∃ n : ℕ, ∀ a : List ℕ,
  n ≤ a.length →
  (sweepNode N.domain N.mean N.field a).present = true →
  (sweepNode N.domain N.mean N.field a).active = true →
  ∃ m : ℕ, closure (points (sweepNode N.domain N.mean N.field a).domain) ⊆
    ball (rationalPoint m) (1 / ((k : ℝ) + 1))

theorem small_set_in_rational_ball {K : Set ℂ} (hb : Bornology.IsBounded K)
    {r : ℝ} (hr : 0 < r) (hd : diam K < r / 2) :
    ∃ m : ℕ, K ⊆ ball (rationalPoint m) r := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, empty_subset _⟩
  obtain ⟨w, hw, m, rfl⟩ := P202.denseRange_rationalPoint.inter_open_nonempty
    (ball z (r / 2)) isOpen_ball ⟨z, mem_ball_self (half_pos hr)⟩
  refine ⟨m, fun x hx => ?_⟩
  have h1 := dist_le_diam_of_mem hb hx hz
  have h2 : dist z (rationalPoint m) < r / 2 := by
    simpa only [mem_ball, dist_comm] using hw
  exact (dist_triangle _ z _).trans_lt (by linarith)

theorem meshCover_iff {N : HalfNode} (hb : Bornology.IsBounded (points N.domain)) :
    MeshCover N ↔ UniformActiveMesh N.domain N.mean N.field := by
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨n, hn⟩ := h k
    refine ⟨n, fun l hl a ha hp hact => ?_⟩
    obtain ⟨m, hm⟩ := hn a (ha ▸ hl) hp hact
    have hdiam := diam_le_of_subset_closedBall (by positivity :
      0 ≤ 1 / ((k : ℝ) + 1)) (hm.trans ball_subset_closedBall)
    exact hdiam.trans_lt (by linarith)
  · intro h k
    have hr : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨n, hn⟩ := h _ (half_pos hr)
    refine ⟨n, fun a ha hp hact => ?_⟩
    exact small_set_in_rational_ball
      ((hb.subset (P214.sweepNode_domain_subset_root _ _ _ a)).closure) hr
      (hn a.length ha a rfl hp hact)

theorem measurable_meshCover (hs : TwoValuedFamilySpec twoValuedFamily)
    (Ω : Type) [MeasurableSpace Ω] (V : Window) (h : Ω → Fld V) (N : Ω → HalfNode)
    (hh : Measurable h) (hb : Bornology.IsBounded (points V)) (hN : P212.MNode h N) :
    MeasurableSet {ω | MeshCover (N ω)} := by
  unfold MeshCover
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun a => ?_
  have hA := mnode_sweep hs hh hN a
  refine MeasurableSet.iInter fun _ => P212.meas_imp
    (measurableSet_eq_fun hA.pres measurable_const) (P212.meas_imp
      (measurableSet_eq_fun hA.act measurable_const) ?_)
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun m => ?_
  simpa only [Lib.N27_1Fin.points_win isOpen_ball] using
    (P212.meas_closure_sub hA.dom (measurable_const (a := win (ball (rationalPoint m)
      (1 / ((k : ℝ) + 1))))) (fun ω => hb.subset (hA.le ω)))

/-- All bounded sides inherit uniform mesh, without assuming an unbiased wall law. -/
theorem wall_uniform_mesh_of (h1 : CriticalFK.S10.U6_1a)
    (h2 : CriticalFK.S10.P6_1) (h3 : CriticalFK.S10.L6_8) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) →
      UniformActiveMesh (sideWindow W s) (baseMean W s) (baseField J W s) := by
  have hr : ∀ V : Window, IsJordanWindow V → ∀ d : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => d * heightGap), MeshCover (rootNode V d k) := by
    intro V hV d
    filter_upwards [h3.2.2 V hV d _ (Measure.AbsolutelyContinuous.refl _)] with k hk
    exact (meshCover_iff hV.2).2 hk.1
  have hx := P211.walls_all (q := MeshCover) (measurable_meshCover h1.1) hr h2.1 h2.2.1 false
  filter_upwards [hx] with J hJ W hW s hS
  exact (meshCover_iff hS.2).1 (hJ W hW s hS)

end CriticalFK.P215
