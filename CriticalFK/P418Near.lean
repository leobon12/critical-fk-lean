import CriticalFK.P414Rescale
import CriticalFK.P418Target
import CriticalFK.P418Vertex
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! P418: the core of E11.22, p.212. One closed set of joint states (the graph has a height in `C` at a pair
which is within the mesh of the two marks) and the portmanteau theorem. No tightness, no U11.7a, no coupling. -/
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.P418

theorem graph_coordinates : Continuous fun p : ST3.GraphPoint => (p.first, p.second, p.height) := by
  obtain ⟨e, he⟩ := ST3.graphPoint_product_homeomorph
  exact e.continuous.congr he

/-- Graph points at a pair within `m` of the two marks and with height in `C`. -/
def nearMarks (C : Set ℝ) : Set (ST3.GraphPoint × ℝ≥0) :=
  {q | dist q.1.first ST1.sphereZero ≤ q.2 ∧ dist q.1.second ST1.sphereOne ≤ q.2 ∧
    (q.1.height : ℝ) ∈ C}

theorem nearMarks_closed {C : Set ℝ} (hC : IsClosed C) : IsClosed (nearMarks C) := by
  have h1 : Continuous fun q : ST3.GraphPoint × ℝ≥0 => (q.1.first, q.1.second, q.1.height) :=
    graph_coordinates.comp continuous_fst
  have h2 : Continuous fun q : ST3.GraphPoint × ℝ≥0 => (q.2 : ℝ) :=
    NNReal.continuous_coe.comp continuous_snd
  exact ((isClosed_le (h1.fst.dist continuous_const) h2).inter
    ((isClosed_le (h1.snd.fst.dist continuous_const) h2).inter
      (hC.preimage (NNReal.continuous_coe.comp h1.snd.snd))))

/-- The states whose graph has such a point, at the mesh of the state. -/
def nearStates (C : Set ℝ) : Set ST3.JointWithMesh :=
  {x | ∃ p ∈ (ST3.jointGraph x.1 : Set ST3.GraphPoint), (p, x.2) ∈ nearMarks C}

theorem nearStates_closed {C : Set ℝ} (hC : IsClosed C) : IsClosed (nearStates C) := by
  let G : ST3.JointWithMesh → Compacts (ST3.GraphPoint × ℝ≥0) := fun x =>
    (ST3.jointGraph x.1).toCompacts.map (fun p => (p, x.2)) (continuous_id.prodMk continuous_const)
  have hf : Continuous fun x : ST3.JointWithMesh => (ST3.jointGraph x.1).toCompacts :=
    NonemptyCompacts.continuous_toCompacts.comp (P414.jointGraph_continuous.comp continuous_fst)
  have hg : Continuous (Function.uncurry fun (x : ST3.JointWithMesh) (p : ST3.GraphPoint) => (p, x.2)) :=
    continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  have hG : Continuous G := hf.compacts_map' hg
  have h : nearStates C = G ⁻¹' {K | ((K : Set (ST3.GraphPoint × ℝ≥0)) ∩ nearMarks C).Nonempty} := by
    ext x; constructor
    · rintro ⟨p, hp, hq⟩
      exact ⟨(p, x.2), ⟨p, hp, rfl⟩, hq⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, hp, hq⟩
  rw [h]
  exact (Compacts.isClosed_inter_nonempty_of_isClosed (nearMarks_closed hC)).preimage hG

theorem target_near {D : ST2.DGMetric} {c : ℝ≥0} {C : Set ℝ} (x : ST2.State × ST3.LoopCollection)
    (h0 : 0 ≤ markDistance D x.1) (h : S22.targetObservation D c x ∈ nearStates C) :
    (c : ℝ) * markDistance D x.1 ∈ C := by
  obtain ⟨p, hp, h1, h2, h3⟩ := h
  have hp' : p.height = S22.targetMetric D c x.1.1 (p.first, p.second) := by
    have : p ∈ (ST3.metricGraph (S22.targetMetric D c x.1.1) : Set ST3.GraphPoint) := hp
    rwa [ST3.metricGraph_coe] at this
  have e1 : p.first = ST1.sphereZero := dist_le_zero.mp h1
  have e2 : p.second = ST1.sphereOne := dist_le_zero.mp h2
  have e : ((S22.targetMetric D c x.1.1 (ST1.sphereZero, ST1.sphereOne) : ℝ≥0) : ℝ) =
      (c : ℝ) * markDistance D x.1 := by
    change (((c : ℝ).toNNReal * (markDistance D x.1).toNNReal : ℝ≥0) : ℝ) = _
    rw [Real.toNNReal_coe, NNReal.coe_mul, Real.coe_toNNReal _ h0]
  rw [← e, ← e1, ← e2, ← hp']
  exact h3

end CriticalFK.P418
