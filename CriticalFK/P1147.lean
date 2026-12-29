import CriticalFK.P1083Plan
import CriticalFK.P203SignedGenerations

/-! Counted loops around a fixed point occur at distinct depths of its branch,
with the same conformal radius; the count is bounded by the branch occupation. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1147
open S10 P38 P203 P1083 InteractingSLE.WangWu

theorem rmap_congr {U V : Window} {z : ℂ} (hU : MoT.S05M2.Disky U z)
    (hV : MoT.S05M2.Disky V z)
    (he : MoT.S05M2.cpt U z = MoT.S05M2.cpt V z) :
    EqOn (MoT.S05M2.rmap U z) (MoT.S05M2.rmap V z) (Metric.ball 0 1) := by
  apply MoT.S05M2.rmap_unique hV
  have h := MoT.S05M2.rmap_isNorm hU
  change _ ∧ _ ∧ _ at h
  change _ ∧ _ ∧ _
  rwa [he] at h

theorem node_isPreconnected {U : Window} {c : ℝ} {k : Fld U} {s : List ℕ}
    (hn : s ≠ []) (ha : ActiveNode U c k s) :
    IsPreconnected (points (nodeState U c k s).1) ∧
      (points (nodeState U c k s).1).Nonempty := by
  cases s with
  | nil => exact (hn rfl).elim
  | cons i s =>
    refine ⟨?_, ⟨_, rationalPoint_mem_cell ha.2⟩⟩
    change IsPreconnected (points (cell (nodeState U c k s).1 (nodeLayer U c k s) i))
    rw [P202.points_cell ha.2]
    exact isPreconnected_connectedComponentIn

/-- A bounded connected open set whose boundary is the Jordan loop is its inside. -/
theorem jordanIn_eq_domain {a : ST3.Loop} {D : Window}
    (hj : LQGMetric.JordanMap.IsJordanCurve (P39.planeTrace a))
    (ht : P39.planeTrace a = frontier (points D))
    (hb : Bornology.IsBounded (points D)) (hc : IsPreconnected (points D))
    (hn : (points D).Nonempty) :
    jordanIn (P39.planeTrace a) = points D := by
  obtain ⟨w, hw⟩ := hn
  have he : points D = connectedComponentIn (frontier (points D))ᶜ w :=
    open_set_eq_component_frontier D.isOpen hc hw
  have hw' : w ∈ jordanIn (P39.planeTrace a) := by
    rw [ht]
    refine ⟨fun hf => (disjoint_frontier_iff_isOpen.2 D.isOpen).le_bot ⟨hf, hw⟩, ?_⟩
    rw [← he]
    exact hb
  rw [← P39.component_eq_inside hj hw']
  change connectedComponentIn (P39.planeTrace a)ᶜ w = _
  rw [ht]
  exact he.symm

theorem conformalRadius_eq {a : ST3.Loop} {D : Window} {z : ℂ}
    (hj : LQGMetric.JordanMap.IsJordanCurve (P39.planeTrace a))
    (he : jordanIn (P39.planeTrace a) = points D)
    (hc : IsPreconnected (points D)) (hz : z ∈ points D) :
    P39.conformalRadius a z = P38.conformalRadius D z := by
  have hz' : z ∈ jordanIn (P39.planeTrace a) := he ▸ hz
  have h1 := P39.jordan_disky hj hz'
  have hD : points (MoT.S05M2.cpt D z) = points D :=
    subset_antisymm (connectedComponentIn_subset _ _)
      (hc.subset_connectedComponentIn hz Subset.rfl)
  have hp : MoT.S05M2.cpt (P39.complementWindow a) z = MoT.S05M2.cpt D z := by
    apply TopologicalSpace.Opens.ext
    exact ((P39.component_eq_inside hj hz').trans he).trans hD.symm
  have h2 : MoT.S05M2.Disky D z := by
    refine ⟨hz, ?_, ?_⟩
    · exact hp ▸ h1.2.1
    · exact hp ▸ h1.2.2
  unfold P39.conformalRadius P38.conformalRadius
  congr 1
  exact Filter.EventuallyEq.deriv_eq
    ((rmap_congr h1 h2 hp).eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos))

/-- The geometric reading of one counted node. -/
theorem node_window {U : Window} (hU : Bornology.IsBounded (points U))
    {c : ℝ} {k : Fld U} {q : ℝ} {i : WindowIndex} (s : ActiveIndex U c k)
    (hs : JordanTrace (windowBoundary (nodeState U c k s).1))
    (hW : nodeWall U c k s ∈ shapeWindow q i) :
    rationalPoint i.1 ∈ points (nodeState U c k s).1 ∧
      (i.2.1 : ℝ) ≤ P38.conformalRadius (nodeState U c k s).1 (rationalPoint i.1) ∧
      P38.conformalRadius (nodeState U c k s).1 (rationalPoint i.1) < (i.2.2.1 : ℝ) := by
  have hsimple : (nestingLoopReader U c k s).IsSimple := hs.reader_spec.1
  have htrace : (nestingLoopReader U c k s).trace =
      frontier (onSphere (nodeState U c k s).1) := hs.reader_spec.2
  obtain ⟨-, -, -, hz, ha, hb⟩ := hW
  rw [nodeWall_loop U c k s s.property.1] at hz ha hb
  have hbd := node_domain_bounded hU c k s.val
  rw [frontier_onSphere_of_bounded hbd] at htrace
  have hinf : OnePoint.infty ∉ (nestingLoopReader U c k s).trace := by
    rw [htrace]
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  have hj := P39.planeTrace_jordan hsimple hinf
  have hp : P39.planeTrace (nestingLoopReader U c k s) =
      frontier (points (nodeState U c k s).1) := by
    unfold P39.planeTrace
    rw [htrace]
    exact preimage_image_eq _ OnePoint.coe_injective
  obtain ⟨hc, hn⟩ := node_isPreconnected s.property.1 s.property.2
  have he := jordanIn_eq_domain hj hp hbd hc hn
  rw [he] at hz
  rw [conformalRadius_eq hj he hc hz] at ha hb
  exact ⟨hz, ha, hb⟩

theorem count_le {U : Window} (hU : Bornology.IsBounded (points U))
    {c q : ℝ} {i : WindowIndex} {k : Fld U}
    (hj : ∀ s : ActiveIndex U c k, JordanTrace (windowBoundary (nodeState U c k s).1))
    (hv : rationalPoint i.1 ∈ points U → ∀ n,
      rationalPoint i.1 ∈ points (pointState U c k (rationalPoint i.1) n).1) :
    wallCounting (signedDiskSystem U c k) (shapeWindow q i) ≤
      occupation U c (rationalPoint i.1) (i.2.1 : ℝ) (i.2.2.1 : ℝ) k := by
  rw [wallCounting_signedDiskSystem, Measure.sum_apply _ (measurableSet_shapeWindow q i)]
  have hroot (s : ActiveIndex U c k) (hs : nodeWall U c k s ∈ shapeWindow q i) :
      rationalPoint i.1 ∈ points U :=
    node_domain_subset_root U c k s (node_window hU s (hj s) hs).1
  by_cases hz : rationalPoint i.1 ∈ points U
  · have haddr (s : ActiveIndex U c k) (hs : nodeWall U c k s ∈ shapeWindow q i) :
        s.val = pointAddress U c k (rationalPoint i.1) s.val.length :=
      point_node_unique (pointAddress_length U c k _ _).symm
        (node_window hU s (hj s) hs).1 (hv hz _)
    let A : Set (ActiveIndex U c k) := {s | nodeWall U c k s ∈ shapeWindow q i}
    let g : ℕ → ℝ≥0∞ := fun n =>
      if (i.2.1 : ℝ) ≤ branchRadius U c (rationalPoint i.1) n k ∧
        branchRadius U c (rationalPoint i.1) n k < (i.2.2.1 : ℝ) then 1 else 0
    have hinj : Function.Injective (fun s : A => s.val.val.length) := by
      intro s t he
      apply Subtype.ext
      apply Subtype.ext
      rw [haddr s.val s.property, haddr t.val t.property]
      exact congrArg _ he
    have hg (s : A) : g s.val.val.length = 1 := by
      have h := (node_window hU s.val (hj s.val) s.property).2
      apply ite_eq_left
      unfold branchRadius pointState
      rw [← haddr s.val s.property]
      exact h
    unfold occupation
    rw [ite_eq_left hz]
    change _ ≤ ∑' n, g n
    calc
      _ = ∑' s : ActiveIndex U c k, A.indicator (fun _ => (1 : ℝ≥0∞)) s := by
        apply tsum_congr
        intro s
        rw [Measure.dirac_apply' _ (measurableSet_shapeWindow q i)]
        rfl
      _ = ∑' s : A, (1 : ℝ≥0∞) := (tsum_subtype A (fun _ => (1 : ℝ≥0∞))).symm
      _ = ∑' s : A, g s.val.val.length := tsum_congr fun s => (hg s).symm
      _ ≤ ∑' n, g n := ENNReal.tsum_comp_le_tsum_of_injective hinj g
  · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun s => ?_) bot_le
    rw [Measure.dirac_apply' _ (measurableSet_shapeWindow q i)]
    exact indicator_of_notMem (fun hs => hz (hroot s hs)) _

theorem Gap2_of : CriticalFK.P1083.Gap2 := by
  intro hF U hU c q i
  have hv : ∀ᵐ k ∂gffLaw U (fun _ => c), rationalPoint i.1 ∈ points U → ∀ n,
      rationalPoint i.1 ∈ points (pointState U c k (rationalPoint i.1) n).1 := by
    by_cases hz : rationalPoint i.1 ∈ points U
    · filter_upwards [ae_pointAddress_valid hF.1 hU c hz] with k hk _ n
      exact (hk n).2
    · exact Filter.Eventually.of_forall fun _ h => (hz h).elim
  filter_upwards [s43_ae_node_jordanTrace hF hU c, hv] with k hj hk
  exact count_le hU.2 hj hk

end CriticalFK.P1147
