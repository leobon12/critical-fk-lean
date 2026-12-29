import CriticalFK.P157Tree
import CriticalFK.P146Actual
import CriticalFK.P149ChildSeparation
import CriticalFK.P228Circle
import CriticalFK.P100Cov

/-! P157: the geometry of the nodes of one sample, from what is known at each single cut.
Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07 S05 S04

variable {c : ℝ} {w : Smp}

/-- What is known almost surely at one node. -/
structure NodeOk (st : LaunchState) : Prop where
  marks : P112.Marks (nodeSample st).1
  fair : P100.Fair (nodeSample st).2
  circ : P228.CircleGood (st.branch.parent.disk.1.2.2 : Measure ℂ)

def AllOk (c : ℝ) (w : Smp) : Prop := ∀ v st, treeStates c w.1 v = some st → NodeOk st

lemma ballD : IGBlueprint.D = ball (0 : ℂ) 1 := rfl

/-- A continuous map of the closed disk which maps the open disk into itself. -/
lemma closed_of_open {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1)) {S : Set ℂ}
    (h : f '' ball 0 1 ⊆ S) : f '' closedBall 0 1 ⊆ closure S := by
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hf ⊢
  exact hf.image_closure.trans (closure_mono h)

structure CutOk (ch : PinchDisk S05.D) : Prop where
  nc : Noncollapsed ch.chart
  sub : ch.chart '' ball 0 1 ⊆ ball 0 1
  closed : MapsTo ch.chart (closedBall 0 1) (closedBall 0 1)
  ne : ch.chart '' ball 0 1 ≠ ball 0 1

lemma rawCut_of {γ : ℝ} {p : CutSample} {j : ℕ} {ch : PinchDisk S05.D}
    (hj : (cutReadout γ p).exploration.offspring j = some ch) :
    ∃ r, rawCut γ p.1 p.2 j = some r ∧ r.chart = ch.chart ∧ r.disk.1 = ch.disk.1 ∧ r.perimeter = ch.perimeter ∧
      ch = pinchChild γ p.1 p.2 r := by
  change (rawCut γ p.1 p.2 j).map (pinchChild γ p.1 p.2) = some ch at hj
  obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.1 hj
  exact ⟨r, h1, rfl, rfl, rfl, rfl⟩

lemma cut_ok {st : LaunchState} {v : Node} (h : treeStates c w.1 v = some st) (hw : NodeOk st) {j : ℕ}
    {ch : PinchDisk S05.D} (hj : st.branch.exploration.offspring j = some ch) : CutOk ch := by
  have hsub := child_sub h hj
  rw [branch_sample h] at hj
  have hc := P103.parentTrace_continuous (nodeSample st).1 hw.fair.1
  have h0 := P112.trace_zero hw.marks hw.fair.1 hw.fair.2
  have hn := P146.actual_children_noncollapsed hc h0 j ch hj
  refine ⟨hn, hsub, ?_, fun he => ?_⟩
  · have := closed_of_open hn.1 hsub
    rw [ballD, closure_ball (0 : ℂ) one_ne_zero] at this
    exact mapsTo_iff_image_subset.2 this
  · obtain ⟨r, hr, e, -⟩ := rawCut_of hj
    obtain ⟨-, hq, -, hne, hrc⟩ := P149.rawCut_component_data hr
    set d := (nodeSample st).1
    set g := (nodeSample st).2
    set q := rationalPoint j
    set s := (birthTime d g q).toNNReal
    have hU := P149.bornRegion_component hq
    have hch : P112.Cht (bornRegion d g q) (componentChart (bornRegion d g q)) := by
      refine P112.comp_chart (P146.physicalPrefix hc s) ?_ (by rw [P146.range_physicalPrefix]; exact hU)
      change ‖parentTrace d g (0 * s)‖ = 1
      simpa using h0
    rw [← e, hrc, hch.bij.image_eq] at he
    have hT := (P112.target_spec hw.marks hw.fair.1 s).1
    obtain ⟨t, ht⟩ := P112.comp_ne hT
    refine hne (P112.comp_eq hU hT ?_ ht)
    rw [he]; exact (P112.comp_sub hT ht).1

lemma label_onto {ν : Measure ℂ} {l : ℝ} (hl : 0 < l) (H : CircleLength ν l) {x : ℂ} (hx : x ∈ boundaryCircle)
    (b : Bool) : (fun q : ℝ => boundaryLabel ν x ((if b then q else -q) / l)) '' Icc 0 l = sphere 0 1 := by
  ext z
  constructor
  · rintro ⟨q, -, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (P91.label_mem ν hx _)
  · intro hz
    have hz' : z ∈ boundaryCircle := mem_sphere_zero_iff_norm.1 hz
    have ht := P91.turn_mem x z
    obtain ⟨h0, h1⟩ := P91.cdf_mem (x := x) hl H (Ico_subset_Icc_self ht)
    have e := P91.label_cdf_turn hl H hx hz'
    set t := P91.cdf ν l x (turn x z)
    cases b with
    | true => exact ⟨t * l, ⟨by positivity, by nlinarith⟩, by simpa [hl.ne'] using e⟩
    | false =>
      refine ⟨(1 - t) * l, ⟨mul_nonneg (by linarith) hl.le, by nlinarith⟩, ?_⟩
      have : -((1 - t) * l) / l = t - 1 := by field_simp; ring
      simp only [Bool.false_eq_true, ite_false, this]
      rw [← P91.label_add_one, sub_add_cancel, e]

lemma raw_perimeter {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ} {r : PinchDisk S05.D}
    (h : rawCut γ d g n = some r) : r.perimeter = ((r.disk.1.2.2 : Measure ℂ) univ).toReal := by
  unfold rawCut at h
  dsimp only at h
  split_ifs at h
  all_goals rw [← Option.some.inj h]; rfl

/-- The boundary loop of a cut disk, read by length, is the image of the unit circle. -/
lemma image_circle {st : LaunchState} {v : Node} (h : treeStates c w.1 v = some st) {j : ℕ}
    {ch : PinchDisk S05.D} (hj : st.branch.exploration.offspring j = some ch)
    (hw : NodeOk (childLaunch st ch (w.1.2.2 (v ++ [j])))) :
    ch.image '' Icc 0 ch.perimeter = ch.chart '' sphere 0 1 := by
  rw [branch_sample h] at hj
  obtain ⟨r, hr, e1, e2, e3, e4⟩ := rawCut_of hj
  have hg : P228.CircleGood (ch.disk.1.2.2 : Measure ℂ) := hw.circ
  have hx : ch.disk.2 ∈ boundaryCircle := hw.marks.1
  have hp : ch.perimeter = ((ch.disk.1.2.2 : Measure ℂ) univ).toReal := by
    rw [← e3, raw_perimeter hr, e2]
  have hpos : 0 < ch.perimeter := by
    rw [hp]
    refine ENNReal.toReal_pos (hg.2.2 univ isOpen_univ ⟨1, mem_univ _, ?_⟩).ne' (measure_ne_top _ _)
    simp [boundaryCircle]
  have H := hg.length
  rw [← hp] at H
  have hpr : ch.prime = fun q => boundaryLabel (ch.disk.1.2.2 : Measure ℂ) ch.disk.2
      ((if (r.side != r.positive) then q else -q) / ch.perimeter) := by
    rw [← e3, ← e2]; rw [e4]; rfl
  have : ch.image = ch.chart ∘ ch.prime := rfl
  rw [this, image_comp, hpr, label_onto hpos H hx]

lemma into_ok (hw : AllOk c w) : ∀ (v : Node) (st : LaunchState), treeStates c w.1 v = some st →
    Noncollapsed st.intoAncestor ∧ MapsTo st.intoAncestor (closedBall 0 1) (closedBall 0 1) ∧
      MapsTo st.intoAncestor (ball 0 1) (ball 0 1) := by
  intro v
  induction v using List.reverseRecOn with
  | nil =>
    intro st h
    rw [states_nil] at h
    rw [← Option.some.inj h]
    exact ⟨⟨continuousOn_id, differentiableOn_id, injOn_id _⟩, mapsTo_id _, mapsTo_id _⟩
  | append_singleton v j ih =>
    intro st' h'
    obtain ⟨st, ch, h1, h2, rfl⟩ := states_snoc.1 h'
    obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := ih st h1
    have k := cut_ok h1 (hw v st h1) h2
    have k1 : MapsTo ch.chart (ball 0 1) (ball 0 1) := mapsTo_iff_image_subset.2 k.sub
    exact ⟨⟨a1.comp k.nc.1 k.closed, a2.comp k.nc.2.1 k1, a3.comp k.nc.2.2 k1⟩, a4.comp k.closed, a5.comp k1⟩

end CriticalFK.P157
