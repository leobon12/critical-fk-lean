import CriticalFK.P929Tours
import CriticalFK.P474Plan

/-! Two independent deterministic orientation obligations. All sampling and
quantum-time transfer steps below are proved. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P929
open S05 S07 P474

/-- Positive tours preserve their direction under the common oriented trace.
Match excursion intervals using P474Tours and EndpointRegular; use
S44.Tours.winds and Tours.mid (S44Defs), and P100.side_exc (P100Flip).
The two parent charts are holomorphic, so their transition preserves winding.
Handle repeated excursions via IsTour.fine. -/
def Gap1 : Prop := ∀ (d e : MarkedD) (g h : Geometry) (J K : HField)
  (s : ℝ≥0) (φ : ℝ≥0 → ℝ≥0),
  ClockPrefix d e g h s φ → d.1 = e.1 → S44.IsTour J g → S44.IsTour K h →
  ∀ q, P100.Cuts d g q → (birthTime d g q).toNNReal ≤ s →
    isPositiveBirth g (birthTime d g q).toNNReal →
    S05.birthSide d g q = S05.birthSide e h q

/-- Negative cuts preserve the left/right Loewner test under target change.
Use ClockPrefix.birth/region, P114.Off.cutOff (P114Born), and the angular
estimates in P105Side leading to P105.CutOff.side. Identify the transition of
the surviving charts via InteractingSLE.HChart.exists_realMobius; boundary
order is controlled by IGBlueprint.Lib.N59_2.mobius_collar_shrink.
Apply P100.side_free (P100Flip). -/
def Gap2 : Prop := ∀ (d e : MarkedD) (g h : Geometry)
  (s : ℝ≥0) (φ : ℝ≥0 → ℝ≥0),
  ClockPrefix d e g h s φ → d.1 = e.1 → P106.Gen g → P106.Gen h →
  ∀ q, P100.Cuts d g q → (birthTime d g q).toNNReal ≤ s →
    ¬ isPositiveBirth g (birthTime d g q).toNNReal →
    S05.birthSide d g q = S05.birthSide e h q

theorem raw_side_plan (h1 : Gap1) (h2 : Gap2)
    {d e : MarkedD} {g h : Geometry} {J K : HField}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (hp : ClockPrefix d e g h s φ)
    (hd : d.1 = e.1) (hg : S44.IsTour J g) (hh : S44.IsTour K h)
    {γ : ℝ} {n : ℕ} {ch dh : PinchDisk S05.D}
    (hn : rawCut γ d g n = some ch) (hm : rawCut γ e h n = some dh)
    (hs : ch.time ≤ s) : ch.side = dh.side := by
  obtain ⟨hq, _, rfl⟩ := P100.raw_iff.1 hn
  obtain ⟨_, _, rfl⟩ := P100.raw_iff.1 hm
  change S05.birthSide d g (rationalPoint n) = S05.birthSide e h (rationalPoint n)
  by_cases hpos : isPositiveBirth g (birthTime d g (rationalPoint n)).toNNReal
  · exact h1 d e g h J K s φ hp hd hg hh _ hq hs hpos
  · exact h2 d e g h s φ hp hd hg.fine.gen hh.fine.gen _ hq hs hpos

theorem offspring_side_plan (h1 : Gap1) (h2 : Gap2)
    {d e : MarkedD} {g h : Geometry} {J K : HField}
    {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (hp : ClockPrefix d e g h s φ)
    (hd : d.1 = e.1) (hg : S44.IsTour J g) (hh : S44.IsTour K h)
    (hk : DyadicKey d g) (hj : MatchedJumps (cutReadout 2 (d, g)))
    {n : ℕ} {ch dh : PinchDisk S05.D}
    (hn : (cutReadout 2 (d, g)).exploration.offspring n = some ch)
    (hm : (cutReadout 2 (e, h)).exploration.offspring n = some dh)
    (hs : completeAt 2 d g ch.time ≤ s) : ch.side = dh.side := by
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some ch at hn
  change (rawCut 2 e h n).map (pinchChild 2 e h) = some dh at hm
  obtain ⟨ch₀, hn₀, rfl⟩ := Option.map_eq_some_iff.1 hn
  obtain ⟨dh₀, hm₀, rfl⟩ := Option.map_eq_some_iff.1 hm
  change ch₀.side = dh₀.side
  exact raw_side_plan h1 h2 hp hd hg hh hn₀ hm₀
    ((raw_time_le_complete hk hj hn₀).trans hs)

theorem Gap3_of_plan (ht : S44.Q13_target) (htr : S44.Q13_transport)
    (h : S44.P5_3) (hm : S44.P5_3_mixed)
    (h1 : Gap1) (h2 : Gap2) : CriticalFK.P474.Gap3 := by
  intro z hz c μ hμ hu
  let := hμ
  filter_upwards [clock_on_random_list ht htr hz c μ hu,
    list_regular htr hz c μ hu, good_on_random_list htr hm hz c μ hu,
    list_dyadicKey htr h hm hz c μ hu, list_tours h htr hz c μ hu]
    with w hw hr hg hk hT
  intro i j H hH hU n ch dh hn hd htH
  have hcollar := collar_of_unseparated (hr i).1 (hr i).2 hU
  obtain ⟨s, φ, hs, hp⟩ := clockPrefix_beyond
    (fun s hs => by
      obtain ⟨_, _, φ, _, hp⟩ := hw i j s hs
      exact ⟨φ, hp⟩) hH hcollar
  exact offspring_side_plan h1 h2 hp rfl (hT i) (hT j) (hk i)
    (hg i).2.2.2.2.1 hn hd
    (hp.complete_le 2 ((NNReal.coe_le_coe.2 htH).trans_lt hs))

end CriticalFK.P929
