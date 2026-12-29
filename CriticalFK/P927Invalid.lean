import CriticalFK.P927Bridge
import CriticalFK.P927Offspring
import CriticalFK.P927Marks

/-! The reader at the empty geometry for invalid marks: a constant record, with at
most one child, cut at time zero, whose region is the punctured disk. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05 P474

/-- The disk without the origin. -/
def Pn : Set ℂ := IGBlueprint.D \ {0}

theorem Pn_open : IsOpen Pn := Metric.isOpen_ball.sdiff isClosed_singleton

theorem Pn_conn : IsConnected Pn := by
  refine ⟨⟨1 / 2, ?_, ?_⟩, ?_⟩
  · change (1 / 2 : ℂ) ∈ Metric.ball 0 1
    rw [mem_ball_zero_iff]; norm_num
  · simp
  · exact InteractingSLE.isPreconnected_diff_singleton_of_ball_subset
      (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1)).isPreconnected one_pos Subset.rfl

theorem Pn_comp {U : Set ℂ} : IsComp Pn U ↔ U = Pn := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact Pn_conn.isPreconnected.connectedComponentIn hz
  · rintro rfl
    obtain ⟨z, hz⟩ := Pn_conn.nonempty
    exact ⟨z, hz, (Pn_conn.isPreconnected.connectedComponentIn hz).symm⟩

theorem Pn_probe : rationalPoint (firstProbe Pn) ∈ Pn := by
  have he := P112.exists_probe Pn_open Pn_conn.nonempty
  rw [firstProbe, dite_eq_left he]
  exact Nat.find_spec he

def Pregion (X : Type) [MeasurableSpace X] : ComponentSamples X where
  region _ := win Pn
  meas := measurable_const
  sub _ := by
    change interior Pn ⊆ _
    exact interior_subset.trans sdiff_subset
  conn _ := by
    change IsConnected (interior Pn)
    rw [Pn_open.interior_eq]; exact Pn_conn
  closed _ f hf := by
    change IsComponentChart (interior Pn) f at hf
    change _ ∧ _ = closure (interior Pn)
    rw [Pn_open.interior_eq] at hf ⊢
    refine P103.chart_closure (ContinuousMap.const _ 0) ?_ hf
    have hr : range (ContinuousMap.const unitInterval (0 : ℂ)) = {0} := range_const
    rw [hr]
    exact Pn_comp.2 rfl

theorem pulled_Pn_meas {X : Type} [MeasurableSpace X] {d : X → S04.DiskState}
    (hd : Measurable d) : Measurable fun x => pulledDisk 2 (d x) (componentChart Pn) := by
  have h := (Pregion X).pulledDisk_meas 2 hd
  have he : points (win Pn) = Pn := Pn_open.interior_eq
  simpa only [Pregion, he] using h

/-! ## Facts for all marks -/

theorem empty_clock (d : MarkedD) (s : ℝ≥0) : quantumClock 2 d emptyGeometry s = 0 := by
  have hn (n : ℕ) (c : PinchDisk S05.D) (hc : S05.rawCut 2 d emptyGeometry n = some c) :
      c.positive = false := by
    unfold S05.rawCut at hc
    dsimp only at hc
    split at hc
    · injection hc with hc
      subst hc
      apply decide_eq_false
      rintro ⟨_, _, _, h, -⟩
      cases h
    · cases hc
  have h0 (ε : ℝ) : positiveCount (S05.rawCut 2 d emptyGeometry) 0 s ε = 0 := by
    have he : {n | ∃ c, S05.rawCut 2 d emptyGeometry n = some c ∧ c.positive = true ∧
        InWindow 0 s ε (2 * ε) c} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro n ⟨c, hc, hp, -⟩
      rw [hn n c hc] at hp
      cases hp
    unfold positiveCount
    rw [he, ncard_empty, Nat.cast_zero]
  unfold quantumClock recoveredClock
  simp only [h0, zero_div]
  exact tendsto_const_nhds.limUnder_eq

theorem empty_duration (d : MarkedD) : duration 2 d emptyGeometry = 0 := by
  simp [duration, empty_clock]

theorem empty_complete (d : MarkedD) (t : ℝ≥0) : completeAt 2 d emptyGeometry t = 0 := by
  have he : {s | (t : ℝ) < quantumClock 2 d emptyGeometry s} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    change (t : ℝ) < _ at hs
    rw [empty_clock] at hs
    exact not_lt.2 t.coe_nonneg hs
  rw [completeAt, he, NNReal.sInf_empty]

theorem empty_lengths (d : MarkedD) : lengthReadout 2 d emptyGeometry = constantLengths 0 := by
  rw [lengthReadout_two]
  refine pathReadout_of (ae_of_all _ fun t _ => ?_)
  rw [rawSplit, ite_eq_right (by rw [empty_duration]; exact not_lt_zero)]
  rfl

theorem empty_run (d : MarkedD) (hd : ¬ P112.Marks d) :
    run 2 d emptyGeometry =
      ⟨emptyGeometry, constantLengths 0, 0, fun _ => none,
        (S05.pinchRun 2 d emptyGeometry).offspring⟩ := by
  have ht : parentTrace d emptyGeometry = fun _ => 0 := by
    funext s; unfold parentTrace; rw [parentChart_invalid hd]; rfl
  rw [run_eq]
  unfold S05.pinchRun S05.run
  simp only [empty_lengths, empty_duration, empty_clock, ht, not_lt_zero', ↓reduceIte,
    Real.toNNReal_zero]
  have hc : completeAt 2 d emptyGeometry = fun _ => 0 := funext (empty_complete d)
  rw [hc]
  rfl

/-! ## The regions for invalid marks -/

section
variable {d : MarkedD} (hd : ¬ P112.Marks d)
include hd

theorem invalid_trace (s : ℝ≥0) : parentTrace d emptyGeometry s = 0 := by
  unfold parentTrace; rw [parentChart_invalid hd]; rfl

theorem invalid_complement (s : ℝ≥0) : complementAt d emptyGeometry s = Pn := by
  have he : parentTrace d emptyGeometry '' Icc 0 s = {0} := by
    rw [show parentTrace d emptyGeometry = fun _ => 0 from funext (invalid_trace hd)]
    exact (nonempty_Icc.2 zero_le).image_const 0
  rw [complementAt, he]; rfl

theorem invalid_target (s : ℝ≥0) : targetComponent d emptyGeometry s =
    if d.2 ≠ 0 ∧ ‖d.2‖ ≤ 1 then Pn else ∅ := by
  have hi (U : Set ℂ) : IsTargetComponent d emptyGeometry s U ↔
      U = Pn ∧ (d.2 ≠ 0 ∧ ‖d.2‖ ≤ 1) := by
    unfold IsTargetComponent
    rw [invalid_complement hd, Pn_comp]
    refine and_congr_right ?_
    rintro rfl
    constructor
    · rintro ⟨ε, hε, h⟩
      have hlo : max 0 (1 - ε) < 1 := max_lt one_pos (by linarith)
      have h0 : d.2 ≠ 0 := by
        intro h0
        obtain ⟨r, hr⟩ := nonempty_Ioo.2 hlo
        apply (h r hr).2
        rw [h0, mul_zero]; rfl
      refine ⟨h0, not_lt.1 fun hn => ?_⟩
      have hn1 : ‖d.2‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
      obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hlo hn1)
      have hr := (h r ⟨(le_max_left _ _).trans_lt hr1, hr2⟩).1
      have hr' : ‖(r : ℂ) * d.2‖ < 1 := mem_ball_zero_iff.1 hr
      have hr0 : 0 < r := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hr1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hr'
      have h3 := (inv_lt_iff_one_lt_mul₀ (one_pos.trans hn)).1 ((le_max_right _ _).trans_lt hr1)
      linarith
    · rintro ⟨h0, h1⟩
      refine ⟨1, one_pos, fun r hr => ?_⟩
      have hr0 : 0 < r := (le_max_left _ _).trans_lt hr.1
      refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        nlinarith [hr.2, norm_nonneg d.2]
      · exact mul_ne_zero (by exact_mod_cast hr0.ne') h0
  unfold targetComponent
  by_cases h' : d.2 ≠ 0 ∧ ‖d.2‖ ≤ 1
  · have h : ∃! U, IsTargetComponent d emptyGeometry s U :=
      ⟨Pn, (hi _).2 ⟨rfl, h'⟩, fun V hV => ((hi _).1 hV).1⟩
    rw [ite_eq_left h', dite_eq_left h]
    exact ((hi _).1 h.exists.choose_spec).1
  · rw [ite_eq_right h', dite_eq_right fun h => h' ((hi _).1 h.exists.choose_spec).2]

theorem invalid_cut_none (hT : d.2 ≠ 0 ∧ ‖d.2‖ ≤ 1) (n : ℕ) :
    S05.rawCut 2 d emptyGeometry n = none := by
  unfold S05.rawCut
  dsimp only
  apply ite_eq_right
  rintro ⟨-, -, hq, -, hne⟩
  rw [invalid_target hd, ite_eq_left hT] at hne
  unfold bornRegion at hq hne
  rw [invalid_complement hd] at hq hne
  exact hne (Pn_conn.isPreconnected.connectedComponentIn (connectedComponentIn_subset _ _ hq))

theorem invalid_birth (hT : ¬ (d.2 ≠ 0 ∧ ‖d.2‖ ≤ 1)) (q : ℂ) :
    birthTime d emptyGeometry q = 0 := by
  have h0 : q ∉ targetComponent d emptyGeometry 0 := by
    rw [invalid_target hd, ite_eq_right hT]; exact notMem_empty q
  exact le_antisymm (iInf_le_of_le ⟨0, h0⟩ (by simp)) zero_le

end

/-- The side at time zero does not depend on the marks. -/
def zeroSide : Bool := decide (∀ᶠ u : ℝ in 𝓝[<] (((0 : ℝ≥0∞).toNNReal : ℝ≥0) : ℝ),
  (QuantumZipper.fwdMap (fun t => emptyGeometry.driver t.toNNReal) u
    (value (IGBlueprint.InverseOn id half (pt (rationalPoint (firstProbe Pn)))))).re < 0)

/-- The only possible child. -/
def zeroChild (s : S04.DiskState) : PinchDisk S05.D where
  disk := (s, lim (⊥ : Filter ℂ))
  time := 0
  side := zeroSide
  positive := false
  perimeter := (s.2.2 univ).toReal
  root := 0
  chart := componentChart Pn
  boundary := s.2.2
  prime := fun q => S04.boundaryLabel s.2.2 (lim (⊥ : Filter ℂ))
    ((if zeroSide != false then q else -q) / (s.2.2 univ).toReal)

theorem zeroChild_meas : Measurable zeroChild := by
  have hb : Measurable fun s : S04.DiskState => s.2.2 := measurable_snd.snd
  have hl := (P91.measurable_mass.comp hb).ennreal_toReal
  have hp : Measurable fun s => (zeroChild s).prime := by
    refine measurable_pi_iff.2 fun q => ?_
    exact P91.measurable_label.comp (hb.prodMk (measurable_const.prodMk
      (measurable_const.div hl)))
  exact measurable_comap_iff.2 ((measurable_id.prodMk measurable_const).prodMk
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      (hl.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (hp.prodMk (measurable_subtype_coe.comp hb)))))))))

theorem invalid_offspring {d : MarkedD} (hd : ¬ P112.Marks d) (n : ℕ) :
    (S05.pinchRun 2 d emptyGeometry).offspring n =
      if d.2 ≠ 0 ∧ ‖d.2‖ ≤ 1 then none
      else if n = firstProbe Pn then
        some (zeroChild (pulledDisk 2 d.1.1 (componentChart Pn))) else none := by
  change (S05.rawCut 2 d emptyGeometry n).map (pinchChild 2 d emptyGeometry) = _
  by_cases hT : d.2 ≠ 0 ∧ ‖d.2‖ ≤ 1
  · rw [ite_eq_left hT, invalid_cut_none hd hT]; rfl
  rw [ite_eq_right hT]
  have hborn : bornRegion d emptyGeometry (rationalPoint n) =
      connectedComponentIn Pn (rationalPoint n) := by
    rw [bornRegion, invalid_complement hd]
  by_cases hn : n = firstProbe Pn
  · have hU : bornRegion d emptyGeometry (rationalPoint n) = Pn := by
      rw [hborn, hn]; exact Pn_conn.isPreconnected.connectedComponentIn Pn_probe
    have hq : rationalPoint n ∈ Pn := hn ▸ Pn_probe
    have hside : S05.birthSide d emptyGeometry (rationalPoint n) = zeroSide := by
      rw [← birthSide_eq (by intro i j a b s h; cases h), birthSide_ite,
        ite_eq_right (by rintro ⟨_, _, h⟩; cases h), invalid_birth hd hT, parentChart_invalid hd, hn]
      rfl
    have hpos : ¬ isPositiveBirth emptyGeometry (0 : ℝ≥0) := by
      rintro ⟨_, _, _, h, -⟩; cases h
    rw [ite_eq_left hn]
    unfold S05.rawCut
    dsimp only
    rw [ite_eq_left (by
      refine ⟨hq.1, ?_, ?_, ?_, ?_⟩
      · rw [invalid_birth hd hT]; exact ENNReal.zero_lt_top
      · rw [hU]; exact hq
      · rw [hU]; exact hn
      · rw [hU, invalid_target hd, ite_eq_right hT]; exact Pn_conn.nonempty.ne_empty)]
    rw [Option.map_some, hU, hside]
    simp only [invalid_birth hd hT, ENNReal.toNNReal_zero, invalid_trace hd, hpos, decide_false]
    congr 1
    unfold pinchChild
    dsimp only
    have hp (c : PinchDisk S05.D) (hc : c.time = 0) :
        incomingPrime d emptyGeometry c = lim (⊥ : Filter ℂ) := by
      have he : incomingTimes d emptyGeometry c = ∅ := by
        apply eq_empty_of_forall_notMem
        intro s hs
        have h1 : s < c.time := hs.1
        rw [hc] at h1
        exact not_lt_zero h1
      unfold incomingPrime limUnder
      rw [he, nhdsWithin_empty, Filter.map_bot]
    rw [hp _ rfl]
    simp only [empty_clock, Real.toNNReal_zero]
    rfl
  · rw [ite_eq_right hn]
    have h0 : S05.rawCut 2 d emptyGeometry n = none := by
      unfold S05.rawCut
      dsimp only
      apply ite_eq_right
      rintro ⟨-, -, hq, hm, -⟩
      rw [hborn] at hq hm
      rw [Pn_conn.isPreconnected.connectedComponentIn (connectedComponentIn_subset _ _ hq)] at hm
      exact hn hm
    rw [h0]; rfl

theorem invalidMarkReader : InvalidMarkReader := by
  intro μ _
  apply Measurable.aemeasurable
  have hT : MeasurableSet {d : {d : MarkedD | ¬ P112.Marks d} |
      d.val.2 ≠ 0 ∧ ‖d.val.2‖ ≤ 1} :=
    ((measurableSet_eq_fun measurable_subtype_coe.snd measurable_const).compl).inter
      (measurableSet_le measurable_subtype_coe.snd.norm measurable_const)
  have ho : Measurable fun d : {d : MarkedD | ¬ P112.Marks d} =>
      (S05.pinchRun 2 d.val emptyGeometry).offspring := by
    refine measurable_pi_iff.2 fun n => ?_
    simp only [fun d : {d : MarkedD | ¬ P112.Marks d} => invalid_offspring d.property n]
    refine Measurable.ite hT measurable_const ?_
    split_ifs
    · exact MoT.measurable_some.comp (zeroChild_meas.comp
        (pulled_Pn_meas measurable_subtype_coe.fst.fst))
    · exact measurable_const
  have hm : Measurable (fun p : Geometry × LengthPath × ℝ≥0∞ ×
      (ℝ≥0 → Option (Component S05.D)) × Offspring S05.D =>
      (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩ : E)) :=
    measurable_comap_iff.2 measurable_id
  simp only [fun d : {d : MarkedD | ¬ P112.Marks d} => empty_run d.val d.property]
  exact hm.comp (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk ho))))

end CriticalFK.P927
