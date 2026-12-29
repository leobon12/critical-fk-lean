import CriticalFK.P229Absolute
import CriticalFK.P229Callers
import CriticalFK.P229Coverage
import CriticalFK.P229Segment
import CriticalFK.P192Length
import CriticalFK.P223LengthEq
import CriticalFK.P223GoodDisk
import CriticalFK.P231Charts

/-! P229: U6.lengthReadout, p. 108. Side arcs: locality of the critical boundary measure.
Frontiers: heights avoided by the path. Matched segments: partners have equal sizes, the
increments are recovered from the jumps, the absolute lengths from the remaining disks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S07 S11

theorem rescaled_heights {b : ℝ≥0} (hb : 0 < b) {v w : CornerPath} (h : P230.Rescaled b v w)
    (hv : ∀ a, ∀ᵐ x : ℝ, P164.Good v (a, x)) : ∀ a, ∀ᵐ x : ℝ, P164.Good w (a, x) := by
  intro a
  have hb' : (0 : ℝ) < b := hb
  have hm : Measure.QuasiMeasurePreserving (fun x : ℝ => (b : ℝ)⁻¹ * x) volume volume := by
    refine ⟨measurable_const_mul _, ?_⟩
    rw [Real.map_volume_mul_left (inv_ne_zero hb'.ne')]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [hm.ae (hv a)] with x hx t ht
  have e : ∀ s : ℝ≥0, b * (b⁻¹ * s) = s := mul_inv_cancel_left₀ hb.ne'
  have ht' : (((b⁻¹ * (t : ℝ≥0) : ℝ≥0)) : ℝ≥0∞) < v.1 := (h.lt_life hb _).1 (by rw [e]; exact ht)
  obtain ⟨ε, hε, h1, -⟩ := clearance hx ht'
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (mul_pos hb' hε)
  refine ⟨m, fun q => hm.le.trans ?_⟩
  have h2 := h1 (b⁻¹ * min (min (q : ℝ≥0) t) t) (by gcongr; exact min_le_right _ _)
  have h3 := h.side a (b⁻¹ * min (min (q : ℝ≥0) t) t)
  rw [e] at h3
  have h4 : S07.coordinate a (F04.stoppedPrefix (t : ℝ≥0) w.2.val (min (q : ℝ≥0) t)) =
      sidePath w a (min (min (q : ℝ≥0) t) t) := rfl
  dsimp only
  rw [h4, h3, show (b : ℝ) * sidePath v a (b⁻¹ * min (min (q : ℝ≥0) t) t) - x =
    b * (sidePath v a (b⁻¹ * min (min (q : ℝ≥0) t) t) - (b : ℝ)⁻¹ * x) by field_simp,
    abs_mul, abs_of_pos hb']
  exact mul_le_mul_of_nonneg_left h2 hb'.le

/-- The properties of the length path which are transferred. -/
structure Paths (v : CornerPath) : Prop where
  clock : ClockReadout v
  recovery : PathRecovery v
  heights : ∀ a, ∀ᵐ x : ℝ, P164.Good v (a, x)

theorem ae_paths : ∀ᵐ v ∂uniformSplitLaw 1, Paths v := by
  have h51 := P149.L5_1_of
  have hz : Measurable fun u : ℝ => ((1 * u, 1 * (1 - u)) : ℝ × ℝ) := by fun_prop
  have hq : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((1 * u, 1 * (1 - u)) : ℝ × ℝ) ∈ F04.positiveQuadrant :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht =>
      ⟨by simpa using ht.1, by simpa using ht.2⟩)
  have h1 : ∀ᵐ v ∂uniformSplitLaw 1, ClockReadout v := mix_readout h51 hz hq
  have h2 : ∀ᵐ v ∂uniformSplitLaw 1, PathRecovery v := mix_recovery h51 hz hq
  have h3 : ∀ᵐ v ∂uniformSplitLaw 1, (0 < v.1 ∧ v.1 < ⊤) ∧ ∀ a, ∀ᵐ x : ℝ, P164.Good v (a, x) :=
    mix_heights h51 hz hq
  filter_upwards [h1, h2, h3] with v a b c
  exact ⟨a, b, c.2⟩

/-- One caller branch, ready for the deterministic comparison. -/
theorem CallerRun.able {l : ℝ} {m : S05.MarkedD} {B : CriticalBranch}
    (h : CallerRun Paths Solid l m B) :
    ∃ g, B = cutReadout 2 (m, g) ∧ Able m g ∧ PathRecovery (branchPath B) ∧
      FrontierCoverage (branchPath B) := by
  obtain ⟨d, g, ⟨h1, h2⟩, h3, rfl⟩ := h
  have F : Fine ClockReadout (d, g) := ⟨h1.good, h1.path.clock, h1.matched⟩
  have r := (h1.good.run h3).path
  have hb := P230.fac_pos (Real.log l)
  exact ⟨g, rfl, (able_of F h2).shift h3, rescaled_recovery hb r h1.path.recovery,
    coverage_of_good (rescaled_heights hb r h1.path.heights)⟩

/-- **The third clause**, one pair of matched segments. -/
theorem Duo.segments {q₁ q₂ : QuantumChart} {U : Window} {d d' : S05.MarkedD} {g g' : S05.Geometry}
    {a b c e : ℝ≥0} (T : Duo q₁ q₂ U d d' g g')
    (rB : PathRecovery (branchPath (cutReadout 2 (d, g))))
    (rC : PathRecovery (branchPath (cutReadout 2 (d', g')))) (hab : a ≤ b) (hce : c ≤ e)
    (hb : (b : ℝ≥0∞) < S05.duration 2 d g) (he : (e : ℝ≥0∞) < S05.duration 2 d' g')
    (hs : fullSegment (cutReadout 2 (d, g)) q₁.embed a b =
      fullSegment (cutReadout 2 (d', g')) q₂.embed c e) (F G : Finset (ℝ≥0 × S07.Side))
    (h : SharedJumps (cutReadout 2 (d, g)) (cutReadout 2 (d', g')) q₁.embed q₂.embed a b c e U F G)
    (h' : SharedJumps (cutReadout 2 (d', g')) (cutReadout 2 (d, g)) q₂.embed q₁.embed c e a b U G F) :
    (∀ side, localIncrement (branchPath (cutReadout 2 (d, g))) side a b F =
      localIncrement (branchPath (cutReadout 2 (d', g'))) side c e G) ∧
    elapsedClock (branchPath (cutReadout 2 (d, g))) a b F =
      elapsedClock (branchPath (cutReadout 2 (d', g'))) c e G ∧
    (SameFrontier (cutReadout 2 (d, g)) (cutReadout 2 (d', g')) q₁.embed q₂.embed a c U →
      F = ∅ → G = ∅ → a < b → ∀ δ : ℝ≥0, δ ≤ b - a →
        (cutReadout 2 (d, g)).exploration.lengths.val (a + δ) =
          (cutReadout 2 (d', g')).exploration.lengths.val (c + δ)) := by
  obtain ⟨k1, k2⟩ := segment_eq T.A.matched T.A'.matched rB rC hab hce hb he T.sizes T.symm.sizes
    T.apart T.symm.apart h h'
  refine ⟨k1, k2, ?_⟩
  rintro hF rfl rfl hlt δ hδ
  obtain ⟨L, hU⟩ := T.link hab hce hb he hs h h' hF
  have key : ∀ t, a ≤ t → t < b → (cutReadout 2 (d, g)).exploration.lengths.val t =
      (cutReadout 2 (d', g')).exploration.lengths.val (c + (t - a)) := fun t h1 h2 =>
    T.absolute L hU hab hce hb he h1 h2
  rcases hδ.lt_or_eq with h1 | rfl
  · have := key (a + δ) le_self_add (by
      have := add_lt_add_right h1 a
      rwa [add_tsub_cancel_of_le hab] at this)
    rwa [add_tsub_cancel_left] at this
  · -- the end of the segment, from the increments
    have e1 := (L.time hb he hab hce ⟨hab, le_rfl⟩).1
    have e2 := (L.symm.time he hb hce hab ⟨hce, le_rfl⟩).1
    have e3 : c + (b - a) = e := by
      refine le_antisymm e1 ?_
      have h2 : e - c ≤ b - a := le_tsub_of_add_le_left e2
      calc e = c + (e - c) := (add_tsub_cancel_of_le hce).symm
        _ ≤ c + (b - a) := by gcongr
    rw [add_tsub_cancel_of_le hab, e3]
    have h0 := key a le_rfl hlt
    rw [tsub_self, add_zero] at h0
    have h3 : ∀ i : S07.Side, coordinate i ((cutReadout 2 (d, g)).exploration.lengths.val b) =
        coordinate i ((cutReadout 2 (d', g')).exploration.lengths.val e) := by
      intro i
      have h4 := k1 i
      simp only [localIncrement, Finset.sum_empty, sub_zero] at h4
      have h5 : sidePath (branchPath (cutReadout 2 (d, g))) i a =
          sidePath (branchPath (cutReadout 2 (d', g'))) i c := congrArg (coordinate i) h0
      rw [h5] at h4
      exact sub_left_injective h4
    exact Prod.ext (h3 .left) (h3 .right)

theorem restrict_field {U V : Window} (h : V ≤ U) {k k' : PlaneField}
    (e : restrictField U k = restrictField U k') : restrictField V k = restrictField V k' := by
  have r : ∀ k : PlaneField, restrictField V k = restrictField V (restrictField U k) := fun k =>
    (Lib.N21_2.restrictField_trans h le_top k).symm
  rw [r k, r k', e]

/-- **U6.lengthReadout-comparison.** -/
theorem U6_lengthReadout_comparison_of (h53 : CriticalFK.S07.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (h56 : CriticalFK.S44.CritMap_exists) : CriticalFK.S11.U6_lengthReadout_comparison := by
  intro d _ K U p q P hP Q _ hPQ
  have h51 := P149.L5_1_of
  have h44 : S04.L4_4_limit := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt
  obtain ⟨-, -, -, hbase, hmarg⟩ := hP
  have h1 := callers_run h53 h57 h44 h56 h51 ae_paths
    (ae_solid h53 h57 h44 h56 h51 P192.intrinsic_version_closed) hmarg hPQ
  have h2 : ∀ᵐ b ∂P, ∀ s n, Present d b s n → P223.GoodDisk (b.quantum s n).disk :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n =>
      ae_imp_of_ae_restrict (P223.ae_good P149.local_chaos h44 (hmarg s n))
  have h3 := h2.and hbase
  rw [← hPQ.1] at h3
  filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h3] with w a1 a2
  obtain ⟨hgood, -, hliou, hchart⟩ := a2
  have hL : ∀ s r, restrictField U (w.1.liouville s) = restrictField U (w.1.liouville r) :=
    fun s r => (hliou s).trans (hliou r).symm
  refine ⟨?_, ?_, ?_⟩
  · intro s n r m V arc hs hr hV _ harc
    obtain ⟨-, -, -, h4⟩ := harc
    have h5 : localBoundaryMeasure w s n V = localBoundaryMeasure w r m V :=
      P223.length_local (P231.fits_slot (hchart s n hs)) (P231.fits_slot (hchart r m hr)) h4
        (hchart s n hs).2.2 (hchart r m hr).2.2 (restrict_field hV (hL s r))
        (hgood s n hs) (hgood r m hr)
    rw [h5]
  · intro s n j hs
    obtain ⟨g, -, -, -, h4⟩ := (a1 s n j hs).able
    exact h4
  · intro s n j r m k a b c e hM
    obtain ⟨hs, hr, hab, hce, hb, he, -, hfull, -⟩ := hM
    obtain ⟨g, eB, A, rB, -⟩ := (a1 s n j hs).able
    obtain ⟨g', eC, A', rC, -⟩ := (a1 r m k hr).able
    rw [eB] at hb hfull rB
    rw [eC] at he hfull rC
    dsimp only
    rw [eB, eC]
    intro F G h4 h5
    have T : Duo (w.1.quantum s n) (w.1.quantum r m) U (slotMarked w s n j) (slotMarked w r m k) g g' :=
      duo_of (P231.fits_slot (hchart s n hs)) (P231.fits_slot (hchart r m hr))
        (hchart s n hs).2.2 (hchart r m hr).2.2 (hL s r) A A' rfl rfl
    exact T.segments rB rC hab hce hb he hfull F G h4 h5

/-- **U6.lengthReadout.** -/
theorem U6_lengthReadout_of (h53 : CriticalFK.S07.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (h56 : CriticalFK.S44.CritMap_exists) : CriticalFK.S11.U6_lengthReadout :=
  ⟨U6_lengthReadout_coverage_of, U6_lengthReadout_comparison_of h53 h57 h56⟩

end CriticalFK.P229
