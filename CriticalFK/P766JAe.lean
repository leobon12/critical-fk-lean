import CriticalFK.P766JBase
import CriticalFK.P470Raw
import CriticalFK.P143Main
import CriticalFK.P149CornerLaw
import CriticalFK.P229Audit
import CriticalFK.P470Early

/-! Copy of `P470Ae` for the path `jumpReadout` (P766).
P470: almost every sample is good, for almost every ratio of the split and every total length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S07 S44 P230
open S05 (MarkedD Geometry PinchDisk rawCut pinchRun duration jumpPayload K J RootInvariant total)
open F04 (positiveQuadrant)
open P112 (Marks)
open P100 (Fine2)
open MoT.Anc6 (ofStrip)
open S04 (autMap)

/-- The field of a sample in the chart of its marks. -/
def cF (w : MarkedD × Fld dWin) : HField := chordField 0 w.1.1.2 w.1.2 w.2
/-- The geometry of a sample. -/
def gE (w : MarkedD × Fld dWin) : Geometry := geo 0 w.1.1.2 w.1.2 w.2

theorem bR_eq (w : MarkedD × Fld dWin) : bR w = cutReadout 2 (w.1, gE w) := rfl

theorem gE_crit {w : MarkedD × Fld dWin} (h : GoodMarks w.1.1.2 w.1.2) : gE w = S44.crit (cF w) := S44.geometry_eq _ _ _ _ h

/-- Marks and area of a disk. -/
structure DOK (d : MarkedD) : Prop where
  marks : Marks d
  fine : P158.Fine d.1.1
  state : d.1.1 = S04.diskState 2 d.1.1.1
  fineD : FineD d.1.1

theorem ae_dok {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ d ∂J 2 z, DOK d := by
  obtain ⟨A, hAm, hAF, -, hA⟩ := exists_fine
  have hs : 0 < total z := add_pos hz.1 hz.2
  have h2 : ∀ᵐ d ∂J 2 z, P158.Fine d.1.1 := by
    have h := P158.K_fine hs
    have e : (J 2 z).map Prod.fst = K 2 (total z) := P91.prescribed_fst _
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [parent_ae hAm hAF hA hz, h2] with d h k
  exact ⟨⟨h.src, h.tgt, h.ne⟩, k, h.state, hAF _ h.mem⟩

/-! ### The path -/

/-- Regularity of the path of the lengths. -/
structure POK (z : ℝ × ℝ) (v : CornerPath) : Prop where
  reg : CornerRegular v
  recov : P229.PathRecovery v
  uni : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → S11.UniformClock v T
  loc : P143.Regular v
  start : v.2.val 0 = z

theorem ae_pok {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ v ∂cornerLaw z, POK z v := by
  have hL := P149.L5_1_of.2 z hz
  have hC := P229.cornerLaw_spec hz
  have h1 : ∀ᵐ v ∂cornerLaw z, P229.PathRecovery v := by
    have h := P229.mix_recovery P149.L5_1_of (m := Measure.dirac ()) (z := fun _ => z) measurable_const (ae_of_all _ fun _ => hz)
    rwa [Measure.bind_const, measure_univ, one_smul] at h
  filter_upwards [hL.2.1, h1, P229.U6_clockReadout_of z hz, P143.corner_good P164.rawCauchyLaw_spec hC, hC.2.2.1] with v a b c d e
  exact ⟨a, b, c.1, P143.regular_of d, e.1⟩

/-! ### One sample -/

theorem Hyp.ae_fok (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ w ∂sL z, DOK w.1 ∧ GoodMarks w.1.1.2 w.1.2 ∧ FOK (cF w) := by
  have := J_prob hz
  have : SFinite (levelLaw 0) := by unfold levelLaw; infer_instance
  have h1 := ae_chord H.trans H.fok (ν := J 2 z) (x := fun d : MarkedD => d.1.2) (y := fun d : MarkedD => d.2) measurable_fst.snd measurable_snd
  have h2 : ∀ᵐ w ∂(J 2 z).prod (levelLaw 0), DOK w.1 := Measure.quasiMeasurePreserving_fst.ae (ae_dok hz)
  filter_upwards [h1, h2] with w a b
  exact ⟨b, b.marks, a b.marks⟩

/-- The reading with the raw path is measurable. -/
theorem Hyp.aem_old (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : AEMeasurable (fun w => S07.cutReadout 2 (S44.signedSample 0 w)) (sL z) := by
  obtain ⟨h1, h2⟩ := H.trans.2.2 z hz 0
  have h3 : AEMeasurable (S07.cutReadout 2) (S44.cutLaw z) := (H.read z hz).1
  rw [← h2] at h3
  exact h3.comp_aemeasurable h1

/-- Everything but the cut disks. -/
theorem Hyp.ae_clk (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (ha : AEMeasurable bR (sL z)) (hp : (sL z).map (fun p => branchPath (bR p)) = cornerLaw z)
    (hm : ∀ᵐ w ∂sL z, MatchedJumps (bR w)) :
    ∀ᵐ w ∂sL z, DOK w.1 ∧ GoodMarks w.1.1.2 w.1.2 ∧ FOK (cF w) ∧ Clk w.1 (gE w) ∧ POK z (branchPath (bR w)) := by
  have h1 := ae_pok hz
  rw [← hp] at h1
  have h2 := ae_of_ae_map (measurable_branchPath.comp_aemeasurable ha) h1
  filter_upwards [H.ae_fok hz, hm, h2] with w ⟨a, b, c⟩ d e
  have e1 := gE_crit b
  have T : IsTour (cF w) (gE w) := by rw [e1]; exact c.tour
  have hf : Fine2 (gE w) := by rw [e1]; exact c.fin
  have hL : P230.Late w.1 (gE w) := tour_late T c.lps a.marks hf c.dense
  exact ⟨a, b, c, ⟨a.marks, hf, key_of d e.uni hL, hL, d, e.uni⟩, e⟩

/-- A cut disk is fine. -/
theorem ae_fineCuts {z : ℝ × ℝ} (ha : AEMeasurable bR (sL z)) (hF : FullMarkedLaw (sL z) bR) (hm : ∀ᵐ w ∂sL z, MatchedJumps (bR w)) :
    ∀ᵐ w ∂sL z, FineCuts w.1 (gE w) := by
  obtain ⟨A, hAm, hAF, hAi, hA⟩ := exists_fine
  let F : S05.D → ℝ≥0∞ := fun S => if ofStrip 2 S.1.1 ∈ A then 0 else 1
  have hset : MeasurableSet {S : S05.D | ofStrip 2 S.1.1 ∈ A} := ((P91.measurable_ofStrip 2).comp (measurable_fst.fst : Measurable fun S : S05.D => S.1.1)) hAm
  have hFm : Measurable F := Measurable.ite hset measurable_const measurable_const
  have hFi : RootInvariant 2 F := by
    intro d d' f s1 s2 hf hc hs ha hl
    obtain ⟨g, hg⟩ := P104.exists_aut hf hc
    have hpts : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
    have hEq : EqOn f (autMap g) (points dWin) := fun z hz => hg (Metric.ball_subset_closedBall (hpts ▸ hz))
    unfold S05.rootSurface Srf.pull at hs
    injection hs with _ e2 e3
    have h1 : S05.unitField 2 d'.1 = chg 2 dWin (autMap g) (S05.unitField 2 d.1) := by
      rw [e2]; exact S03S2.chg_congr' 2 hEq _
    have h2 := P100.moved_unit 2 g h1
    have h3 : ofStrip 2 d'.1.1 ∈ A ↔ ofStrip 2 d.1.1 ∈ A := by
      rw [h2]
      refine ⟨fun h => ?_, fun h => hAi g _ h⟩
      rw [← P104.moved_one (ofStrip 2 d.1.1) g]; exact hAi _ _ h
    show (if _ then _ else _) = if _ then _ else _
    simp only [h3]
  have h0 : ∀ l : ℝ, 0 < l → ∫⁻ d, F d ∂K 2 l = 0 := by
    intro l hl
    have hz : ((l / 2, l / 2) : ℝ × ℝ) ∈ positiveQuadrant := ⟨half_pos hl, half_pos hl⟩
    have ht : total ((l / 2, l / 2) : ℝ × ℝ) = l := add_halves l
    have e : (J 2 (l / 2, l / 2)).map Prod.fst = K 2 l := by
      have := P91.prescribed_fst (γ := 2) (s := total ((l / 2, l / 2) : ℝ × ℝ)) ((l / 2) / total ((l / 2, l / 2) : ℝ × ℝ))
      rw [ht] at this
      show (S04.prescribedTargetLaw 2 (total ((l / 2, l / 2) : ℝ × ℝ)) _).map Prod.fst = _
      rw [ht]; exact this
    rw [← e, lintegral_map hFm measurable_fst]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [parent_ae hAm hAF hA hz] with d hd
    exact (ite_eq_left hd.mem : (if ofStrip 2 d.1.1.1 ∈ A then (0 : ℝ≥0∞) else 1) = 0)
  have h := P231.ae_child_test ha hF hm hFm hFi (fun d => by show (if _ then _ else _) ≤ _; split_ifs <;> simp) h0
  filter_upwards [h] with w hw n x hx
  have h1 := hw n (S05.pinchChild 2 w.1 (gE w) x) (by
    show (rawCut 2 w.1 (gE w) n).map _ = _
    rw [hx]; rfl)
  have h2 : ofStrip 2 x.disk.1.1 ∈ A := by
    by_contra hc
    have : F (S05.pinchChild 2 w.1 (gE w) x).disk = 1 := ite_eq_right hc
    rw [this] at h1; exact one_ne_zero h1
  exact hAF _ h2

/-! ### Change of the sample space -/

theorem full_map {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {f : Ω → Y} {X : Y → CriticalBranch} (hf : AEMeasurable f μ)
    (hX : AEMeasurable X (μ.map f)) (h : FullMarkedLaw (μ.map f) X) : FullMarkedLaw μ fun ω => X (f ω) := by
  intro n pick hp hi F hF hFi hF1 A hA hj
  have hb : AEMeasurable (fun y => branchPath (X y)) (μ.map f) := measurable_branchPath.comp_aemeasurable hX
  have hq : ∀ i, Measurable fun v => pick v i := fun i => measurable_pi_iff.1 hp i
  have hN : NullMeasurableSet ((fun y => branchPath (X y)) ⁻¹' A) (μ.map f) := hb.nullMeasurable hA
  have hE : AEMeasurable (fun y => (X y).exploration) (μ.map f) := P231.measurable_explore.comp_aemeasurable hX
  have m1 : AEMeasurable (fun y => ∏ i, branchJumpPayload (X y) (pick (branchPath (X y)) i) (F i)) (μ.map f) := by
    refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
    have m3 : Measurable fun e : S05.E => ((e.lifetime, e.lengths) : CornerPath) := P231.measurable_parts.snd.snd.fst.prodMk P231.measurable_parts.snd.fst
    have m4 : Measurable fun e : S05.E => ((pick (e.lifetime, e.lengths) i).1, toBool (pick (e.lifetime, e.lengths) i).2) :=
      ((hq i).comp m3).fst.prodMk ((measurable_from_top (f := toBool)).comp ((hq i).comp m3).snd)
    exact (P104.measurable_payload m4 (hF i)).comp_aemeasurable hE
  have m2 : AEMeasurable (fun y => ∏ i, branchJumpKernel (X y) (pick (branchPath (X y)) i) (F i)) (μ.map f) := by
    refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
    have h1 : Measurable fun s : ℝ => ∫⁻ d, F i d ∂K 2 s := (Measure.measurable_lintegral (hF i)).comp (P101.measurable_K (Or.inr rfl))
    have h2 : Measurable fun v : CornerPath => |sideJump v (pick v i).2 (pick v i).1| := by
      have h3 : ∀ a, Measurable fun v : CornerPath => sideJump v a (pick v i).1 := fun a =>
        (P156.measurable_sideJump a).comp (measurable_id.prodMk (hq i).fst)
      have h4 : (fun v : CornerPath => sideJump v (pick v i).2 (pick v i).1) =
          fun v => if (pick v i).2 = .left then sideJump v .left (pick v i).1 else sideJump v .right (pick v i).1 := by
        funext v
        rcases h5 : (pick v i).2 with _ | _ <;> simp
      have h6 : Measurable fun v : CornerPath => sideJump v (pick v i).2 (pick v i).1 := by
        rw [h4]
        exact Measurable.ite ((hq i).snd (measurableSet_singleton _)) (h3 _) (h3 _)
      exact h6.abs
    exact (h1.comp h2).comp_aemeasurable hb
  have h3 := h n pick hp hi F hF hFi hF1 A hA hj
  rw [(P104.setLIntegral_map_ae hf hN m1).2, (P104.setLIntegral_map_ae hf hN m2).2] at h3
  exact h3

/-! ### Good samples -/

/-- Everything which is used of one sample with the split `z`. -/
structure Smp (z : ℝ × ℝ) (w : MarkedD × Fld dWin) : Prop where
  dok : DOK w.1
  fok : FOK (cF w)
  good : Good (cF w) w.1 (gE w)
  pok : POK z (branchPath (bR w))
  own : (bR w).exploration.lengths.val 0 = ownSplit w.1
  cuts : CutVal w.1 (gE w)

theorem Smp.gm {z : ℝ × ℝ} {w : MarkedD × Fld dWin} (S : Smp z w) : GoodMarks w.1.1.2 w.1.2 := S.dok.marks
theorem Smp.raw {z : ℝ × ℝ} {w : MarkedD × Fld dWin} (S : Smp z w) : RawOK (cF w) w.1 (gE w) := S.good.raw S.dok.fine

theorem Hyp.ae_smp (H : Hyp) {z : ℝ × ℝ} (T : Typ z) : ∀ᵐ w ∂sL z, Smp z w := by
  filter_upwards [H.ae_clk T.pos T.meas T.path T.matched, ae_fineCuts T.meas T.full T.matched, input_split T.pos 0, T.cuts] with w ⟨a, b, c, d, e⟩ f h k
  have T : IsTour (cF w) (gE w) := by rw [gE_crit b]; exact c.tour
  exact ⟨a, c, ⟨T, c.lps, d, f, e.recov, e.reg⟩, e, e.start.trans h.symm, k⟩

/-- **Typical splits**: a null set of ratios contains all splits which are not typical. -/
theorem Hyp.typ (H : Hyp) : ∃ B : Set ℝ, volume B = 0 ∧ ∀ u ∈ Ioo (0 : ℝ) 1, u ∉ B → ∀ s : ℝ, 0 < s → Typ (s * u, s * (1 - u)) := by
  have h1 := (H.path 1 one_pos).and ((H.marked 1 one_pos).and (H.sep 1 one_pos))
  have h2 := (ae_restrict_iff' measurableSet_Ioo).1 h1
  refine ⟨_, h2, fun u hu hn s hs => ?_⟩
  obtain ⟨⟨m, a, b⟩, c, k⟩ := not_not.1 hn hu
  have hz : ((1 * u, 1 * (1 - u)) : ℝ × ℝ) ∈ positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
  have T : Typ (1 * u, 1 * (1 - u)) := ⟨hz, m, a, b.mono fun w hw => hw.2.2.1, c, k⟩
  have T' := typ_scale H.sc (fun z hz => H.aem_old hz) (Real.toNNReal_pos.2 hs) T
    ((H.ae_clk T.pos T.meas T.path T.matched).mono fun w hw => ⟨hw.2.2.2.1.marks, hw.2.2.2.1.fin.fair, hw.2.2.2.1.key⟩)
  have e1 : P156.dz s.toNNReal (1 * u, 1 * (1 - u)) = (s * u, s * (1 - u)) := by
    unfold P156.dz; rw [Real.coe_toNNReal s hs.le]; simp
  rwa [e1] at T'

end CriticalFK.P766.J
