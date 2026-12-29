import CriticalFK.P470Clock
import CriticalFK.P470Fine
import CriticalFK.P470Kern
import CriticalFK.P981Samples

/-! P1031: almost surely all disks cut off are fine, for every split and every constant (`P470.ae_fineCuts` on the law `cutLaw`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1031
open S07 S44 P933
open S05 (MarkedD Geometry rawCut K J RootInvariant total)
open F04 (positiveQuadrant)
open MoT.Anc6 (ofStrip)
open S04 (autMap)

theorem cutLaw_fineCuts {z : ℝ × ℝ} (ha : AEMeasurable (cutReadout 2) (S44.cutLaw z)) (hF : FullMarkedLaw (S44.cutLaw z) (cutReadout 2))
    (hm : ∀ᵐ p ∂S44.cutLaw z, MatchedJumps (cutReadout 2 p)) : ∀ᵐ p ∂S44.cutLaw z, P470.FineCuts p.1 p.2 := by
  obtain ⟨A, hAm, hAF, hAi, hA⟩ := P470.exists_fine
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
    have ht : ((l / 2, l / 2) : ℝ × ℝ).1 + ((l / 2, l / 2) : ℝ × ℝ).2 = l := add_halves l
    have e : (J 2 (l / 2, l / 2)).map Prod.fst = K 2 l := by rw [P474.marked_fst, ht]
    rw [← e, lintegral_map hFm measurable_fst]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [P470.parent_ae hAm hAF hA hz] with d hd
    exact (ite_eq_left hd.mem : (if ofStrip 2 d.1.1.1 ∈ A then (0 : ℝ≥0∞) else 1) = 0)
  have h := P231.ae_child_test ha hF hm hFm hFi (fun d => by show (if _ then _ else _) ≤ _; split_ifs <;> simp) h0
  filter_upwards [h] with p hp n x hx
  have h1 := hp n (S05.pinchChild 2 p.1 p.2 x) (by
    show (rawCut 2 p.1 p.2 n).map _ = _
    rw [hx]; rfl)
  have h2 : ofStrip 2 x.disk.1.1 ∈ A := by
    by_contra hc
    have : F (S05.pinchChild 2 p.1 p.2 x).disk = 1 := ite_eq_right hc
    rw [this] at h1; exact one_ne_zero h1
  exact hAF _ h2

/-- What is used of a sample: different marks, a fair geometry, fine cuts. -/
structure Ok (d : MarkedD) (g : Geometry) : Prop where
  marks : P112.Marks d
  fair : P100.Fair g
  cuts : P470.FineCuts d g

theorem signed_ok (htr : S44.Q13_transport) (h : S44.P5_3) {z : S05.Split} (hz : z ∈ positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, Ok w.1 (inputGeometry c w) := by
  obtain ⟨hr, hl, hg⟩ := P474.cuttingLaw h hz
  have H := cutLaw_fineCuts hr.1 hl.2.2.2.1 (hg.mono fun p hp => hp.2.2.2.2.1)
  rw [← (htr.2.2 z hz c).2] at H
  filter_upwards [P474.signed_good htr h hz c, ae_of_ae_map (htr.2.2 z hz c).1 H] with w a b
  exact ⟨a.1, a.2.1, b⟩

theorem redirect_ok (htr : S44.Q13_transport) (h : S44.P5_3) {z : S05.Split} (hz : z ∈ positiveQuadrant) (c : ℝ)
    (a : S07.Side) (u : ℝ) (hu : 0 < u) (huz : u < coordinate a z) :
    ∀ᵐ w ∂signedInputLaw z c, Ok (redirectDisk z a u w) (redirectGeometry z c a u w) := by
  have hv := sideLabel_mem hz hu huz
  have hs := add_pos hz.1 hz.2
  have H := signed_ok htr h (z := ((z.1 + z.2) * S44.sideLabel z a u, (z.1 + z.2) * (1 - S44.sideLabel z a u)))
    ⟨mul_pos hs hv.1, mul_pos hs (sub_pos.2 hv.2)⟩ c
  rw [← P474.remark_split hz c] at H
  exact ae_of_ae_map (P474.measurable_remark _).aemeasurable H

end CriticalFK.P1031
