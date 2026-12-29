import CriticalFK.P607HalfTest
import CriticalFK.P607Good
import CriticalFK.P607Mark

/-! P607: disintegration of area marks and the prescribed-root calculation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S41 S49
attribute [local irreducible] centered pointField halfTest halfAM goodSet fineSet goodBead
attribute [local irreducible] S04.diskField S04.diskState S04.diskHalfLaw S04.diskLaw S04.shapeLaw rootedTest

theorem halfTest_disk_integral {l : ℝ} (hl : 0 < l)
    {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) (b : ℝ) :
    ∫⁻ h, halfTest F b h ∂diskHalfLaw 2 l = ∫⁻ h, F (h,b) ∂discLaw 2 l := by
  rw [disc_integral hl hF b]
  have m1 : Measurable fun h : HField => halfTest F b h :=
    (measurable_halfTest hF).comp (measurable_id.prodMk measurable_const)
  have m2 : Measurable fun d : DiskState => rootedTest F b (d,-1) :=
    (measurable_rootedTest hF).comp
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have mhalf : Measurable (fun ω => chg 2 hWin Complex.log (S04.diskField 2 l ω)) :=
    P88.measurable_halfSample 2 l
  have mdisk : Measurable (fun ω => diskState 2 (S04.diskField 2 l ω)) :=
    (P101.measurable_state 2).comp (measurable_const.prodMk measurable_id)
  rw [diskHalfLaw, diskLaw, lintegral_map m1 mhalf, lintegral_map m2 mdisk]
  have he : shapeLaw 2 = stripNoiseLaw := by unfold shapeLaw; exact ite_eq_left rfl
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [P468.critical_disk_good_area l] with ω hω using by
    change halfTest F b (MoT.Anc6.ofStrip 2 (S04.diskField 2 l ω)) = _
    rw [← rootedTest_half hF b hω]
    change rootedTest F b (diskState 2 (MoT.Anc6.toStrip 2 (MoT.Anc6.ofStrip 2 (S04.diskField 2 l ω))), -1) = _
    rw [S06P9.toStrip_ofStrip]

theorem marked_integral {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (chg 2 pWin (rootH p.2) p.1.1, (sideLens 2 p.1.1).2) ∂markedLaw =
      ∫⁻ h, halfTest F (sideLens 2 h).2 h ∂D2 := by
  let M : MDuo → ℝ≥0∞ := fun p => F
    (centered 2 (chg 2 dWin uncayley p.1.1) (S04.cayley p.2) (-1), (sideLens 2 p.1.1).2)
  have mM : Measurable M :=
    hF.comp (((measurable_centered 2).comp
      (((measurable_chg 2 P88.conf_uncayley).comp measurable_fst.fst).prodMk
        ((P88.measurable_cayley.comp measurable_snd).prodMk measurable_const))).prodMk
      ((P281.measurable_sideLens 2).snd.comp measurable_fst.fst))
  have he : (fun p : MDuo => F (chg 2 pWin (rootH p.2) p.1.1, (sideLens 2 p.1.1).2))
      =ᵐ[markedLaw] M :=
    mark_in_half.mono fun p hp => by dsimp only [M]; rw [centered_half 2 _ hp]
  rw [lintegral_congr_ae he, markedLaw,
    Measure.lintegral_bind measurable_markKernel.aemeasurable mM.aemeasurable]
  have ei : (fun x : S44.Duo => ∫⁻ p, M p ∂(area 2 x.1).map (Prod.mk x))
      =ᵐ[S44.duoLaw] fun x => halfTest F (sideLens 2 x.1).2 x.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae P291.area_fin] with x hx
    rw [lintegral_map mM measurable_prodMk_left]
    letI hfin : IsFiniteMeasure (S01.criticalChaos x.1) :=
      ⟨by simpa only [P291.area_two] using hx.2⟩
    simp only [halfTest, halfAM, P91.finiteVersion_coe, P291.area_two]
    rfl
  rw [lintegral_congr_ae ei, S44.duoLaw]
  have mH : Measurable fun h : HField => halfTest F (sideLens 2 h).2 h :=
    (measurable_halfTest hF).comp (measurable_id.prodMk (P281.measurable_sideLens 2).snd)
  rw [lintegral_prod _ (show AEMeasurable (fun x : S44.Duo => halfTest F (sideLens 2 x.1).2 x.1) _ from
    (mH.comp measurable_fst).aemeasurable)]
  simp

theorem J_split {l : ℝ} (hl : 0 < l) (t : ℝ) :
    S05.J 2 (l*t,l*(1-t)) = prescribedTargetLaw 2 l t := by
  have he : l*t+l*(1-t) = l := by ring
  simp only [S05.J, S05.total, he]
  congr 1
  exact mul_div_cancel_left₀ t hl.ne'

theorem normalized_prescribed {l t : ℝ} (hl : 0 < l) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hg : ∀ᵐ d ∂prescribedTargetLaw 2 l t, markedField 2 d ∈ goodSet)
    {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) {L : Bead 2 → ℝ} (b : ℝ)
    (hL : ∀ᵐ d ∂prescribedTargetLaw 2 l t, L (Bead.of 2 (P281.mvD 2 d)) = b) :
    ∫⁻ d, halfTest F (L (Bead.of 2 (P281.mvD 2 d)))
      (P467.nrmB (Bead.of 2 (P281.mvD 2 d))) ∂prescribedTargetLaw 2 l t =
      ∫⁻ d, rootedTest F b d ∂S05.K 2 l := by
  have he : ∫⁻ d, halfTest F (L (Bead.of 2 (P281.mvD 2 d)))
      (P467.nrmB (Bead.of 2 (P281.mvD 2 d))) ∂prescribedTargetLaw 2 l t =
      ∫⁻ d, rootedTest F b (S44.rootedDisk (markedField 2 d) true)
        ∂prescribedTargetLaw 2 l t := by
    apply lintegral_congr_ae
    filter_upwards [hg, hL, P281.presc_marks P430.disk_limit (Or.inr rfl) hl ht] with d hd hb hm
    rw [hb, ← P281.marked_bead hm, P467.nrmB_of,
      halfTest_nrm hF b (goodSet_area hd) (goodSet_G0 hd), rootedTest_half hF b (goodSet_area hd)]
  rw [he, ← J_split hl t]
  have hp : (l*t,l*(1-t)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hl ht.1, mul_pos hl (sub_pos.2 ht.2)⟩
  have e := P468.critical_rooted_integral _ hp true
    ((measurable_rootedTest hF).comp (measurable_id.prodMk measurable_const))
    (rootedTest_invariant hF b)
  simpa only [Function.comp_apply, id_eq, show l*t+l*(1-t)=l by ring] using e

end CriticalFK.P607
#print axioms CriticalFK.P607.marked_integral
#print axioms CriticalFK.P607.normalized_prescribed
