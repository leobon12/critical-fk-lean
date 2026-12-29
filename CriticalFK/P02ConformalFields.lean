import CriticalFK.P02ACBridge
import CriticalFK.P03ChartMeasurable
import CriticalFK.S01StatementsTransfer
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N22_1FinFlat
import CriticalFK.P53ConformalClass

/-! Bridges between the distributional coordinate conventions, and preservation
of the local law class. Preservation of local laws is supplied by the proved P53 transfer results. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance
open scoped ENNReal
namespace CriticalFK.P02

variable {U V : Window} {φ : ℂ → ℂ}

theorem confPullbackField_eq_chg (hφ : IsConformalBijection φ U V) (h : Fld V) :
    confPullbackField 2 hφ h = MoT.chg 2 U φ h := by
  rw [P03.confPullbackField_eq_pullAdd]
  congr 2
  funext z
  norm_num [MoT.corr, MoT.Q, QuantumZipper.Qc]

theorem confPullbackField_shift (Q : ℝ) (hφ : IsConformalBijection φ U V)
    (h : Fld V) (c : ℝ) :
    confPullbackField Q hφ (shift h c) = shift (confPullbackField Q hφ h) c := by
  simp only [P03.confPullbackField_eq_pullAdd]
  apply IGBlueprint.Lib.N21_2.pullAdd_shift_window hφ.1 hφ.2.injOn hφ.2.mapsTo
  refine continuousOn_const.mul (((hφ.1.deriv U.isOpen).continuousOn.norm).log ?_)
  exact fun z hz => norm_ne_zero_iff.mpr
    (QuantumZipper.CA.deriv_ne_zero_of_injOn U.isOpen hφ.1 hφ.2.injOn hz)

theorem locallyAC_conformal
    (hφ : IsConformalBijection φ U V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld V) (hac : LocallyAC V P h) :
    LocallyAC U P (fun ω => confPullbackField 2 hφ (h ω)) := by
  have hm := MoT.measurable_chg 2 (show MoT.ConfOnto φ U V from hφ).conf
  have hl := P53.localAC_chg ((LocalACBridge_of P V h hac.1).mpr hac)
    (show MoT.ConfOnto φ U V from hφ) 2
  have he : (fun ω => confPullbackField 2 hφ (h ω)) = MoT.chg 2 U φ ∘ h := by
    funext ω
    exact confPullbackField_eq_chg hφ _
  rw [he]
  apply (LocalACBridge_of P U _ (hm.comp hac.1)).mp
  simpa only [Measure.map_map hm hac.1] using hl

theorem locallyAC_comp {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (π : Ω' → Ω)
    (hπ : MeasurePreserving π P' P) (U : Window)
    (h : Ω → Fld U) (hac : LocallyAC U P h) : LocallyAC U P' (h ∘ π) := by
  refine ⟨hac.1.comp hπ.measurable, fun z hz => ?_⟩
  obtain ⟨r, hr, hsub, μ, hμp, hμ, hAC⟩ := hac.2 z hz
  refine ⟨r, hr, hsub, μ, hμp, hμ, ?_⟩
  have hm : Measurable (fun ω => moduloConstants (disk z r)
      (restrictField (disk z r) (h ω))) :=
    measurable_moduloConstants.comp
      ((IGBlueprint.Lib.N2_3R.measurable_restrictField
        (Metric.ball_subset_closedBall.trans hsub)).comp hac.1)
  simpa only [← hπ.map_eq, Measure.map_map hm hπ.measurable, Function.comp_def] using hAC

theorem locallyAC_wholePlane {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → LQGMetric.DistC) (hg : LQGMetric.IsWholePlaneGFF g P) (U : Window) :
    LocallyAC U P (fun ω => LQGMetric.restrictTo U (g ω)) := by
  refine ⟨(LQGMetric.measurable_restrictTo U).comp hg.1, fun z hz => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen z hz
  have hsub : Metric.closedBall z (r / 2) ⊆ (U : Set ℂ) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hBU : disk z (r / 2) ≤ U := Metric.ball_subset_closedBall.trans hsub
  let μ := P.map g
  have hμ : LQGMetric.IsWholePlaneGFF id μ := by
    exact IGBlueprint.Lib.N22_1Fin.isWholePlaneGFF_map hg
  refine ⟨r / 2, by positivity, hsub, μ,
    (by exact MeasureTheory.Measure.isProbabilityMeasure_map_iff hg.1.aemeasurable |>.mpr inferInstance), hμ, ?_⟩
  have he (η : LQGMetric.DistC) : restrictField (disk z (r / 2))
      (LQGMetric.restrictTo U η) = LQGMetric.restrictTo (disk z (r / 2)) η := by
    rw [← restrictField_eq_restrictTo, ← restrictField_eq_restrictTo,
      restrictField_restrict hBU (show U ≤ ⊤ from le_top), restrictField_eq_restrictTo]
  simp only [he]
  dsimp [μ]
  have hm := Measure.map_map (μ := P)
    (measurable_moduloConstants.comp (LQGMetric.measurable_restrictTo (disk z (r / 2)))) hg.1
  simp only [Function.comp_def] at hm
  rw [hm]

end CriticalFK.P02
