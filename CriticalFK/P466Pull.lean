import CriticalFK.P466Faces
import CriticalFK.P466Graph
import IGBlueprint.Lib.ExtYuCf
import IGBlueprint.Lib.N79_1RulWstDet

/-!
# The formula of the field given the union, read in the chart of a `Scn`

`Scn.char_fl`: the characteristic function of the field in the chart (as `Scene.char_transport` of `IGBlueprint.Lib.ExtYuPull`, for `κ = 4`,
where no argument term occurs). `Scn.char_run`: it is the character of the force mean of the path in the chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv logDerivFwd IsForwardSol chiC zeroGFFTestCov)
open LQGMetric (DistOn TestOn)
open scoped Real NNReal ENNReal

namespace CriticalFK.P466
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart.DomainMarkov InteractingSLE.Sec7
open InteractingSLE.Sec7.PocketTraversal IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtYu
open IGBlueprint.Lib.N29_4Fin (Kf)
open MartChar.RealFlow InteractingSLE.Ito
open IGBlueprint.Lib.N29_8Fin (chr bR)
open IGBlueprint.Lib.N79_1RulWst (Fv)
local notation "H" => QuantumZipper.H

namespace Scn
variable {W V : ℝ → ℝ} {s T : ℝ} {E E' Λ : Set ℂ} {F A : ℂ → ℂ} (S : Scn W s E V T E' Λ F A)
include S

/-- The field in the chart, tested against `ψ`. -/
theorem fl_apply (g : HField) (ψ : HTest) : fl F g ψ = g (Chart.pushTest S.isConformal_read ψ) := by
  have hc := S.isConformal_read
  have hd0 : ∀ z ∈ points hWin, deriv F z ≠ 0 := fun z hz h0 => by
    have := S.log.2 z hz; rw [h0] at this; exact Complex.exp_ne_zero _ this
  have hpush : ∀ φ : HTest, tsupport (Chart.pushTest hc φ) ⊆ F '' points hWin := fun φ => by
    have h1 := Chart.tsupport_pushTest_subset hc φ
    rw [hc.coe_dom] at h1
    exact h1
  have hval : ∀ (φ : HTest), ∀ z ∈ points hWin, Chart.pushTest hc φ (F z) * ‖deriv F z‖ ^ 2 = φ z := by
    intro φ z hz
    have hfz : F z ∈ (readChart F A).dom := hc.inv_mem_dom hz
    rw [Chart.pushTest_apply_of_mem hc φ hfz]
    have e1 : (readChart F A).1 (F z) = z := hc.2.2 z hz
    have e2 : deriv (readChart F A).1 (F z) = (deriv F z)⁻¹ :=
      (SmallGammaGeodesics.CC.hasDerivAt_leftInv QuantumZipper.isOpen_H S.hFd S.injH (fun w hw => S.inv_F hw)
        ⟨z, hz, rfl⟩).deriv.trans (by rw [S.inv_F hz])
    rw [e1, e2, norm_inv]
    have hn : ‖deriv F z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
    field_simp
  obtain ⟨P, hP1, hP2, -, hP4⟩ := fl_rule S.hFd S.hFi (fun z hz => (S.mapsTo hz).1)
  rw [hP1]
  congr 1
  exact N9_5.push_unique (f := F) hd0 ψ ((hP2 ψ).trans (image_mono ψ.tsupport_subset)) (hpush ψ) (hP4 ψ).2 (hval ψ)

/-- **The characteristic function in the chart.** -/
theorem char_fl {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {h : Ω → HField} {G : ℂ → ℝ} (hG : ContinuousOn G H)
    (hcf : ∀ φ : HTest, tsupport φ ⊆ ((readChart F A).loewner V T).dom →
      ∫ ω', Complex.exp (Complex.I * (h ω' φ : ℂ)) ∂μ =
        Complex.exp (Complex.I * ((∫ z, (G (((readChart F A).loewner V T).1 z) -
          chiC 4 * ((readChart F A).loewner V T).2.2 z) * φ z : ℝ) : ℂ)) *
          ((Real.exp (-(1 / 2) * zeroGFFTestCov ((readChart F A).loewner V T).dom φ φ) : ℝ) : ℂ))
    {ψ : HTest} (hψ : Disjoint (tsupport ψ) (fwdHull V T)) :
    ∫ ω', Complex.exp (Complex.I * (fl F (h ω') ψ : ℂ)) ∂μ =
      Complex.exp (Complex.I * ((∫ z, couplingMean 4 V T G z * ψ z : ℝ) : ℂ) - ((loewnerGreenEnergy V T ψ : ℝ) : ℂ) / 2) := by
  have hχ : chiC 4 = 0 := WangWu.chiC_four
  have hc := S.isConformal_read
  have hψH : tsupport ψ ⊆ H := ψ.tsupport_subset
  have hψK : tsupport ψ ⊆ H \ fwdHull V T := fun z hz => ⟨hψH hz, Set.disjoint_left.1 hψ hz⟩
  have hU := QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.hV S.hT
  have hsupp : tsupport (Chart.pushTest hc ψ) ⊆ (((readChart F A).loewner V T).dom : Set ℂ) := by
    rw [S.dom_chart]
    exact InteractingSLE.Chart.IsConformal.tsupport_pushTest_subset_image (O := ⟨_, hU⟩) hc sdiff_subset ψ hψK
  have hcov : zeroGFFTestCov (((readChart F A).loewner V T).dom : Set ℂ) (Chart.pushTest hc ψ) (Chart.pushTest hc ψ) =
      loewnerGreenEnergy V T ψ := by
    rw [S.dom_chart, InteractingSLE.Coupling.loewnerGreenEnergy_eq_zeroGFFTestCov S.hV S.hV0 S.hT ψ hψ]
    exact Restart.DomainMarkov.Mean.zeroGFFTestCov_pushTest_of_subset hc hU sdiff_subset hψK
  simp_rw [S.fl_apply]
  rw [hcf _ hsupp, hcov, Chart.integral_mul_pushTest hc ψ]
  have e2 : ∫ w, (G (((readChart F A).loewner V T).1 ((readChart F A).2.1 w)) -
      chiC 4 * ((readChart F A).loewner V T).2.2 ((readChart F A).2.1 w)) * ψ w = ∫ z, couplingMean 4 V T G z * ψ z := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ H
    · simp only [Chart.loewner, readChart, couplingMean, hχ, zero_mul]; rw [S.inv_F hw]
    · simp only; rw [image_eq_zero_of_notMem_tsupport fun h => hw (hψH h)]; ring
  rw [e2, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

end Scn

/-- **The formula in the chart**: the law with boundary data of the coupling on the hull and `0` on `Λ` is, in the chart, the character of
the force mean of the path `a`, whose driver up to the time `c` is `v`. -/
theorem Scn.char_run {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → HField} {w : Word} (hw : w.ordered)
    {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {s : ℝ≥0} {ω : Ω} {v : ℝ≥0 → ℝ} {a : HalfPath} {c t : ℝ≥0} (hv : Fv a c v) (ht : t ≤ c) {E E' Λ K : Set ℂ} {F A : ℂ → ℂ}
    (S : Scn (fun t => W t.toNNReal ω) s E (rpath v) (a.cap t) E' Λ F A)
    (hK : K = fwdHull (fun t => W t.toNNReal ω) s) {m : ℂ → ℝ} (hchar : CharAt 4 ρL ρR W VL VR h s ω K Λ m μ)
    {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hVL : ∀ i, VL i s ω = -rightImg (fun t => -W t.toNNReal ω) (aL i) s) (haL : ∀ i, 0 ≤ aL i)
    (hVR : ∀ j, VR j s ω = rightImg (fun t => W t.toNNReal ω) (aR j) s) (haR : ∀ j, 0 ≤ aR j)
    {J₀ : Set ℝ} (hJ₀ : J₀.Finite) (hJy : forceJumpSet w.xL w.xR ⊆ J₀)
    (hm : ∀ x ∉ J₀, Tendsto (fun z => m (F z)) (𝓝[H] (x : ℂ)) (𝓝 (forceBoundaryData 4 w.ρL w.ρR w.xL w.xR x)))
    {ψ : HTest} (hψ : a.survives ψ t) :
    ∫ ω', Complex.exp (Complex.I * (fl F (h ω') ψ : ℂ)) ∂μ = chr a 4 w (bR 4 w) (fun r => v (a.cap r)) ψ t := by
  subst hK
  obtain ⟨n, J, hJf, hJs, hJ⟩ := S.faces (ρL := ρL) (ρR := ρR) (pL := w.ρL) (pR := w.ρR) hVL haL hVR haR hw.2.1 hw.2.2.2 hJ₀ hJy hm
  have S' := S.shift n
  set V : ℝ≥0 → Unit → ℝ := fun u _ => v u with hV
  have hVc : ∀ ω, Continuous fun u => V u ω := fun _ => hv.cont
  set G : ℂ → ℝ := bheProc 4 w.ρL w.ρR V (geomLW V fun _ => w.xL) (geomRW V fun _ => w.xR) () (a.cap t) with hG
  have hGe := isBoundedHarmonicExtension_bheProc (κ := 4) (ρL := w.ρL) (ρR := w.ρR) (W := V)
    (VL := geomLW V fun _ => w.xL) (VR := geomRW V fun _ => w.xR) () (a.cap t)
  have hGc : ContinuousOn G H := fun z hz => (hGe.1 z hz).1.continuousAt.continuousWithinAt
  have hGJ : IsBoundedHarmonicExtension (forceBoundaryData 4 w.ρL w.ρR
      (fun i => -rightImg (fun t => -rpath v t) (-w.xL i) (a.cap t) - rpath v (a.cap t))
      (fun j => rightImg (rpath v) (w.xR j) (a.cap t) - rpath v (a.cap t))) J G := by
    have e1 : rpath v (a.cap t : ℝ) = V (a.cap t) () := by simp [rpath, hV]
    rw [e1]
    rw [e1] at hJs
    exact ⟨hGe.1, hGe.2.1, fun x hx => hGe.2.2 x fun h => hx (hJs h)⟩
  have hdis : Disjoint (tsupport ψ) (fwdHull (rpath v) (a.cap t)) := by
    rw [← hv.hull t ht]
    have h1 : tsupport ψ ⊆ a.exterior t := hψ
    rw [N29_4Fin.ext_eq hv.val] at h1
    exact disjoint_left.2 fun z hz hk => (h1 hz).2 hk
  have key := S'.char_fl (μ := μ) (h := h) hGc
    (hchar _ _ _ _ _ S'.isConformal_chart (by rw [S'.dom_chart]; exact S.image_eq_component) S'.isDerivLog_chart
      (fun z _ => Scn.lift_chart z) hJf hGJ hJ) hdis
  rw [key]
  have h2 := N29_8Fin.chr_cf (q := 4) (w := w) (ψ := ψ) (hv.drv ht) hψ (hv.left (Q := V) (ω := ()) hw ht) (hv.right (Q := V) (ω := ()) hw ht)
    (fun i => geomLW_le hVc (fun _ => w.xL) () _ i) (fun i => le_geomRW hVc (fun _ => w.xR) () _ i) hGe
  rw [h2]
  congr 1
  push_cast
  ring

end CriticalFK.P466
