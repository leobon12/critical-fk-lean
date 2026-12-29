import CriticalFK.P466Piece
import CriticalFK.P466Local
import InteractingSLE.Spec.Sec7.LocalExtDGFF
import InteractingSLE.Spec.Sec2.T24BrFiltration

/-!
# The conditional law given the past satisfies `Fbd`

`Cfg`: a coupled path `X` of the field `h`, a determined marked local set `Λ` with marks `ℋ` and conditional mean `m`, and for almost every sample the
data `Gd` (chart `F` of a component, lift `Z` of the path after `T`). `Cfg.at_time`: the clauses of `Fbd` at one time, under the conditional
law given `ℋ`. `Cfg.fbd`: for almost every past the conditional law satisfies `Fbd`. `Cfg.graph`: so the lift is the graph path.
The pattern is `IGBlueprint.Lib.ExtYu.Arms.facts`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtYu
open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Coupling InteractingSLE.Sec7
open InteractingSLE.Sec7.PocketStopWallsFin
open IGBlueprint.Lib.N29_8Fin (Run runPath ck chr bR)
open InteractingSLE.MartChar.RealFlow
open QuantumZipper (fwdHull)
local notation "QH" => QuantumZipper.H

/-- The path, read from its driver. -/
def gam {Ω : Type} (X : Ω → Stage) (ω : Ω) (s : ℝ≥0) : ℂ :=
  LP.traceAt s (regDrv (fun t ω => (X ω).W t) (fun ω => (X ω).life) ω)

structure Cfg {Ω : Type} (ℋ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (w : Word) (𝓕 : Filtration ℝ≥0 mΩ) (X : Ω → Stage)
    (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField) (u : ℂ → ℝ) (Λ : Ω → Set ℂ) (m : Ω → ℂ → ℝ) (F : Ω → ℂ → ℂ) (T : Ω → ℝ≥0) (Z : Ω → ℝ → ℂ) : Prop where
  coup : SignedCoupling 4 w P 𝓕 X B h
  drv : RecordedDrive w X
  legal : w.legal
  flat : ∀ x ∉ forceJumpSet w.xL w.xR, forceBoundaryData 4 w.ρL w.ρR w.xL w.xR x = 0
  mean : IsBoundedHarmonicExtension (forceBoundaryData 4 w.ρL w.ρR w.xL w.xR) (forceJumpSet w.xL w.xR) u
  life : ∀ᵐ ω ∂P, (X ω).life = ⊤
  det : LP.IsFieldDeterminedHistory P (centredField h u) (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun i t ω => (X ω).toDrive.right w i t) fun ω => (X ω).life
  marked : MarkedSet ℋ P (centredField h u) Λ
  given : IsMeanGiven P (centredField h u) Λ u m
  cst : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P ℋ ω₀, F ω = F ω₀
  good : ∀ᵐ ω ∂P, Gd (Λ ω) (m ω) (F ω) (T ω) (Z ω) (X ω).W (X ω).η

namespace Cfg
variable {Ω : Type} {𝒢 ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {w : Word} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} {u : ℂ → ℝ} {Λ : Ω → Set ℂ} {m : Ω → ℂ → ℝ} {F : Ω → ℂ → ℂ} {T : Ω → ℝ≥0}
  {Z : Ω → ℝ → ℂ} (C : Cfg ℋ P w 𝓕 X B h u Λ m F T Z)
include C

theorem ae_reg : ∀ᵐ ω ∂P, regDrv (fun t ω => (X ω).W t) (fun ω => (X ω).life) ω = (X ω).W := by
  filter_upwards [C.life, C.good] with ω h1 h2
  exact regDrv_eq h2.hW h1

theorem ae_gam : ∀ᵐ ω ∂P, gam X ω = (X ω).η := by
  filter_upwards [C.life, C.good, C.ae_reg, C.coup.2.2] with ω h1 h2 h3 h4
  funext s
  rw [h1] at h4
  unfold gam; rw [h3]
  exact LP.traceAt_eq_of_isGeneratingTrace h4 h2.hW.continuousOn h2.hW0 ENNReal.coe_lt_top

theorem gam_adapted {s t : ℝ≥0} (hst : s ≤ t) : Measurable[driveInfo P w X C.drv t] fun ω => gam X ω s := by
  have h1 : ∀ r, Measurable[driveInfo P w X C.drv r] fun ω => regDrv (fun t ω => (X ω).W t) (fun ω => (X ω).life) ω r := fun r => by
    refine measurable_regDrv_driving C.drv ?_ r
    filter_upwards [C.life, C.good, C.ae_reg] with ω h1 h2 h3
    rw [h3]; funext t
    simp only [killedPath, h1, ENNReal.coe_lt_top, ite_true]
  exact ((InteractingSLE.Sec2.T24Bridge.measurable_traceAt_of_adapted (𝓕 := driveInfo P w X C.drv) (W := fun r ω => regDrv (fun t ω => (X ω).W t) (fun ω => (X ω).life) ω r)
    (t := s) fun r hr => (h1 r).mono ((driveInfo P w X C.drv).mono hr) le_rfl)).mono ((driveInfo P w X C.drv).mono hst) le_rfl

theorem gam_meas (s : ℝ≥0) : Measurable fun ω => gam X ω s := (C.gam_adapted (le_refl s)).mono ((driveInfo P w X C.drv).le s) le_rfl

theorem xs_adapted (t : ℚ) : Measurable[driveInfo P w X C.drv (t : ℝ).toNNReal] (xs (gam X) t) :=
  (@measurable_pi_iff Ω ℚ (fun _ => ℂ) (driveInfo P w X C.drv (t : ℝ).toNNReal) _ _).2 fun s => C.gam_adapted (Real.toNNReal_le_toNNReal (by exact_mod_cast min_le_right s t))

theorem shift (ω : Ω) (ψ : HTest) : h ω ψ = centredField h u ω ψ + ∫ z, u z * ψ z := by
  rw [centredField_apply h C.mean.1]; ring

/-- The kernel given the past and the driving history. -/
def Kt (t : ℚ) : Ω → Measure Ω := fun ω =>
  condExpKernel P (unionSigma ℋ P (centredField h u) C.drv Λ (t : ℝ).toNNReal) ω

/-- The conditional law given the past of the path, all marks and the germs near the union. -/
theorem law_aux {A : Ω → Set ℂ} {g₀ : Ω → HField} {s : ℝ≥0} {t : ℚ} (hs : s = (t : ℝ).toNNReal) (hAe : A =ᵐ[P] trk X s)
    (hle : driveInfo P w X C.drv s ⊔ ℋ ≤ 𝒢) (hL : CLaw 𝒢 P (centredField h u) (fun ω => A ω ∪ Λ ω) g₀) {g : Ω → HField}
    (hg : g = fun ω => g₀ ω + SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u) :
    Measurable g ∧ (∀ᵐ ω ∂P, ∀ ψ : HTest, tsupport ψ ⊆ F ω '' QH → ∫ ω', cis (h ω' ψ) ∂condExpKernel P 𝒢 ω =
      charGaussian (g ω ψ) (greenCov (F ω '' QH \ gam X ω '' Icc 0 s) ψ ψ)) ∧
    (∀ᵐ ω ∂P, HarmonicDist (g ω) (F ω '' QH \ gam X ω '' Icc 0 s)) ∧
    ∀ᵐ ω₀ ∂P, ∀ C', MeasurableSet[observed fun ω => (xs (gam X) t ω, g ω)] C' → ∀ f : Ω → ℂ, Measurable f → (∀ ω, ‖f ω‖ ≤ 1) →
      ∫ x in C', f x ∂(condExpKernel P ℋ ω₀) = ∫ x in C', (∫ y, f y ∂(condExpKernel P 𝒢 x)) ∂(condExpKernel P ℋ ω₀) := by
  have hhm : Measurable h := C.coup.2.1.2.1
  have hcm : Measurable (centredField h u) := measurable_centredField hhm u
  have hsm : ContinuousOn u QH := fun z hz => (C.mean.1 z hz).1.continuousAt.continuousWithinAt
  set Sm : HField := SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u with hSm
  have hSma : ∀ ψ : HTest, Sm ψ = ∫ z, u z * ψ z := fun ψ => smoothDist_apply_eq hsm ψ
  have hfull := ae_full_kernel hL.le hcm (A := fun ω => A ω ∪ Λ ω) (ae_of_all _ fun ω => (hL.reg ω).2) g₀ hL.law
  have hset : ∀ᵐ ω ∂P, QH \ (A ω ∪ Λ ω) = (QH \ Λ ω) \ gam X ω '' Icc 0 s := by
    filter_upwards [hAe, C.ae_gam] with ω h1 h2
    rw [h1, h2]; ext z
    simp only [trk, Stage.track, Set.mem_sdiff, mem_union, mem_inter_iff, not_or, not_and]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1 h.1⟩, fun h => ⟨h.1.1, fun _ => h.2, h.1.2⟩⟩
  have hP1 : ∀ᵐ ω ∂P, ∀ ψ : HTest, tsupport ψ ⊆ F ω '' QH → ∫ ω', cis (h ω' ψ) ∂condExpKernel P 𝒢 ω =
      charGaussian (g ω ψ) (greenCov (F ω '' QH \ gam X ω '' Icc 0 s) ψ ψ) := by
    filter_upwards [hfull, hset, C.good] with ω h1 h2 h3 ψ hψ
    obtain ⟨z₀, -, hc⟩ := h3.comp
    have h4 : greenCov ((QH \ Λ ω) \ gam X ω '' Icc 0 s) ψ ψ = greenCov (F ω '' QH \ gam X ω '' Icc 0 s) ψ ψ :=
      cov_piece (C.marked.reg ω).2 hc (h2 ▸ (hL.reg ω).2) hψ
    have h5 := h1 ψ
    have e : (fun ω' => cis (h ω' ψ)) = fun ω' => Complex.exp (Complex.I * ((Sm ψ : ℝ) : ℂ)) * Complex.exp (Complex.I * (centredField h u ω' ψ : ℂ)) := by
      funext ω'
      rw [cis_exp, C.shift, ← hSma, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, integral_const_mul, h5, h2]
    rw [show QuantumZipper.zeroGFFTestCov ((QH \ Λ ω) \ gam X ω '' Icc 0 s) ψ ψ = _ from h4]
    unfold charGaussian
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have e3 : g ω ψ = g₀ ω ψ + Sm ψ := by rw [hg]; rfl
    rw [e3]; push_cast; ring
  have hP2 : ∀ᵐ ω ∂P, HarmonicDist (g ω) (F ω '' QH \ gam X ω '' Icc 0 s) := by
    filter_upwards [hL.harm, hset, C.good] with ω h1 h2 h3
    obtain ⟨v, hv, hv'⟩ := h1
    have hsub : F ω '' QH \ gam X ω '' Icc 0 s ⊆ QH \ (A ω ∪ Λ ω) := by
      rw [h2]; exact sdiff_subset_sdiff_left h3.maps.image_subset
    refine ⟨fun z => v z + u z, fun z hz => (hv z (hsub hz)).add (C.mean.1 z (hsub hz).1), fun ψ hψ => ?_⟩
    have e3 : g ω ψ = g₀ ω ψ + Sm ψ := by rw [hg]; rfl
    rw [e3]
    rw [hv' ψ (hψ.trans hsub), hSma, ← integral_add (integrable_mul_testOn (fun z hz => (hv z hz).1.continuousAt.continuousWithinAt) ψ (hψ.trans hsub))
      (integrable_mul_testOn hsm ψ ψ.tsupport_subset)]
    congr 1; funext z; ring
  have hgG : Measurable[𝒢] g := by rw [hg]; exact (measurable_add_dist Sm).comp hL.mean
  have hxs : Measurable[𝒢] (xs (gam X) t) := by
    subst hs; exact (C.xs_adapted t).mono (le_sup_left.trans hle) le_rfl
  have hY1 : Measurable[𝒢] fun ω => (xs (gam X) t ω, g ω) := hxs.prodMk hgG
  exact ⟨hgG.mono hL.le le_rfl, hP1, hP2, ae_forall_setIntegral_kernel (P := P) (le_sup_right.trans hle) hL.le hY1⟩

/-- The same, without the record. -/
theorem law_ex {s : ℝ≥0} {t : ℚ} (hs : s = (t : ℝ).toNNReal) : ∃ (g : Ω → HField) (K' : Ω → Measure Ω), Measurable g ∧
      (∀ᵐ ω ∂P, ∀ ψ : HTest, tsupport ψ ⊆ F ω '' QH → ∫ ω', cis (h ω' ψ) ∂K' ω =
        charGaussian (g ω ψ) (greenCov (F ω '' QH \ gam X ω '' Icc 0 s) ψ ψ)) ∧
      (∀ᵐ ω ∂P, HarmonicDist (g ω) (F ω '' QH \ gam X ω '' Icc 0 s)) ∧
      ∀ᵐ ω₀ ∂P, ∀ C', MeasurableSet[observed fun ω => (xs (gam X) t ω, g ω)] C' → ∀ f : Ω → ℂ, Measurable f → (∀ ω, ‖f ω‖ ≤ 1) →
        ∫ x in C', f x ∂(condExpKernel P ℋ ω₀) = ∫ x in C', (∫ y, f y ∂K' x) ∂(condExpKernel P ℋ ω₀) := by
  obtain ⟨A, 𝒢, g₀, hAe, hle, hL⟩ := union_law C.coup (by norm_num) C.legal.1 C.drv C.mean C.life C.det C.marked s
  obtain ⟨q1, hP1, hP2, q2⟩ := C.law_aux (mΩ := mΩ) hs hAe hle hL rfl
  exact ⟨_, _, q1, hP1, hP2, q2⟩

/-- **The clauses at one time.** -/
theorem at_time (t : ℚ) : ∃ g : Ω → HField, Measurable g ∧ ∀ᵐ ω₀ ∂P,
    (∀ ψ : HTest, tsupport ψ ⊆ F ω₀ '' QH →
      condExp (observed fun ω => (xs (gam X) t ω, g ω)) (condExpKernel P ℋ ω₀) (fun ω => cis (h ω ψ)) =ᵐ[condExpKernel P ℋ ω₀] fun ω =>
        charGaussian (g ω ψ) (greenCov (F ω₀ '' QH \ gam X ω '' Icc 0 (t : ℝ).toNNReal) ψ ψ)) ∧
    (∀ᵐ ω ∂condExpKernel P ℋ ω₀, HarmonicDist (g ω) (F ω₀ '' QH \ gam X ω '' Icc 0 (t : ℝ).toNNReal)) ∧
    (∀ C', MeasurableSet[observed (xs (gam X) t)] C' → ∀ ψ : HTest,
      ∫ ω in C', cis (h ω ψ) ∂condExpKernel P ℋ ω₀ = ∫ ω in C', (∫ ω', cis (h ω' ψ) ∂C.Kt t ω) ∂condExpKernel P ℋ ω₀) ∧
    ∀ᵐ ω ∂condExpKernel P ℋ ω₀, (T ω : ℝ) < t → Z ω t ∈ QH → ∀ W, (runPath (Ioi (T ω : ℝ)) (Z ω)).driven W → ∀ φ : HTest,
      (runPath (Ioi (T ω : ℝ)) (Z ω)).survives φ (ck (Ioi (T ω : ℝ)) (Z ω) t).toNNReal →
        ∫ ω', cis (fl (F ω₀) (h ω') φ) ∂C.Kt t ω =
          chr (runPath (Ioi (T ω : ℝ)) (Z ω)) 4 w (bR 4 w) W φ (ck (Ioi (T ω : ℝ)) (Z ω) t).toNNReal := by
  set s : ℝ≥0 := (t : ℝ).toNNReal with hs
  have hO : IsOptionalHullCoupling 4 w.xL w.xR w.ρL w.ρR P 𝓕 (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
    (fun i t ω => (X ω).toDrive.right w i t) B (fun ω => (X ω).life) h := C.coup.2.1
  have hhm : Measurable h := hO.2.1
  have hℋ : ℋ ≤ mΩ := C.marked.le
  have hcism : ∀ ψ : HTest, Measurable fun ω => cis (h ω ψ) := fun ψ => N29_8Fin.cisf_meas hhm ψ
  have hcis1 : ∀ (ψ : HTest) ω, ‖cis (h ω ψ)‖ ≤ 1 := fun ψ ω => (N29_8Fin.norm_cis _).le
  obtain ⟨g, K', q1, hP1, hP2, q2⟩ := C.law_ex hs
  have hside := ae_char_of_sideLimits hO (by norm_num) C.mean C.drv C.life C.det C.marked C.given s
  have hP4 : ∀ᵐ ω ∂P, (T ω : ℝ) < t → Z ω t ∈ QH → ∀ W, (runPath (Ioi (T ω : ℝ)) (Z ω)).driven W → ∀ φ : HTest,
      (runPath (Ioi (T ω : ℝ)) (Z ω)).survives φ (ck (Ioi (T ω : ℝ)) (Z ω) t).toNNReal →
        ∫ ω', cis (fl (F ω) (h ω') φ) ∂C.Kt t ω =
          chr (runPath (Ioi (T ω : ℝ)) (Z ω)) 4 w (bR 4 w) W φ (ck (Ioi (T ω : ℝ)) (Z ω) t).toNNReal := by
    filter_upwards [hside.2, ae_regHull_eq hO C.life, C.good, hO.1.2.2.2.2, C.life] with ω h1 h2 h3 h4 h5 ht hZ W hW φ hφ
    have ht0 : (0 : ℝ) ≤ t := (T ω).2.trans ht.le
    have hst : (s : ℝ) = t := Real.coe_toNNReal _ ht0
    rw [h2 s] at h1
    rw [← hst] at ht hZ hφ ⊢
    exact h3.ker (W := fun t ω => (X ω).W t) (VL := fun i t ω => (X ω).toDrive.left w i t) (VR := fun i t ω => (X ω).toDrive.right w i t)
      C.legal.1 C.flat (by unfold forceJumpSet; exact Set.toFinite _) h1 (aL := fun i => -w.xL i) (aR := w.xR)
      (fun i => WangWu.vL_eq_neg_rightImg h4 h3.hW (by rw [h5]; exact ENNReal.coe_lt_top) i) (fun i => neg_nonneg.2 (C.legal.1.2.1 i))
      (fun j => WangWu.vR_eq_rightImg h4 h3.hW (by rw [h5]; exact ENNReal.coe_lt_top) j) C.legal.1.2.2.2 (by exact_mod_cast ht) hZ hW hφ
  have hY2 : Measurable[unionSigma ℋ P (centredField h u) C.drv Λ s] (xs (gam X) t) :=
    (C.xs_adapted t).mono (le_sup_left.trans le_sup_right) le_rfl
  refine ⟨g, q1, ?_⟩
  filter_upwards [C.cst, C.good, Aux122Disint.ae_ae_condExpKernel hℋ hP1, Aux122Disint.ae_ae_condExpKernel hℋ hP2,
    Aux122Disint.ae_ae_condExpKernel hℋ hP4, Aux122Disint.ae_ae_condExpKernel hℋ C.ae_gam, Aux122Disint.ae_ae_condExpKernel hℋ C.good,
    q2,
    ae_forall_setIntegral_kernel (P := P) (le_sup_right.trans le_sup_right) hside.1 hY2] with ω₀ k1 k2 k3 k4 k5 k6 k7 k8 k9
  have hD : IsOpen (F ω₀ '' QH) := by obtain ⟨z₀, -, hc⟩ := k2.comp; rw [hc]; exact (C.marked.reg ω₀).2.connectedComponentIn
  refine ⟨?_, ?_, fun C' hC' ψ => k9 C' hC' _ (hcism ψ) (hcis1 ψ), ?_⟩
  · refine law_in (K := K') hD k2.mapsH.image_subset C.gam_meas q1 hhm ?_ ?_ k8
    · filter_upwards [k6, k7] with ω h1 h2; rw [h1]; exact h2.hη
    · filter_upwards [k1, k3] with ω h1 h2; rw [h1] at h2; exact h2
  · filter_upwards [k1, k4] with ω h1 h2; rwa [h1] at h2
  · filter_upwards [k1, k5] with ω h1 h2; rwa [h1] at h2

/-- **For almost every past the conditional law satisfies `Fbd`.** -/
theorem fbd : ∃ (g : ℚ → Ω → HField), ∀ᵐ ω₀ ∂P, Fbd (condExpKernel P ℋ ω₀) (F ω₀) T (gam X) h Z g C.Kt 4 w := by
  choose g q1 q2 using fun t => C.at_time t
  have hℋ : ℋ ≤ mΩ := C.marked.le
  refine ⟨g, ?_⟩
  filter_upwards [ae_all_iff.2 q2, C.good, C.cst, Aux122Disint.ae_ae_condExpKernel hℋ C.good, Aux122Disint.ae_ae_condExpKernel hℋ C.ae_gam]
    with ω₀ k1 k2 k3 k4 k5
  exact
    { prob := inferInstance
      hd := k2.hFd
      hi := k2.hFi
      hm := k2.mapsH
      hb := k2.hb
      γm := C.gam_meas
      gm := q1
      run := k4.mono fun ω h => h.run
      cont := by filter_upwards [k4, k5] with ω h1 h2; rw [h2]; exact h1.hη
      old := by filter_upwards [k3, k4, k5] with ω h1 h2 h3; rw [h3, ← h1]; exact h2.old
      val := by filter_upwards [k3, k4, k5] with ω h1 h2 h3; rw [h3, ← h1]; exact h2.val
      law := fun t => (k1 t).1
      harm := fun t => (k1 t).2.1
      tow := fun t => (k1 t).2.2.1
      ker := fun t => (k1 t).2.2.2 }

/-- The conditional law of the field in the chart: the characteristic function. -/
theorem cf_chart : ∀ᵐ ω₀ ∂P, ∀ φ : HTest, ∫ ω, cis (fl (F ω₀) (h ω) φ) ∂condExpKernel P ℋ ω₀ =
    ((Real.exp (-(1 / 2) * greenCov QH φ φ) : ℝ) : ℂ) := by
  have hO := C.coup.2.1
  have hhm : Measurable h := hO.2.1
  have hcm : Measurable (centredField h u) := measurable_centredField hhm u
  have hh0 := isZeroBoundaryGFF_centredField hO C.mean
  have hℋ : ℋ ≤ mΩ := C.marked.le
  have hΛm : Measurable[mΩ, hittingSigma] Λ := C.marked.meas.mono hℋ le_rfl
  obtain ⟨gL, hgL, hgm⟩ := C.given
  have hgerm : germSigma Λ (centredField h u) ≤ mΩ := germSigma_le hΛm hh0.measurable
  have hle : germSigma Λ (centredField h u) ⊔ ℋ ≤ mΩ := sup_le hgerm hℋ
  have hfull := ae_full_kernel hle hcm (ae_of_all _ fun ω => (C.marked.reg ω).2) gL
    fun φ => Supp8.RelSafeS.ae_condExp_cexp_marked hh0 hΛm C.marked.reg hℋ C.marked.loc hgL φ
  have hsm : ContinuousOn u QH := fun z hz => (C.mean.1 z hz).1.continuousAt.continuousWithinAt
  have hin : ∀ᵐ ω ∂P, ∀ φ : HTest, ∫ ω', cis (fl (F ω) (h ω') φ) ∂condExpKernel P (germSigma Λ (centredField h u) ⊔ ℋ) ω =
      ((Real.exp (-(1 / 2) * greenCov QH φ φ) : ℝ) : ℂ) := by
    filter_upwards [hfull, hgm, C.good] with ω h1 h2 h3 φ
    obtain ⟨R, r1, r2, r3, r4⟩ := fl_rule h3.hFd h3.hFi h3.mapsH
    have hψ : tsupport (R φ) ⊆ F ω '' QH := (r2 φ).trans (image_mono φ.tsupport_subset)
    obtain ⟨z₀, -, hc⟩ := h3.comp
    have h4 : greenCov (QH \ Λ ω) (R φ) (R φ) = greenCov QH φ φ := by
      have e1 := cov_piece (A := ∅) (C.marked.reg ω).2 hc (by rw [sdiff_empty]; exact (C.marked.reg ω).2) hψ
      have e2 := green_chart h3.hFd h3.hFi isClosed_empty isClosed_empty (fun z _ => by simp) (r4 φ)
      rw [sdiff_empty, sdiff_empty] at e1
      rw [sdiff_empty, sdiff_empty] at e2
      exact e1.trans e2
    have hmc : ContinuousOn (m ω) (QH \ Λ ω) := fun z hz => (h2.1 z hz).1.continuousAt.continuousWithinAt
    have hsub : tsupport (R φ) ⊆ QH \ Λ ω := hψ.trans h3.maps.image_subset
    have h5 : gL ω (R φ) + ∫ z, u z * R φ z = 0 := by
      rw [h2.2 _ hsub]
      have e7 : ∫ z, m ω z * R φ z = 0 := (r3 (m ω) φ).trans (integral_eq_zero_of_ae (ae_of_all _ fun z => by
        by_cases hz : z ∈ QH
        · simp only [h3.mean z hz, zero_mul, Pi.zero_apply]
        · simp only [test_zero φ hz, mul_zero, Pi.zero_apply]))
      have e6 := integral_sub (integrable_mul_testOn hmc _ hsub) (integrable_mul_testOn hsm _ (R φ).tsupport_subset)
      have e8 : ∫ z, (m ω z - u z) * R φ z = (∫ z, m ω z * R φ z) - ∫ z, u z * R φ z := by
        refine Eq.trans ?_ e6
        congr 1; funext z; exact sub_mul _ _ _
      linarith
    have e : (fun ω' => cis (fl (F ω) (h ω') φ)) = fun ω' => Complex.exp (Complex.I * ((∫ z, u z * R φ z : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (centredField h u ω' (R φ) : ℂ)) := by
      funext ω'
      rw [cis_exp, r1, C.shift, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e, integral_const_mul, h1 (R φ), ← mul_assoc, ← Complex.exp_add]
    have e0 : Complex.I * ((∫ z, u z * R φ z : ℝ) : ℂ) + Complex.I * (gL ω (R φ) : ℂ) = Complex.I * ((gL ω (R φ) + ∫ z, u z * R φ z : ℝ) : ℂ) := by
      push_cast; ring
    rw [e0, h5, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show QuantumZipper.zeroGFFTestCov (QH \ Λ ω) (R φ) (R φ) = _ from h4]
  filter_upwards [C.cst, C.good, Aux122Disint.ae_ae_condExpKernel hℋ hin,
    ae_forall_setIntegral_kernel (P := P) (m := ℋ) le_sup_right hle (Y := fun _ : Ω => ()) measurable_const] with ω₀ k1 k2 k3 k4 φ
  obtain ⟨R, r1, -, -, -⟩ := fl_rule k2.hFd k2.hFi k2.mapsH
  have hm1 : Measurable fun ω => cis (fl (F ω₀) (h ω) φ) := by simp only [r1]; exact N29_8Fin.cisf_meas hhm (R φ)
  have h1 := k4 univ MeasurableSet.univ _ hm1 fun ω => (N29_8Fin.norm_cis _).le
  rw [setIntegral_univ, setIntegral_univ] at h1
  rw [h1]
  have h2 : ∀ᵐ ω ∂condExpKernel P ℋ ω₀, ∫ ω', cis (fl (F ω₀) (h ω') φ) ∂condExpKernel P (germSigma Λ (centredField h u) ⊔ ℋ) ω =
      ((Real.exp (-(1 / 2) * greenCov QH φ φ) : ℝ) : ℂ) := by
    filter_upwards [k1, k3] with ω h3 h4; rw [← h3]; exact h4 φ
  rw [integral_congr_ae h2, integral_const, probReal_univ, one_smul]

/-- **For almost every past the lift is the graph path of the field in the chart.** -/
theorem graph (hw0 : ∀ z ∈ QH, w.mean 4 z = 0) : ∀ᵐ ω₀ ∂P, GFF (condExpKernel P ℋ ω₀) (fun ω => fl (F ω₀) (h ω)) (w.mean 4) ∧
    ∀ᵐ ω ∂condExpKernel P ℋ ω₀, F ω = F ω₀ ∧
      N29_8Fin.hcurve (runPath (Ioi (T ω : ℝ)) (Z ω)) = graphPath 4 w (fl (F ω₀) (h ω)) := by
  obtain ⟨g, hg⟩ := C.fbd
  have hhm : Measurable h := C.coup.2.1.2.1
  have hh0 := isZeroBoundaryGFF_centredField C.coup.2.1 C.mean
  filter_upwards [hg, C.cf_chart, C.good, C.cst] with ω₀ k1 k2 k3 k4
  have hflm : Measurable fun ω => fl (F ω₀) (h ω) := by
    obtain ⟨R, r1, -, -, -⟩ := fl_rule k3.hFd k3.hFi k3.mapsH
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    simp only [r1]; exact (LQGMetric.measurable_distOn_apply (R φ)).comp hhm
  have hz : ∀ φ : HTest, ∫ z, w.mean 4 z * φ z = 0 := fun φ => integral_eq_zero_of_ae (ae_of_all _ fun z => by
    by_cases hz : z ∈ QH
    · simp only [hw0 z hz, zero_mul, Pi.zero_apply]
    · simp only [test_zero φ hz, mul_zero, Pi.zero_apply])
  have hG : GFF (condExpKernel P ℋ ω₀) (fun ω => fl (F ω₀) (h ω)) (w.mean 4) := by
    refine ⟨inferInstance, hflm, ?_⟩
    have := LocalExt.isZBGFFProcess_of_integral_cexp_eq (Q := condExpKernel P ℋ ω₀) hflm 0 (X' := centredField h u) 0 (P := P)
      (by simpa using hh0.process) fun φ => by
        have h1 := k2 φ
        have h2 := WangWu.integral_cexp_of_isZeroBoundaryGFF hh0 φ
        simp only [cis_exp] at h1
        simp only [ContinuousLinearMap.zero_apply, sub_zero]
        exact h1.trans h2.symm
    simp only [hz]
    simpa using this
  refine ⟨hG, ?_⟩
  filter_upwards [k1.graph C.legal (by norm_num) hG, k4] with ω h1 h2
  exact ⟨h2, h1⟩

end Cfg
end CriticalFK.P466
