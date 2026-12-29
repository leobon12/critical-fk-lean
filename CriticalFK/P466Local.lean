import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.ExtYuUnion
import InteractingSLE.Spec.Supplement.RelSafeS6

/-!
# The trace of a coupled path at a fixed time, together with a marked local set

`trace_local`: the trace up to the time `s` has a version which is a marked local set of the centred field, with the past of the driver as marks.
`union_local`: so has its union with a determined marked local set `Λ`. `union_law`: given the marks (and the germs) every test of the centred
field is Gaussian, with the covariance of the complement of the union.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N2_2Integrand IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.ExtYu
open InteractingSLE InteractingSLE.LocalSets InteractingSLE.Coupling InteractingSLE.WholeField

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
  {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} {u : ℂ → ℝ}

/-- The trace in the open half-plane up to the time `s`. -/
def trk (X : Ω → Stage) (s : ℝ≥0) (ω : Ω) : Set ℂ := IGBlueprint.H ∩ (X ω).track s

theorem trace_local (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered) (r : RecordedDrive w X)
    (hu : IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR w.xL w.xR) (forceJumpSet w.xL w.xR) u)
    (hl : ∀ᵐ ω ∂P, (X ω).life = ⊤) (s : ℝ≥0) :
    ∃ A : Ω → Set ℂ, Measurable[driveInfo P w X r s, hittingSigma] A ∧ A =ᵐ[P] trk X s ∧
      (∀ ω, A ω ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ A ω)) ∧
      IsHistoryAvoidanceLocal (driveInfo P w X r s) A (centredField h u) P := by
  have : IsProbabilityMeasure P := hC.1
  have hτ : IsStoppingTime (driveInfo P w X r) fun _ : Ω => ((s : ℝ≥0) : ℝ≥0∞) := isStoppingTime_const _ s
  have hτζ : ∀ᵐ ω ∂P, ((s : ℝ≥0) : ℝ≥0∞) < (X ω).life := hl.mono fun ω h => by rw [h]; exact ENNReal.coe_lt_top
  have hms : hτ.measurableSpace = driveInfo P w X r s := IsStoppingTime.measurableSpace_const _ s
  obtain ⟨A, hAm, hAK, hAc⟩ := exists_trace_version hC r hτ hτζ
  obtain ⟨M, hM, hmean, hcf⟩ := exists_master hC hq hw r hτ hτζ
  have hharm := ae_isHarmonicDistOn_master hC hq hw r hτ hτζ hmean
  have hle := stop_le hτ
  have hS := isHarmonicDistOn_smoothDist hu.1
  set S := SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens u with hSd
  have hcm := measurable_centredField hC.2.1.2.1 u
  have key := WFS.isHistoryAvoidanceLocal_of_retainedKernel (ℋ := hτ.measurableSpace) (h := centredField h u) (M := fun ω => M ω - S) (A := A)
    hle hcm hAm (Eventually.of_forall hAc) (by
      filter_upwards [hharm, hAK] with ω h1 h2
      have h3 : IsHarmonicDistOn (M ω) (QuantumZipper.H \ A ω) := by rw [h2]; exact h1
      exact IsHarmonicDistOn.sub' (hAc ω).2 h3 (IsHarmonicDistOn.mono hS sdiff_subset)) fun φ => by
    have e : (fun ω => Complex.exp (Complex.I * (centredField h u ω φ : ℂ))) =
        fun ω => Complex.exp (-(Complex.I * (S φ : ℂ))) * Complex.exp (Complex.I * (h ω φ : ℂ)) := by
      funext ω
      show Complex.exp (Complex.I * (((h ω - S) φ : ℝ) : ℂ)) = _
      rw [sub_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    have e2 : P[fun ω => Complex.exp (-(Complex.I * (S φ : ℂ))) * Complex.exp (Complex.I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
        fun ω => Complex.exp (-(Complex.I * (S φ : ℂ))) * P[fun ω => Complex.exp (Complex.I * (h ω φ : ℂ)) | hτ.measurableSpace] ω :=
      condExp_smul (𝕜 := ℂ) (Complex.exp (-(Complex.I * (S φ : ℂ)))) _ _
    rw [e]
    filter_upwards [e2, hcf φ, vcov_eq_greenCov hC hτζ φ φ, hAK] with ω h1 h2 h3 h4
    rw [h1, h2, h3]
    unfold rangeKerCF charGaussian
    rw [h4, sub_apply, ← Complex.exp_add]
    congr 1
    show _ + (_ - ((QuantumZipper.zeroGFFTestCov _ _ _ : ℝ) : ℂ) / 2) = _ - (((1 / 2 : ℝ) * QuantumZipper.zeroGFFTestCov _ _ _ : ℝ) : ℂ)
    push_cast; ring_nf; rfl
  rw [hms] at key hAm
  exact ⟨A, hAm, hAK, hAc, key⟩

/-- The law of all tests of `k` given a record `𝒢`: Gaussian with the mean `g ω`, harmonic off `C ω`, and the covariance of the complement
of `C ω`. -/
structure CLaw {Ω : Type} (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (k : Ω → HField) (C : Ω → Set ℂ)
    (g : Ω → HField) : Prop where
  le : 𝒢 ≤ mΩ
  reg : ∀ ω, C ω ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ C ω)
  meas : Measurable[𝒢, hittingSigma] C
  mean : Measurable[𝒢] g
  harm : ∀ᵐ ω ∂P, IsHarmonicDistOn (g ω) (QuantumZipper.H \ C ω)
  law : ∀ φ : HTest, ∀ᵐ ω ∂P, P[fun ω' => Complex.exp (Complex.I * (k ω' φ : ℂ)) | 𝒢] ω =
    Complex.exp (Complex.I * (g ω φ : ℂ)) *
      ((Real.exp (-(1 / 2) * QuantumZipper.zeroGFFTestCov (QuantumZipper.H \ C ω) φ φ) : ℝ) : ℂ)

/-- The law of the centred field given a determined marked local set. -/
theorem claw_of {Ω : Type} {ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : Ω → HField}
    (hh0 : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens k P) (hℋ : ℋ ≤ mΩ) {C : Ω → Set ℂ}
    (hBm : Measurable[ℋ, hittingSigma] C) (hreg : ∀ ω, C ω ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ C ω))
    (hloc : IsHistoryAvoidanceLocal ℋ C k P) : ∃ (𝒢 : MeasurableSpace Ω) (g : Ω → HField), ℋ ≤ 𝒢 ∧ @CLaw Ω 𝒢 mΩ P k C g := by
  have hBm' : Measurable[mΩ, hittingSigma] C := hBm.mono hℋ le_rfl
  have hBl : IsLocalSet C k P :=
    ((isLocalSet_tfae hh0 hBm' (Eventually.of_forall hreg)).out 1 4).1 hloc.isAvoidanceLocal
  obtain ⟨g, hg⟩ := IsLocalSet.exists_isLocalSetMean hh0 hBm' hBl
  have hgerm : germSigma C k ≤ mΩ := germSigma_le hBm' hh0.measurable
  exact ⟨germSigma C k ⊔ ℋ, g, le_sup_right, sup_le hgerm hℋ, hreg, hBm.mono le_sup_right le_rfl, hg.1.mono le_sup_left le_rfl, hg.2.1,
    fun φ => Supp8.RelSafeS.ae_condExp_cexp_marked hh0 hBm' hreg hℋ hloc hg φ⟩

/-- **The trace together with a determined marked local set.** -/
theorem union_law {Ω : Type} {ℋL : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} {u : ℂ → ℝ} {Λ : Ω → Set ℂ}
    (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ordered) (r : RecordedDrive w X)
    (hu : IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR w.xL w.xR) (forceJumpSet w.xL w.xR) u)
    (hl : ∀ᵐ ω ∂P, (X ω).life = ⊤)
    (hdet : LP.IsFieldDeterminedHistory P (centredField h u) (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun i t ω => (X ω).toDrive.right w i t) fun ω => (X ω).life)
    (hΛ : MarkedSet ℋL P (centredField h u) Λ) (s : ℝ≥0) :
    ∃ (A : Ω → Set ℂ) (𝒢 : MeasurableSpace Ω) (g : Ω → HField), A =ᵐ[P] trk X s ∧ driveInfo (mΩ := mΩ) P w X r s ⊔ ℋL ≤ 𝒢 ∧
      @CLaw Ω 𝒢 mΩ P (centredField h u) (fun ω => A ω ∪ Λ ω) g := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨A, hAm, hAK, hAc, hAl⟩ := trace_local hC hq hw r hu hl s
  have hh0 := isZeroBoundaryGFF_centredField hC.2.1 hu
  have hDle : driveInfo P w X r s ≤ mΩ := (driveInfo P w X r).le s
  have hloc : IsHistoryAvoidanceLocal (driveInfo P w X r s ⊔ ℋL) (fun ω => A ω ∪ Λ ω) (centredField h u) P :=
    Theorem14.WalkLaw.isHistoryAvoidanceLocal_union_of_det hh0.measurable
      (fun U hU => hAm (measurableSet_avoid U.isOpen hU)) (fun U hU => hΛ.meas (measurableSet_avoid U.isOpen hU))
      (Supp8.Q3Chain.drivingFiltration_le_aeSigma hdet r s) hΛ.det hAl hΛ.loc
  have hBm : Measurable[driveInfo P w X r s ⊔ ℋL, hittingSigma] fun ω => A ω ∪ Λ ω :=
    @measurable_union_hitting Ω (driveInfo P w X r s ⊔ ℋL) _ _ (hAm.mono le_sup_left le_rfl) (hΛ.meas.mono le_sup_right le_rfl)
  have hℋ : driveInfo P w X r s ⊔ ℋL ≤ mΩ := sup_le hDle hΛ.le
  have hreg : ∀ ω, (A ω ∪ Λ ω) ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ (A ω ∪ Λ ω)) := fun ω => by
    refine ⟨union_subset (hAc ω).1 (hΛ.reg ω).1, ?_⟩
    have e : QuantumZipper.H \ (A ω ∪ Λ ω) = (QuantumZipper.H \ A ω) ∩ (QuantumZipper.H \ Λ ω) := by
      ext z; simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]; tauto
    rw [e]
    exact (hAc ω).2.inter (hΛ.reg ω).2
  obtain ⟨𝒢, g, h1, h2⟩ := claw_of hh0 hℋ hBm hreg hloc
  exact ⟨A, 𝒢, g, hAK, h1, h2⟩

end CriticalFK.P466
