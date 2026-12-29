import NonposCharge.Proofs.S14StrLoc
import NonposCharge.Proofs.S02IndScale
import GeodesicThickness.StatementCheckCanonical
import SubcriticalLimit.StatementCheckMetric

/-! Dimension-two adapters for the noise realization and metric locality.
These extend the dimensional wrappers in NonposCharge; the underlying field
normalization and locality arguments only need `2 ≤ d`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric NonposCharge
open NonposCharge.Proofs
open scoped NNReal ENNReal Pointwise
namespace CriticalFK.P01.Field
variable {d : ℕ}

theorem normalized_setup [NeZero d] (hd : 2 ≤ d) {K : NoiseKernel d}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    IsNormalizedLGF S.h P := by
  rw [S.h_eq_spherePinnedField]
  have hs := S.isPrePinned.isWholeSpaceLGF S.whiteNoise
  exact hs.isNormalizedLGF_normalize (by omega)
    (hs.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0)

theorem exists_normalized (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → Distribution d} (hη : IsLGFPlusCont η P) :
    ∃ (h' : Ω → Distribution d) (f : Ω → C(Space d, ℝ)), IsNormalizedLGF h' P ∧ Measurable f ∧
      ∀ ω, η ω = addFun (h' ω) (f ω) := by
  obtain ⟨-, f, hf, hk⟩ := hη
  have hn := hk.isNormalizedLGF_normalize (by omega)
    (hk.ae_exists_tendsto_sphereAvgSeq (by omega) zero_lt_one 0)
  have hm : Measurable fun ω => sphereAvg (η ω - ofCont (f ω)) 1 0 :=
    (measurable_sphereAvg_left 1 0).comp hk.measurable
  refine ⟨_, fun ω => f ω + ContinuousMap.const (Space d) (sphereAvg (η ω - ofCont (f ω)) 1 0), hn,
    ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 hf) x).add hm, fun ω => ?_⟩
  change η ω = η ω - ofCont (f ω) + ofCont (ContinuousMap.const (Space d) (-_)) + ofCont (f ω + _)
  rw [add_assoc, ← ofCont_add]
  have he : ∀ c : ℝ, ContinuousMap.const (Space d) (-c) + (f ω + ContinuousMap.const (Space d) c) = f ω := fun c => by
    ext x; simp
  rw [he, sub_add_cancel]

theorem isLGFPlusCont_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d) {K : NoiseKernel d} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} (S : Setup K P₀) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (η : Ω → Distribution d) :
    IsLGFPlusCont η P ↔ ∃ (h' : Ω → Distribution d) (f : Ω → C(Space d, ℝ)), Measurable h' ∧
      P.map h' = P₀.map S.h ∧ Measurable f ∧ ∀ ω, η ω = addFun (h' ω) (f ω) := by
  have := S.isProbabilityMeasure
  have hS := normalized_setup hd S
  constructor
  · intro hη
    obtain ⟨h', f, hn, hf, he⟩ := exists_normalized hd hη
    refine ⟨h', f, hn.1.measurable, ?_, hf, he⟩
    rw [SubcriticalLimit.ST.map_eq_normLGFLaw hd hn, SubcriticalLimit.ST.map_eq_normLGFLaw hd hS]
  · rintro ⟨h', f, hh', hlaw, hf, he⟩
    obtain rfl : η = fun ω => addFun (h' ω) (f ω) := funext he
    have hn : IsNormalizedLGF h' P := l8_isNormalizedLGF_of_map_eq hh' hS hlaw
    refine ⟨hh'.add (Measurable.ofCont hf), f, hf, ?_⟩
    simpa only [addFun, add_sub_cancel_right] using hn.1


variable [NeZero d]
section Inputs

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_{0,∞} = h - G` is an admissible input. -/
theorem isLGFPlusCont_Hfine (hd : 2 ≤ d) (S : Setup K P) : IsLGFPlusCont S.Hfine P := by
  have := S.isProbabilityMeasure
  have hc : Measurable S.sphereConst := (measurable_sphereAvg_left 1 0).comp (S.fine.measurable.add (Measurable.ofCont S.measurable_g))
  have hG : Measurable S.G := ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 S.measurable_g) x).sub hc
  refine ⟨S.fine.measurable, fun ω => -S.G ω, ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 hG) x).neg, ?_⟩
  have h := (normalized_setup hd S).1
  have he : (fun ω => S.Hfine ω - ofCont (-S.G ω)) = S.h := funext fun ω => by
    have h1 : ofCont (S.G ω) + ofCont (-S.G ω) = 0 := by rw [← ofCont_add, add_neg_cancel, ofCont_zero]
    change _ = S.Hfine ω + ofCont (S.G ω)
    rw [eq_neg_of_add_eq_zero_left h1, sub_eq_add_neg]
  rw [he]; exact h

theorem isLGFPlusCont_fineBelow (hd : 2 ≤ d) (S : Setup K P) (s : ℝ≥0) :
    IsLGFPlusCont (fun ω => fineBelow (S.Hfine ω) (S.sharp s ω)) P := by
  simp only [fineBelow_eq_addFun]
  exact (isLGFPlusCont_Hfine hd S).addFun (g := fun ω => -S.sharp s ω) (ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp s)) x).neg)

/-- An admissible input for the law of `T`, evaluated at `T`, is an admissible input. -/
theorem isLGFPlusCont_comp (hd : 2 ≤ d) (S : Setup K P) {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {Q : Measure Ω₁}
    [IsProbabilityMeasure Q] {T : Ω₁ → Ω₂} (hT : Measurable T) {η : Ω₂ → Distribution d} (hη : IsLGFPlusCont η (Q.map T)) :
    IsLGFPlusCont (fun x => η (T x)) Q := by
  have : IsProbabilityMeasure (Q.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  obtain ⟨h', f, hh, hlaw, hf, he⟩ := (isLGFPlusCont_iff hd S η).1 hη
  refine (isLGFPlusCont_iff hd S _).2 ⟨fun x => h' (T x), fun x => f (T x), hh.comp hT, ?_, hf.comp hT, fun x => he (T x)⟩
  rw [← hlaw, Measure.map_map hh hT]; rfl

/-- The fair mixture of two inputs. -/
theorem isLGFPlusCont_mix (hd : 2 ≤ d) (S : Setup K P) {Ω₁ : Type*} [MeasurableSpace Ω₁] {Q : Measure Ω₁}
    [IsProbabilityMeasure Q] {η₁ η₂ : Ω₁ → Distribution d} (h₁ : IsLGFPlusCont η₁ Q) (h₂ : IsLGFPlusCont η₂ Q) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Q.map (fun x => (x, true)) + Q.map fun x => (x, false))) ∧
    IsLGFPlusCont (fun p : Ω₁ × Bool => cond p.2 (η₁ p.1) (η₂ p.1))
      ((2⁻¹ : ℝ≥0∞) • (Q.map (fun x => (x, true)) + Q.map fun x => (x, false))) := by
  have m1 : Measurable fun x : Ω₁ => (x, true) := by fun_prop
  have m2 : Measurable fun x : Ω₁ => (x, false) := by fun_prop
  have hP : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Q.map (fun x => (x, true)) + Q.map fun x => (x, false))) := ⟨by
    rw [Measure.smul_apply, Measure.add_apply, Measure.map_apply m1 .univ, Measure.map_apply m2 .univ]
    simp only [preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  refine ⟨hP, ?_⟩
  obtain ⟨g₁, f₁, hg₁, hl₁, hf₁, he₁⟩ := (isLGFPlusCont_iff hd S η₁).1 h₁
  obtain ⟨g₂, f₂, hg₂, hl₂, hf₂, he₂⟩ := (isLGFPlusCont_iff hd S η₂).1 h₂
  have mc : ∀ {E : Type _} [MeasurableSpace E] {a b : Ω₁ → E}, Measurable a → Measurable b →
      Measurable fun p : Ω₁ × Bool => cond p.2 (a p.1) (b p.1) := fun {E _ a b} ha hb =>
    measurable_from_prod_countable_left fun i => by cases i; exacts [hb, ha]
  refine (isLGFPlusCont_iff hd S _).2 ⟨fun p => cond p.2 (g₁ p.1) (g₂ p.1), fun p => cond p.2 (f₁ p.1) (f₂ p.1), mc hg₁ hg₂, ?_,
    mc hf₁ hf₂, ?_⟩
  · rw [Measure.map_smul (hf := (mc hg₁ hg₂).aemeasurable), Measure.map_add _ _ (mc hg₁ hg₂), Measure.map_map (mc hg₁ hg₂) m1, Measure.map_map (mc hg₁ hg₂) m2]
    change (2⁻¹ : ℝ≥0∞) • (Q.map g₁ + Q.map g₂) = _
    rw [hl₁, hl₂, ← two_smul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
  · rintro ⟨x, i⟩
    cases i
    exacts [he₂ x, he₁ x]

end Inputs

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
theorem noise_scaling (hd : 2 ≤ d) (S : Setup K P) (c : ℝ) (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsWhiteNoise P (fun v => S.W (noiseSim c z O v)) ∧
    (∀ {s t : ℝ}, s < t →
      HigherDimLFPP.IsBandVersion P (fun v => S.W (noiseSim c z O v)) K.1 ((2 : ℝ) ^ (-(t - c)))
        ((2 : ℝ) ^ (-(s - c))) (fun x => S.H s t (z + (2 : ℝ) ^ (-c) • O x))) ∧
    P.map (fun ω (p : {p : ℝ × ℝ // p.1 < p.2}) x => S.H p.1.1 p.1.2 (z + (2 : ℝ) ^ (-c) • O x) ω) =
      P.map (fun ω (p : {p : ℝ × ℝ // p.1 < p.2}) x => S.H (p.1.1 - c) (p.1.2 - c) x ω) ∧
    (0 ≤ c → ∀ F : Ω → Distribution d,
      IsFineVersion P (fun v => S.W (noiseSim c z O v)) K ⟨1, zero_lt_one⟩ F →
        ∀ᵐ ω ∂P, ∀ φ : Test d,
          F ω φ = affineComp ((2 : ℝ) ^ (-c)) z (fineBelow (S.Hfine ω) (S.sharp c.toNNReal ω)) (testOrth O φ)) := by
  have hW' : IsWhiteNoise P (fun v => S.W (noiseSim c z O v)) :=
    S.whiteNoise.comp_linearIsometryEquiv (noiseSim c z O)
  refine ⟨hW', fun hst => isBandVersion_sim S c z O hst, ?_, fun hc F hF => ?_⟩
  · have h := HigherDimLFPP.map_bandVersion_family_eq (J := {p : ℝ × ℝ // p.1 < p.2})
      (fun p => isBandVersion_sim S c z O p.2)
      (fun p => S.band (p.1.1 - c) (p.1.2 - c) (sub_lt_sub_right p.2 c)) hW' S.whiteNoise
    have hcur : Measurable fun (f : {p : ℝ × ℝ // p.1 < p.2} × Space d → ℝ) p x => f (p, x) :=
      measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun x => measurable_pi_apply (p, x)
    have h' := congrArg (Measure.map fun (f : {p : ℝ × ℝ // p.1 < p.2} × Space d → ℝ) p x => f (p, x)) h
    rw [Measure.map_map hcur (measurable_pi_iff.2 fun p => S.measurable_H p.1.2.le _),
      Measure.map_map hcur (measurable_pi_iff.2 fun p => S.measurable_H (sub_lt_sub_right p.1.2 c).le _)] at h'
    exact h'
  · have h1 : scaleOf ((c.toNNReal : ℝ) - c) = ⟨1, zero_lt_one⟩ := Subtype.ext <| by
      simp only [scaleOf]; rw [Real.coe_toNNReal c hc, sub_self, neg_zero, Real.rpow_zero]
    have h := ae_eq_distribution (P := P) (F := F)
      (G := fun ω => distOrth O (affineComp ((2 : ℝ) ^ (-c)) z (fineBelow (S.Hfine ω) (S.sharp c.toNNReal ω))))
      fun φ => by
        have h2 := fineBelow_sim_ae_eq S c z O c.toNNReal φ
        rw [h1] at h2
        exact (hF.ae_pairing φ).trans h2.symm
    filter_upwards [h] with ω hω φ
    rw [hω, distOrth_apply]

end CriticalFK.P01.Field
