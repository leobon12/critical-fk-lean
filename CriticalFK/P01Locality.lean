import CriticalFK.P01Field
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
variable {d : ℕ} [NeZero d]
/-- (A2) for two inputs which agree on `U`: the internal metrics on `U` agree. -/
theorem internal_eq_of_restrict_eq (hd : 2 ≤ d) (K : NoiseKernel d) {ξ q : ℝ} {Z : Distribution d → LSCMetric (Space d)}
    (hZ : IsStrongExpMetric ξ q Z) {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {η₁ η₂ : Ω → Distribution d}
    (h₁ : IsLGFPlusCont η₁ Q) (h₂ : IsLGFPlusCont η₂ Q) (U : Opens (Space d))
    (h : ∀ᵐ x ∂Q, restrictTo U (η₁ x) = restrictTo U (η₂ x)) :
    ∀ᵐ x ∂Q, ∀ p : U × U, (Z (η₁ x)).toExtMetric.internal U p = (Z (η₂ x)).toExtMetric.internal U p := by
  obtain ⟨Ω₀, _, P₀, ⟨S⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨hP, hm⟩ := isLGFPlusCont_mix hd S h₁ h₂
  obtain ⟨F, -, hF⟩ := hZ.locality _ _ hm U
  have m1 : Measurable fun x : Ω => (x, true) := by fun_prop
  have m2 : Measurable fun x : Ω => (x, false) := by fun_prop
  rw [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hF
  have hF := ae_add_measure_iff.1 (ae_iff.2 (hF.resolve_left (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)))
  filter_upwards [ae_of_ae_map m1.aemeasurable hF.1, ae_of_ae_map m2.aemeasurable hF.2, h] with x e1 e2 e3 p
  have e1 := e1 p
  have e2 := e2 p
  simp only [Bool.cond_true, Bool.cond_false] at e1 e2
  rw [e1, e2, e3]

variable {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Part (c) for the metric `Z_η`, `η = H_{0,∞} - H_s`: `Z_η(·,·;F)` is a.s. equal to a function of the noise in `N`. -/
theorem exists_local_fam (hd : 2 ≤ d) {ξ q : ℝ} {Z : Distribution d → LSCMetric (Space d)} (hZ : IsStrongExpMetric ξ q Z)
    (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)} (hU : IsOpen U) (s : ℝ≥0) (F : Polycube d)
    (hF : (F : Set (Space d)) ⊆ U) : ∃ G : Ω → LSCOn F.1,
      Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(s : ℝ))) 0 ((2 : ℝ) ^ (-(s : ℝ))))] G ∧
        ∀ᵐ ω ∂P, (Z (fineBelow (S.Hfine ω) (S.sharp s ω))).toExtMetric.fam F = G ω := by
  have := S.isProbabilityMeasure
  set A : Set (ℝ × Space d) := noiseBox U (R * (2 : ℝ) ^ (-(s : ℝ))) 0 ((2 : ℝ) ^ (-(s : ℝ))) with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod hU.add_right.measurableSet
  let Uo : Opens (Space d) := ⟨U, hU⟩
  -- the first coordinate `ω'` gives the noise off `A`, the second coordinate `ω` the noise in `A`
  let α : Ω → Noise d := fun ω f => S.W (cutN hA f) ω
  let β : Ω → Noise d := fun ω f => S.W (cutN hA.compl f) ω
  have hα : Measurable α := measurable_pi_iff.2 fun f => S.whiteNoise.measurable _
  have hβ : Measurable β := measurable_pi_iff.2 fun f => S.whiteNoise.measurable _
  let T : Ω × Ω → Noise d × Noise d := fun p => (β p.1, α p.2)
  have hT : Measurable T := (hβ.comp measurable_fst).prodMk (hα.comp measurable_snd)
  let W' : WhiteNoiseIndex d → Noise d × Noise d → ℝ := fun f p => p.1 f + p.2 f
  have hW'm : ∀ f, Measurable (W' f) := fun f =>
    ((measurable_pi_apply f).comp measurable_fst).add ((measurable_pi_apply f).comp measurable_snd)
  have hW' : IsWhiteNoise ((P.prod P).map T) W' := by
    refine isWhiteNoise_map hW'm hT ?_
    have h := isWhiteNoise_glue S.whiteNoise S.whiteNoise hA.compl
    simpa only [compl_compl] using h
  obtain ⟨S', hS'⟩ := Setup.exists_setup hW' K
  let η' : Noise d × Noise d → Distribution d := fun p => fineBelow (S'.Hfine p) (S'.sharp s p)
  have hη'm : Measurable η' := measurable_fineBelow S' s
  have h2 : IsLGFPlusCont (fun p => η' (T p)) (P.prod P) := isLGFPlusCont_comp hd S hT (isLGFPlusCont_fineBelow hd S' s)
  have hsnd : (P.prod P).map Prod.snd = P := Measure.map_snd_prod.trans (by simp)
  have h1 : IsLGFPlusCont (fun p : Ω × Ω => fineBelow (S.Hfine p.2) (S.sharp s p.2)) (P.prod P) :=
    isLGFPlusCont_comp hd S measurable_snd (η := fun ω => fineBelow (S.Hfine ω) (S.sharp s ω))
      (by rw [hsnd]; exact isLGFPlusCont_fineBelow hd S s)
  -- the two fields agree on `U`
  have hres : ∀ᵐ p ∂(P.prod P), restrictTo Uo (fineBelow (S.Hfine p.2) (S.sharp s p.2)) = restrictTo Uo (η' (T p)) := by
    have hj : ∀ᵐ p ∂(P.prod P), ∀ j : ℕ × ℕ, restrictTo Uo (fineBelow (S.Hfine p.2) (S.sharp s p.2)) (distGen Uo j) =
        restrictTo Uo (η' (T p)) (distGen Uo j) := by
      refine ae_all_iff.2 fun j => ?_
      set φ : Test d := testIncl Uo (distGen Uo j) with hφ
      set f := fineVector K (scaleOf s) φ with hf
      have hsupp : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → f p = 0 :=
        fineVector_supported hR (scaleOf s) φ fun x hx => by
          rw [hφ, testIncl_apply]
          exact image_eq_zero_of_notMem_tsupport fun h => hx ((distGen Uo j).tsupport_subset h)
      have q1 : ∀ᵐ p ∂(P.prod P), fineBelow (S.Hfine p.2) (S.sharp s p.2) φ = S.W f p.2 :=
        ae_of_ae_map measurable_snd.aemeasurable (by rw [hsnd]; exact fineBelow_ae_eq S s φ)
      have q2 : ∀ᵐ p ∂(P.prod P), η' (T p) φ = W' f (T p) :=
        ae_of_ae_map hT.aemeasurable (by have h := fineBelow_ae_eq S' s φ; rw [hS'] at h; exact h)
      have q3 : ∀ᵐ p ∂(P.prod P), S.W 0 p.1 = 0 :=
        ae_of_ae_map measurable_fst.aemeasurable (by
          rw [show (P.prod P).map Prod.fst = P from Measure.map_fst_prod.trans (by simp)]
          exact whiteNoise_zero S.whiteNoise)
      filter_upwards [q1, q2, q3] with p e1 e2 e3
      change fineBelow (S.Hfine p.2) (S.sharp s p.2) φ = η' (T p) φ
      rw [e1, e2]
      change _ = S.W (cutN hA.compl f) p.1 + S.W (cutN hA f) p.2
      rw [cutN_compl_eq_zero hA hsupp, cutN_eq_self hA hsupp, e3, zero_add]
    filter_upwards [hj] with p hp
    exact injective_distOn_pairings Uo (funext hp)
  have hfam : ∀ᵐ p ∂(P.prod P), (Z (fineBelow (S.Hfine p.2) (S.sharp s p.2))).toExtMetric.fam F =
      (Z (η' (T p))).toExtMetric.fam F := by
    filter_upwards [internal_eq_of_restrict_eq hd K hZ h1 h2 Uo hres] with p hp
    exact fam_congr F hF hp
  obtain ⟨ω', hω'⟩ := (Measure.ae_ae_of_ae_prod hfam).exists
  have hg : Measurable fun p : Noise d × Noise d => (Z (η' p)).toExtMetric.fam F :=
    (measurable_fam_lsc F).comp (hZ.measurable.comp hη'm)
  refine ⟨fun ω => (Z (η' (β ω', α ω))).toExtMetric.fam F, ?_, hω'⟩
  have hαN : Measurable[noiseBlockSigma P S.W A] α := (@measurable_pi_iff Ω _ _ (noiseBlockSigma P S.W A) _ α).2 fun f =>
    measurable_noiseBlockSigma (S.whiteNoise.measurable _) (cutN_supported hA f) (ae_eq_refl _)
  exact (hg.comp measurable_prodMk_left).comp hαN

end CriticalFK.P01.Field
