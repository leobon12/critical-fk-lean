import CriticalFK.P209Core
import CriticalFK.P209Star

/-! P209: the exhaustion principle for the auxiliary field. The outside data (`A₀`, `A`,
`L`, the window number `q n` and the lift `ℓ`) agree at two fields which agree outside
the chosen window; the windows exhaust the domain in the sense of the Green variance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
open scoped ENNReal ComplexConjugate
namespace CriticalFK.P209

local notation "μ" => S10.auxiliaryLaw

theorem cutVar_nonneg {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty)
    (φ : PlaneTest) : 0 ≤ cutVar B φ := by
  obtain ⟨_, Q₂, _, h2, _, hX, _⟩ := exists_resample hB hBU hU
  exact (integral_cis_ext hX φ).1

/-- Everything the outside of the `n`th window sees of a sample in `A₀`. -/
structure Outside {ι : Type} (A₀ A : Set S10.AuxiliaryField) (L : S10.AuxiliaryField → ℂ)
    (ℓ : S10.AuxiliaryField → PlaneField) (q : ℕ → S10.AuxiliaryField → ι) (U : ι → Window)
    (G : Set S10.AuxiliaryField) : Prop where
  stay : ∀ n, ∀ J ∈ G, ∀ J' ∈ G, J ∈ A₀ →
    S10.localField (U (q n J)) J = S10.localField (U (q n J)) J' →
      J' ∈ A₀ ∧ q n J' = q n J ∧ L J' = L J ∧ (J' ∈ A ↔ J ∈ A) ∧
      ∀ χ : PlaneTest, tsupport χ ⊆ points (U (q n J)) → ℓ J χ = ℓ J' χ

theorem field_exhaustion {ι : Type} [Countable ι] {B U : ι → Window}
    (hB : ∀ i, ZBAdmissible (B i))
    (hBU : ∀ i, Disjoint (closure (points (B i))) (points (U i)))
    (hU : ∀ i, (points (U i)).Nonempty)
    {A₀ A G : Set S10.AuxiliaryField} {L : S10.AuxiliaryField → ℂ}
    {ℓ : S10.AuxiliaryField → PlaneField} {q : ℕ → S10.AuxiliaryField → ι}
    (hG : ∀ᵐ J ∂μ, J ∈ G) (hout : Outside A₀ A L ℓ q U G)
    (hA₀ : NullMeasurableSet A₀ μ) (hA : NullMeasurableSet A μ) (hsub : A ⊆ A₀)
    (hL : AEStronglyMeasurable L μ) (hL1 : ∀ J, ‖L J‖ ≤ 1)
    (hℓ : AEMeasurable ℓ μ)
    (hlift : ∀ J ∈ G, J ∈ A₀ → reduceField S10.commonPeriod (ℓ J) = J)
    (hq : ∀ n i, NullMeasurableSet {J | q n J = i} μ) (φ : PlaneTest)
    (hvar : ∀ᵐ J ∂μ, J ∈ A₀ →
      Tendsto (fun n => Real.exp (-(cutVar (B (q n J)) φ) / 2)) atTop (𝓝 ‖L J‖))
    (hself : ∫ J in A₀, cis (ℓ J φ) * conj (L J) ∂μ = ((∫ J in A₀, ‖L J‖ ^ 2 ∂μ : ℝ) : ℂ)) :
    ∫ J in A, cis (ℓ J φ) ∂μ = ∫ J in A, L J ∂μ := by
  have hZ : AEStronglyMeasurable (fun J => cis (ℓ J φ)) μ :=
    (measurable_cis.comp_aemeasurable
      ((GFFInv.measurable_pair φ).comp_aemeasurable hℓ)).aestronglyMeasurable
  have hem : ∀ n, AEMeasurable (fun J => Real.exp (-(cutVar (B (q n J)) φ) / 2)) μ := by
    intro n
    let : MeasurableSpace ι := ⊤
    have : AEMeasurable (q n) μ := by
      have : Nonempty ι := ⟨q 0 (Classical.choice (by infer_instance))⟩
      refine NullMeasurable.aemeasurable fun S _ => ?_
      rw [← biUnion_of_singleton S, preimage_iUnion₂]
      exact NullMeasurableSet.biUnion S.to_countable fun i _ => hq n i
    exact (measurable_from_top (f := fun i => Real.exp (-(cutVar (B i) φ) / 2))).comp_aemeasurable this
  refine exhaustion hZ hL (ae_of_all _ fun J => (norm_cis _).le) (ae_of_all _ hL1) hA₀ hA hsub
    (fun n => (hem n).aestronglyMeasurable) (fun n => ae_of_all _ fun J => ?_) hvar hself ?_
  · rw [abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have := cutVar_nonneg (hB (q n J)) (hBU _) (hU _) φ
    linarith
  intro n z
  let F : S10.AuxiliaryField → ℂ := fun J => conj (L J) + z * A.indicator 1 J
  have hF : AEStronglyMeasurable F μ :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hL).add
      (((aestronglyMeasurable_const (b := (1 : ℂ))).indicator₀ hA).const_mul z)
  have hFb : ∀ J, ‖F J‖ ≤ 1 + ‖z‖ := fun J => by
    refine (norm_add_le _ _).trans (add_le_add (by rw [RCLike.norm_conj]; exact hL1 J) ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    by_cases h : J ∈ A <;> simp [h]
  let s : ι → Set S10.AuxiliaryField := fun i => A₀ ∩ {J | q n J = i}
  have hs : ∀ i, NullMeasurableSet (s i) μ := fun i => hA₀.inter (hq n i)
  have hsU : ⋃ i, s i = A₀ := by
    ext J; simp [s]
  have hsd : Pairwise (Function.onFun (AEDisjoint μ) s) := fun i j hij =>
    (disjoint_left.2 fun J h1 h2 => hij (h1.2.symm.trans h2.2)).aedisjoint
  have iZF : Integrable (fun J => cis (ℓ J φ) * F J) μ :=
    Integrable.of_bound (hZ.mul hF) (1 + ‖z‖) (ae_of_all _ fun J => by
      rw [norm_mul, norm_cis, one_mul]; exact hFb J)
  have ieF : Integrable (fun J => Real.exp (-(cutVar (B (q n J)) φ) / 2) * ‖F J‖) μ :=
    Integrable.of_bound ((hem n).aestronglyMeasurable.mul hF.norm) (1 + ‖z‖)
      (ae_of_all _ fun J => by
        rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hFb J)
        rw [Real.exp_le_one_iff]
        have := cutVar_nonneg (hB (q n J)) (hBU _) (hU _) φ
        linarith)
  have h1 := hasSum_integral_iUnion_ae hs hsd (f := fun J => cis (ℓ J φ) * F J)
    (hsU ▸ iZF.integrableOn)
  have h2 := hasSum_integral_iUnion_ae hs hsd
    (f := fun J => Real.exp (-(cutVar (B (q n J)) φ) / 2) * ‖F J‖) (hsU ▸ ieF.integrableOn)
  rw [hsU] at h1 h2
  have hterm : ∀ i, ‖∫ J in s i, cis (ℓ J φ) * F J ∂μ‖ ≤
      ∫ J in s i, Real.exp (-(cutVar (B (q n J)) φ) / 2) * ‖F J‖ ∂μ := by
    intro i
    have key := exterior_bound (hB i) (hBU i) (hU i) (F := (s i).indicator F) (ℓ := ℓ)
      (hF.indicator₀ (hs i)) hℓ (C := 1 + ‖z‖)
      (ae_of_all _ fun J => (norm_indicator_le_norm_self _ _).trans (hFb J)) hG
      (fun J hJ h0 => hlift J hJ (mem_of_indicator_ne_zero h0).1)
      (fun J hJ J' hJ' hloc => by
        have step : ∀ J ∈ G, ∀ J' ∈ G, S10.localField (U i) J = S10.localField (U i) J' →
            J ∈ s i → J' ∈ s i ∧ F J = F J' ∧
              ∀ χ : PlaneTest, tsupport χ ⊆ points (U i) → ℓ J χ = ℓ J' χ := by
          rintro J hJ J' hJ' hloc ⟨hJA, rfl⟩
          obtain ⟨a, b, c, d, e⟩ := hout.stay n J hJ J' hJ' hJA hloc
          refine ⟨⟨a, b⟩, ?_, e⟩
          simp only [F]
          rw [c]
          congr 2
          by_cases h : J ∈ A
          · rw [indicator_of_mem h, indicator_of_mem (d.2 h)]; rfl
          · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (d.1 h'))]
        by_cases h : J ∈ s i
        · obtain ⟨a, b, c⟩ := step J hJ J' hJ' hloc h
          rw [indicator_of_mem h, indicator_of_mem a]
          exact ⟨b, fun _ => c⟩
        · have h' : J' ∉ s i := fun h' => h (step J' hJ' J hJ hloc.symm h').1
          rw [indicator_of_notMem h, indicator_of_notMem h']
          exact ⟨rfl, fun h0 => (h0 rfl).elim⟩) φ
    have e1 : (fun J => (s i).indicator F J * cis (ℓ J φ)) =
        (s i).indicator (fun J => cis (ℓ J φ) * F J) := by
      funext J
      by_cases h : J ∈ s i
      · rw [indicator_of_mem h, indicator_of_mem h]; exact mul_comm _ _
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    have e2 : (fun J => ‖(s i).indicator F J‖) = (s i).indicator (fun J => ‖F J‖) := by
      funext J
      by_cases h : J ∈ s i
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
    rw [e1, e2, integral_indicator₀ (hs i), integral_indicator₀ (hs i),
      ← integral_const_mul] at key
    refine key.trans (le_of_eq (setIntegral_congr_ae₀ (hs i) (ae_of_all _ fun J hJ => ?_)))
    rw [show q n J = i from hJ.2]
  rw [← h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm (h2.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm)).trans ?_
  rw [← h2.tsum_eq]
  exact (h2.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm).tsum_le_tsum hterm h2.summable

end CriticalFK.P209
