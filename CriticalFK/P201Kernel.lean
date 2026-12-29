import CriticalFK.P201Limit
import CriticalFK.P201Splice
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! P201: the conditional law of the field given a record, and one more step of revealing. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one exists_seq_test tendsto_cov)
open scoped ENNReal NNReal

namespace CriticalFK.P201

variable {U : Window}

/-- Measurable, bounded prescriptions: a mean and an open set for every record. -/
structure Presc {R : Type} [MeasurableSpace R] (U : Window) (B : ℝ) (m : R → ℂ → ℝ)
    (W : R → Window) : Prop where
  mz : ∀ r, Measurable (m r)
  bd : ∀ r z, |m r z| ≤ B
  le : ∀ r, W r ≤ U
  mm : ∀ φ : Test U, Measurable fun r => ∫ z, m r z * φ z
  mg : ∀ φ : Test U, Measurable fun r => gv (W r : Set ℂ) φ

/-- The identity of characters on all events of the record. -/
def Ident {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R] (P : Measure Ω) (h : Ω → Fld U)
    (r : Ω → R) (m : R → ℂ → ℝ) (W : R → Window) : Prop :=
  ∀ B : Set R, MeasurableSet B → ∀ φ : Test U,
    ∫ ω in r ⁻¹' B, cis (h ω φ) ∂P =
      ∫ ω in r ⁻¹' B, charGaussian (∫ z, m (r ω) z * φ z) (gv (W (r ω) : Set ℂ) φ) ∂P

theorem Presc.meas {R : Type} [MeasurableSpace R] {B : ℝ} {m : R → ℂ → ℝ} {W : R → Window}
    (h : Presc U B m W) (φ : Test U) :
    Measurable fun r => charGaussian (∫ z, m r z * φ z) (gv (W r : Set ℂ) φ) :=
  charG_cont.measurable.comp ((h.mm φ).prodMk (h.mg φ))

section
variable (hU : Bornology.IsBounded (points U)) {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U} {r : Ω → R} {B : ℝ}
  {m : R → ℂ → ℝ} {W : R → Window}
include hU

theorem Presc.nrm (hp : Presc U B m W) (φ : Test U) (x : R) :
    ‖charGaussian (∫ z, m x z * φ z) (gv (W x : Set ℂ) φ)‖ ≤ 1 :=
  norm_charG (gv_nonneg hU (hp.le x) φ)

/-- **The conditional law given the record.** -/
theorem exists_kernel (hh : Measurable h) (hr : Measurable r) (hp : Presc U B m W)
    (hI : Ident P h r m W) : ∃ K : Kernel R (Fld U), IsMarkovKernel K ∧
      P.map (fun ω => (r ω, h ω)) = (P.map r) ⊗ₘ K ∧
      ∀ᵐ x ∂P.map r, Chars (K x) (m x) (W x) := by
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have : Nonempty (Fld U) := ⟨0⟩
  have hPr : IsProbabilityMeasure (P.map r) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have hj : P.map (fun ω => (r ω, h ω)) = (P.map r) ⊗ₘ condDistrib h r P :=
    (compProd_map_condDistrib hr.aemeasurable hh.aemeasurable).symm
  refine ⟨condDistrib h r P, inferInstance, hj, ?_⟩
  set K := condDistrib h r P
  have mc : ∀ φ : Test U, Measurable fun T : Fld U => cis (T φ) := fun φ =>
    cis_cont.measurable.comp (meas_ev φ)
  have msm : ∀ φ : Test U, StronglyMeasurable fun x => ∫ T, cis (T φ) ∂K x := fun φ =>
    ((mc φ).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have key : ∀ φ : Test U, ∀ᵐ x ∂P.map r, ∫ T, cis (T φ) ∂K x =
      charGaussian (∫ z, m x z * φ z) (gv (W x : Set ℂ) φ) := by
    intro φ
    have i1 : Integrable (fun x => ∫ T, cis (T φ) ∂K x) (P.map r) :=
      Integrable.of_bound (msm φ).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun T => (norm_cis_one _).le)).trans ?_
        simp)
    have i2 : Integrable (fun x => charGaussian (∫ z, m x z * φ z) (gv (W x : Set ℂ) φ)) (P.map r) :=
      Integrable.of_bound (hp.meas φ).aestronglyMeasurable 1 (ae_of_all _ (hp.nrm hU φ))
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ i1 i2 fun C hC _ => ?_
    rw [setIntegral_map hC (hp.meas φ).aestronglyMeasurable hr.aemeasurable, ← hI C hC φ]
    have h6 : ∫ ω in r ⁻¹' C, cis (h ω φ) ∂P =
        ∫ z in C ×ˢ (univ : Set (Fld U)), cis (z.2 φ) ∂(P.map r) ⊗ₘ K := by
      rw [← hj, setIntegral_map (f := fun z : R × Fld U => cis (z.2 φ)) (hC.prod MeasurableSet.univ)
        ((mc φ).comp measurable_snd).aestronglyMeasurable (hr.prodMk hh).aemeasurable]
      refine setIntegral_congr_set (Eventually.of_forall fun ω => propext ?_)
      show r ω ∈ C ↔ (r ω, h ω) ∈ C ×ˢ (univ : Set (Fld U))
      simp
    rw [h6, Measure.setIntegral_compProd (f := fun z : R × Fld U => cis (z.2 φ)) hC MeasurableSet.univ
      (Integrable.of_bound ((mc φ).comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun z => (norm_cis_one _).le)).integrableOn]
    simp only [Measure.restrict_univ]
  have h1 : ∀ᵐ x ∂P.map r, ∀ j : ℕ × ℕ, ∫ T, cis (T (LQGMetric.distGen U j)) ∂K x =
      charGaussian (∫ z, m x z * LQGMetric.distGen U j z) (gv (W x : Set ℂ) (LQGMetric.distGen U j)) :=
    ae_all_iff.2 fun j => key _
  filter_upwards [h1] with x h2 φ
  obtain ⟨j, hj⟩ := exists_seq_test φ
  have h5 := tendsto_cov (A := W x) (adm hU) (hp.le x) hj
  have hli : LocallyIntegrableOn (m x) (points U) := by
    refine LocallyIntegrable.locallyIntegrableOn (fun z => ?_) _
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
    exact Measure.integrableOn_of_bounded (M := B) measure_ball_lt_top.ne
      (hp.mz x).aestronglyMeasurable (ae_of_all _ fun z => hp.bd x z)
  have h6 : Tendsto (fun i => ∫ z, m x z * LQGMetric.distGen U (j i) z) atTop (𝓝 (∫ z, m x z * φ z)) := by
    have := ((regular U (m x)).continuous.tendsto φ).comp hj
    have e : ∀ ψ : Test U, regular U (m x) ψ = ∫ z, m x z * ψ z := fun ψ =>
      Lib.N25_2.regular_apply hli ψ
    rw [← e φ]
    exact this.congr fun i => e _
  have h7 := (charG_cont.tendsto _).comp (h6.prodMk_nhds h5)
  have h8 : Tendsto (fun i => ∫ T, cis (T (LQGMetric.distGen U (j i))) ∂K x) atTop
      (𝓝 (∫ T, cis (T φ) ∂K x)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (mc _).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ fun h => (norm_cis_one _).le)
      (ae_of_all _ fun T => (cis_cont.tendsto _).comp ((T.continuous.tendsto φ).comp hj))
  exact tendsto_nhds_unique h8 (h7.congr fun i => (h2 (j i)).symm)

/-- What one more record does in a fibre. -/
def FibStep {S : Type} [MeasurableSpace S] (m : ℂ → ℝ) (W : Window) (F : Fld U → S)
    (m' : S → ℂ → ℝ) (W' : S → Window) : Prop :=
  ∀ κ : Measure (Fld U), IsProbabilityMeasure κ → Chars κ m W → ∀ C : Set S, MeasurableSet C →
    ∀ φ : Test U, ∫ T in F ⁻¹' C, cis (T φ) ∂κ =
      ∫ T in F ⁻¹' C, charGaussian (∫ z, m' (F T) z * φ z) (gv (W' (F T) : Set ℂ) φ) ∂κ

/-- **One more step of revealing.** -/
theorem step {S : Type} [MeasurableSpace S] (hh : Measurable h) (hr : Measurable r)
    (hp : Presc U B m W) (hI : Ident P h r m W) {F : R → Fld U → S}
    (hF : Measurable (Function.uncurry F)) {m' : R × S → ℂ → ℝ} {W' : R × S → Window}
    (hp' : Presc U B m' W')
    (hs : ∀ᵐ x ∂P.map r, FibStep (m x) (W x) (F x) (fun s => m' (x, s)) (fun s => W' (x, s))) :
    Ident P h (fun ω => (r ω, F (r ω) (h ω))) m' W' := by
  obtain ⟨K, hK, hj, hch⟩ := exists_kernel hU hh hr hp hI
  have hPr : IsProbabilityMeasure (P.map r) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  intro C hC φ
  have mq : Measurable fun q : R × Fld U => (q.1, F q.1 q.2) := measurable_fst.prodMk hF
  have mE : MeasurableSet ((fun q : R × Fld U => (q.1, F q.1 q.2)) ⁻¹' C) := mq hC
  have mc : Measurable fun q : R × Fld U => cis (q.2 φ) :=
    (cis_cont.measurable.comp (meas_ev φ)).comp measurable_snd
  have mg : Measurable fun q : R × Fld U => charGaussian (∫ z, m' (q.1, F q.1 q.2) z * φ z)
      (gv (W' (q.1, F q.1 q.2) : Set ℂ) φ) := (hp'.meas φ).comp mq
  have hsec : ∀ (f : R × Fld U → ℂ), Measurable f → (∀ q, ‖f q‖ ≤ 1) →
      ∫ ω in (fun ω => (r ω, F (r ω) (h ω))) ⁻¹' C, f (r ω, h ω) ∂P =
        ∫ x, ∫ T in F x ⁻¹' (Prod.mk x ⁻¹' C), f (x, T) ∂K x ∂P.map r := by
    intro f hf hb
    have e1 : ∫ ω in (fun ω => (r ω, F (r ω) (h ω))) ⁻¹' C, f (r ω, h ω) ∂P =
        ∫ q in (fun q : R × Fld U => (q.1, F q.1 q.2)) ⁻¹' C, f q ∂(P.map r) ⊗ₘ K := by
      rw [← hj, setIntegral_map mE hf.aestronglyMeasurable (hr.prodMk hh).aemeasurable]
      rfl
    rw [e1, ← integral_indicator mE, Measure.integral_compProd]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have m1 : MeasurableSet (F x ⁻¹' (Prod.mk x ⁻¹' C)) :=
        (hF.comp measurable_prodMk_left) (measurable_prodMk_left hC)
      show _ = ∫ T in F x ⁻¹' (Prod.mk x ⁻¹' C), f (x, T) ∂K x
      rw [← integral_indicator m1]
      rfl
    · refine (Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)).indicator mE
  rw [hsec (fun q => cis (q.2 φ)) mc fun _ => (norm_cis_one _).le,
    hsec (fun q => charGaussian (∫ z, m' (q.1, F q.1 q.2) z * φ z)
      (gv (W' (q.1, F q.1 q.2) : Set ℂ) φ)) mg fun _ => hp'.nrm hU φ _]
  refine integral_congr_ae ?_
  filter_upwards [hs, hch] with x h1 h2
  exact h1 (K x) inferInstance h2 _ (measurable_prodMk_left hC) φ

end
end CriticalFK.P201
