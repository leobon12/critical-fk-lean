import CriticalFK.P206Product
import CriticalFK.P204Measure
import CriticalFK.S10StatementsPalm
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Sigma-finiteness for conditionally independent products. The hypotheses
concern the two joint laws, not a Campbell source before forgetting marks. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CriticalFK.P206

theorem conditional_product_window_bound
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [IsFiniteMeasure μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel A C) [IsSFiniteKernel η]
    (E : Set (A × B)) (F : Set (A × C))
    (hE : MeasurableSet E) (hF : MeasurableSet F) (k : ℕ) :
    (μ.compProd (κ.prod η))
      {x | (x.1, x.2.1) ∈ E ∧ (x.1, x.2.2) ∈ F ∧
        κ x.1 (Prod.mk x.1 ⁻¹' E) ≤ k ∧ η x.1 (Prod.mk x.1 ⁻¹' F) ≤ k} ≤
      (k : ℝ≥0∞) ^ 2 * μ univ := by
  have hg := Kernel.measurable_kernel_prodMk_left (κ := κ) hE
  have hh := Kernel.measurable_kernel_prodMk_left (κ := η) hF
  have hs : MeasurableSet
      {x : A × (B × C) | (x.1, x.2.1) ∈ E ∧ (x.1, x.2.2) ∈ F ∧
        κ x.1 (Prod.mk x.1 ⁻¹' E) ≤ k ∧ η x.1 (Prod.mk x.1 ⁻¹' F) ≤ k} :=
    (((measurable_fst.prodMk measurable_snd.fst) hE).inter
      (((measurable_fst.prodMk measurable_snd.snd) hF).inter
        ((measurableSet_le (hg.comp measurable_fst) measurable_const).inter
          (measurableSet_le (hh.comp measurable_fst) measurable_const))))
  rw [Measure.compProd_apply hs]
  calc
    _ ≤ ∫⁻ _ : A, (k : ℝ≥0∞) ^ 2 ∂μ := by
      apply lintegral_mono
      intro a
      dsimp only
      by_cases hk : κ a (Prod.mk a ⁻¹' E) ≤ k ∧ η a (Prod.mk a ⁻¹' F) ≤ k
      · have heq : Prod.mk a ⁻¹'
            {x : A × (B × C) | (x.1, x.2.1) ∈ E ∧ (x.1, x.2.2) ∈ F ∧
              κ x.1 (Prod.mk x.1 ⁻¹' E) ≤ k ∧ η x.1 (Prod.mk x.1 ⁻¹' F) ≤ k} =
            (Prod.mk a ⁻¹' E) ×ˢ (Prod.mk a ⁻¹' F) := by
          ext x
          simp only [mem_preimage, mem_ofPred_eq, mem_prod]
          tauto
        rw [heq, Kernel.prod_apply_prod, pow_two]
        exact mul_le_mul' hk.1 hk.2
      · have heq : Prod.mk a ⁻¹'
            {x : A × (B × C) | (x.1, x.2.1) ∈ E ∧ (x.1, x.2.2) ∈ F ∧
              κ x.1 (Prod.mk x.1 ⁻¹' E) ≤ k ∧ η x.1 (Prod.mk x.1 ⁻¹' F) ≤ k} = ∅ := by
          ext x
          simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          tauto
        rw [heq, measure_empty]
        exact bot_le
    _ = _ := lintegral_const _

/-- Finite base mass and sigma-finite single-observation joint laws imply
sigma-finiteness of the independent conditional product. No uniform bound
on either full conditional intensity is needed. -/
theorem sigmaFinite_conditional_product
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [IsFiniteMeasure μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel A C) [IsSFiniteKernel η]
    [SigmaFinite (μ.compProd κ)] [SigmaFinite (μ.compProd η)] :
    SigmaFinite (μ.compProd (κ.prod η)) := by
  let E := spanningSets (μ.compProd κ)
  let F := spanningSets (μ.compProd η)
  let g := fun n a => κ a (Prod.mk a ⁻¹' E n)
  let h := fun n a => η a (Prod.mk a ⁻¹' F n)
  have hg : ∀ n, Measurable (g n) := fun n =>
    Kernel.measurable_kernel_prodMk_left (measurableSet_spanningSets _ n)
  have hh : ∀ n, Measurable (h n) := fun n =>
    Kernel.measurable_kernel_prodMk_left (measurableSet_spanningSets _ n)
  have hgf : ∀ n, ∀ᵐ a ∂μ, g n a < ∞ := by
    intro n
    apply ae_lt_top (hg n)
    rw [← Measure.compProd_apply (measurableSet_spanningSets _ n)]
    exact (measure_spanningSets_lt_top _ n).ne
  have hhf : ∀ n, ∀ᵐ a ∂μ, h n a < ∞ := by
    intro n
    apply ae_lt_top (hh n)
    rw [← Measure.compProd_apply (measurableSet_spanningSets _ n)]
    exact (measure_spanningSets_lt_top _ n).ne
  have hgood : ∀ᵐ x ∂μ.compProd (κ.prod η),
      (∀ n, g n x.1 < ∞) ∧ ∀ n, h n x.1 < ∞ := by
    apply Measure.ae_compProd_of_ae_ae
    · convert
        (MeasurableSet.iInter fun n =>
          measurableSet_lt ((hg n).comp (measurable_fst (β := B × C)))
            (measurable_const (a := (∞ : ℝ≥0∞)))).inter
          (MeasurableSet.iInter fun n =>
            measurableSet_lt ((hh n).comp (measurable_fst (β := B × C)))
              (measurable_const (a := (∞ : ℝ≥0∞)))) using 1
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Function.comp_apply]
    filter_upwards [ae_all_iff.mpr hgf, ae_all_iff.mpr hhf] with a ha hb
    exact Filter.Eventually.of_forall fun _ => ⟨ha, hb⟩
  let T : ℕ × ℕ × ℕ → Set (A × (B × C)) := fun i =>
    {x | (x.1, x.2.1) ∈ E i.1 ∧ (x.1, x.2.2) ∈ F i.2.1 ∧
      g i.1 x.1 ≤ i.2.2 ∧ h i.2.1 x.1 ≤ i.2.2}
  let e : ℕ ≃ ℕ × ℕ × ℕ :=
    Nat.pairEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) Nat.pairEquiv.symm)
  apply P204.sigmaFinite_of_ae_cover _ (fun n => T (e n))
  · intro n
    apply lt_of_le_of_lt (conditional_product_window_bound μ κ η _ _
      (measurableSet_spanningSets _ _) (measurableSet_spanningSets _ _) _)
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) (measure_lt_top _ _)
  · filter_upwards [hgood] with x hx
    obtain ⟨n, hn⟩ : ∃ n, (x.1, x.2.1) ∈ E n := by
      have := Set.mem_univ (x.1, x.2.1)
      rw [← iUnion_spanningSets (μ.compProd κ)] at this
      exact mem_iUnion.mp this
    obtain ⟨m, hm⟩ : ∃ m, (x.1, x.2.2) ∈ F m := by
      have := Set.mem_univ (x.1, x.2.2)
      rw [← iUnion_spanningSets (μ.compProd η)] at this
      exact mem_iUnion.mp this
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (hx.1 n).ne
    obtain ⟨l, hl⟩ := ENNReal.exists_nat_gt (hx.2 m).ne
    refine ⟨e.symm (n, m, max k l), ?_⟩
    change x ∈ T (e (e.symm (n, m, max k l)))
    rw [e.apply_symm_apply]
    exact ⟨hn, hm, hk.le.trans (by exact_mod_cast le_max_left k l),
      hl.le.trans (by exact_mod_cast le_max_right k l)⟩

/-- The repaired single-observation marginal bounds imply sigma-finiteness
of both joint laws and hence of the actual conditional product. -/
theorem doubleLaw_sigmaFinite
    (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : IGBlueprint.Window) (hball : S10.CoordinateBall B)
    :
    SigmaFinite (S10.doubleLaw p q B) := by
  let : SigmaFinite ((S10.wallCampbell (S10.preliminaryLaw p)).map Prod.snd) :=
    (hB p).1.2.2.2.2.2.2.2.2.2
  let : SigmaFinite ((S10.arcCampbell q B).map Prod.snd) :=
    (hL q B hball).2.2.2.2.2.2.2.2.2.2.2
  have : SigmaFinite ((S10.wallCampbell (S10.preliminaryLaw p)).map
      (fun x => (x.1.1, x.2))) := by
    have : SigmaFinite (((S10.wallCampbell (S10.preliminaryLaw p)).map
        (fun x => (x.1.1, x.2))).map Prod.snd) := by
      rw [Measure.map_map measurable_snd (measurable_fst.fst.prodMk measurable_snd)]
      exact inferInstanceAs (SigmaFinite
        ((S10.wallCampbell (S10.preliminaryLaw p)).map Prod.snd))
    exact SigmaFinite.of_map _ (measurable_snd (α := S10.AuxiliaryField)
      (β := S10.Wall)).aemeasurable inferInstance
  have : SigmaFinite ((S10.arcCampbell q B).map
      (fun x => (x.1.1.1, (x.1.2, x.2)))) := by
    have : SigmaFinite (((S10.arcCampbell q B).map
        (fun x => (x.1.1.1, (x.1.2, x.2)))).map (fun x => x.2.2)) := by
      rw [Measure.map_map measurable_snd.snd
        (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))]
      exact inferInstanceAs (SigmaFinite ((S10.arcCampbell q B).map Prod.snd))
    exact SigmaFinite.of_map _
      (measurable_snd.snd : Measurable (fun x : S10.AuxiliaryField × (S10.Wall × S10.ArcData) => x.2.2)).aemeasurable
      inferInstance
  have hp := (hB p).2.2.2.1
  have hq := (hL q B hball).2.2.2.1
  let : IsSFiniteKernel (S10.loopIntensity p) := hp.1
  let : IsSFiniteKernel (S10.markedArcIntensity q B) := hq.1
  have : SigmaFinite (S10.auxiliaryLaw.compProd (S10.loopIntensity p)) := by
    rw [hp.2]
    infer_instance
  have : SigmaFinite (S10.auxiliaryLaw.compProd (S10.markedArcIntensity q B)) := by
    rw [hq.2]
    infer_instance
  exact sigmaFinite_conditional_product _ _ _

end CriticalFK.P206
