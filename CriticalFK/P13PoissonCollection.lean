import CriticalFK.P13Counting
import MoT.S04J1
import MoT.POIA
import MoT.S04C2ED
import MoT.S08LA

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical

namespace CriticalFK.P13
open ST3

lemma list_integral_grouped (r : ℕ → Option Loop) (f : Loop → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ a, f a ∂MoT.pointMeasure r =
      ∑' a : Loop, ({n | r n = some a}.encard : ℝ≥0∞) * f a := by
  rw [MoT.S04J0.lintegral_pointMeasure r hf,
    ← ENNReal.tsum_fiberwise (fun n => (r n).elim 0 f) r]
  have hnone : (∑' n : r ⁻¹' {none}, (r n.val).elim 0 f) = 0 := by
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    simp [show r n.val = none from n.property]
  rw [← (Equiv.optionEquivSumPUnit.{0} Loop).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr,
    hnone, tsum_zero, add_zero]
  apply tsum_congr
  intro a
  calc (∑' n : r ⁻¹' {some a}, (r n.val).elim 0 f)
      = ∑' _n : r ⁻¹' {some a}, f a := by
          apply tsum_congr
          intro n
          simp [show r n.val = some a from n.property]
    _ = _ := ENNReal.tsum_set_const _ _

lemma list_collection_exists (r : ℕ → Option Loop)
    (hpos : ∀ n a, r n = some a → 0 < a.diameter)
    (hfin : ∀ ε : ℝ, 0 < ε → {n | ∃ a, r n = some a ∧ ε < a.diameter}.Finite) :
    ∃ Γ : LoopCollection, counting Γ = MoT.pointMeasure r := by
  have hf (a : NonconstantLoop) : {n | r n = some a.val}.Finite :=
    (hfin (a.val.diameter / 2) (half_pos a.property)).subset
      (fun n hn => ⟨a.val, hn, half_lt_self a.property⟩)
  let Γ : LoopCollection :=
    { multiplicity := fun a => {n | r n = some a.val}.ncard
      locallyFinite := by
        intro ε hε
        have hs (n : ℕ) : {a : NonconstantLoop | r n = some a.val}.Finite := by
          apply Set.Subsingleton.finite
          intro a ha b hb
          exact Subtype.ext (Option.some.inj (ha.symm.trans hb))
        refine ((hfin ε hε).biUnion (fun n _ => hs n)).subset ?_
        rintro a ⟨ha, hm⟩
        obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero hm
        exact mem_biUnion ⟨a.val, hn, ha⟩ hn }
  refine ⟨Γ, ?_⟩
  apply Measure.ext
  intro A hA
  rw [counting_apply Γ hA, ← lintegral_indicator_one hA,
    list_integral_grouped _ _ (measurable_one.indicator hA), loopSum_eq]
  have he (a : NonconstantLoop) : (Γ.multiplicity a : ℝ≥0∞) =
      ({n | r n = some a.val}.encard : ℝ≥0∞) := by
    change ({n | r n = some a.val}.ncard : ℝ≥0∞) = _
    rw [← ENat.toENNReal_coe, Set.ncard, ENat.natCast_toNat (Set.encard_ne_top_iff.mpr (hf a))]
  simp_rw [he]
  apply tsum_subtype_eq_of_support_subset (s := {a : Loop | 0 < a.diameter})
    (f := fun a : Loop => ({n | r n = some a}.encard : ℝ≥0∞) * A.indicator 1 a)
  intro a ha
  by_contra hdiam
  have hempty : {n | r n = some a} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact hdiam (hpos n a hn)
  simp [hempty] at ha

lemma recoverCollection_list (r : ℕ → Option Loop)
    (hpos : ∀ n a, r n = some a → 0 < a.diameter)
    (hfin : ∀ ε : ℝ, 0 < ε → {n | ∃ a, r n = some a ∧ ε < a.diameter}.Finite) :
    counting (recoverCollection (MoT.pointMeasure r)) = MoT.pointMeasure r := by
  obtain ⟨Γ, hΓ⟩ := list_collection_exists r hpos hfin
  rw [← hΓ, recoverCollection_counting]

/-- The Poisson Laplace functional on the collection space. -/
def HasPoissonIntensity (μ : Measure Loop) (P : ProbabilityMeasure LoopCollection) : Prop :=
  ∀ f : Loop → ℝ≥0∞, Measurable f →
    (∫⁻ Γ, MoT.POIA.nexp (loopSum Γ f) ∂(P : Measure LoopCollection)) =
      MoT.POIA.nexp (∫⁻ a, 1 - MoT.POIA.nexp (f a) ∂μ)

lemma poissonCollection_unique (μ : Measure Loop) (P Q : ProbabilityMeasure LoopCollection)
    (hP : HasPoissonIntensity μ P) (hQ : HasPoissonIntensity μ Q) : P = Q := by
  have : IsFiniteMeasure ((P : Measure LoopCollection).map counting) := inferInstance
  have : IsFiniteMeasure ((Q : Measure LoopCollection).map counting) := inferInstance
  have heq : (P : Measure LoopCollection).map counting =
      (Q : Measure LoopCollection).map counting := by
    apply MoT.POIA.ext_measure
    intro f hf
    have hm : Measurable (fun M : Measure Loop => MoT.POIA.nexp (∫⁻ a, f a ∂M)) :=
      MoT.POIA.measurable_nexp.comp (Measure.measurable_lintegral hf)
    rw [lintegral_map hm counting_measurable, lintegral_map hm counting_measurable]
    simp_rw [counting_integral _ f hf]
    exact (hP f hf).trans (hQ f hf).symm
  exact Subtype.ext (countingLaw_injective heq)

lemma sigmaFinite_of_large_finite (μ : Measure Loop)
    (hzero : μ {a | ¬ 0 < a.diameter} = 0)
    (hfinite : ∀ ε : ℝ, 0 < ε → μ {a | ε < a.diameter} < ⊤) : SigmaFinite μ := by
  let B : ℕ → Set Loop := fun n => {a | ¬ 0 < a.diameter} ∪ largeLoops n
  refine ⟨⟨{ set := B, set_mem := fun _ => mem_univ _, finite := ?_, spanning := ?_ }⟩⟩
  · intro n
    apply lt_of_le_of_lt (measure_union_le _ _)
    rw [hzero, zero_add]
    exact hfinite _ (by positivity)
  · apply eq_univ_iff_forall.mpr
    intro a
    by_cases ha : 0 < a.diameter
    · obtain ⟨n, hn⟩ := exists_largeLoops ⟨a, ha⟩
      exact mem_iUnion.mpr ⟨n, Or.inr hn⟩
    · exact mem_iUnion.mpr ⟨0, Or.inl ha⟩

/-- Poisson collections for any intensity finite above every positive diameter. -/
theorem poissonCollection_exists_unique (μ : Measure Loop)
    (hzero : μ {a | ¬ 0 < a.diameter} = 0)
    (hfinite : ∀ ε : ℝ, 0 < ε → μ {a | ε < a.diameter} < ⊤) :
    ∃! P : ProbabilityMeasure LoopCollection, HasPoissonIntensity μ P := by
  letI : Inhabited Loop := ⟨loopOf (ContinuousMap.const _ OnePoint.infty)⟩
  have := sigmaFinite_of_large_finite μ hzero hfinite
  let M := MoT.poissonSeq μ
  let F : (ℕ → Option Loop) → LoopCollection := recoverCollection ∘ MoT.pointMeasure
  have hF : Measurable F := recoverCollection_measurable.comp MoT.S04J0.measurable_pointMeasure
  have hrec : ∀ᵐ r ∂M, counting (F r) = MoT.pointMeasure r := by
    have hpos := MoT.S08L.ae_poissonSeq (μ := μ) (p := fun a => 0 < a.diameter)
      (show ∀ᵐ a ∂μ, 0 < a.diameter from hzero)
    have hfin : ∀ᵐ r ∂M, ∀ n, {k | ∃ a ∈ largeLoops n, r k = some a}.Finite :=
      ae_all_iff.mpr fun n => MoT.S04C2E.ae_finite_count μ (largeLoops_measurable n)
        (hfinite _ (by positivity)).ne
    filter_upwards [hpos, hfin] with r hr hrf
    apply recoverCollection_list r hr
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine (hrf n).subset ?_
    rintro k ⟨a, ha, hεa⟩
    exact ⟨a, hn.trans hεa, ha⟩
  let P : ProbabilityMeasure LoopCollection := ⟨M.map F, inferInstance⟩
  have hP : HasPoissonIntensity μ P := by
    intro f hf
    change (∫⁻ Γ, MoT.POIA.nexp (loopSum Γ f) ∂M.map F) = _
    have hmf : Measurable (fun Γ => MoT.POIA.nexp (loopSum Γ f)) :=
      MoT.POIA.measurable_nexp.comp (loopSum_measurable f hf)
    rw [lintegral_map hmf hF]
    calc (∫⁻ r, MoT.POIA.nexp (loopSum (F r) f) ∂M)
        = ∫⁻ r, MoT.POIA.nexp (∫⁻ a, f a ∂MoT.pointMeasure r) ∂M := by
            apply lintegral_congr_ae
            filter_upwards [hrec] with r hr
            rw [← counting_integral _ f hf, hr]
      _ = _ := MoT.POIA.laplace (MoT.S04J0.isPoisson_poissonSeq μ) hf
  exact ⟨P, hP, fun Q hQ => poissonCollection_unique μ Q P hQ hP⟩

end CriticalFK.P13
