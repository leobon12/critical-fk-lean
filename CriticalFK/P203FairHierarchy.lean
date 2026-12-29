import CriticalFK.P203AllSubtrees

/-! First-layer signs are independent of the complete oriented future,
conditionally on the unsigned first layer. No depth cutoff is present. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

theorem fair_signs_with_allDirectedSubtrees (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} (hfair : S43.FairLabels U c)
    {n : ℕ} (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    {B : Set Layer} (hB : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k))
    (ε : Fin n → Bool) {D : Set (ℕ → WallSystem)} (hD : MeasurableSet D) :
    gffLaw U (fun _ => c) {h | rootLayer U c h ∈ B ∧
      (fun k => layerSign c (rootLayer U c h) (I (rootLayer U c h) k)) = ε ∧
      allDirectedSubtrees U c h ∈ D} =
    (1 / 2 : ℝ≥0∞) ^ n *
      gffLaw U (fun _ => c) {h | rootLayer U c h ∈ B ∧ allDirectedSubtrees U c h ∈ D} := by
  letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
  let G : Set (Fld U) := {h |
    (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)).map
      (allDirectedSubtrees U c) =
      Measure.infinitePi (directedCellLaw U (rootLayer U c h))}
  have hG : ∀ᵐ h ∂gffLaw U (fun _ => c), h ∈ G :=
    fibre_allDirectedSubtrees_product hF hU c
  refine fair_signs_with_observation hF hU hfair (allDirectedSubtrees U c)
    (measurable_allDirectedSubtrees hF hU.2 c) I hIm hIt hB hBt hIi hIa hG ?_ ε hD
  intro h hh k hk ht _
  rw [hh, hk]
  exact congrArg Measure.infinitePi (funext (directedCellLaw_trace ht))

def hierarchyFuture (U : Window) (c : ℝ) (h : Fld U) :
    (ℕ → Bool) × (ℕ → WallSystem) :=
  (traceCode (rootLayer U c h), allDirectedSubtrees U c h)

theorem measurable_hierarchyFuture (hF : S43.U6_1a)
    {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    Measurable (hierarchyFuture U c) :=
  (measurable_traceCode.comp (measurable_rootLayer hF.1 U c)).prodMk
    (measurable_allDirectedSubtrees hF hU c)

/-- The unsigned layer and all oriented descendants may be retained jointly
when resampling any finite, trace-measurable selection of active signs. -/
theorem hierarchyFuture_signs_joint_law (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} (hfair : S43.FairLabels U c)
    {n : ℕ} (I : Layer → Fin n → ℕ) (hIm : Measurable I)
    (hIt : ∀ A A', A.trace = A'.trace → I A = I A')
    {B : Set Layer} (hB : MeasurableSet B)
    (hBt : ∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B))
    (hIi : ∀ A ∈ B, Function.Injective (I A))
    (hIa : ∀ A ∈ B, ∀ k, CellIndex U A (I A k)) :
    ((gffLaw U (fun _ => c)).restrict (rootLayer U c ⁻¹' B)).map
      (fun h => (hierarchyFuture U c h,
        fun k => layerSign c (rootLayer U c h) (I (rootLayer U c h) k))) =
    (((gffLaw U (fun _ => c)).restrict (rootLayer U c ⁻¹' B)).map
      (hierarchyFuture U c)).prod (fairSignLaw n) := by
  let μ := gffLaw U (fun _ => c)
  let T := hierarchyFuture U c
  let S : Fld U → Fin n → Bool :=
    fun h k => layerSign c (rootLayer U c h) (I (rootLayer U c h) k)
  let E := rootLayer U c ⁻¹' B
  have hm := measurable_rootLayer hF.1 U c
  have hT : Measurable T := measurable_hierarchyFuture hF hU.2 c
  have hS : Measurable S := (measurable_selected_signs c hIm).comp hm
  letI : IsProbabilityMeasure μ := P201.gff_prob hU.2 c
  apply measure_eq_prod_of_singleton_slices
  intro C hC ε
  let ν : Measure ((ℕ → Bool) × (ℕ → WallSystem)) :=
    ((μ.restrict E).restrict (S ⁻¹' {ε})).map T
  have hv : ν = (1 / 2 : ℝ≥0∞) ^ n • (μ.restrict E).map T := by
    apply Measure.ext_prod
    intro A D hA hD
    rw [Measure.map_apply hT (hA.prod hD),
      Measure.restrict_apply (hT (hA.prod hD)),
      Measure.restrict_apply ((hT (hA.prod hD)).inter (hS (measurableSet_singleton _))),
      Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hT (hA.prod hD), Measure.restrict_apply (hT (hA.prod hD))]
    have he := fair_signs_with_allDirectedSubtrees hF hU hfair I hIm hIt
      (hB.inter (measurable_traceCode hA))
      (fun A A' ht => and_congr (hBt A A' ht)
        (by simpa only [Set.mem_preimage, (traceCode_eq_iff A A').2 ht]))
      (fun A h => hIi A h.1) (fun A h => hIa A h.1) ε hD
    convert he using 1
    · congr 1
      ext h
      simp only [T, S, E, hierarchyFuture, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_setOf_eq]
      tauto
    · congr 2
      ext h
      simp only [T, S, E, hierarchyFuture, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_setOf_eq]
      tauto
  have he := congrArg (fun ρ => ρ C) hv
  rw [Measure.map_apply hT hC, Measure.restrict_apply (hT hC),
    Measure.restrict_apply ((hT hC).inter (hS (measurableSet_singleton _))),
    Measure.smul_apply, smul_eq_mul] at he
  rw [Measure.map_apply (hT.prodMk hS) (hC.prod (measurableSet_singleton _)),
    Measure.restrict_apply ((hT.prodMk hS) (hC.prod (measurableSet_singleton _))),
    fairSignLaw_singleton, mul_comm]
  exact he

end CriticalFK.P203
