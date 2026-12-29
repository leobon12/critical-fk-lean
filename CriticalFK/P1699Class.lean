import CriticalFK.P1699Kernel
import CriticalFK.P743Resampling

/-! P1699: the class of the law of marked sphere and height. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08 S48 P495 I01 P1637

/-! One real variable. -/

theorem mixed_null {A : Set ℝ} (hA : MeasurableSet A) : mixedLength A = 0 ↔ volume (A ∩ Ioi 0) = 0 := by
  let f : ℝ → ℝ≥0∞ := fun s => if 0 < s then ENNReal.ofReal (Real.exp (-s - 1 / s)) else 0
  have hf : Measurable f := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hp := P1361.mixedLength_prob
  have hc : ((volume.withDensity f) univ)⁻¹ ≠ 0 := fun h => by
    have h1 : mixedLength univ = 1 := measure_univ
    have h2 : mixedLength univ = ((volume.withDensity f) univ)⁻¹ * (volume.withDensity f) univ := rfl
    rw [h2, h, zero_mul] at h1
    exact zero_ne_one h1
  have e : mixedLength A = ((volume.withDensity f) univ)⁻¹ * (volume.withDensity f) A := rfl
  rw [e, mul_eq_zero, or_iff_right hc, withDensity_apply _ hA, lintegral_eq_zero_iff hf, EventuallyEq, ae_restrict_iff' hA,
    measure_eq_zero_iff_ae_notMem]
  refine eventually_congr (ae_of_all _ fun s => ?_)
  by_cases hs : 0 < s
  · have : f s ≠ 0 := by simp [f, hs, Real.exp_pos]
    simp [this, hs]
  · have : f s = 0 := by simp [f, hs]
    simp [this, hs]

/-- The logarithm of the length, shifted, has the null sets of the line. -/
theorem log_null {A : Set ℝ} (hA : MeasurableSet A) (c : ℝ) :
    (∀ᵐ s ∂mixedLength, Real.log s - c ∉ A) ↔ ∀ᵐ t ∂(volume : Measure ℝ), t ∉ A := by
  have m : Measurable fun s => Real.log s - c := Real.measurable_log.sub_const c
  have e0 : (∀ᵐ s ∂mixedLength, Real.log s - c ∉ A) ↔ mixedLength ((fun s => Real.log s - c) ⁻¹' A) = 0 :=
    (measure_eq_zero_iff_ae_notMem (μ := mixedLength) (s := (fun s => Real.log s - c) ⁻¹' A)).symm
  rw [e0, mixed_null (m hA), ← measure_eq_zero_iff_ae_notMem]
  have e1 : (fun s => Real.log s - c) ⁻¹' A ∩ Ioi 0 = (fun t => Real.exp (t + c)) '' A := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, h1, by simp [Real.exp_log h2]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simpa using ht, Real.exp_pos _⟩
  have hd : Differentiable ℝ fun t : ℝ => Real.exp (t + c) := by fun_prop
  constructor
  · intro h
    have e2 : A = (fun s => Real.log s - c) '' ((fun s => Real.log s - c) ⁻¹' A ∩ Ioi 0) := by
      rw [e1, image_image]; simp
    rw [e2]
    refine MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun s hs => ?_) h
    exact ((Real.differentiableAt_log (ne_of_gt hs.2)).sub_const c).differentiableWithinAt
  · intro h
    rw [e1]
    exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn h

/-- Null sets of the class of the pairs. -/
theorem class_null {N : Set (S09.SphereMarked × ℝ)} (hN : MeasurableSet N) : pairContinuumClass N = 0 ↔
    ∀ᵐ d ∂criticalDecoratedPalm, d.2.2.2 = false → ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ m ∂P782.palmMarks d,
      ((((d.1, d.2.1), m), (d.2.2.1, false)), t) ∉ N := by
  have s1 := P192.marked_sfinite
  have hF : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} := (by fun_prop : Measurable fun z : S09.SphereMarked => z.2.2) (measurableSet_singleton false)
  have a1 : pairContinuumClass N = 0 ↔ ∀ᵐ z ∂S09.sphereMarkedLaw, z.2.2 = false → ∀ᵐ t ∂(volume : Measure ℝ), (z, t) ∉ N := by
    rw [pairContinuumClass, Measure.measure_prod_null hN, EventuallyEq, ae_restrict_iff' hF]
    refine eventually_congr (ae_of_all _ fun z => imp_congr_right fun _ => ?_)
    change gaussianReal 0 1 (Prod.mk z ⁻¹' N) = 0 ↔ _
    rw [measure_eq_zero_iff_ae_notMem]
    exact ⟨fun h => (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h, fun h => (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le h⟩
  let B : Set S09.SphereMarked := {z | z.2.2 = false ∧ volume (Prod.mk z ⁻¹' N) ≠ 0}
  have hB : MeasurableSet B := hF.inter ((measurable_measure_prodMk_left hN) (measurableSet_singleton (0 : ℝ≥0∞)).compl)
  have a2 : pairContinuumClass N = 0 ↔ S09.sphereMarkedLaw B = 0 := by
    rw [a1, measure_eq_zero_iff_ae_notMem]
    refine eventually_congr (ae_of_all _ fun z => ?_)
    simp only [B, mem_ofPred_eq, not_and, not_not]
    exact imp_congr_right fun _ => (measure_eq_zero_iff_ae_notMem (s := Prod.mk z ⁻¹' N)).symm
  have mB : Measurable fun d => P743.markKernel false d B := (Measure.measurable_coe hB).comp (P743.markKernel_measurable false)
  rw [a2, ← P743.palm_bind false, Measure.bind_apply hB (P743.markKernel_measurable false).aemeasurable,
    lintegral_eq_zero_iff mB, EventuallyEq]
  refine eventually_congr (ae_of_all _ fun d => ?_)
  have mk : Measurable fun p : Marks => (((d.1, d.2.1), p), d.2.2.1, P743.turn false d.2.2.2) := by fun_prop
  change (P782.palmMarks d).map (fun p => (((d.1, d.2.1), p), d.2.2.1, P743.turn false d.2.2.2)) B = 0 ↔ _
  rw [Measure.map_apply mk hB, measure_eq_zero_iff_ae_notMem]
  have hb : P743.turn false d.2.2.2 = d.2.2.2 := by simp [P743.turn]
  rw [hb]
  by_cases hf : d.2.2.2 = false
  · have mN : MeasurableSet {v : Marks × ℝ | ((((d.1, d.2.1), v.1), (d.2.2.1, false)), v.2) ∉ N} :=
      ((by fun_prop : Measurable fun v : Marks × ℝ => ((((d.1, d.2.1), v.1), (d.2.2.1, false)), v.2)) hN).compl
    rw [Measure.ae_ae_comm (p := fun (t : ℝ) (m : Marks) => ((((d.1, d.2.1), m), (d.2.2.1, false)), t) ∉ N) (measurable_swap mN)]
    simp only [hf, forall_const]
    refine eventually_congr (ae_of_all _ fun m => ?_)
    simp only [B, mem_preimage, mem_ofPred_eq, true_and, not_not]
    exact measure_eq_zero_iff_ae_notMem
  · simp [B, hf]

/-- **Class of the law of the moved records with a mixed length.** -/
theorem moved_null {J : Measure CutRecord} [SigmaFinite J] (hg : ∀ᵐ r ∂J, PalmGood r.1)
    (hJ : (J ⊗ₘ freeMarks).map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm)
    {ρ : Measure (CutRecord × ℝ)} [IsProbabilityMeasure ρ] (h1 : ρ ≪ J.prod P494.unif) (h2 : J.prod P494.unif ≪ ρ)
    {N : Set (S09.SphereMarked × ℝ)} (hN : MeasurableSet N) : pairContinuumClass N = 0 ↔
      ∀ᵐ x ∂ρ, ∀ᵐ p ∂redMarks x.1.1, ∀ᵐ s ∂mixedLength, ∀ᵐ m ∂P782.palmMarks (P623.movedPalm x.1.1 p),
        (((((P623.movedPalm x.1.1 p).1, (P623.movedPalm x.1.1 p).2.1), m), ((P623.movedPalm x.1.1 p).2.2.1, false)), heightOf s x.1) ∉ N := by
  have hp := P1361.mixedLength_prob
  let g : (DecoratedPalmPoint × ℝ) × Marks → S09.SphereMarked × ℝ := fun v => ((((v.1.1.1, v.1.1.2.1), v.2), (v.1.1.2.2.1, false)), v.1.2)
  have mg : Measurable g := by fun_prop
  let A : Set (DecoratedPalmPoint × ℝ) := {v | P782.palmMarks v.1 (Prod.mk v ⁻¹' (g ⁻¹' N)) ≠ 0}
  have hA : MeasurableSet A := by
    have := Kernel.measurable_kernel_prodMk_left (κ := P782.palmMarks.comap Prod.fst measurable_fst) (mg hN)
    exact this (measurableSet_singleton (0 : ℝ≥0∞)).compl
  have hA' : ∀ d t, (∀ᵐ m ∂P782.palmMarks d, ((((d.1, d.2.1), m), (d.2.2.1, false)), t) ∉ N) ↔ (d, t) ∉ A := fun d t => by
    simp only [A, mem_ofPred_eq, not_not]
    exact (measure_eq_zero_iff_ae_notMem (s := Prod.mk (d, t) ⁻¹' (g ⁻¹' N))).symm
  let D : Set DecoratedPalmPoint := {d | volume (Prod.mk d ⁻¹' A) = 0}
  have hD : MeasurableSet D := (measurable_measure_prodMk_left hA) (measurableSet_singleton 0)
  have hD' : ∀ d, (∀ᵐ t ∂(volume : Measure ℝ), (d, t) ∉ A) ↔ d ∈ D := fun d => (measure_eq_zero_iff_ae_notMem (s := Prod.mk d ⁻¹' A)).symm
  have e1 : ∀ (r : CutRecord) (p : Marks), (∀ᵐ s ∂mixedLength, (P623.movedPalm r.1 p, heightOf s r) ∉ A) ↔ P623.movedPalm r.1 p ∈ D := fun r p =>
    (log_null (measurable_prodMk_left hA) (Real.log r.2.1.1.1)).trans (hD' _)
  have mv := P782.measurable_movedPalm
  rw [class_null hN]
  simp only [hA', hD', e1]
  -- the right hand side
  have e2 : (∀ᵐ x ∂ρ, ∀ᵐ p ∂redMarks x.1.1, P623.movedPalm x.1.1 p ∈ D) ↔ ∀ᵐ x ∂J.prod P494.unif, ∀ᵐ p ∂redMarks x.1.1, P623.movedPalm x.1.1 p ∈ D :=
    ⟨fun h => h2.ae_le h, fun h => h1.ae_le h⟩
  have pu : IsProbabilityMeasure P494.unif := inferInstance
  have e3 : (∀ᵐ x ∂J.prod P494.unif, ∀ᵐ p ∂redMarks x.1.1, P623.movedPalm x.1.1 p ∈ D) ↔ ∀ᵐ r ∂J, ∀ᵐ p ∂redMarks r.1, P623.movedPalm r.1 p ∈ D := by
    refine ⟨fun h => ?_, fun h => Measure.quasiMeasurePreserving_fst.ae h⟩
    refine (Measure.ae_ae_of_ae_prod h).mono fun r hr => ?_
    exact hr.exists.choose_spec
  have hS : MeasurableSet {d : DecoratedPalmPoint | d.2.2.2 = false → d ∈ D} := by
    have hF : MeasurableSet {d : DecoratedPalmPoint | d.2.2.2 = false} :=
      (by fun_prop : Measurable fun d : DecoratedPalmPoint => d.2.2.2) (measurableSet_singleton false)
    have : {d : DecoratedPalmPoint | d.2.2.2 = false → d ∈ D} = {d | d.2.2.2 = false}ᶜ ∪ D := by
      ext d; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [this]; exact hF.compl.union hD
  have mv' : Measurable fun x : CutRecord × Marks => P623.movedPalm x.1.1 x.2 := mv.comp (measurable_fst.fst.prodMk measurable_snd)
  have e4 : (∀ᵐ d ∂criticalDecoratedPalm, d.2.2.2 = false → d ∈ D) ↔
      ∀ᵐ r ∂J, ∀ᵐ p ∂freeMarks r, (P623.movedPalm r.1 p).2.2.2 = false → P623.movedPalm r.1 p ∈ D := by
    rw [← hJ]
    exact (ae_map_iff mv'.aemeasurable hS).trans (Measure.ae_compProd_iff (mv' hS))
  rw [e2, e3, e4]
  refine eventually_congr (hg.mono fun r hr => ?_)
  have hr0 : redProb r.1 ≠ 0 := by rw [redProb_eq]; exact (hr.sides _).ne'
  refine Iff.trans ?_ (red_ae hr0 (S := {p | P623.movedPalm r.1 p ∈ D}) ((mv.comp measurable_prodMk_left) hD)).symm
  change (∀ᵐ p ∂P782.palmMarks r.1, _) ↔ _
  refine eventually_congr ?_
  filter_upwards [hr.distinct, third_off hr] with p hp ho
  exact imp_congr_left (moved_flag hr hp ho)

end CriticalFK.P1699
#print axioms CriticalFK.P1699.moved_null
