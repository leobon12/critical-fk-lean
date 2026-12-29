import CriticalFK.P07OUBridgeKernel
import CriticalFK.P07EndpointLaw

/-! Finite families of Gaussian paths: independence, uniqueness of the law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace CriticalFK.P200
open MoT.S03F3

/-- Centered Gaussian path law with covariance `c` (no growth condition). -/
structure PathG (Q : Measure C(ℝ, ℝ)) (c : ℝ → ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure Q
  gauss : IsGaussianProcess (fun (t : ℝ) (X : C(ℝ, ℝ)) => X t) Q
  mean : ∀ t, ∫ X, X t ∂Q = 0
  cov : ∀ s t, cov[fun X => X s, fun X => X t; Q] = c s t

theorem PathG.memLp {Q : Measure C(ℝ, ℝ)} {c : ℝ → ℝ → ℝ} (H : PathG Q c) (t : ℝ) :
    MemLp (fun X : C(ℝ, ℝ) => X t) 2 Q := (H.gauss.hasGaussianLaw_eval t).memLp_two

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem family_ext {μ ν : Measure (ι → C(ℝ, ℝ))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ J : Finset (ι × ℝ), μ.map (fun X (k : J) => X k.1.1 k.1.2) =
      ν.map (fun X (k : J) => X k.1.1 k.1.2)) : μ = ν := by
  let ev : (ι → C(ℝ, ℝ)) → ι × ℝ → ℝ := fun X k => X k.1 k.2
  have hev : Measurable ev :=
    measurable_pi_iff.2 fun k => (measurable_coord k.2).comp (measurable_pi_apply k.1)
  have hmap : μ.map ev = ν.map ev := by
    have h1 : IsProbabilityMeasure (μ.map ev) := inferInstance
    have h2 : IsProbabilityMeasure (ν.map ev) := inferInstance
    refine IsProjectiveLimit.unique (P := fun I : Finset (ι × ℝ) => (μ.map ev).map I.restrict)
      (fun I => rfl) fun I => ?_
    show (ν.map ev).map I.restrict = (μ.map ev).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hev,
      Measure.map_map (Finset.measurable_restrict I) hev]
    exact (h I).symm
  have hsig : (MeasurableSpace.pi : MeasurableSpace (ι → C(ℝ, ℝ))) ≤
      MeasurableSpace.comap ev MeasurableSpace.pi := by
    refine iSup_le fun i => ?_
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun x => ?_
    rintro s ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    exact ⟨(fun f => f (i, x)) ⁻¹' T, measurable_pi_apply (i, x) hT, rfl⟩
  ext s hs
  obtain ⟨T, hT, rfl⟩ := hsig s hs
  rw [← Measure.map_apply hev hT, hmap, Measure.map_apply hev hT]

omit [Fintype ι] [DecidableEq ι] in
/-- Two centered Gaussian families with the same covariance have the same law. -/
theorem family_eq {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {F : Ω → ι → C(ℝ, ℝ)} {F' : Ω' → ι → C(ℝ, ℝ)} (hF : Measurable F) (hF' : Measurable F')
    (hG : ∀ J : Finset (ι × ℝ), HasGaussianLaw (fun ω (k : J) => F ω k.1.1 k.1.2) P)
    (hG' : ∀ J : Finset (ι × ℝ), HasGaussianLaw (fun ω (k : J) => F' ω k.1.1 k.1.2) P')
    (hm : ∀ i t, ∫ ω, F ω i t ∂P = 0) (hm' : ∀ i t, ∫ ω, F' ω i t ∂P' = 0)
    (hc : ∀ i s j t, cov[fun ω => F ω i s, fun ω => F ω j t; P] =
      cov[fun ω => F' ω i s, fun ω => F' ω j t; P']) : P.map F = P'.map F' := by
  have he (i : ι) (t : ℝ) : Measurable fun X : ι → C(ℝ, ℝ) => X i t :=
    (measurable_coord t).comp (measurable_pi_apply i)
  apply family_ext
  intro J
  have hr : Measurable fun (X : ι → C(ℝ, ℝ)) (k : J) => X k.1.1 k.1.2 :=
    measurable_pi_iff.2 fun k => he _ _
  rw [Measure.map_map hr hF, Measure.map_map hr hF']
  exact QuantumZipper.WedgeRes.map_eq_of_gaussian_vec
    (U := fun (k : J) ω => F ω k.1.1 k.1.2) (V := fun (k : J) ω => F' ω k.1.1 k.1.2)
    (hG J) (hG' J) (fun k => (he _ _).comp hF) (fun k => (he _ _).comp hF')
    (fun k => ((hG J).eval k).memLp_two) (fun k => ((hG' J).eval k).memLp_two)
    (fun k => hm _ _) (fun k => hm' _ _) (fun k l => hc _ _ _ _)

section Independent
variable {Q : Measure C(ℝ, ℝ)} {c : ℝ → ℝ → ℝ} (H : PathG Q c)
include H

omit [DecidableEq ι] in
theorem pi_gaussian (J : Finset (ι × ℝ)) :
    HasGaussianLaw (fun (Z : ι → C(ℝ, ℝ)) (k : J) => Z k.1.1 k.1.2)
      (Measure.pi fun _ : ι => Q) := by
  have := H.prob
  let Y : ι → (ι → C(ℝ, ℝ)) → J → ℝ := fun i Z k => Z i k.1.2
  have hr : Measurable fun (X : C(ℝ, ℝ)) (k : J) => X k.1.2 :=
    measurable_pi_iff.2 fun k => measurable_coord _
  have h0 : HasGaussianLaw (fun (X : C(ℝ, ℝ)) (k : J) => X k.1.2) Q :=
    P07.Gaussian.finite_process (H.gauss.comp_right fun k : J => k.1.2)
  have h1 (i : ι) : HasGaussianLaw (Y i) (Measure.pi fun _ : ι => Q) := by
    have e : (Measure.pi fun _ : ι => Q).map (Y i) =
        Q.map (fun (X : C(ℝ, ℝ)) (k : J) => X k.1.2) := by
      calc _ = ((Measure.pi fun _ : ι => Q).map (Function.eval i)).map
            (fun (X : C(ℝ, ℝ)) (k : J) => X k.1.2) :=
          (Measure.map_map hr (measurable_pi_apply i)).symm
        _ = _ := by rw [(measurePreserving_eval (fun _ : ι => Q) i).map_eq]
    have hY : Measurable (Y i) := hr.comp (measurable_pi_apply i)
    exact ⟨hY.aemeasurable, by rw [e]; exact h0.isGaussian_map⟩
  have h2 : iIndepFun Y (Measure.pi fun _ : ι => Q) :=
    iIndepFun_pi (X := fun _ : ι => fun (X : C(ℝ, ℝ)) (k : J) => X k.1.2)
      fun _ => hr.aemeasurable
  exact (h2.hasGaussianLaw h1).map
    { toFun := fun x k => x k.1.1 k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [DecidableEq ι] in
theorem pi_memLp (i : ι) (t : ℝ) :
    MemLp (fun Z : ι → C(ℝ, ℝ) => Z i t) 2 (Measure.pi fun _ : ι => Q) := by
  have := H.prob
  exact (H.memLp t).comp_measurePreserving (measurePreserving_eval (fun _ : ι => Q) i)

omit [DecidableEq ι] in
theorem pi_mean (i : ι) (t : ℝ) :
    ∫ Z : ι → C(ℝ, ℝ), Z i t ∂(Measure.pi fun _ : ι => Q) = 0 := by
  have := H.prob
  have h := integral_map (μ := Measure.pi fun _ : ι => Q) (measurable_pi_apply i).aemeasurable
    (measurable_coord t).aestronglyMeasurable
  exact h.symm.trans (by
    rw [show (Measure.pi fun _ : ι => Q).map (fun Z => Z i) = Q from
      (measurePreserving_eval (fun _ : ι => Q) i).map_eq]; exact H.mean t)

theorem pi_cov (i j : ι) (s t : ℝ) :
    cov[fun Z : ι → C(ℝ, ℝ) => Z i s, fun Z => Z j t; Measure.pi fun _ : ι => Q] =
      if i = j then c s t else 0 := by
  have := H.prob
  split_ifs with hij
  · subst hij
    have h := covariance_map (μ := Measure.pi fun _ : ι => Q) (Z := fun Z => Z i)
      (measurable_coord s).aestronglyMeasurable (measurable_coord t).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable
    exact h.symm.trans (by
      rw [show (Measure.pi fun _ : ι => Q).map (fun Z => Z i) = Q from
        (measurePreserving_eval (fun _ : ι => Q) i).map_eq]; exact H.cov s t)
  · have hi := (iIndepFun_pi (μ := fun _ : ι => Q)
      (X := fun _ : ι => (id : C(ℝ, ℝ) → C(ℝ, ℝ))) fun _ => aemeasurable_id).indepFun hij
    exact (hi.comp (measurable_coord s) (measurable_coord t)).covariance_eq_zero
      (pi_memLp H i s) (pi_memLp H j t)

end Independent
end CriticalFK.P200
