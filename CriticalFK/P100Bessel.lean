import CriticalFK.S05DefsBranch
import ParameterizedWalk.Joint.LaplaceLaws

/-! The squared Bessel law of `S05DefsBranch` is determined by its Laplace transition rule,
and it is invariant under the scaling `w ↦ w (c ·) / c`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05

/-! ## Laplace transforms on the half-line -/

def expTest (m : ℕ) : BoundedContinuousFunction ℝ≥0 ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ≥0 => Real.exp (-(m * (x : ℝ))))
    (by fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      positivity)

theorem expTest_apply (m : ℕ) (x : ℝ≥0) : expTest m x = Real.exp (-(m * (x : ℝ))) := rfl

theorem laplace_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (h : ∀ m : ℕ, ∫ x, Real.exp (-(m * x)) ∂μ = ∫ x, Real.exp (-(m * x)) ∂ν) : μ = ν := by
  have mT := measurable_real_toNNReal
  have key : ∀ (ρ : Measure ℝ), (∀ᵐ x ∂ρ, 0 ≤ x) →
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := fun ρ hρ => by
    rw [Measure.map_map measurable_coe_nnreal_real mT]
    conv_rhs => rw [← Measure.map_id (μ := ρ)]
    exact Measure.map_congr (hρ.mono fun x hx => Real.coe_toNNReal _ hx)
  have hi : ∀ (ρ : Measure ℝ), (∀ᵐ x ∂ρ, 0 ≤ x) → ∀ m : ℕ,
      ∫ x, expTest m x ∂(ρ.map Real.toNNReal) = ∫ x, Real.exp (-(m * x)) ∂ρ := fun ρ hρ m => by
    rw [integral_map mT.aemeasurable (expTest m).continuous.aestronglyMeasurable]
    refine integral_congr_ae (hρ.mono fun x hx => ?_)
    simp only [expTest_apply, Real.coe_toNNReal _ hx]
  have : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine ParameterizedWalk.ext_of_forall_integral_eq_of_multiplicative expTest ?_ ?_ ?_ ?_
    · ext x; simp [expTest_apply]
    · intro a b; ext x
      simp only [expTest_apply, BoundedContinuousFunction.coe_mul, Pi.mul_apply, ← Real.exp_add]
      push_cast; ring_nf
    · intro x y hxy
      refine ⟨1, fun h0 => hxy ?_⟩
      simp only [expTest_apply, Nat.cast_one, one_mul] at h0
      exact NNReal.coe_injective (neg_injective (Real.exp_injective h0))
    · intro m; rw [hi μ hμ, hi ν hν, h m]
  rw [← key μ hμ, ← key ν hν, this]

/-! ## Uniqueness -/

theorem measurable_evalR (t : ℝ≥0) : Measurable fun w : RadialPath => w t :=
  (continuous_eval_const t).measurable

/-- the path read on a finite set of times -/
def frozen (I : Finset ℝ≥0) (w : RadialPath) : ℝ≥0 → ℝ := fun s => if s ∈ I then w s else 0

theorem measurable_frozen (I : Finset ℝ≥0) : Measurable (frozen I) :=
  measurable_pi_iff.2 fun s => by
    unfold frozen; split_ifs
    exacts [measurable_evalR s, measurable_const]

theorem frozen_past {I : Finset ℝ≥0} {s : ℝ≥0} (h : ∀ x ∈ I, x ≤ s) :
    Measurable[radialPast s] (frozen I) := by
  have e : frozen I = (fun v : ℝ≥0 → ℝ => fun x => if x ∈ I then v x else 0) ∘
      fun (w : RadialPath) (r : ℝ≥0) => w (min r s) := by
    funext w x
    simp only [frozen, Function.comp]
    split_ifs with hx
    · rw [min_eq_left (h x hx)]
    · rfl
  rw [e]
  refine Measurable.comp (measurable_pi_iff.2 fun x => ?_) (comap_measurable _)
  split_ifs
  exacts [measurable_pi_apply x, measurable_const]

theorem past_le (s : ℝ≥0) : radialPast s ≤ (inferInstance : MeasurableSpace RadialPath) := by
  unfold radialPast
  refine measurable_iff_comap_le.1 (measurable_pi_iff.2 fun x => measurable_evalR _)

theorem step_law {δ : ℝ} {P Q : Measure RadialPath} (hP : IsSquaredBessel δ P)
    (hQ : IsSquaredBessel δ Q) {I : Finset ℝ≥0} {s a : ℝ≥0} (hs : s ∈ I) (hI : ∀ x ∈ I, x ≤ s)
    (hsa : s ≤ a) (h : P.map (frozen I) = Q.map (frozen I)) :
    P.map (fun w => (frozen I w, w a)) = Q.map (fun w => (frozen I w, w a)) := by
  have p1 := hP.1
  have q1 := hQ.1
  have mI := measurable_frozen I
  have ma := measurable_evalR a
  have mp : Measurable fun w : RadialPath => (frozen I w, w a) := mI.prodMk ma
  refine Measure.ext_prod fun {B C} hB hC => ?_
  have cyl : ∀ (R : Measure RadialPath), R.map (fun w => (frozen I w, w a)) (B ×ˢ C) =
      ((R.restrict (frozen I ⁻¹' B)).map (fun w => w a)) C := fun R => by
    rw [Measure.map_apply mp (hB.prod hC), Measure.map_apply ma hC,
      Measure.restrict_apply (ma hC), inter_comm]
    rfl
  rw [cyl P, cyl Q]
  congr 1
  have pos : ∀ {R : Measure RadialPath}, IsSquaredBessel δ R →
      ∀ᵐ x ∂((R.restrict (frozen I ⁻¹' B)).map fun w => w a), 0 ≤ x := fun {R} hR => by
    refine (ae_map_iff ma.aemeasurable (measurableSet_le measurable_const measurable_id)).2 ?_
    exact ae_restrict_of_ae (hR.2.1.mono fun w hw => hw.2 a)
  refine laplace_ext (pos hP) (pos hQ) fun m => ?_
  -- the kernel read at time `s`
  let k : (ℝ≥0 → ℝ) → ℝ := fun v => (1 + 2 * (m : ℝ) * ((a : ℝ) - s)) ^ (-δ / 2) *
      Real.exp (-(m : ℝ) * v s / (1 + 2 * (m : ℝ) * ((a : ℝ) - s)))
  have mk : Measurable k := by
    refine Measurable.const_mul (Measurable.exp ?_) _
    exact ((measurable_pi_apply s).const_mul _).div_const _
  have one : ∀ {R : Measure RadialPath}, IsSquaredBessel δ R →
      ∫ x, Real.exp (-(m * x)) ∂((R.restrict (frozen I ⁻¹' B)).map fun w => w a) =
        ∫ v in B, k v ∂(R.map (frozen I)) := fun {R} hR => by
    rw [integral_map ma.aemeasurable (by fun_prop : Continuous fun x : ℝ =>
      Real.exp (-(m * x))).aestronglyMeasurable,
      setIntegral_map hB mk.aestronglyMeasurable mI.aemeasurable]
    have := hR.2.2 s a hsa _ (frozen_past hI hB) m (Nat.cast_nonneg m)
    simp only [neg_mul] at this ⊢
    rw [this]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [k, frozen, hs, ite_true, neg_mul]
  rw [one hP, one hQ, h]

theorem frozen_law {δ : ℝ} {P Q : Measure RadialPath} (hP : IsSquaredBessel δ P)
    (hQ : IsSquaredBessel δ Q) (I : Finset ℝ≥0) :
    P.map (frozen (insert 0 I)) = Q.map (frozen (insert 0 I)) := by
  classical
  have p1 := hP.1
  have q1 := hQ.1
  induction I using Finset.induction_on_max with
  | empty =>
    have e : ∀ {R : Measure RadialPath}, IsSquaredBessel δ R →
        R.map (frozen (insert 0 ∅)) = R.map (fun _ => (0 : ℝ≥0 → ℝ)) := fun {R} hR => by
      refine Measure.map_congr (hR.2.1.mono fun w hw => ?_)
      funext s
      simp only [frozen, Finset.mem_insert, Finset.notMem_empty, or_false, Pi.zero_apply]
      split_ifs with hs
      · rw [hs, hw.1]
      · rfl
    rw [e hP, e hQ, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | insert a s hmax ih =>
    set I := insert 0 s
    have hne : I.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    have hle : I.max' hne ≤ a := by
      refine Finset.max'_le _ _ _ fun x hx => ?_
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [zero_le, (hmax x hx).le]
    have st := step_law hP hQ (Finset.max'_mem I hne) (fun x hx => Finset.le_max' I x hx) hle ih
    let G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0 → ℝ := fun p r => if r = a then p.2 else p.1 r
    have mG : Measurable G := measurable_pi_iff.2 fun r => by
      by_cases hr : r = a
      · simp only [G, hr, ite_true]; exact measurable_snd
      · simp only [G, hr, ite_false]; exact (measurable_pi_apply r).comp measurable_fst
    have eG : frozen (insert 0 (insert a s)) = G ∘ fun w => (frozen I w, w a) := by
      funext w r
      simp only [frozen, G, Function.comp, I, Finset.mem_insert]
      by_cases hr : r = a
      · simp [hr]
      · simp [hr]
    have mp : Measurable fun w : RadialPath => (frozen I w, w a) :=
      (measurable_frozen I).prodMk (measurable_evalR a)
    rw [eG, ← Measure.map_map mG mp, ← Measure.map_map mG mp, st]

/-- **Uniqueness.** -/
theorem bessel_unique {δ : ℝ} {P Q : Measure RadialPath} (hP : IsSquaredBessel δ P)
    (hQ : IsSquaredBessel δ Q) : P = Q := by
  have p1 := hP.1
  have q1 := hQ.1
  let j : RadialPath → ℝ≥0 → ℝ := fun w s => w s
  have mj : Measurable j := measurable_pi_iff.2 measurable_evalR
  have pr : ∀ {R : Measure RadialPath} (I : Finset ℝ≥0), (R.map j).map I.restrict =
      (R.map (frozen (insert 0 I))).map I.restrict := fun {R} I => by
    have mr : Measurable (I.restrict (π := fun _ => ℝ)) := I.measurable_restrict
    rw [Measure.map_map mr mj, Measure.map_map mr (measurable_frozen _)]
    congr 1
    funext w ⟨x, hx⟩
    simp [j, frozen, Finset.restrict, hx]
  have e : P.map j = Q.map j := by
    have : ∀ I : Finset ℝ≥0, IsFiniteMeasure ((P.map j).map (I.restrict (π := fun _ => ℝ))) :=
      fun I => inferInstance
    refine IsProjectiveLimit.unique (P := fun I => (P.map j).map I.restrict)
      (fun I => rfl) fun I => ?_
    exact (pr (R := Q) I).trans ((congrArg _ (frozen_law hP hQ I)).symm.trans (pr (R := P) I).symm)
  have hm : ∀ A : Set RadialPath, MeasurableSet A →
      MeasurableSet[MeasurableSpace.comap j inferInstance] A := by
    change ContinuousMap.measurableSpace ≤ _
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun a => ?_
    have : Measurable[MeasurableSpace.comap j inferInstance] fun w : RadialPath => w a :=
      (measurable_pi_apply a).comp (comap_measurable j)
    exact this.comap_le
  ext A hA
  obtain ⟨B, hB, rfl⟩ := hm A hA
  rw [← Measure.map_apply mj hB, ← Measure.map_apply mj hB, e]

/-! ## Scaling -/

def scaleP (c : ℝ≥0) (w : RadialPath) : RadialPath :=
  ⟨fun t => w (c * t) / c, by fun_prop⟩

theorem scaleP_apply (c : ℝ≥0) (w : RadialPath) (t : ℝ≥0) : scaleP c w t = w (c * t) / c := rfl

theorem measurable_scaleP (c : ℝ≥0) : Measurable (scaleP c) :=
  ContinuousMap.measurable_iff_eval.2 fun t => (measurable_evalR (c * t)).div_const _

theorem scale_past {c : ℝ≥0} {s : ℝ≥0} {A : Set RadialPath} (hA : MeasurableSet[radialPast s] A) :
    MeasurableSet[radialPast (c * s)] (scaleP c ⁻¹' A) := by
  obtain ⟨B, hB, rfl⟩ := hA
  let r : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun v x => v (c * x) / c
  have mr : Measurable r := measurable_pi_iff.2 fun x => (measurable_pi_apply (c * x)).div_const _
  refine ⟨r ⁻¹' B, mr hB, ?_⟩
  ext w
  have : (fun x : ℝ≥0 => (scaleP c w) (min x s)) = r fun x => w (min x (c * s)) := by
    funext x
    simp only [scaleP_apply, r, mul_min]
  simp only [mem_preimage]
  rw [this]

theorem scale_bessel {δ : ℝ} {P : Measure RadialPath} (hP : IsSquaredBessel δ P) {c : ℝ≥0}
    (hc : 0 < c) : IsSquaredBessel δ (P.map (scaleP c)) := by
  have p1 := hP.1
  have mS := measurable_scaleP c
  have hc' : (0 : ℝ) < c := hc
  refine ⟨inferInstance, ?_, fun s t hst A hA q hq => ?_⟩
  · have cl : IsClosed {w : RadialPath | w 0 = 0 ∧ ∀ t, 0 ≤ w t} := by
      have e : {w : RadialPath | w 0 = 0 ∧ ∀ t, 0 ≤ w t} =
          {w | w 0 = 0} ∩ ⋂ t, {w | 0 ≤ w t} := by ext; simp
      rw [e]
      exact (isClosed_eq (continuous_eval_const _) continuous_const).inter
        (isClosed_iInter fun t => isClosed_le continuous_const (continuous_eval_const _))
    refine (ae_map_iff mS.aemeasurable cl.measurableSet).2 (hP.2.1.mono fun w hw => ?_)
    exact ⟨by simp [scaleP_apply, hw.1], fun t => div_nonneg (hw.2 _) hc'.le⟩
  · have mA : MeasurableSet A := past_le s _ hA
    have m1 : Measurable fun w : RadialPath => Real.exp (-q * w t) :=
      ((measurable_evalR t).const_mul _).exp
    have m2 : Measurable fun w : RadialPath => (1 + 2 * q * ((t : ℝ) - s)) ^ (-δ / 2) *
        Real.exp (-q * w s / (1 + 2 * q * ((t : ℝ) - s))) :=
      ((((measurable_evalR s).const_mul _).div_const _).exp).const_mul _
    rw [setIntegral_map mA m1.aestronglyMeasurable mS.aemeasurable,
      setIntegral_map mA m2.aestronglyMeasurable mS.aemeasurable]
    have := hP.2.2 (c * s) (c * t) (mul_le_mul_right hst c) _ (scale_past hA) (q / c)
      (div_nonneg hq hc'.le)
    have f : 1 + 2 * (q / c) * (((c * t : ℝ≥0) : ℝ) - ((c * s : ℝ≥0) : ℝ)) =
        1 + 2 * q * ((t : ℝ) - s) := by push_cast; field_simp
    rw [f] at this
    refine Eq.trans ?_ (this.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [scaleP_apply]; congr 1; ring
    · refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [scaleP_apply]; congr 3; ring

theorem squaredBessel_scale (δ : ℝ) {c : ℝ≥0} (hc : 0 < c) :
    (squaredBessel δ).map (scaleP c) = squaredBessel δ := by
  unfold squaredBessel
  split_ifs with h
  · exact bessel_unique (scale_bessel h.choose_spec hc) h.choose_spec
  · simp

theorem mp_scaleP (δ : ℝ) {c : ℝ≥0} (hc : 0 < c) :
    MeasurePreserving (scaleP c) (squaredBessel δ) (squaredBessel δ) :=
  ⟨measurable_scaleP c, squaredBessel_scale δ hc⟩

end CriticalFK.P100
#print axioms CriticalFK.P100.mp_scaleP
