import CriticalFK.P210Incr
import CriticalFK.P210Max

/-! P210 (Lemma 6.5): the increments of the means are orthogonal, so for almost every sample almost
every point of the half-plane lies in a cell of finite depth. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib

/-- A function with integral zero on all rectangles of `Y` is orthogonal to the functions of `Y`. -/
theorem orth {Ω A B : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] {ν : Measure Ω} [IsFiniteMeasure ν] {Y : Ω → A × B}
    (hY : Measurable Y) {D : Ω → ℝ} (hD : Integrable D ν) (h : ∀ s t, MeasurableSet s → MeasurableSet t → ∫ ω in Y ⁻¹' (s ×ˢ t), D ω ∂ν = 0)
    {g : A × B → ℝ} (hg : Measurable g) (hi : Integrable (fun ω => g (Y ω) * D ω) ν) : ∫ ω, g (Y ω) * D ω ∂ν = 0 := by
  have hall : ∀ T, MeasurableSet T → ∫ ω in Y ⁻¹' T, D ω ∂ν = 0 := by
    intro T hT
    induction T, hT using MeasurableSpace.induction_on_inter (generateFrom_prod (α := A) (β := B)).symm isPiSystem_prod with
    | empty => simp
    | basic T hT =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hT
      exact h s t hs ht
    | compl T hT ih =>
      have h1 := integral_add_compl (hY hT) hD
      have h2 := h univ univ MeasurableSet.univ MeasurableSet.univ
      rw [univ_prod_univ, preimage_univ, Measure.restrict_univ] at h2
      rw [ih, zero_add, h2] at h1
      exact h1
    | iUnion f hd hf ih =>
      rw [preimage_iUnion, integral_iUnion (fun i => hY (hf i)) (fun i j hij => (hd hij).preimage Y) hD.integrableOn]
      simp [ih]
  have hm : MeasurableSpace.comap Y inferInstance ≤ mΩ := hY.comap_le
  have h1 : (fun _ : Ω => (0 : ℝ)) =ᵐ[ν] ν[D | MeasurableSpace.comap Y inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hD (fun _ _ _ => (integrable_const (0 : ℝ)).integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_const.aestronglyMeasurable
    obtain ⟨T, hT, rfl⟩ := hs
    rw [hall T hT]; simp
  have hgm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] fun ω => g (Y ω) := (hg.comp (comap_measurable Y)).stronglyMeasurable
  have h2 := condExp_mul_of_stronglyMeasurable_left (μ := ν) hgm hi hD
  have h3 := integral_condExp (μ := ν) (f := (fun ω => g (Y ω)) * D) hm
  refine Eq.trans h3.symm ((integral_congr_ae h2).trans ((integral_congr_ae (h1.mono fun ω hω => ?_)).trans (integral_zero _ _)))
  show g (Y ω) * (ν[D | MeasurableSpace.comap Y inferInstance]) ω = 0
  rw [← hω, mul_zero]

/-- The truncation to the depths smaller than `n`. -/
def tr (n : ℕ) (z : Cvs) : Cvs := fun j => if j < n then z j else fun _ => default

theorem measurable_tr (n : ℕ) : Measurable (tr n) := measurable_pi_iff.2 fun j => by
  unfold tr
  by_cases h : j < n
  · simp only [h, ite_true]; exact measurable_pi_apply j
  · simp only [h, ite_false]; exact measurable_const

theorem tr_past (n : ℕ) (ω : Smp) : tr n (past (n + 1) ω) = past n ω := by
  funext j
  unfold tr past
  by_cases h : j < n
  · simp [h, Nat.lt_succ_of_lt h]
  · simp [h]

theorem past_next (n : ℕ) (B : Set Cvs) : past n ⁻¹' B = past (n + 1) ⁻¹' (tr n ⁻¹' B) := by
  ext ω; show past n ω ∈ B ↔ tr n (past (n + 1) ω) ∈ B; rw [tr_past]

theorem E_mul_int (n : ℕ) (Φ : HTest) (S : Set Smp) : Integrable (fun p : Smp × ℂ => E n p * Φ p.2) ((smp.restrict S).prod volume) := by
  have hΦ : Integrable Φ := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  exact (hΦ.comp_snd (smp.restrict S)).bdd_mul (c := lam 4) (measurable_E n).aestronglyMeasurable (ae_of_all _ fun p => abs_E n p)

/-- The increments have mean zero given the past, at almost every point. -/
theorem incr_zero (n : ℕ) {B : Set Cvs} (hB : MeasurableSet B) :
    ∀ᵐ w ∂(volume : Measure ℂ), w ∈ H → ∫ ω in past n ⁻¹' B, (E (n + 1) (ω, w) - E n (ω, w)) ∂smp = 0 := by
  let S := past n ⁻¹' B
  let f : ℂ → ℝ := fun w => ∫ ω in S, (E (n + 1) (ω, w) - E n (ω, w)) ∂smp
  have hjm : Measurable (Function.uncurry fun (w : ℂ) (ω : Smp) => E (n + 1) (ω, w) - E n (ω, w)) :=
    ((measurable_E (n + 1)).sub (measurable_E n)).comp measurable_swap
  have hsm : StronglyMeasurable f := hjm.stronglyMeasurable.integral_prod_right (ν := smp.restrict S)
  have hb : ∀ w, |f w| ≤ 2 * lam 4 := fun w => by
    have h1 := norm_integral_le_of_norm_le_const (μ := smp.restrict S) (f := fun ω => E (n + 1) (ω, w) - E n (ω, w)) (C := 2 * lam 4)
      (ae_of_all _ fun ω => (norm_sub_le _ _).trans (by have := abs_E (n + 1) (ω, w); have := abs_E n (ω, w); rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith))
    refine h1.trans ?_
    have h2 : (smp.restrict S).real univ ≤ 1 := measureReal_le_one_of _
    nlinarith [Ty.lam_pos]
  have hloc : LocallyIntegrableOn f H := by
    refine ((locallyIntegrable_const (2 * lam 4)).mono hsm.aestronglyMeasurable (ae_of_all _ fun w => ?_)).locallyIntegrableOn H
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hb w).trans (le_abs_self _)
  refine hWin.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g h1 h2 h3 => ?_
  let Φ : HTest := ⟨g, h1, h2, h3⟩
  have key : ∀ k, n ≤ k → ∫ w, Φ w * ∫ ω in S, E k (ω, w) ∂smp = ∫ ω in S, ω 0 () Φ ∂smp := fun k hk => by
    have hS : ∃ B', MeasurableSet B' ∧ S = past k ⁻¹' B' := by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨B, hB, rfl⟩
      | succ k hk ih => obtain ⟨B', a, b⟩ := ih; exact ⟨_, measurable_tr k a, b.trans (past_next k B')⟩
    obtain ⟨B', a, b⟩ := hS
    have e1 : ∫ ω in S, (∫ w, E k (ω, w) * Φ w) ∂smp = ∫ ω in S, ω 0 () Φ ∂smp := by
      rw [b, mean_id k Φ a]
      refine setIntegral_congr_ae ((measurable_past k) a) (ae_Sm.mono fun ω h _ => ?_)
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show mnS k (cv ω, w) * _ = _
      rw [mnS, ite_eq_left (h k)]
    rw [← e1, integral_integral_swap (f := fun ω w => E k (ω, w) * Φ w) (E_mul_int k Φ S)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show Φ w * _ = _
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hE : ∀ k w, Integrable (fun ω => E k (ω, w)) (smp.restrict S) := fun k w =>
    Integrable.of_bound ((measurable_E k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (lam 4) (ae_of_all _ fun ω => abs_E k _)
  have hΦi : ∀ k, Integrable fun w => Φ w * ∫ ω in S, E k (ω, w) ∂smp := fun k => by
    have h4 := (E_mul_int k Φ S).integral_prod_right
    refine h4.congr (ae_of_all _ fun w => ?_)
    show ∫ ω in S, E k (ω, w) * Φ w ∂smp = _
    rw [integral_mul_const, mul_comm]
  calc ∫ w, g w • f w = ∫ w, (Φ w * ∫ ω in S, E (n + 1) (ω, w) ∂smp) - (Φ w * ∫ ω in S, E n (ω, w) ∂smp) := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        show g w * _ = g w * _ - g w * _
        rw [← mul_sub, ← integral_sub (hE _ _) (hE _ _)]
    _ = 0 := by rw [integral_sub (hΦi _) (hΦi _), key _ (by omega), key _ le_rfl, sub_self]
where measureReal_le_one_of (S : Set Smp) : (smp.restrict S).real univ ≤ 1 := by
        rw [measureReal_restrict_apply_univ]; exact measureReal_le_one

end CriticalFK.P210
