import CriticalFK.P210Limit

/-! P210 (Lemma 6.5): given all curves, the root field has the Gaussian law with the constants `±λ`
in the cells and the Green function of the cells. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5K (gCF)

theorem ae_thin : ∀ᵐ ω ∂smp, Thin (cv ω) := ae_fine.and absorb

def chl (Φ : HTest) (ω : Smp) : ℂ := gCF (win (cls (cv ω))) (mlim (cv ω)) Φ

theorem norm_gcf {V : Window} (hV : (V : Set ℂ) ⊆ H) (m : ℂ → ℝ) (Φ : HTest) : ‖gCF V m Φ‖ ≤ 1 := by
  unfold gCF
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have h1 : 0 ≤ QuantumZipper.zeroGFFTestCov (V : Set ℂ) Φ Φ := green_nonneg V.isOpen hV Φ
  rw [Complex.sub_re, Complex.ofReal_re, mul_comm, Complex.re_ofReal_mul, Complex.I_re]
  linarith

theorem chr_lim (Φ : HTest) {ω : Smp} (h : Thin (cv ω)) : Tendsto (fun n => chr n Φ ω) atTop (𝓝 (chl Φ ω)) := by
  unfold chr chl gCF
  refine (Complex.continuous_exp.tendsto _).comp (Tendsto.sub ?_ ?_)
  · exact ((Complex.continuous_ofReal.tendsto _).comp (mean_lim h Φ)).const_mul _
  · refine (Complex.continuous_ofReal.tendsto _).comp (Tendsto.const_mul _ ?_)
    have h1 := green_lim h Φ
    have e : ∀ n, (outW (cv ω) n : Set ℂ) = out (cv ω) n := fun n => coe_outW (h.1 n)
    simp only [e]
    rw [show ((win (cls (cv ω)) : Window) : Set ℂ) = cls (cv ω) from (isOpen_cls h.1).interior_eq]
    exact h1

theorem chl_meas (Φ : HTest) : AEStronglyMeasurable (chl Φ) smp :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n => (depth_char n Φ).1) (ae_thin.mono fun _ h => chr_lim Φ h)

theorem chl_norm (Φ : HTest) {ω : Smp} (h : Thin (cv ω)) : ‖chl Φ ω‖ ≤ 1 :=
  norm_gcf (by rw [show ((win (cls (cv ω)) : Window) : Set ℂ) = cls (cv ω) from (isOpen_cls h.1).interior_eq]; exact cls_sub h.1) _ _

theorem chr_norm (n : ℕ) (Φ : HTest) {ω : Smp} (h : Thin (cv ω)) : ‖chr n Φ ω‖ ≤ 1 :=
  norm_gcf (by rw [coe_outW (h.1 n)]; exact out_sub (h.1 n)) _ _

theorem past_tr (n : ℕ) (ω : Smp) : tr n (cv ω) = past n ω := rfl

theorem exp_meas (Φ : HTest) : Measurable fun ω : Smp => Complex.exp (Complex.I * (ω 0 () Φ : ℂ)) :=
  (ev_meas Φ).comp ((measurable_pi_apply _).comp (measurable_pi_apply 0))

theorem all_char_past (Φ : HTest) (n : ℕ) {B : Set Cvs} (hB : MeasurableSet B) :
    ∫ ω in past n ⁻¹' B, Complex.exp (Complex.I * (ω 0 () Φ : ℂ)) ∂smp = ∫ ω in past n ⁻¹' B, chl Φ ω ∂smp := by
  have h1 : ∀ k, n ≤ k → ∃ B', MeasurableSet B' ∧ past n ⁻¹' B = past k ⁻¹' B' := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨B, hB, rfl⟩
    | succ k hk ih => obtain ⟨B', a, b⟩ := ih; exact ⟨_, measurable_tr k a, b.trans (past_next k B')⟩
  have h2 : ∀ k, n ≤ k → ∫ ω in past n ⁻¹' B, chr k Φ ω ∂smp = ∫ ω in past n ⁻¹' B, Complex.exp (Complex.I * (ω 0 () Φ : ℂ)) ∂smp := fun k hk => by
    obtain ⟨B', a, b⟩ := h1 k hk
    rw [b]; exact ((depth_char k Φ).2 a).symm
  have h3 : Tendsto (fun k => ∫ ω in past n ⁻¹' B, chr k Φ ω ∂smp) atTop (𝓝 (∫ ω in past n ⁻¹' B, chl Φ ω ∂smp)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => (depth_char k Φ).1.restrict) (integrable_const _)
      (fun k => ae_restrict_of_ae (ae_thin.mono fun ω h => chr_norm k Φ h)) (ae_restrict_of_ae (ae_thin.mono fun ω h => chr_lim Φ h))
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k hk => (h2 k hk).symm)) h3

/-- The events of finite depth. -/
def fin : Set (Set Cvs) := {T | ∃ n B, MeasurableSet B ∧ T = tr n ⁻¹' B}

theorem tr_tr {n m : ℕ} (h : n ≤ m) (z : Cvs) : tr n (tr m z) = tr n z := by
  funext j; unfold tr
  by_cases hj : j < n
  · simp [hj, hj.trans_le h]
  · simp [hj]

theorem fin_pi : IsPiSystem fin := by
  rintro _ ⟨n, B, hB, rfl⟩ _ ⟨m, B', hB', rfl⟩ -
  refine ⟨max n m, tr n ⁻¹' B ∩ tr m ⁻¹' B', (measurable_tr n hB).inter (measurable_tr m hB'), ?_⟩
  ext z
  simp only [mem_inter_iff, mem_preimage, tr_tr (le_max_left n m), tr_tr (le_max_right n m)]

theorem fin_gen : (inferInstance : MeasurableSpace Cvs) = MeasurableSpace.generateFrom fin := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun j => ?_
    rintro _ ⟨s, hs, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨j + 1, (fun z : Cvs => z j) ⁻¹' s, measurable_pi_apply j hs, ?_⟩
    ext z
    show z j ∈ s ↔ tr (j + 1) z j ∈ s
    unfold tr; rw [ite_eq_left (Nat.lt_succ_self j)]
  · rintro _ ⟨n, B, hB, rfl⟩
    exact measurable_tr n hB

/-- **The coupling with all cells.** -/
theorem all_char (Φ : HTest) {T : Set Cvs} (hT : MeasurableSet T) :
    ∫ ω in cv ⁻¹' T, Complex.exp (Complex.I * (ω 0 () Φ : ℂ)) ∂smp = ∫ ω in cv ⁻¹' T, chl Φ ω ∂smp := by
  have i1 : Integrable (fun ω : Smp => Complex.exp (Complex.I * (ω 0 () Φ : ℂ))) smp :=
    Integrable.of_bound (exp_meas Φ).aestronglyMeasurable 1 (ae_of_all _ fun ω => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have i2 : Integrable (chl Φ) smp := Integrable.of_bound (chl_meas Φ) 1 (ae_thin.mono fun ω h => chl_norm Φ h)
  induction T, hT using MeasurableSpace.induction_on_inter fin_gen fin_pi with
  | empty => simp
  | basic T hT =>
    obtain ⟨n, B, hB, rfl⟩ := hT
    exact all_char_past Φ n hB
  | compl T hT ih =>
    have h1 := integral_add_compl (measurable_cvs hT) i1
    have h2 := integral_add_compl (measurable_cvs hT) i2
    have h3 := all_char_past Φ 0 (B := univ) MeasurableSet.univ
    rw [preimage_univ, Measure.restrict_univ] at h3
    rw [ih, h3, ← h2] at h1
    exact add_left_cancel h1
  | iUnion f hd hf ih =>
    rw [preimage_iUnion, integral_iUnion (fun i => measurable_cvs (hf i)) (fun i j hij => (hd hij).preimage cv) i1.integrableOn,
      integral_iUnion (fun i => measurable_cvs (hf i)) (fun i j hij => (hd hij).preimage cv) i2.integrableOn]
    simp [ih]

end CriticalFK.P210
