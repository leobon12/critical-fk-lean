import CriticalFK.P285Bead
import CriticalFK.P284Scale
import CriticalFK.P99Critical
import CriticalFK.P99Affine
import CriticalFK.P91Field
import MoT.S24N8AG
import MoT.S05M4E

/-! P284: the total length of a bead is the same in all dilated charts at once, also at `γ = 2`; so the state carries the perimeter. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

theorem edge_good_all (γ₀ W : ℝ) {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ ω ∂noise, Sk03.EdgeGood γ {0}ᶜ (beadShape γ₀ W ω) := by
  set c := wedgeDrift γ₀ W
  have hc : ∀ᵐ ω ∂noise, ContinuousOn (fun z : ℂ => hat 2 c ω.1 (Real.log ‖z‖) - Q γ₀ * Real.log ‖z‖) (points hWin ∪ Anc.onLine ({0}ᶜ : Set ℝ)) := by
    filter_upwards [SRO3.ae_good_sample latH] with ω hω
    have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ Anc.onLine ({0}ᶜ : Set ℝ)) :=
      ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 (S03S2.half_edge hz)
    exact ((SRO3.hat_good zero_le_two c hω).1.comp_continuousOn hl).sub (continuousOn_const.mul hl)
  have hE : Anc.LocGFFEdge hWin {0}ᶜ (noise.map fun ω => ω.2 + regular hWin fun z => hat 2 c ω.1 (Real.log ‖z‖) - Q γ₀ * Real.log ‖z‖) := by
    refine S03S2.locGFFEdge_add (P := noise) (h := Prod.snd) isOpen_compl_singleton measurable_snd.aemeasurable (fun z => ?_) hc ?_
    · exact ((measurable_hat 2 c).comp (measurable_fst.prodMk measurable_const)).sub_const _
    · have : noise.map Prod.snd = gaussField hWin latH := P91.stripNoise_lat
      rw [this]; exact S03S2.edge_latH
  have e : beadShape γ₀ W = fun ω => ω.2 + regular hWin fun z => hat 2 c ω.1 (Real.log ‖z‖) - Q γ₀ * Real.log ‖z‖ := by
    funext ω
    show radField γ₀ (fun x => 0 + hat 2 c ω.1 x) ω.2 = _
    simp only [zero_add]; rfl
  rw [← e] at hE
  exact ae_of_ae_map (S04C3.aem_zero latH γ₀ (by norm_num) c) (S05M4.ae_edge hγ hE)

theorem par_pos (n : ℕ) : 0 < P99.par n := (P47.nearParameter_mem _).1

/-- Changing the parameter of a dilation adds a constant. -/
theorem chg_param (γ γ' : ℝ) {a : ℝ} (ha : 0 < a) (h : HField) :
    chg γ hWin (mulChart (a : ℂ)) h = shift (chg γ' hWin (mulChart (a : ℂ)) h) ((Q γ - Q γ') * Real.log a) := by
  have hf : Conf (mulChart (a : ℂ)) hWin hWin := conf_mul_half ha
  refine Lib.N25_2.fld_ext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  have hd : ∀ z, deriv (mulChart (a : ℂ)) z = a := fun z => by
    show deriv (fun z : ℂ => (a : ℂ) * z) z = a
    simp
  have e : ∀ (g : ℝ), chg g hWin (mulChart (a : ℂ)) h φ = h ψ + Q g * Real.log a * ∫ z, φ z := fun g => by
    rw [← integral_const_mul]
    refine (hψ.apply hf.diff hf.inj hf.maps (hf.corr_cont g) h).trans ?_
    simp only [corr, hd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [S03F1.shift_eval, e, e]; ring

theorem below_dil {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) {a : ℝ} (ha : 0 < a) :
    S04.boundaryBelow γ {0}ᶜ (chg γ hWin (mulChart (a : ℂ)) h) = (S04.boundaryBelow γ {0}ᶜ h).map fun x => a⁻¹ * x := by
  have e : ∀ g : HField, Anc.edgeLen γ {0}ᶜ g = qLen γ g := fun g => Anc.edgeLen_half _ _ _
  have h1 := S24N8A.len_seen hγ H (Real.log a)
  rw [Real.exp_neg, Real.exp_log ha] at h1
  unfold S04.boundaryBelow
  rw [e, e, Measure.map_smul _ (measurable_const_mul _).aemeasurable, ← h1]
  rfl

/-- **The critical length in a dilated chart.** -/
theorem limit_dil {h : HField} (H : ∀ n, Sk03.EdgeGood (P99.par n) {0}ᶜ h) {a : ℝ} (ha : 0 < a) {μ : Measure ℝ}
    (hμ : S04.BoundarySequenceLimit {0}ᶜ P99.par h μ) :
    S04.BoundarySequenceLimit {0}ᶜ P99.par (chg 2 hWin (mulChart (a : ℂ)) h) (μ.map fun x => a⁻¹ * x) := by
  obtain ⟨h1, h2, h3⟩ := hμ
  have hm : Measurable fun x : ℝ => a⁻¹ * x := measurable_const_mul _
  have hi : (a⁻¹ : ℝ) ≠ 0 := (inv_pos.2 ha).ne'
  have e0 : (fun x : ℝ => a⁻¹ * x) ⁻¹' ({0}ᶜ : Set ℝ) = {0}ᶜ := by ext x; simp [ha.ne']
  have hem := Homeomorph.mulLeft₀ (a⁻¹ : ℝ) hi
  refine ⟨?_, fun K hK hKI => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.map_apply hm isOpen_compl_singleton.measurableSet.compl, preimage_compl, e0]; exact h1
  · rw [Measure.map_apply hm hK.measurableSet]
    refine h2 _ ((Homeomorph.mulLeft₀ (a⁻¹ : ℝ) hi).isCompact_preimage.2 hK) ?_
    rw [← e0]; exact preimage_mono hKI
  · have hf' : Continuous fun x : ℝ => f (a⁻¹ * x) := hf.comp (continuous_const.mul continuous_id)
    have hc' : HasCompactSupport fun x : ℝ => f (a⁻¹ * x) := hc.comp_homeomorph (Homeomorph.mulLeft₀ (a⁻¹ : ℝ) hi)
    have hs' : tsupport (fun x : ℝ => f (a⁻¹ * x)) ⊆ {0}ᶜ := by
      refine (tsupport_comp_subset_preimage f (continuous_const.mul continuous_id)).trans ?_
      refine Subset.trans (preimage_mono hs) ?_
      exact e0.le
    have h4 := h3 _ hf' hc' hs'
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    have e1 : ∀ n, ∫ x, f x ∂S04.boundaryBelow (P99.par n) {0}ᶜ (chg 2 hWin (mulChart (a : ℂ)) h) =
        Real.exp (P99.par n / 2 * ((Q 2 - Q (P99.par n)) * Real.log a)) * ∫ x, f (a⁻¹ * x) ∂S04.boundaryBelow (P99.par n) {0}ᶜ h := fun n => by
      rw [chg_param 2 (P99.par n) ha, P99.below_shift, below_dil ⟨par_pos n, P99.par_lt n⟩ (H n) ha, integral_smul_measure,
        integral_map hm.aemeasurable hf.aestronglyMeasurable, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    simp only [e1]
    have hQ : Tendsto (fun n => Q (P99.par n)) atTop (𝓝 (Q 2)) := by
      have : ContinuousAt Q 2 := by
        unfold Q QuantumZipper.Qc
        exact (continuousAt_const.div continuousAt_id two_ne_zero).add (continuousAt_id.div_const _)
      exact this.tendsto.comp P99.tendsto_par
    have hE : Tendsto (fun n => Real.exp (P99.par n / 2 * ((Q 2 - Q (P99.par n)) * Real.log a))) atTop (𝓝 1) := by
      have h5 := (P99.tendsto_par.div_const 2).mul ((hQ.const_sub (Q 2)).mul_const (Real.log a))
      have h6 := (Real.continuous_exp.tendsto _).comp h5
      simp only [sub_self, zero_mul, mul_zero, Real.exp_zero] at h6
      exact h6
    simpa using hE.mul h4

/-- The total length is the same in all dilated charts. -/
def Same (γ : ℝ) (h : HField) : Prop := ∀ a : ℝ, 0 < a → lenM γ (chg γ hWin (mulChart (a : ℂ)) h) univ = lenM γ h univ

theorem same_two {h : HField} (H : ∀ n, Sk03.EdgeGood (P99.par n) {0}ᶜ h) (h0 : lenM 2 h univ ≠ 0) : Same 2 h := by
  intro a ha
  unfold lenM S04.halfLength S04.boundaryInitial at h0 ⊢
  simp only [ite_eq_left, Measure.smul_apply, smul_eq_mul] at h0 ⊢
  have hex : ∃ μ, S04.BoundarySequenceLimit {0}ᶜ P99.par h μ := by
    by_contra hn
    refine h0 (mul_eq_zero_of_right _ ?_)
    unfold S04.boundaryCritical
    exact (congrArg (fun m : Measure ℝ => m univ) (dite_eq_right hn)).trans (by simp)
  obtain ⟨μ, hμ⟩ := hex
  rw [P99.critical_eq hμ, P99.critical_eq (limit_dil H ha hμ), Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, preimage_univ]

theorem same_below {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Sk03.EdgeGood γ {0}ᶜ h) : Same γ h := by
  intro a ha
  unfold lenM S04.halfLength S04.boundaryInitial
  simp only [ite_eq_right hγ.2.ne, Measure.smul_apply, smul_eq_mul]
  rw [below_dil hγ H ha, Measure.map_apply (measurable_const_mul _) MeasurableSet.univ, preimage_univ]

theorem same_shift {γ : ℝ} {h : HField} (H : Same γ h) (c : ℝ) : Same γ (shift h c) := fun a ha => by
  rw [S08J.chg_shift (conf_mul_half ha), P285.lenM_shift, P285.lenM_shift, Measure.smul_apply, Measure.smul_apply, H a ha]

theorem ae_same {γ : ℝ} (hγ : Near γ) (W : ℝ) (h0 : ∀ᵐ ω ∂noise, lenM γ (beadShape γ W ω) univ ≠ 0) :
    ∀ᵐ ω ∂noise, Same γ (beadShape γ W ω) := by
  have hp : 0 < γ := (Real.sqrt_nonneg 3).trans_lt hγ.1
  rcases hγ.2.lt_or_eq with h | h
  · exact (edge_good_all γ W ⟨hp, h⟩).mono fun ω hω => same_below ⟨hp, h⟩ hω
  · subst h
    filter_upwards [ae_all_iff.2 fun n => edge_good_all 2 W (γ := P99.par n) ⟨par_pos n, P99.par_lt n⟩, h0] with ω h1 h2
    exact same_two h1 h2

end CriticalFK.P284
