import CriticalFK.S41StatementsWeld
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Critical
import CriticalFK.P91Field
import MoT.S15O3F
import MoT.S24N8AG
import MoT.S05M4E

/-! P438, part G: the critical lengths of the two banks of a bead are the same in all dilated charts at once, almost surely.
The route is the one of `P284Dil.lean` (there for the total length); repeated here for each bank, so that this file does not depend on unfinished work. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P438
open CriticalFK.S41

theorem len_shift (s : Side) (h : HField) (c : ℝ) : len 2 s (shift h c) = ENNReal.ofReal (Real.exp c) * len 2 s h := by
  unfold len lenM S04.halfLength S04.boundaryInitial
  simp only [ite_eq_left, Measure.smul_apply, smul_eq_mul]
  rw [P99.critical_shift, Measure.smul_apply, smul_eq_mul, mul_left_comm]

theorem measurable_len (s : Side) : Measurable (len 2 s) :=
  (Measure.measurable_coe (show MeasurableSet s.ray from measurableSet_lt measurable_const (measurable_const_mul _))).comp P99.measurable_halfLength_two

/-- The law of the shape of a bead is in the class with free boundary, off the mark 0. -/
theorem edge_shape (W : ℝ) : Anc.LocGFFEdge hWin {0}ᶜ (noise.map (beadShape 2 W)) := by
  set c := wedgeDrift 2 W
  have hc : ∀ᵐ ω ∂noise, ContinuousOn (fun z : ℂ => hat 2 c ω.1 (Real.log ‖z‖) - Q 2 * Real.log ‖z‖) (points hWin ∪ Anc.onLine ({0}ᶜ : Set ℝ)) := by
    filter_upwards [SRO3.ae_good_sample latH] with ω hω
    have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ Anc.onLine ({0}ᶜ : Set ℝ)) :=
      ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 (S03S2.half_edge hz)
    exact ((SRO3.hat_good zero_le_two c hω).1.comp_continuousOn hl).sub (continuousOn_const.mul hl)
  have hE : Anc.LocGFFEdge hWin {0}ᶜ (noise.map fun ω => ω.2 + regular hWin fun z => hat 2 c ω.1 (Real.log ‖z‖) - Q 2 * Real.log ‖z‖) := by
    refine S03S2.locGFFEdge_add (P := noise) (h := Prod.snd) isOpen_compl_singleton measurable_snd.aemeasurable (fun z => ?_) hc ?_
    · exact ((measurable_hat 2 c).comp (measurable_fst.prodMk measurable_const)).sub_const _
    · have : noise.map Prod.snd = gaussField hWin latH := P91.stripNoise_lat
      rw [this]; exact S03S2.edge_latH
  have e : beadShape 2 W = fun ω => ω.2 + regular hWin fun z => hat 2 c ω.1 (Real.log ‖z‖) - Q 2 * Real.log ‖z‖ := by
    funext ω
    show radField 2 (fun x => 0 + hat 2 c ω.1 x) ω.2 = _
    simp only [zero_add]; rfl
  rw [e]; exact hE

theorem aem_shape (W : ℝ) : AEMeasurable (beadShape 2 W) noise := S04C3.aem_zero latH 2 (by norm_num) _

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
  refine ⟨?_, fun K hK hKI => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.map_apply hm isOpen_compl_singleton.measurableSet.compl, preimage_compl, e0]; exact h1
  · rw [Measure.map_apply hm hK.measurableSet]
    refine h2 _ ((Homeomorph.mulLeft₀ (a⁻¹ : ℝ) hi).isCompact_preimage.2 hK) ?_
    rw [← e0]; exact preimage_mono hKI
  · have hf' : Continuous fun x : ℝ => f (a⁻¹ * x) := hf.comp (continuous_const.mul continuous_id)
    have hc' : HasCompactSupport fun x : ℝ => f (a⁻¹ * x) := hc.comp_homeomorph (Homeomorph.mulLeft₀ (a⁻¹ : ℝ) hi)
    have hs' : tsupport (fun x : ℝ => f (a⁻¹ * x)) ⊆ {0}ᶜ := by
      refine (tsupport_comp_subset_preimage f (continuous_const.mul continuous_id)).trans ?_
      exact (preimage_mono hs).trans e0.le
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
      simpa [Function.comp_def] using h6
    simpa using hE.mul h4

/-- The lengths of the two banks are the same in all dilated charts. -/
def SameLen (h : HField) : Prop := ∀ a : ℝ, 0 < a → ∀ s, len 2 s (chg 2 hWin (mulChart (a : ℂ)) h) = len 2 s h

theorem sameLen_of {h : HField} (H : ∀ n, Sk03.EdgeGood (P99.par n) {0}ᶜ h) (h0 : S04.boundaryCritical hWin {0}ᶜ h ≠ 0) : SameLen h := by
  intro a ha s
  have hex : ∃ μ, S04.BoundarySequenceLimit {0}ᶜ P99.par h μ := by
    by_contra hn
    refine h0 ?_
    unfold S04.boundaryCritical
    exact dite_eq_right hn
  obtain ⟨μ, hμ⟩ := hex
  unfold len lenM S04.halfLength S04.boundaryInitial
  simp only [ite_eq_left, Measure.smul_apply, smul_eq_mul]
  rw [P99.critical_eq hμ, P99.critical_eq (limit_dil H ha hμ), Measure.map_apply (measurable_const_mul _)
    (show MeasurableSet s.ray from measurableSet_lt measurable_const (measurable_const_mul _))]
  congr 2
  ext x
  show 0 < s.sign * (a⁻¹ * x) ↔ 0 < s.sign * x
  rw [mul_left_comm]
  exact mul_pos_iff_of_pos_left (inv_pos.2 ha)

theorem SameLen.shift {h : HField} (H : SameLen h) (c : ℝ) : SameLen (shift h c) := fun a ha s => by
  rw [S08J.chg_shift (conf_mul_half ha), len_shift, len_shift, H a ha s]

theorem ae_same_shape (W : ℝ) : ∀ᵐ ω ∂noise, SameLen (beadShape 2 W ω) := by
  have hP : IsProbabilityMeasure (noise.map (beadShape 2 W)) := (Measure.isProbabilityMeasure_map_iff (aem_shape W)).2 inferInstance
  have h1 := ae_of_ae_map (aem_shape W) (ae_all_iff.2 fun n => S05M4.ae_edge ⟨par_pos n, P99.par_lt n⟩ (edge_shape W))
  have h2 := ae_of_ae_map (aem_shape W) ((P149.local_chaos.1 hWin {0}ᶜ S08L.flat_zero).2 _ hP (edge_shape W))
  filter_upwards [h1, h2] with ω h3 h4
  refine sameLen_of h3 fun h0 => ?_
  have := h4.2 {0}ᶜ isOpen_compl_singleton ⟨1, one_ne_zero⟩ Subset.rfl
  rw [h0] at this; exact lt_irrefl _ this

/-- **Almost every bead has the same lengths in all dilated charts.** -/
theorem ae_bead (W : ℝ) : ∀ᵐ h ∂beadLaw 2 W, SameLen h := by
  have : StandardBorelSpace HField := S15O3.stdFld hWin
  refine S15O3.ae_map_law (aemeasurable_beadOf 2 W) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((ae_same_shape W).and (SRO3.ae_good_sample latH))] with p hp
  have e : beadOf 2 (wedgeDrift 2 W) 2 p = shift (beadShape 2 W p.1) p.2 := by
    have h1 := S04C3.bead_shift (γ := 2) (v := 2) (by norm_num) (c := wedgeDrift 2 W) hp.2 0 p.2
    rw [zero_add] at h1
    exact h1.symm
  rw [e]; exact hp.1.shift _

end CriticalFK.P438
