import CriticalFK.P99Joint
import CriticalFK.P99Affine
import CriticalFK.P91Marking
import CriticalFK.P53BoundaryWeyl

/-! P99: the critical boundary measure is a measurable function of the field and follows the rule for constants, for
every field (it is the vague limit along one sequence of parameters). Along a sequence the disks converge almost
surely, field and boundary measure, to the critical disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

/-- The parameters of the critical limit. -/
def par (n : ℕ) : ℝ := S01.nearParameter (boundarySubsequence n)

theorem par_lt (n : ℕ) : par n < 2 := (P47.nearParameter_mem _).2

theorem tendsto_par : Tendsto par atTop (𝓝 2) := by
  have h1 : StrictMono boundarySubsequence := by
    unfold boundarySubsequence
    split_ifs with h
    · exact h.choose_spec.1
    · exact strictMono_id
  have h2 : Tendsto S01.nearParameter atTop (𝓝 2) := by
    unfold S01.nearParameter
    have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    simpa using h3.const_sub 2
  exact h2.comp h1.tendsto_atTop

theorem below_fin {γ : ℝ} (hγ : γ < 2) (h : HField) {k : Set ℝ} (hk : IsCompact k) (hkI : k ⊆ {0}ᶜ) :
    boundaryBelow γ {0}ᶜ h k < ⊤ := by
  have h1 : (ENNReal.ofReal (gap γ))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hγ))
  refine ENNReal.mul_lt_top h1 ?_
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.2.1 k hk hkI
  · simp

theorem limit_iff (h : HField) (μ : Measure ℝ) : BoundarySequenceLimit {0}ᶜ par h μ ↔
    Lib.N76_1VagueLocal.LocalVague {0}ᶜ (fun n => boundaryBelow (par n) {0}ᶜ h) μ :=
  ⟨fun H => ⟨H.1, fun k hkI hk => H.2.1 k hk hkI, fun _ hkI hk => Eventually.of_forall fun n =>
      below_fin (par_lt n) h hk hkI, H.2.2⟩,
    fun H => ⟨H.1, fun k hk hkI => H.2.1 k hkI hk, H.2.2.2⟩⟩

theorem choice_congr {p q : Measure ℝ → Prop} (e : p = q) :
    (if H : ∃ μ, p μ then H.choose else 0) = if H : ∃ μ, q μ then H.choose else 0 := by subst e; rfl

theorem measurable_critical : Measurable (boundaryCritical hWin {0}ᶜ) := by
  have hm := fun n => P53.measurable_boundaryBelow (par n) S08L.flat_zero
  have hint : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ({0}ᶜ : Set ℝ) → ∀ n, Measurable fun h : HField =>
      ∫ z, f z ∂boundaryBelow (par n) {0}ᶜ h := fun f hf _ _ n =>
    (hf.measurable.stronglyMeasurable.integral_kernel (κ := (⟨_, hm n⟩ : Kernel HField ℝ))).measurable
  convert Lib.N76_1VagueReader.measurable_measure_choice isOpen_compl_singleton hm hint using 1
  funext h
  exact choice_congr (funext fun μ => propext (limit_iff h μ))

theorem below_shift (γ : ℝ) (h : HField) (c : ℝ) : boundaryBelow γ {0}ᶜ (shift h c) =
    ENNReal.ofReal (Real.exp (γ / 2 * c)) • boundaryBelow γ {0}ᶜ h := by
  have e : ∀ g : HField, edgeLen γ {0}ᶜ g = qLen γ g := fun g => edgeLen_half _ _ _
  unfold boundaryBelow
  rw [e, e, smul_comm]
  congr 1
  ext A _
  rw [S15A4.qLen_shift]; rfl

theorem limit_shift {h : HField} {μ : Measure ℝ} (c : ℝ) (H : BoundarySequenceLimit {0}ᶜ par h μ) :
    BoundarySequenceLimit {0}ᶜ par (shift h c) (ENNReal.ofReal (Real.exp c) • μ) := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨by rw [Measure.smul_apply, h1, smul_zero], fun K hK hKI => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h2 K hK hKI)
  · simp only [below_shift, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    refine Tendsto.mul ?_ (h3 f hf hc hs)
    refine (Real.continuous_exp.tendsto _).comp ?_
    simpa using (tendsto_par.div_const 2).mul_const c

theorem critical_eq {h : HField} {μ : Measure ℝ} (H : BoundarySequenceLimit {0}ᶜ par h μ) : boundaryCritical hWin {0}ᶜ h = μ := by
  have hex : ∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) h μ := ⟨μ, H⟩
  unfold boundaryCritical
  rw [dite_eq_left hex]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique isOpen_compl_singleton hex.choose_spec H

theorem shift_back (h : HField) (c : ℝ) : shift (shift h c) (-c) = h :=
  Lib.N25_2.fld_ext fun φ => by rw [S03F1.shift_eval, S03F1.shift_eval]; ring

/-- The rule for constants. -/
theorem critical_shift (h : HField) (c : ℝ) :
    boundaryCritical hWin {0}ᶜ (shift h c) = ENNReal.ofReal (Real.exp c) • boundaryCritical hWin {0}ᶜ h := by
  by_cases H : ∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) h μ
  · obtain ⟨μ, hμ⟩ := H
    rw [critical_eq hμ, critical_eq (limit_shift c hμ)]
  · have H' : ¬∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) (shift h c) μ := by
      rintro ⟨μ, hμ⟩
      have := limit_shift (-c) hμ
      rw [shift_back] at this
      exact H ⟨_, this⟩
    unfold boundaryCritical
    rw [dite_eq_right H, dite_eq_right H', smul_zero]

theorem measurable_halfLength_two : Measurable (halfLength 2) := by
  have e : halfLength 2 = fun h => ENNReal.ofReal (boundaryScale 2) • boundaryCritical hWin {0}ᶜ h := by
    funext h; unfold halfLength boundaryInitial; rw [ite_eq_left rfl]
  rw [e]
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ((Measure.measurable_coe hB).comp measurable_critical).const_mul _

theorem lenOf_shift_two (h : StripField) (c : ℝ) : lenOf 2 (shift h c) = (Real.exp (2 / 2 * c)).toNNReal • lenOf 2 h := by
  have e : stripLengthInitial 2 (shift h c) = ENNReal.ofReal (Real.exp c) • stripLengthInitial 2 h := by
    simp only [stripLengthInitial, ite_eq_left, stripBoundaryCritical]
    rw [S08J.chg_shift S06P9.conf_log, critical_shift, Measure.map_smul _ P90.measurable_stripBoundary.aemeasurable]
  rw [lenOf, e, Measure.map_smul _ measurable_compactify.aemeasurable, finiteVersion_smul (Real.exp_pos _), div_self two_ne_zero, one_mul]
  rfl

/-- At the critical value the state is the rescaled raw state, as below it. -/
theorem st_two {ℓ b : ℝ} (hℓ : 0 < ℓ) (hb : 0 < b) {ω : StripNoise}
    (hV : 0 < shapePerimeter 2 ω ∧ shapePerimeter 2 ω < ⊤) : st 2 ℓ b ω = rescale 2 ℓ b (shapePerimeter 2 ω).toReal (raw 2 ω) := by
  rw [st, areaOf_shift, lenOf_shift_two, exp_area two_pos hℓ hV, exp_length two_pos hℓ hV, smul_smul, ← Real.toNNReal_mul hb.le]
  rfl

/-! ## Almost sure convergence -/

theorem st_tendsto (h2 : U4_2_untilted_limit) {v ℓ b : ℕ → ℝ} {ℓ₀ b₀ : ℝ}
    (hv : Tendsto v atTop (𝓝[<] 2)) (hs : ∀ n, Subcritical (v n))
    (H : ∀ᵐ ω ∂stripNoiseLaw, Tendsto (fun n => raw (v n) ω) atTop (𝓝 (raw 2 ω)) ∧
      Tendsto (fun n => (shapePerimeter (v n) ω).toReal) atTop (𝓝 (shapePerimeter 2 ω).toReal))
    (hℓ : ∀ n, 0 < ℓ n) (hb : ∀ n, 0 < b n) (hℓ0 : 0 < ℓ₀) (h1 : Tendsto ℓ atTop (𝓝 ℓ₀)) (h4 : Tendsto b atTop (𝓝 b₀)) :
    ∀ᵐ ω ∂stripNoiseLaw, Tendsto (fun n => st (v n) (ℓ n) (b n) ω) atTop
      (𝓝 (rescale 2 ℓ₀ b₀ (shapePerimeter 2 ω).toReal (raw 2 ω))) := by
  have hf : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, 0 < shapePerimeter (v n) ω ∧ shapePerimeter (v n) ω < ⊤ :=
    ae_all_iff.2 fun n => (h2.2.1 _ (Or.inl (hs n))).2.2.mono fun ω h => h.2.2
  filter_upwards [H, hf, (h2.2.1 2 (Or.inr rfl)).2.2] with ω H hf h0
  refine (tendsto_rescale (hv.mono_right nhdsWithin_le_nhds) h1 h4 H.2 H.1 two_ne_zero hℓ0
    (ENNReal.toReal_pos h0.2.2.1.ne' h0.2.2.2.ne)).congr fun n => ?_
  exact (state_eq (sub_mem (hs n)).1 (hs n).2.ne (hℓ n) (hb n) (hf n)).symm

/-- **Almost sure convergence of the disks along a sequence.** -/
theorem disks_tendsto (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) {s : ℝ} (hs : 0 < s) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝[<] 2) ∧ (∀ n, Subcritical (v n)) ∧ ∀ᵐ ω ∂stripNoiseLaw,
      Conv (fun n => S04.diskField (v n) s ω) (S04.diskField 2 s ω) ∧
      Tendsto (fun n => (diskState (v n) (S04.diskField (v n) s ω)).2.2) atTop (𝓝 (diskState 2 (S04.diskField 2 s ω)).2.2) := by
  have hb0 := scale_pos h2 h3 (Or.inr rfl)
  have Hb : Tendsto boundaryScaleBelow (𝓝[<] (2:ℝ)) (𝓝 (boundaryScale 2)) := scale_two ▸ (scale_critical h2 h3).2
  obtain ⟨v, hv, hsub, H⟩ := exists_sequence h2
  have hbn : ∀ n, 0 < boundaryScaleBelow (v n) := fun n => (P90.scale_spec (hsub n)).1
  have T := st_tendsto h2 hv hsub H (fun n => div_pos hs (hbn n)) hbn (div_pos hs hb0)
    (tendsto_const_nhds.div (Hb.comp hv) hb0.ne') (Hb.comp hv)
  refine ⟨v, hv, hsub, ?_⟩
  filter_upwards [T, (h2.2.1 2 (Or.inr rfl)).2.2] with ω h h'
  have e : ∀ n, diskState (v n) (S04.diskField (v n) s ω) = st (v n) (s / boundaryScaleBelow (v n)) (boundaryScaleBelow (v n)) ω := fun n => by
    rw [st_scale (scale_pos h2 h3 (Or.inl (hsub n))), boundaryScale, ite_eq_right (hsub n).2.ne]
  rw [← st_two (div_pos hs hb0) hb0 h'.2.2, ← st_scale hb0] at h
  constructor
  · intro φ
    have h1 := (tendsto_dist_iff quantumStrip).1 ((continuous_fst.tendsto _).comp h) φ
    refine h1.congr fun n => ?_
    show (st _ _ _ ω).1 φ = _
    rw [← e]; rfl
  · refine ((continuous_snd.snd.tendsto _).comp h).congr fun n => ?_
    show (st _ _ _ ω).2.2 = _
    rw [← e]

end CriticalFK.P99
