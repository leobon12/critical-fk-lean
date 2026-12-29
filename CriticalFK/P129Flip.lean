import CriticalFK.P129Side
import CriticalFK.P129Tau
import CriticalFK.P130Chain
import MoT.S04C1F
import MoT.S06P3B

/-! The reflection of the strip exchanges the two kinds of sides. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

theorem exp_tau (z : ℂ) : Complex.exp (tau z) = -star (Complex.exp z) := by
  unfold tau
  rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one, show star (Complex.exp z) = Complex.exp (star z) from (Complex.exp_conj z).symm]

theorem tau_im (z : ℂ) : (tau z).im = Real.pi - z.im := by simp [tau]; ring
theorem tau_re (z : ℂ) : (tau z).re = z.re := by simp [tau]
theorem tau_strip {z : ℂ} (hz : z ∈ points quantumStrip) : tau z ∈ points quantumStrip := by
  have := P130.mem_strip.1 hz
  refine P130.mem_strip.2 ?_
  rw [tau_im]; constructor <;> linarith

/-- The field of the strip of the reflected field. -/
theorem comp_flip (h : HField) (φ ψ : Test quantumStrip) (e : ∀ z, ψ z = φ (tau z)) :
    S03F1.comp quantumStrip Complex.exp (S03F3.flipFld h) φ = S03F1.comp quantumStrip Complex.exp h ψ := by
  have hf := S06O2.conf_exp
  obtain ⟨Φ, hΦ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  obtain ⟨Ψ, hΨ, h1⟩ := S03F3.flip_eval h Φ
  have hpush : Lib.N21_2Fin.IsPush Complex.exp quantumStrip ψ Ψ := by
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · rw [hΨ]
      refine hΦ.off _ fun ⟨z, hz, hzy⟩ => hy ⟨tau z, tau_strip hz, ?_⟩
      rw [exp_tau, hzy, star_neg, star_star, neg_neg]
    · have := hΦ.val _ (tau_strip hz)
      rw [Complex.deriv_exp, exp_tau, norm_neg, norm_star] at this
      rw [hΨ, Complex.deriv_exp, e]
      exact this
  rw [S06P3.comp_eval hf hΦ, h1, S06P3.comp_eval hf hpush]

theorem flip_law : AEMeasurable S03F3.flipFld latLaw ∧ latLaw.map S03F3.flipFld = latLaw :=
  ⟨S03F3.gauss_flip.meas, S03F3.gauss_flip.map_eq⟩

theorem radius_tau (z : ℂ) : stripRadius (tau z) = stripRadius z := by
  unfold stripRadius
  rw [tau_im, sub_sub_cancel, min_comm (Real.pi - z.im)]

theorem orient_tau (k : ℤ) (u r : Bool) (z : ℂ) : tau (orient k (!u) r z) = orient k u r z := by
  apply Complex.ext
  · rw [tau_re]; cases u <;> cases r <;> simp [orient]
  · rw [tau_im]; cases u <;> cases r <;> simp [orient]

/-- **The metric of the reflected field.** -/
theorem flip_metric (γ : ℝ) : ∀ᵐ h ∂latLaw, ∀ (k : ℤ) (u r : Bool),
    Below coarseBox 1 (lateralProxy γ h k u r) (lateralProxy γ (S03F3.flipFld h) k (!u) r) := by
  have hV := P124.localProxy_version
  have hN := P124.normalizedProxy
  have mc := S03F1.measurable_comp S06O2.conf_exp
  obtain ⟨G, hG⟩ := P126.exists_gp hN
  have j1 := ae_of_ae_map mc.aemeasurable (P126.loc_ae hV hG (mir_as hN hG) strip_lat)
  have j2 := ae_of_ae_map mc.aemeasurable (hV.2.1 _ _ strip_lat strip_connected)
  have fl : ∀ {p : HField → Prop}, (∀ᵐ h ∂latLaw, p h) → ∀ᵐ h ∂latLaw, p (S03F3.flipFld h) := fun {p} hp =>
    ae_of_ae_map flip_law.1 (by rw [flip_law.2]; exact hp)
  filter_upwards [j1, j2, fl j1, fl j2] with h i1 i2 i3 i4 k u r
  have b := below_chart i4 i2 quantumStrip.isOpen quantumStrip.isOpen tau_cont.continuousOn (fun z hz => tau_strip hz)
    (e := fun _ => 0) continuousOn_const (fun z hz => loc_tau (fun z hz => tau_strip hz) (comp_flip h) i1 i3 hz) (lw_cont γ)
  have e1 : weightedDistance (points quantumStrip) (localProxy quantumStrip (S03F1.comp quantumStrip Complex.exp h)) (fun x => P126.ex (lw γ x)) =
      weightedDistance (points quantumStrip) (localProxy quantumStrip (S03F1.comp quantumStrip Complex.exp h)) (upperWeight γ) :=
    wdist_congr fun z hz => ex_lw γ (radius_pos hz)
  have e2 : weightedDistance (points quantumStrip) (localProxy quantumStrip (S03F1.comp quantumStrip Complex.exp (S03F3.flipFld h)))
      (fun x => P126.ex (0 + lw γ (tau x))) =
      weightedDistance (points quantumStrip) (localProxy quantumStrip (S03F1.comp quantumStrip Complex.exp (S03F3.flipFld h))) (upperWeight γ) :=
    wdist_congr fun z hz => by
      show P126.ex (0 + lw γ (tau z)) = _
      rw [zero_add, ex_lw γ (radius_pos (tau_strip hz)), upperWeight, radius_tau]; rfl
  rw [e1, e2] at b
  have oc : Continuous (orient k (!u) r) := by
    unfold orient; cases u <;> cases r <;> simp <;> fun_prop
  have := b.comp oc (V := coarseBox) fun z hz => P130.orient_strip.2 (P130.coarseBox_strip hz)
  simp only [orient_tau] at this
  exact this

/-! ### The masses -/

/-- The boundary measure of the reflected field. -/
theorem initial_flip (γ : ℝ) (g : HField) :
    boundaryInitial γ {0}ᶜ (S03F3.flipFld g) = (boundaryInitial γ {0}ᶜ g).map (MeasurableEquiv.neg ℝ) := by
  have low : ∀ a : ℝ, boundaryBelow a {0}ᶜ (S03F3.flipFld g) = (boundaryBelow a {0}ᶜ g).map (MeasurableEquiv.neg ℝ) := fun a => by
    unfold boundaryBelow
    rw [S33P1.edgeLen_zero, S33P1.edgeLen_zero, Measure.map_smul _ (MeasurableEquiv.neg ℝ).measurable.aemeasurable]
    congr 1
    exact S04C1.len_flip a g
  unfold boundaryInitial
  split_ifs with h2
  · have lim : ∀ (g' : HField) (μ : Measure ℝ), BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) g' μ →
        boundaryCritical hWin {0}ᶜ g' = μ := fun g' μ H => by
      have H' : ∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) g' μ := ⟨μ, H⟩
      unfold boundaryCritical
      rw [dite_eq_left H']
      exact QuantumZipper.CoordChange.isVagueLimitOnR_unique isOpen_compl_singleton H'.choose_spec H
    have tr : ∀ (μ : Measure ℝ), BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) g μ →
        BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) (S03F3.flipFld g) (μ.map (MeasurableEquiv.neg ℝ)) := fun μ H => by
      unfold BoundarySequenceLimit
      simp only [low]
      exact S04C1.vague_neg H
    by_cases H : ∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) g μ
    · obtain ⟨μ, H⟩ := H
      rw [lim _ _ H, lim _ _ (tr μ H)]
    · have H' : ¬∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) (S03F3.flipFld g) μ := by
        rintro ⟨μ, hμ⟩
        refine H ⟨μ.map (MeasurableEquiv.neg ℝ), ?_⟩
        have h3 := S04C1.vague_neg hμ
        simp only [low, S04C1.map_neg_neg] at h3
        exact h3
      unfold boundaryCritical
      rw [dite_eq_right H, dite_eq_right H', Measure.map_zero]
  · exact low γ

theorem Hf_flip (γ : ℝ) (h : HField) : Hf γ (S03F3.flipFld h) = S03F3.flipFld (Hf γ h) := by
  have e : ∀ g : HField, Hf γ g = g + regular hWin fun z => 0 - Q γ * Real.log ‖z‖ := fun g => by
    have := chg_lat γ (X := fun _ => 0) continuous_const ((0, g) : StripNoise)
    rwa [regular_zero, add_zero] at this
  have hc : ContinuousOn (fun z : ℂ => 0 - Q γ * Real.log ‖z‖) (points hWin) :=
    continuousOn_const.sub (continuousOn_const.mul (logn_cont.mono subset_union_left))
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, h1, h2⟩ := S03F3.flip_eval (Hf γ h) φ
  obtain ⟨ψ', h3, h4⟩ := S03F3.flip_eval h φ
  have h5 : ψ' = ψ := by ext z; rw [h1, h3]
  subst h5
  rw [h2, e, e]
  show S03F3.flipFld h φ + regular hWin _ φ = h ψ' + regular hWin _ ψ'
  rw [h4, S03S2.reg_apply (S03S2.loc_cont hc), S03S2.reg_apply (S03S2.loc_cont hc)]
  congr 1
  rw [← S03F3.integral_flip]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * φ (-star z) = _ * ψ' z
  rw [h1, norm_neg, norm_star]

/-- **The mass of the reflected field.** -/
theorem flip_mass {γ : ℝ} (hγ : γ ≤ 2) (h : HField) (k : ℤ) (u r : Bool) (a b : ℝ) :
    lateralBoundary γ (S03F3.flipFld h) k (!u) r (Ioo a b) = lateralBoundary γ h k u r (Ioo a b) := by
  rw [lateral_eq, lateral_eq, Hf_flip, initial_flip, MeasurableEquiv.map_apply]
  refine measure_congr ?_
  have h0 : boundaryInitial γ {0}ᶜ (Hf γ h) ({0}ᶜ)ᶜ = 0 := (P88.initial_fin hγ {0}ᶜ (Hf γ h)).1
  have h1 : ∀ᵐ y ∂boundaryInitial γ {0}ᶜ (Hf γ h), y ≠ 0 := by
    rw [ae_iff]; convert h0 using 2; ext y; simp
  filter_upwards [h1] with y hy
  refine propext ?_
  show stripBoundary (-y) ∈ {z : ℂ | _} ↔ stripBoundary y ∈ {z : ℂ | _}
  have e1 : (stripBoundary (-y)).re = (stripBoundary y).re := by
    unfold stripBoundary; rw [abs_neg]; split_ifs <;> simp
  have e2 : (stripBoundary (-y)).im = Real.pi - (stripBoundary y).im := by
    unfold stripBoundary
    rcases lt_or_gt_of_ne hy with hy | hy
    · rw [ite_eq_right (by linarith), ite_eq_left hy]; simp
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; simp
  show ((stripBoundary (-y)).im = (if (!u) then Real.pi else 0) ∧
      (if r then (stripBoundary (-y)).re - (k : ℝ) else (k : ℝ) - (stripBoundary (-y)).re) ∈ Ioo a b) ↔
    ((stripBoundary y).im = (if u then Real.pi else 0) ∧
      (if r then (stripBoundary y).re - (k : ℝ) else (k : ℝ) - (stripBoundary y).re) ∈ Ioo a b)
  rw [e1, e2]
  refine and_congr_left fun _ => ?_
  cases u
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    constructor <;> intro h <;> linarith
  · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    constructor <;> intro h <;> linarith

/-- **All four sides.** -/
theorem all_sides (hcov : U4_3_critical_covariance) {γ θ q : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hγ0 : γ ∈ Ioc 0 2) (hθ : 0 ≤ θ)
    (hq : 0 ≤ q) (k : ℤ) (u r : Bool) :
    ∫⁻ h, slabMajorant γ θ (lateralProxy γ h k u r) (lateralBoundary γ h k u r) ^ q ∂latLaw ≤
      ∫⁻ h, tS γ θ (S03F1.comp Vw Complex.exp h) ^ q ∂latLaw := by
  have gen : ∀ {f : HField → Fld Vw}, Measurable f → LocGFF Vw (latLaw.map f) →
      AEMeasurable (fun h => tS γ θ (f h) ^ q) latLaw ∧ ∫⁻ h, tS γ θ (f h) ^ q ∂latLaw = ∫⁻ g, tS γ θ g ^ q ∂latLaw.map f := fun {f} mf L => by
    have pm : IsProbabilityMeasure (latLaw.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
    have : AEMeasurable (tS γ θ) (latLaw.map f) := aem_tS (g := id) measurable_id (by rw [Measure.map_id]; exact L) γ θ
    exact ⟨(aem_tS mf L γ θ).pow_const q, (lintegral_map' (this.pow_const q) mf.aemeasurable).symm⟩
  have all : ∀ {A σ : ℝ} (hs : 0 < A * σ) (hσ : σ * σ = 1), ∫⁻ h, tS γ θ (S03F1.comp Vw (ec A σ) h) ^ q ∂latLaw =
      ∫⁻ h, tS γ θ (S03F1.comp Vw Complex.exp h) ^ q ∂latLaw := fun {A σ} hs hσ => by
    rw [(gen (S03F1.measurable_comp (ec_conf hs hσ)) (comp_local hs hσ S03S2.loc_latH S03S2.edge_latH).1).2, law_ec hs hσ,
      ← (gen (S03F1.measurable_comp exp_conf) (exp_local S03S2.loc_latH S03S2.edge_latH).1).2]
  by_cases hur : u = !r
  · obtain ⟨A, σ, hs, hσ, h1⟩ := side_le hcov (θ := θ) hγ hγ0.1 hθ k hur
    rw [← all hs hσ]
    exact lintegral_mono_ae (h1.mono fun h hh => ENNReal.rpow_le_rpow hh hq)
  · have hur' : (!u) = !r := by revert hur; cases u <;> cases r <;> simp
    obtain ⟨A, σ, hs, hσ, h1⟩ := side_le hcov (θ := θ) hγ hγ0.1 hθ k hur'
    have h2 := ae_of_ae_map flip_law.1 (by rw [flip_law.2]; exact h1)
    have m := (gen (S03F1.measurable_comp (ec_conf hs hσ)) (comp_local hs hσ S03S2.loc_latH S03S2.edge_latH).1).1
    have e : ∫⁻ h, tS γ θ (S03F1.comp Vw (ec A σ) (S03F3.flipFld h)) ^ q ∂latLaw = ∫⁻ h, tS γ θ (S03F1.comp Vw (ec A σ) h) ^ q ∂latLaw := by
      have := lintegral_map' (μ := latLaw) (g := S03F3.flipFld) (f := fun h => tS γ θ (S03F1.comp Vw (ec A σ) h) ^ q)
        (by rw [flip_law.2]; exact m) flip_law.1
      rw [flip_law.2] at this
      exact this.symm
    rw [← all hs hσ, ← e]
    refine lintegral_mono_ae ?_
    filter_upwards [h2, flip_metric γ] with h h2 h3
    refine ENNReal.rpow_le_rpow (le_trans ?_ h2) hq
    have := slabIn_le (alpha_nonneg hγ0.1 hθ) (h3 k u r) one_ne_zero ENNReal.one_ne_top reads_coarseBox (m := lateralBoundary γ h k u r)
      one_ne_zero ENNReal.one_ne_top (m' := lateralBoundary γ (S03F3.flipFld h) k (!u) r) fun a b _ _ _ => by
        rw [one_mul, flip_mass hγ0.2]
    rwa [ENNReal.one_rpow, one_mul, one_mul] at this

end CriticalFK.P129
