import CriticalFK.P456SysC

/-! # P456. The system of the bridge -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide IsBridge Masses bridgeLaw)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

variable {μ : Measure SP} {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {M : ℝ × ℝ → Measure SP} {φ : X3 → ℝ≥0∞}

/-- The law of the point measure of the beads. -/
def Pb (n1 : ℝ → ℝ → ℝ≥0∞) (M : ℝ × ℝ → Measure SP) (b : Bool) : Measure (Measure X3) := (bridgeLaw n1 M).map (Nb b)

lemma meas_ex (α β : ℝ) : Measurable fun e : E => ex2 α β e.1 := (meas_ex2 α β).comp measurable_fst

lemma jc_ne_top (c l m : ℝ) : jc c l m ≠ ⊤ := ENNReal.ofReal_ne_top
lemma ex2_ne_top (α β : ℝ) (p : ℝ × ℝ) : ex2 α β p ≠ ⊤ := ENNReal.ofReal_ne_top

lemma lint_rh_mul (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) {k : ℝ≥0∞} (hk : k ≠ ⊤) :
    k * ∫⁻ x, g x ∂rh n3 = ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * (k * g (l, y.1.2))) ∂bridgeLaw n1 M := by
  rw [← lint_rh hm hb hg, ← lintegral_const_mul' _ _ hk]
  refine lintegral_congr fun y => ?_
  rw [← lintegral_const_mul' _ _ hk]
  exact lintegral_congr fun l => mul_left_comm _ _ _

lemma e2_gen {β : Measure E} {P : Measure (Measure X3)} {b : Bool} (hP : P = β.map (Nb b)) (hG : ∀ᵐ e ∂β, GE e) {ρ : Measure (ℝ × ℝ)} [SFinite ρ]
    (hφ : Measurable φ) {W : ℝ → ℝ≥0∞} (mW : Measurable W) {R : E → ℝ≥0∞}
    (hA : ∀ e, Measurable (fun x : ℝ × ℝ => nexp (lin x) * ((1 - nexp (φ (e.1.2, x))) * W (e.1.2 + x.2))) →
      ex2 1 1 e.1 * ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (e.1.2, x))) * W (e.1.2 + x.2)) ∂ρ = R e) :
    ∫⁻ N, wt N * ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (Tr N, x))) * W (Tr N + x.2)) ∂ρ ∂P = ∫⁻ e, R e ∂β := by
  have mg : Measurable fun q : ℝ × (ℝ × ℝ) => nexp (lin q.2) * ((1 - nexp (φ (q.1, q.2))) * W (q.1 + q.2.2)) :=
    (measurable_nexp.comp (meas_lin.comp measurable_snd)).mul ((measurable_const.sub (measurable_nexp.comp hφ)).mul (mW.comp (by fun_prop)))
  have mI : Measurable fun T : ℝ => ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (T, x))) * W (T + x.2)) ∂ρ := mg.lintegral_prod_right'
  have mI' : Measurable fun N : Measure X3 => wt N * ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (Tr N, x))) * W (Tr N + x.2)) ∂ρ :=
    meas_wt.mul (mI.comp meas_Tr)
  rw [hP, lintegral_map mI' (meas_Nb b)]
  refine lintegral_congr_ae (hG.mono fun e he => ?_)
  beta_reduce
  rw [he.wt_eq, he.Tr_eq]
  have mt : Measurable fun x : ℝ × ℝ => ((e.1.2 : ℝ), x) := by fun_prop
  have h3 := mg.comp mt
  simp only [Function.comp_def] at h3
  exact hA e h3

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

lemma ae_GE' : ∀ᵐ e ∂bridgeLaw n1 M, GE e := ae_br h1 h2 hμ hm hb (ae_GE hμ)

lemma Wf_Pb (hφ : Measurable φ) (b : Bool) : Wf (Pb n1 M b) φ = ∫⁻ e, ex2 1 1 e.1 * nexp (∫⁻ z, φ z ∂Nb b e) ∂bridgeLaw n1 M := by
  have m1 : Measurable fun N : Measure X3 => wt N * nexp (∫⁻ z, φ z ∂N) := meas_wt.mul (MoT.POIA.measurable_nexp_int hφ)
  rw [Wf, Pb, lintegral_map m1 (meas_Nb b)]
  exact lintegral_congr_ae ((ae_GE' h1 h2 hμ hm hb).mono fun e he => by dsimp only; rw [he.wt_eq])

lemma lint_wt_Pb (b : Bool) {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ N, wt N * u (Tr N) ∂Pb n1 M b = ∫⁻ p in S41.quadrant, n1 p.1 p.2 * (ex2 1 1 p * u p.2) := by
  have m1 : Measurable fun N : Measure X3 => wt N * u (Tr N) := meas_wt.mul (hu.comp meas_Tr)
  have m2 : Measurable fun e : E => ex2 1 1 e.1 * u e.1.2 := (meas_ex 1 1).mul (hu.comp (by fun_prop))
  rw [Pb, lintegral_map m1 (meas_Nb b), lintegral_congr_ae ((ae_GE' h1 h2 hμ hm hb).mono fun e he => by
    change wt (Nb b e) * u (Tr (Nb b e)) = ex2 1 1 e.1 * u e.1.2
    rw [he.wt_eq, he.Tr_eq]), lint_bridge hm.meas1 hb.meas hb.prob m2]
  refine lintegral_congr fun p => ?_
  have := hb.prob p
  dsimp only
  rw [lintegral_const, measure_univ, mul_one]

lemma fin_Pb (b : Bool) : ∫⁻ N, wt N ∂Pb n1 M b < ⊤ := by
  rw [Pb, lintegral_map meas_wt (meas_Nb b), lintegral_congr_ae ((ae_GE' h1 h2 hμ hm hb).mono fun e he => he.wt_eq),
    bridge_eq_BB h1 h2 hμ hm hb, lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (kc_pos hm.pos))) (LT_ne_top hμ zero_le_one one_pos).lt_top

lemma meas_Wf_Pb (hφ : Measurable φ) (b : Bool) : Measurable fun s : ℝ => Wf (Pb n1 M b) (shf s φ) := by
  have := sf_bridge h1 h2 hμ hm hb
  have e : (fun s : ℝ => Wf (Pb n1 M b) (shf s φ)) = fun s => ∫⁻ e, ex2 1 1 e.1 * nexp (∫⁻ z, shf s φ z ∂Nb b e) ∂bridgeLaw n1 M :=
    funext fun s => Wf_Pb h1 h2 hμ hm hb (meas_shf s hφ) b
  rw [e]
  have hsum : ∀ p : ℝ × E, ∫⁻ z, shf p.1 φ z ∂Nb b p.2 = ∑' n, (Lb b p.2 n).elim 0 fun z => φ (p.1 + z.1, z.2) := fun p =>
    MoT.S04J0.lintegral_pointMeasure _ (meas_shf _ hφ)
  have m1 : Measurable fun p : ℝ × E => ∫⁻ z, shf p.1 φ z ∂Nb b p.2 := by
    simp only [hsum]
    refine .tsum fun n => measurable_elim ((measurable_pi_iff.1 (meas_Lb b) n).comp measurable_snd) measurable_const ?_
    exact hφ.comp (by fun_prop : Measurable fun q : (ℝ × E) × X3 => (q.1.1 + q.2.1, q.2.2))
  exact (((meas_ex 1 1).comp measurable_snd).mul (measurable_nexp.comp m1)).lintegral_prod_right'

lemma sys_aux2 (hφ : Measurable φ) (b : Bool) (e : E) (l : ℝ) (y : E) : ∫⁻ e2, Gs φ b e (l, y) e2 ∂bridgeLaw n1 M =
    ex2 1 1 e.1 * (nexp (lin (l, y.1.2)) * ((1 - nexp (φ (e.1.2, (l, y.1.2)))) * Wf (Pb n1 M b) (shf (e.1.2 + y.1.2) φ))) := by
  rw [Wf_Pb h1 h2 hμ hm hb (meas_shf _ hφ) b]
  unfold Gs
  refine (lintegral_const_mul' _ _ (ex2_ne_top _ _ _)).trans (congrArg _ ?_)
  refine (lintegral_const_mul' _ _ (MoT.POIA.nexp_ne_top _)).trans (congrArg _ ?_)
  exact lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

lemma sys_aux (hφ : Measurable φ) (b : Bool) (e : E)
    (mg : Measurable fun x : ℝ × ℝ => nexp (lin x) * ((1 - nexp (φ (e.1.2, x))) * Wf (Pb n1 M b) (shf (e.1.2 + x.2) φ))) :
    ex2 1 1 e.1 * ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (e.1.2, x))) * Wf (Pb n1 M b) (shf (e.1.2 + x.2) φ)) ∂rh n3 =
      ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * ∫⁻ e2, Gs φ b e (l, y) e2 ∂bridgeLaw n1 M) ∂bridgeLaw n1 M := by
  rw [lint_rh_mul hm hb mg (ex2_ne_top _ _ _)]
  exact lintegral_congr fun y => lintegral_congr fun l => by rw [sys_aux2 h1 h2 hμ hm hb hφ b]

/-- The second term of the equation. -/
lemma sys_e2 (hφ : Measurable φ) (b : Bool) :
    ∫⁻ N, wt N * ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (Tr N, x))) * Wf (Pb n1 M b) (shf (Tr N + x.2) φ)) ∂rh n3 ∂Pb n1 M b =
      ∫⁻ e, sD (Gb φ b) e ∂bridgeLaw n1 M := by
  rw [palm_b h1 h2 hμ hm hb hφ b]
  exact e2_gen (W := fun s => Wf (Pb n1 M b) (shf s φ)) rfl (ae_GE' h1 h2 hμ hm hb) hφ (meas_Wf_Pb h1 h2 hμ hm hb hφ b) (sys_aux h1 h2 hμ hm hb hφ b)

/-- **The beads of the bridge form a system.** -/
theorem sysB (b : Bool) : Sys (Pb n1 M b) (rh n3) := by
  have sB := sf_bridge h1 h2 hμ hm hb
  have hG := ae_GE' h1 h2 hμ hm hb
  refine ⟨by unfold Pb; infer_instance, ?_, fin_Pb h1 h2 hμ hm hb b, fun φ hφ ⟨δ, hδ, h0⟩ => ?_⟩
  · have hT : ∀ᵐ e ∂bridgeLaw n1 M, (∀ᵐ z ∂Nb b e, 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), Nb b e {z | δ < z.2.2} < ⊤ := hG.mono fun e he => he.good_Nb
    have m1 : MeasurableSet {z : X3 | 0 ≤ z.1} := measurableSet_le measurable_const (by fun_prop)
    have m2 : ∀ δ : ℝ, MeasurableSet {z : X3 | δ < z.2.2} := fun δ => measurableSet_lt measurable_const (by fun_prop)
    have mS : MeasurableSet {z : X3 | 0 ≤ z.1 ∧ 0 < z.2.2} := m1.inter (m2 0)
    have key : ∀ N : Measure X3, ((∀ᵐ z ∂N, 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), N {z | δ < z.2.2} < ⊤) ↔
        N {z | 0 ≤ z.1 ∧ 0 < z.2.2}ᶜ = 0 ∧ ∀ n : ℕ, N {z | 1 / ((n : ℝ) + 1) < z.2.2} < ⊤ := by
      intro N
      refine and_congr Iff.rfl ⟨fun h n => h _ (by positivity), fun h δ hδ => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact (measure_mono fun z hz => hn.trans hz).trans_lt (h n)
    have mE : MeasurableSet {N : Measure X3 | (∀ᵐ z ∂N, 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), N {z | δ < z.2.2} < ⊤} := by
      simp only [key, ofPred_and, ofPred_forall]
      exact (measurableSet_eq_fun (Measure.measurable_coe mS.compl) measurable_const).inter
        (.iInter fun n => measurableSet_lt (Measure.measurable_coe (m2 _)) measurable_const)
    exact (ae_map_iff (meas_Nb b).aemeasurable mE).2 hT
  · have e2 := sys_e2 h1 h2 hμ hm hb hφ b
    have hP := ae_br h1 h2 hμ hm hb (ae_parts_GE hμ)
    have mF : Measurable fun e : E => ex2 1 1 e.1 * nexp (∫⁻ z, φ z ∂Nb b e) :=
      (meas_ex 1 1).mul ((MoT.POIA.measurable_nexp_int hφ).comp (meas_Nb b))
    refine (congrArg₂ (· + ·) (Wf_Pb h1 h2 hμ hm hb hφ b) e2).trans ?_
    rw [← lintegral_add_left mF, Pb, lintegral_map meas_wt (meas_Nb b)]
    refine lintegral_congr_ae ?_
    filter_upwards [hG, hP] with e he hp
    rw [he.wt_eq]
    exact remove he hp hφ hδ h0 b

end

end CriticalFK.P456
