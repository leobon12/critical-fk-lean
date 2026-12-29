import CriticalFK.P456PoiC

/-! # P456. The free chain, labelled by the trunk length, forms a system -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsChainKernel)
open MoT (pointMeasure poissonSeq lab Chain)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {φ : X3 → ℝ≥0∞} {s u : ℝ} {r : ℕ → Option X3}

/-- The chain up to the label `u`, the label being the trunk length before the bead. -/
def fl (u : ℝ) (r : ℕ → Option X3) : ℕ → Option X3 := fun n => (r n).bind fun z => if z.1 ≤ u then some (tB 0 (pointMeasure r) z.1, z.2) else none

lemma meas_fl : Measurable fun p : ℝ × (ℕ → Option X3) => fl p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun q : (ℝ × (ℕ → Option X3)) × X3 => tB 0 (pointMeasure q.1.2) q.2.1 := meas_tB measurable_const (mpm.comp (by fun_prop)) (by fun_prop)
  exact measurable_bind ((measurable_pi_apply n).comp measurable_snd)
    (f := fun (p : ℝ × (ℕ → Option X3)) (z : X3) => if z.1 ≤ p.1 then some (tB 0 (pointMeasure p.2) z.1, z.2) else none)
    (.ite (measurableSet_le (by fun_prop) (by fun_prop)) (MoT.S06P1B.measurable_some'.comp (h1.prodMk (by fun_prop))) measurable_const)

lemma lint_fl (h : Gl r) (u : ℝ) {g : X3 → ℝ≥0∞} (hg : Measurable g) : ∫⁻ z, g z ∂pointMeasure (fl u r) =
    ∫⁻ z, (if 0 < z.1 ∧ z.1 ≤ u then g (tB 0 (pointMeasure r) z.1, z.2) else 0) ∂Kk (pointMeasure r) := by
  have m1 : Measurable fun z : X3 => tB 0 (pointMeasure r) z.1 := meas_tB measurable_const measurable_const (by fun_prop)
  have m2 : Measurable fun z : X3 => (tB 0 (pointMeasure r) z.1, z.2) := m1.prodMk measurable_snd
  have m3 : Measurable fun z : X3 => if 0 < z.1 ∧ z.1 ≤ u then g (tB 0 (pointMeasure r) z.1, z.2) else 0 := .ite (mC _ _) (hg.comp m2) measurable_const
  rw [Kk_eq h.nice, MoT.S04J0.lintegral_pointMeasure _ hg, MoT.S04J0.lintegral_pointMeasure _ m3]
  refine tsum_congr fun n => ?_
  unfold fl
  cases hz : r n with
  | none => rfl
  | some z =>
    have hp := (h.pos n z hz).1
    simp only [Option.bind_some, Option.elim_some]
    by_cases hu : z.1 ≤ u
    · rw [ite_eq_left hu, ite_eq_left ⟨hp, hu⟩]; rfl
    · rw [ite_eq_right hu, ite_eq_right fun h' => hu h'.2]; rfl

lemma Gl.wt_fl (h : Gl r) (u : ℝ) : wt (pointMeasure (fl u r)) = wB 0 u (pointMeasure r) := by
  rw [wt, lint_fl h u (g := fun z => lin z.2) mlz]; rfl

lemma Gl.phi_fl (h : Gl r) (hφ : Measurable φ) (u c' : ℝ) : ∫⁻ z, shf c' φ z ∂pointMeasure (fl u r) = JB φ c' 0 u (pointMeasure r) := by
  rw [lint_fl h u (meas_shf _ hφ)]; rfl

lemma Gl.Tr_fl (h : Gl r) {u : ℝ} (hu : pointMeasure r {z | z.1 = u} = 0) : Tr (pointMeasure (fl u r)) = tB 0 (pointMeasure r) u := by
  rw [Tr, lint_fl h u (g := fun z => ENNReal.ofReal z.2.2) (by fun_prop), tB, Kk_eq h.nice]
  have ha : ∀ᵐ w ∂pointMeasure r, w.1 ≠ u := ae_iff.2 (by simpa only [ne_eq, not_not] using hu)
  refine congrArg _ (lintegral_congr_ae (ha.mono fun w hw => ?_))
  dsimp only
  by_cases h' : 0 < w.1 ∧ w.1 < u
  · rw [ite_eq_left h', ite_eq_left ⟨h'.1, h'.2.le⟩]
  · rw [ite_eq_right h', ite_eq_right fun h'' => h' ⟨h''.1, lt_of_le_of_ne h''.2 hw⟩]

lemma wB_wo (h : Nice (pointMeasure r)) (h0 : 0 < u) (hu : pointMeasure r {z | z.1 = u} = 0) : wB 0 u (pointMeasure r) = wo 0 u (pointMeasure r) := by
  rw [wB_split h h0 le_rfl hu]
  have : wB u u (pointMeasure r) = 1 := by
    unfold wB
    rw [lintegral_congr fun z => ite_eq_right fun h' => absurd h'.1 (not_lt.2 h'.2), lintegral_zero, nexp_zero]
  rw [this, mul_one]

/-- The good point measures. -/
lemma measSet_good : MeasurableSet {N : Measure X3 | (∀ᵐ z ∂N, 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), N {z | δ < z.2.2} < ⊤} := by
  have m1 : MeasurableSet {z : X3 | 0 ≤ z.1} := measurableSet_le measurable_const (by fun_prop)
  have m2 : ∀ δ : ℝ, MeasurableSet {z : X3 | δ < z.2.2} := fun δ => measurableSet_lt measurable_const (by fun_prop)
  have mS : MeasurableSet {z : X3 | 0 ≤ z.1 ∧ 0 < z.2.2} := m1.inter (m2 0)
  have key : ∀ N : Measure X3, ((∀ᵐ z ∂N, 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), N {z | δ < z.2.2} < ⊤) ↔
      N {z | 0 ≤ z.1 ∧ 0 < z.2.2}ᶜ = 0 ∧ ∀ n : ℕ, N {z | 1 / ((n : ℝ) + 1) < z.2.2} < ⊤ := by
    intro N
    refine and_congr Iff.rfl ⟨fun h n => h _ (by positivity), fun h δ hδ => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact (measure_mono fun z hz => hn.trans hz).trans_lt (h n)
  simp only [key, ofPred_and, ofPred_forall]
  exact (measurableSet_eq_fun (Measure.measurable_coe mS.compl) measurable_const).inter
    (.iInter fun n => measurableSet_lt (Measure.measurable_coe (m2 _)) measurable_const)

lemma Gl.good_fl (h : Gl r) (u : ℝ) : (∀ᵐ z ∂pointMeasure (fl u r), 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), pointMeasure (fl u r) {z | δ < z.2.2} < ⊤ := by
  have m1 : MeasurableSet {z : X3 | 0 ≤ z.1} := measurableSet_le measurable_const (by fun_prop)
  have m2 : MeasurableSet {z : X3 | 0 < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
  constructor
  · refine (ae_pm (m1.inter m2)).2 fun n z hz => ?_
    unfold fl at hz
    obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.1 hz
    split_ifs at hw' with hu
    cases hw'
    exact ⟨ENNReal.toReal_nonneg, (h.pos n w hw).2.2⟩
  · intro δ hδ
    have ml : Measurable fun z : X3 => lin z.2 := mlz
    have h1 : ∫⁻ z, lin z.2 ∂pointMeasure (fl u r) ≠ ⊤ := by
      rw [lint_fl h u (g := fun z => lin z.2) ml, Kk_eq h.nice]
      exact (h.fin u).ne
    have h2 : ∀ᵐ z ∂pointMeasure (fl u r), 0 < z.2.1 := by
      refine (ae_pm (measurableSet_lt measurable_const (by fun_prop))).2 fun n z hz => ?_
      unfold fl at hz
      obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.1 hz
      split_ifs at hw' with hu
      cases hw'
      exact (h.pos n w hw).2.1
    refine (measure_mono_ae ?_).trans_lt ((meas_ge_le_lintegral_div ml.aemeasurable (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.div_lt_top h1 (ENNReal.ofReal_pos.2 hδ).ne'))
    filter_upwards [h2] with z hz hd
    exact ENNReal.ofReal_le_ofReal (by have : δ < z.2.2 := hd; linarith)

/-- The law of the point measure of the free chain, labelled by the trunk length. -/
def Pf (n3 : ℝ → ℝ → ℝ≥0∞) : Measure (Measure X3) := ((volume.restrict (Ioi (0 : ℝ))).prod (Pq n3)).map fun p => pointMeasure (fl p.1 p.2)

lemma meas_pfl : Measurable fun p : ℝ × (ℕ → Option X3) => pointMeasure (fl p.1 p.2) := mpm.comp meas_fl

lemma lint_Pf {F : Measure X3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ N, F N ∂Pf n3 = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ r, F (pointMeasure (fl u r)) ∂Pq n3 := by
  have m1 : Measurable fun p : ℝ × (ℕ → Option X3) => F (pointMeasure (fl p.1 p.2)) := hF.comp meas_pfl
  rw [Pf, lintegral_map hF meas_pfl, lintegral_prod _ m1.aemeasurable]

section
variable (hm : Masses n1 n3 c)
include hm

lemma Wf_Pf (hφ : Measurable φ) (c' : ℝ) : Wf (Pf n3) (shf c' φ) = Wp n3 φ c' := by
  have m1 : Measurable fun N : Measure X3 => wt N * nexp (∫⁻ z, shf c' φ z ∂N) := meas_wt.mul (MoT.POIA.measurable_nexp_int (meas_shf _ hφ))
  rw [Wf, lint_Pf m1]
  refine lintegral_congr fun u => lintegral_congr_ae ((ae_GL hm).mono fun r hr => ?_)
  dsimp only
  rw [hr.wt_fl, hr.phi_fl hφ]; rfl

/-- **The free chain forms a system.** -/
theorem sysF (hfin : ∫⁻ N, wt N ∂Pf n3 < ⊤) : Sys (Pf n3) (rh n3) := by
  have hG := ae_GL hm
  refine ⟨by unfold Pf; infer_instance, ?_, hfin, fun φ hφ ⟨δ, hδ, h0⟩ => ?_⟩
  · refine (ae_map_iff meas_pfl.aemeasurable measSet_good).2 ?_
    have h1 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (Pq n3), Gl p.2 := Measure.quasiMeasurePreserving_snd.ae hG
    exact h1.mono fun p hp => hp.good_fl p.1
  · have mW := meas_Wp (n3 := n3) hφ
    have hW : ∀ c', Wf (Pf n3) (shf c' φ) = Wp n3 φ c' := Wf_Pf hm hφ
    have hW0 : Wf (Pf n3) φ = Wp n3 φ 0 := by
      rw [← hW 0]; congr 1; funext z; simp [shf]
    simp only [hW, hW0]
    have mg : Measurable fun q : ℝ × (ℝ × ℝ) => nexp (lin q.2) * ((1 - nexp (φ (q.1, q.2))) * Wp n3 φ (q.1 + q.2.2)) :=
      (measurable_nexp.comp (meas_lin.comp measurable_snd)).mul ((measurable_const.sub (measurable_nexp.comp hφ)).mul (mW.comp (by fun_prop)))
    have mI : Measurable fun T : ℝ => ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (T, x))) * Wp n3 φ (T + x.2)) ∂rh n3 := mg.lintegral_prod_right'
    have mI' : Measurable fun N : Measure X3 => wt N * ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (Tr N, x))) * Wp n3 φ (Tr N + x.2)) ∂rh n3 :=
      meas_wt.mul (mI.comp meas_Tr)
    rw [lint_Pf mI', lint_Pf meas_wt]
    refine Eq.trans ?_ ((poi_sys hm hφ hδ h0).trans ?_)
    · congr 1
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => lintegral_congr_ae ?_)
      filter_upwards [hG, ae_label hm u] with r hr hl
      rw [hr.wt_fl, hr.Tr_fl hl, wB_wo hr.nice hu hl]
    · exact lintegral_congr fun u => lintegral_congr_ae (hG.mono fun r hr => (hr.wt_fl u).symm)

end

end CriticalFK.P456
