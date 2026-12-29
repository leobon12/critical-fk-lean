import CriticalFK.P456PoiA
import CriticalFK.P456SysC

/-! # P456. The Poisson list of beads is good -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses HasExponent)
open MoT (pointMeasure poissonSeq)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ}

abbrev Ch := MoT.Chain (ℝ × ℝ)
/-- The order of a list. -/
def mk' (r : ℕ → Option X3) : Ch := MoT.Chain.mk r
lemma meas_mk' : Measurable mk' := MoT.Chain.measurable_mk

/-- The intensity of the labels with the beads. -/
def nu (n3 : ℝ → ℝ → ℝ≥0∞) : Measure X3 := (volume.restrict (Ioi (0 : ℝ))).prod (rh n3)
instance : SFinite (nu n3) := by unfold nu; infer_instance

lemma one_sub_nexp_lin {x : ℝ × ℝ} (h1 : 0 < x.1) (h2 : 0 < x.2) : 1 - nexp (lin x) = ENNReal.ofReal (1 - Real.exp (-(1 * x.1 + 1 * x.2))) := by
  rw [lin, MoT.POIA.nexp_ofReal (add_pos h1 h2).le, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  simp

lemma meas_lin1 : Measurable fun x : ℝ × ℝ => 1 - nexp (lin x) := measurable_const.sub (measurable_nexp.comp meas_lin)

/-- The exponent. -/
lemma rh_val (hm : Masses n1 n3 c) : ∫⁻ x, (1 - nexp (lin x)) ∂rh n3 =
    ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, ENNReal.ofReal (1 - Real.exp (-(1 * a + 1 * b))) * n3 a b := by
  have m1 : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(1 * x.1 + 1 * x.2))) * n3 x.1 x.2 :=
    (by fun_prop : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (1 - Real.exp (-(1 * x.1 + 1 * x.2)))).mul hm.meas3
  rw [rh, lintegral_withDensity_eq_lintegral_mul _ hm.meas3 meas_lin1, ← lintegral_prod _ m1.aemeasurable, ← vol_quad]
  refine lintegral_congr_ae ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun x hx => ?_)
  dsimp only [Pi.mul_apply]
  rw [one_sub_nexp_lin hx.1 hx.2, mul_comm]

/-- Finite exponent. -/
lemma rh_fin (hm : Masses n1 n3 c) : ∫⁻ x, (1 - nexp (lin x)) ∂rh n3 < ⊤ := by
  obtain ⟨Φ, -, h2, -⟩ := hm.exponent 1 1 zero_le_one zero_le_one (by norm_num)
  rw [rh_val hm, h2]; exact ENNReal.ofReal_lt_top

lemma ae_rh (hm : Masses n1 n3 c) : ∀ᵐ x ∂rh n3, 0 < x.1 ∧ 0 < x.2 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi))

lemma sig_rh (hm : Masses n1 n3 c) : SigmaFinite (rh n3) := by
  refine SigmaFinite.withDensity_of_ne_top ?_
  have h1 := rh_fin hm
  have h2 : ∀ᵐ x ∂volume.restrict S41.quadrant, (1 - nexp (lin x)) * n3 x.1 x.2 < ⊤ := by
    refine ae_lt_top' ((meas_lin1.mul hm.meas3).aemeasurable) ?_
    rw [rh, lintegral_withDensity_eq_lintegral_mul _ hm.meas3 meas_lin1] at h1
    refine ne_of_eq_of_ne (lintegral_congr fun x => ?_) h1.ne
    exact mul_comm _ _
  filter_upwards [h2, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with x hx hQ htop
  rw [htop, one_sub_nexp_lin hQ.1 hQ.2] at hx
  have h3 : 0 < 1 - Real.exp (-(1 * x.1 + 1 * x.2)) := by
    have h4 : 0 < x.1 := hQ.1
    have h5 : 0 < x.2 := hQ.2
    exact sub_pos.2 ((Real.exp_lt_exp.2 (show -(1 * x.1 + 1 * x.2) < 0 by linarith)).trans_eq Real.exp_zero)
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 h3).ne'] at hx
  exact lt_irrefl _ hx

lemma ae_pm {r : ℕ → Option X3} {p : X3 → Prop} (hp : MeasurableSet {z | p z}) : (∀ᵐ z ∂pointMeasure r, p z) ↔ ∀ n z, r n = some z → p z := by
  change pointMeasure r {z | p z}ᶜ = 0 ↔ _
  rw [← lintegral_indicator_one hp.compl, MoT.S04J0.lintegral_pointMeasure r (measurable_one.indicator hp.compl), ENNReal.tsum_eq_zero]
  refine forall_congr' fun n => ?_
  cases h : r n with
  | none => simp
  | some z =>
    simp only [Option.elim_some, Option.some.injEq]
    constructor
    · rintro h1 _ rfl
      by_contra hn
      rw [indicator_of_mem (show z ∈ {z | p z}ᶜ from hn)] at h1
      exact one_ne_zero h1
    · intro h1; exact indicator_of_notMem (not_not.2 (h1 z rfl)) _

section
variable (hm : Masses n1 n3 c)
include hm

/-- The point measure of the Poisson list. -/
lemma isP : MoT.Lev.IsPoisson (pointMeasure : (ℕ → Option X3) → Measure X3) (nu n3) (poissonSeq (nu n3)) := by
  have := sig_rh hm
  unfold nu
  exact MoT.S04J0.isPoisson_poissonSeq _

lemma sig_nu : SigmaFinite (nu n3) := by have := sig_rh hm; unfold nu; infer_instance

lemma ae_nu : ∀ᵐ z ∂nu n3, 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 := by
  have h1 : ∀ᵐ z ∂nu n3, 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have h2 : ∀ᵐ z ∂nu n3, 0 < z.2.1 ∧ 0 < z.2.2 := Measure.quasiMeasurePreserving_snd.ae (ae_rh hm)
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

omit hm in
lemma nu_label (s : ℝ) : nu n3 {z | z.1 = s} = 0 := by
  have e : {z : X3 | z.1 = s} = {s} ×ˢ univ := by ext z; simp
  rw [nu, e, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton s),
    measure_mono_null inter_subset_left (measure_singleton s), zero_mul]

/-- A null set of the intensity has no points. -/
lemma ae_no {A : Set X3} (hA : MeasurableSet A) (h : nu n3 A = 0) : ∀ᵐ r ∂poissonSeq (nu n3), pointMeasure r A = 0 := by
  have := sig_nu hm
  have h1 := MoT.POIA.lintegral_lintegral (isP hm) (measurable_one.indicator hA)
  simp only [lintegral_indicator_one hA] at h1
  rw [h] at h1
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp MoT.S04J0.measurable_pointMeasure)).1 h1

lemma ae_label (s : ℝ) : ∀ᵐ r ∂poissonSeq (nu n3), pointMeasure r {z | z.1 = s} = 0 := ae_no hm (measSet_eq s) (nu_label s)

lemma ae_posP : ∀ᵐ r ∂poissonSeq (nu n3), ∀ n z, r n = some z → 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2 := by
  have a1 : MeasurableSet {z : X3 | 0 < z.2.1} := measurableSet_lt measurable_const (by fun_prop)
  have a2 : MeasurableSet {z : X3 | 0 < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
  have hA : MeasurableSet {z : X3 | 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2} := (measSet_gt 0).inter (a1.inter a2)
  filter_upwards [ae_no hm hA.compl (mem_ae_iff.1 (ae_nu hm))] with r hr
  exact (ae_pm hA).1 (mem_ae_iff.2 hr)

lemma ae_finP : ∀ᵐ r ∂poissonSeq (nu n3), ∀ u, ∫⁻ z, (if 0 < z.1 ∧ z.1 ≤ u then lin z.2 else 0) ∂pointMeasure r < ⊤ := by
  have := sig_nu hm
  have key : ∀ k : ℕ, ∀ᵐ r ∂poissonSeq (nu n3), ∫⁻ z, (if 0 < z.1 ∧ z.1 ≤ (k : ℝ) then lin z.2 else 0) ∂pointMeasure r < ⊤ := by
    intro k
    have ml : Measurable fun z : X3 => if 0 < z.1 ∧ z.1 ≤ (k : ℝ) then lin z.2 else 0 := .ite (mC _ _) mlz measurable_const
    refine MoT.POIA.ae_lintegral_lt_top (isP hm) ml (fun z => ?_) (ne_of_lt ?_)
    · split_ifs
      · exact ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top
    · have e : ∀ z : X3, (1 - nexp (if 0 < z.1 ∧ z.1 ≤ (k : ℝ) then lin z.2 else 0)) = (Ioc (0 : ℝ) k).indicator 1 z.1 * (1 - nexp (lin z.2)) := by
        intro z
        by_cases h : 0 < z.1 ∧ z.1 ≤ (k : ℝ)
        · rw [ite_eq_left h, indicator_of_mem (show z.1 ∈ Ioc (0 : ℝ) k from h), Pi.one_apply, one_mul]
        · rw [ite_eq_right h, indicator_of_notMem (show z.1 ∉ Ioc (0 : ℝ) k from h), zero_mul, nexp_zero, tsub_self]
      simp only [e]
      rw [nu, lintegral_prod_mul (measurable_one.indicator measurableSet_Ioc).aemeasurable meas_lin1.aemeasurable, lintegral_indicator_one measurableSet_Ioc]
      refine ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt ?_) (rh_fin hm)
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  filter_upwards [ae_all_iff.2 key] with r hr u
  obtain ⟨k, hk⟩ := exists_nat_ge u
  refine (lintegral_mono fun z => ?_).trans_lt (hr k)
  by_cases h : 0 < z.1 ∧ z.1 ≤ u
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.trans hk⟩]
  · rw [ite_eq_right h]; exact zero_le

omit hm in
lemma nice_of {r : ℕ → Option X3} (h1 : ∀ n z, r n = some z → 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2)
    (h2 : ∀ u, ∫⁻ z, (if 0 < z.1 ∧ z.1 ≤ u then lin z.2 else 0) ∂pointMeasure r < ⊤) : Nice (pointMeasure r) := by
  intro k
  obtain ⟨⟨a, j⟩, rfl⟩ : ∃ p : ℕ × ℕ, Nat.pair p.1 p.2 = k := ⟨Nat.unpair k, Nat.pair_unpair k⟩
  have a1 : MeasurableSet {z : X3 | 0 < z.2.1} := measurableSet_lt measurable_const (by fun_prop)
  have a2 : MeasurableSet {z : X3 | 0 < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
  have hA : MeasurableSet {z : X3 | 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2} := (measSet_gt 0).inter (a1.inter a2)
  have hae := (ae_pm hA).2 h1
  have ml : Measurable fun z : X3 => if 0 < z.1 ∧ z.1 ≤ (a : ℝ) then lin z.2 else 0 := .ite (mC _ _) mlz measurable_const
  have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  refine (measure_mono_ae ?_).trans_lt ((meas_ge_le_lintegral_div ml.aemeasurable (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top).trans_lt
    (ENNReal.div_lt_top (h2 a).ne (ENNReal.ofReal_pos.2 hε).ne'))
  filter_upwards [hae] with z hz hk
  have hk' : cell z = Nat.pair a j := hk
  obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.1 hk'
  change _ ≤ if 0 < z.1 ∧ z.1 ≤ (a : ℝ) then lin z.2 else 0
  rw [ite_eq_left ⟨hz.1, by rw [← e1]; exact Nat.le_ceil _⟩]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 1 / z.2.2 ≤ (j : ℝ) + 1 := by rw [← e2]; linarith [Nat.le_ceil (1 / z.2.2)]
  have h4 : 1 / ((j : ℝ) + 1) ≤ z.2.2 := by
    rw [div_le_iff₀ hz.2.2] at h3
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith [hz.2.1]

omit hm in
/-- Number of the points with the label of `z`. -/
def Uf (z : X3) (N : Measure X3) : ℝ≥0∞ := ∫⁻ w, {w : X3 | w.1 = z.1}.indicator 1 w ∂Kk N

omit hm in
lemma meas_Uf : Measurable (Function.uncurry Uf) := by
  have mQ : MeasurableSet {q : (X3 × Measure X3) × X3 | q.2.1 = q.1.1.1} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact meas_intK measurable_snd (f := fun (p : X3 × Measure X3) (w : X3) => {w : X3 | w.1 = p.1.1}.indicator 1 w) (measurable_one.indicator mQ)

omit hm in
lemma Uf_eq {N : Measure X3} (h : Nice N) (z : X3) : Uf z N = N {w | w.1 = z.1} := by
  unfold Uf; rw [Kk_eq h, lintegral_indicator_one (measSet_eq _)]

omit hm in
/-- Is there another point with the same label? -/
def Uq (z : X3) (N : Measure X3) : ℝ≥0∞ := if 1 < Uf z N then 1 else 0

omit hm in
lemma meas_Uq : Measurable (Function.uncurry Uq) := .ite (measurableSet_lt measurable_const meas_Uf) measurable_const measurable_const

lemma ae_nice : ∀ᵐ r ∂poissonSeq (nu n3), Nice (pointMeasure r) := by
  filter_upwards [ae_posP hm, ae_finP hm] with r h1 h2 using nice_of h1 h2

lemma mean_Uq : ∫⁻ r, ∫⁻ z, Uq z (pointMeasure r) ∂pointMeasure r ∂poissonSeq (nu n3) = 0 := by
  have := sig_nu hm
  have mpm := MoT.S04J0.measurable_pointMeasure (X := X3)
  rw [MoT.POIA.mecke (isP hm) mpm.aemeasurable meas_Uq]
  refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun z => lintegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [ae_label hm z.1, ae_nice hm] with r hr hn
  refine ite_eq_right (not_lt.2 (le_of_eq ?_))
  rw [Uf_eq (hn.add_dirac z), Measure.add_apply, hr, zero_add, Measure.dirac_apply]
  exact indicator_of_mem (show z ∈ {w : X3 | w.1 = z.1} from rfl) 1

omit hm in
lemma inj_of {r : ℕ → Option X3} (hn : Nice (pointMeasure r)) (h : ∀ n, (r n).elim 0 (fun z => Uq z (pointMeasure r)) = 0) :
    ∀ m n z z', r m = some z → r n = some z' → z.1 = z'.1 → m = n := by
  intro m n z z' hz hz' hzz
  by_contra hne
  have h3 := h m
  rw [hz, Option.elim_some] at h3
  have h4 : ¬ 1 < Uf z (pointMeasure r) := fun h => by
    have : Uq z (pointMeasure r) = 1 := ite_eq_left h
    rw [this] at h3; exact one_ne_zero h3
  refine h4 ?_
  rw [Uf_eq hn, MoT.S04J0.pointMeasure_apply r (measSet_eq _)]
  refine lt_of_lt_of_le ?_ (ENNReal.sum_le_tsum {m, n})
  rw [Finset.sum_pair hne, hz, hz', Option.elim_some, Option.elim_some, indicator_of_mem (show z ∈ {w : X3 | w.1 = z.1} from rfl),
    indicator_of_mem (show z' ∈ {w : X3 | w.1 = z.1} from hzz.symm)]
  norm_num

omit hm in
/-- The sum of a function of the points and of their measure. -/
lemma sumU {f : X3 → Measure X3 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) (r : ℕ → Option X3) :
    ∫⁻ z, f z (pointMeasure r) ∂pointMeasure r = ∑' n, (r n).elim 0 fun z => f z (pointMeasure r) :=
  MoT.S04J0.lintegral_pointMeasure r (hf.comp (measurable_id.prodMk measurable_const))

omit hm in
lemma meas_sumU {f : X3 → Measure X3 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun r : ℕ → Option X3 => ∑' n, (r n).elim 0 fun z => f z (pointMeasure r) := by
  have mpm := MoT.S04J0.measurable_pointMeasure (X := X3)
  refine .tsum fun n => measurable_elim (measurable_pi_apply n) measurable_const (f := fun (r : ℕ → Option X3) z => f z (pointMeasure r)) ?_
  have h3 := hf.comp (measurable_snd.prodMk (mpm.comp measurable_fst) : Measurable fun q : (ℕ → Option X3) × X3 => (q.2, pointMeasure q.1))
  exact h3

omit hm in
/-- If the mean of the sum is 0, almost surely all terms are 0. -/
lemma ae_terms {f : X3 → Measure X3 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {P : Measure (ℕ → Option X3)}
    (h : ∫⁻ r, ∫⁻ z, f z (pointMeasure r) ∂pointMeasure r ∂P = 0) : ∀ᵐ r ∂P, ∀ n, (r n).elim 0 (fun z => f z (pointMeasure r)) = 0 := by
  rw [lintegral_congr (sumU hf)] at h
  exact ((lintegral_eq_zero_iff (meas_sumU hf)).1 h).mono fun r hr => ENNReal.tsum_eq_zero.1 hr

lemma ae_injP : ∀ᵐ r ∂poissonSeq (nu n3), Nice (pointMeasure r) → ∀ m n z z', r m = some z → r n = some z' → z.1 = z'.1 → m = n :=
  (ae_terms meas_Uq (mean_Uq hm)).mono fun _ hr hn => inj_of hn hr

/-- **The Poisson list is good.** -/
theorem ae_GL : ∀ᵐ r ∂poissonSeq (nu n3), Gl r := by
  filter_upwards [ae_posP hm, ae_finP hm, ae_injP hm] with r h1 h2 h3
  exact ⟨nice_of h1 h2, h3 (nice_of h1 h2), h1, h2⟩

end

end CriticalFK.P456
