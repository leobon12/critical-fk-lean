import CriticalFK.P796Law
import CriticalFK.P602Base
import CriticalFK.P795Exist
import CriticalFK.P795Bounds
import CriticalFK.P617Plan
import CriticalFK.P601Basic

/-! P795: the perimeter mixture of the cut sphere is not zero and finite on compact sets of lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P795
open S49 ST3
open P796 (shiftRec measurable_shiftRec)

def len (r : Rec deletedPlane) : ℝ := (perim 2 r.core.1).toReal
def area (r : Rec deletedPlane) : ℝ := (mass 2 r.1.1.1).toReal

theorem measurable_len : Measurable len :=
  (((Measure.measurable_coe MeasurableSet.univ).comp P601.measurable_circleLen).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).ennreal_toReal

theorem measurable_area : Measurable area :=
  P602.measurable_massReal.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))

theorem len_shift (c : ℝ) (r : Rec deletedPlane) : len (shiftRec c r) = Real.exp c * len r := by
  show (perim 2 (shift r.core.1 c)).toReal = _
  rw [P796.perim_shift one_pos, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le]
  rfl

theorem area_shift (c : ℝ) (r : Rec deletedPlane) : area (shiftRec c r) = Real.exp (2 * c) * area r := by
  show (mass 2 (shift r.1.1.1 c)).toReal = _
  rw [P796.mass_shift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

/-- The scale-free moment is the same in all area windows. -/
theorem window_moment (hE : S49.E1_twoEnded) (hC : S49.E4_count) {J : Measure (Rec deletedPlane)} (H : SphereCut J)
    {p : ℝ} (hp : 0 < p) (k : ℝ) :
    ∫⁻ r in {r | area r ∈ Icc (Real.exp k) (Real.exp (k + 1))},
        ENNReal.ofReal ((len r / Real.sqrt (area r)) ^ p) ∂J =
      ENNReal.ofReal (1 / Real.pi ^ 2) * ∫⁻ t : ℝ, seamMoment p t := by
  rw [← hC J H p hp]
  change _ = ∫⁻ r in {r | area r ∈ Icc 1 (Real.exp 1)},
    ENNReal.ofReal ((len r / Real.sqrt (area r)) ^ p) ∂J
  have hm : MeasurableSet {r | area r ∈ Icc 1 (Real.exp 1)} := measurable_area measurableSet_Icc
  have hf : Measurable fun r => ENNReal.ofReal ((len r / Real.sqrt (area r)) ^ p) :=
    ((measurable_len.div measurable_area.sqrt).pow_const p).ennreal_ofReal
  have hJ := P796.sphereCut_shift hE H (-(k / 2))
  conv_rhs => rw [← hJ]
  rw [setLIntegral_map hm hf (measurable_shiftRec _)]
  have hs : shiftRec (-(k / 2)) ⁻¹' {r | area r ∈ Icc 1 (Real.exp 1)} =
      {r | area r ∈ Icc (Real.exp k) (Real.exp (k + 1))} := by
    ext r
    simp only [mem_preimage, mem_ofPred_eq, area_shift, mem_Icc]
    have e : 2 * -(k / 2) = -k := by ring
    have hk := Real.exp_pos k
    rw [e, Real.exp_neg, Real.exp_add, inv_mul_eq_div, le_div_iff₀ hk, div_le_iff₀ hk, one_mul,
      mul_comm (Real.exp 1)]
  rw [hs]
  refine lintegral_congr fun r => ?_
  have e : Real.exp (2 * -(k / 2)) = Real.exp (-(k / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [len_shift, area_shift, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Mass of the cuts with length at least `a` in one area window. -/
theorem window_mass {J : Measure (Rec deletedPlane)} {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (k : ℝ) :
    J ({r | area r ∈ Icc (Real.exp k) (Real.exp (k + 1))} ∩ {r | len r ∈ Icc a b}) ≤
      ENNReal.ofReal (a ^ (-p) * Real.exp ((k + 1) * p / 2)) *
        ∫⁻ r in {r | area r ∈ Icc (Real.exp k) (Real.exp (k + 1))},
          ENNReal.ofReal ((len r / Real.sqrt (area r)) ^ p) ∂J := by
  have hA : MeasurableSet {r | area r ∈ Icc (Real.exp k) (Real.exp (k + 1))} :=
    measurable_area measurableSet_Icc
  have hL : MeasurableSet {r | len r ∈ Icc a b} := measurable_len measurableSet_Icc
  have hf : Measurable fun r => ENNReal.ofReal ((len r / Real.sqrt (area r)) ^ p) :=
    ((measurable_len.div measurable_area.sqrt).pow_const p).ennreal_ofReal
  rw [← lintegral_const_mul _ hf, ← setLIntegral_one]
  refine (setLIntegral_mono' (hA.inter hL) fun r hr => ?_).trans (lintegral_mono_set inter_subset_left)
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hr
  have hA0 : 0 < area r := (Real.exp_pos k).trans_le h1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : Real.sqrt (area r) ≤ Real.exp ((k + 1) / 2) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    refine h2.trans (le_of_eq ?_)
    congr 1; push_cast; ring
  have hb : a * Real.exp (-((k + 1) / 2)) ≤ len r / Real.sqrt (area r) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div₀ (ha.le.trans h3) h3 (Real.sqrt_pos.2 hA0) hsq
  have hpw := Real.rpow_le_rpow (by positivity) hb hp.le
  rw [Real.mul_rpow ha.le (Real.exp_pos _).le, ← Real.exp_mul] at hpw
  calc (1 : ℝ) = a ^ (-p) * Real.exp ((k + 1) * p / 2) * (a ^ p * Real.exp (-((k + 1) / 2) * p)) := by
        have e1 : a ^ (-p) * a ^ p = 1 := by rw [← Real.rpow_add ha]; simp
        have e2 : Real.exp ((k + 1) * p / 2) * Real.exp (-((k + 1) / 2) * p) = 1 := by
          rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
        calc (1 : ℝ) = (a ^ (-p) * a ^ p) * (Real.exp ((k + 1) * p / 2) * Real.exp (-((k + 1) / 2) * p)) := by
              rw [e1, e2, one_mul]
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpw (by positivity)

/-- The gauge of the total area is integrable on compact sets of lengths. -/
theorem gauge_finite (hE : S49.E1_twoEnded) (hC : S49.E4_count) (hB : S49.E4_bound)
    {J : Measure (Rec deletedPlane)} (H : SphereCut J) (hpos : ∀ᵐ r ∂J, 0 < area r)
    {a b : ℝ} (ha : 0 < a) :
    ∫⁻ r in {r | len r ∈ Icc a b}, ENNReal.ofReal (1 + area r)⁻¹ ∂J < ⊤ := by
  obtain ⟨p, hp, hp1, hM⟩ := moment_finite hB
  set M := ENNReal.ofReal (1 / Real.pi ^ 2) * ∫⁻ t : ℝ, seamMoment p t with hMdef
  have hMt : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM
  let W : ℤ → Set (Rec deletedPlane) := fun k => {r | area r ∈ Icc (Real.exp k) (Real.exp (k + 1))}
  have hW : ∀ k, MeasurableSet (W k) := fun k => measurable_area measurableSet_Icc
  have hL : MeasurableSet {r | len r ∈ Icc a b} := measurable_len measurableSet_Icc
  have hcov : ∀ᵐ r ∂J.restrict {r | len r ∈ Icc a b}, r ∈ ⋃ k, W k := by
    refine ae_restrict_of_ae (hpos.mono fun r hr => mem_iUnion.2 ⟨⌊Real.log (area r)⌋, ?_, ?_⟩)
    · exact (Real.le_log_iff_exp_le hr).1 (Int.floor_le _)
    · exact (Real.log_le_iff_le_exp hr).1 (Int.lt_floor_add_one _).le
  rw [← Measure.restrict_eq_self_of_ae_mem hcov]
  refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
  have hterm : ∀ k : ℤ, ∫⁻ r in W k, ENNReal.ofReal (1 + area r)⁻¹
      ∂J.restrict {r | len r ∈ Icc a b} ≤
      ENNReal.ofReal (a ^ (-p)) * M *
        ENNReal.ofReal (Real.exp ((k + 1) * p / 2) / (1 + Real.exp k)) := by
    intro k
    rw [Measure.restrict_restrict (hW k)]
    calc _ ≤ ∫⁻ _ in W k ∩ {r | len r ∈ Icc a b}, ENNReal.ofReal (1 + Real.exp k)⁻¹ ∂J := by
          refine setLIntegral_mono' ((hW k).inter hL) fun r hr => ENNReal.ofReal_le_ofReal ?_
          have := hr.1.1
          have := Real.exp_pos (k : ℝ)
          gcongr
      _ = ENNReal.ofReal (1 + Real.exp k)⁻¹ * J (W k ∩ {r | len r ∈ Icc a b}) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (1 + Real.exp k)⁻¹ *
          (ENNReal.ofReal (a ^ (-p) * Real.exp ((k + 1) * p / 2)) * M) := by
          have h := window_mass (J := J) (b := b) hp ha (k : ℝ)
          rw [window_moment hE hC H hp (k : ℝ)] at h
          exact mul_le_mul_right h _
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), div_eq_mul_inv (Real.exp _) (1 + Real.exp (k : ℝ)),
            ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMt) (windows_summable hp hp1)

theorem measurable_gauge : Measurable (gauge : PField → ℝ≥0∞) :=
  (measurable_const.add P601.measurable_mass).inv

/-- The mean of the gauge as a measurable function of the length. -/
def gaugeMean (l : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (l ^ 2 / (v * (1 + v)) * Real.exp (-(l ^ 2) / v))

theorem measurable_gaugeMean : Measurable gaugeMean := by
  unfold gaugeMean
  exact Measurable.lintegral_prod_right'
    (f := fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ 2 / (q.2 * (1 + q.2)) * Real.exp (-(q.1 ^ 2) / q.2)))
    (by fun_prop)

/-- What is used of a cut, almost surely. -/
structure Good (r : Rec deletedPlane) : Prop where
  area_pos : 0 < area r
  area_lt : mass 2 r.1.1.1 < ⊤
  area_eq : mass 2 r.1.1.1 = mass 2 r.rim.core.1 + mass 2 r.core.1
  len_pos : 0 < len r
  len_eq : (perim 2 r.rim.core.1).toReal = len r

theorem ae_good (hA : S49.E3_area) (hE : S49.E1_twoEnded) {J : Measure (Rec deletedPlane)}
    (H : SphereCut J) : ∀ᵐ r ∂J, Good r := by
  have hm := cut_field_ae H (S := {k | 0 < mass 2 k})
    (P602.measurable_mass measurableSet_Ioi) (hE.2.2.2.1.mono fun k hk => hk.1)
  filter_upwards [hm, hA J H, H.valid] with r h1 h2 h3
  have hn : ‖r.rim.1‖ ≤ radius 0 := by rw [P617.sphere_rim_zero h3, norm_zero]; exact le_rfl
  exact ⟨ENNReal.toReal_pos h1.ne' h2.2.ne, h2.2, h2.1,
    ENNReal.toReal_pos h3.finite.1.1.ne' h3.finite.1.2.1.ne,
    congrArg ENNReal.toReal (h3.match_len 0 hn).1⟩

theorem mix_apply (J : Measure (Rec deletedPlane)) {A : Set ℝ} (hA : MeasurableSet A) :
    P617.perimeterMix J A = ∫⁻ r in len ⁻¹' A, P617.cutWeight r ∂J := by
  rw [P617.perimeterMix]
  exact (Measure.map_apply measurable_len hA).trans (withDensity_apply _ (measurable_len hA))

theorem mix_ne_zero (h : S49.E4_chain) (hA : S49.E3_area) (hG : S49.E1_gauge)
    (hE : S49.E1_twoEnded) {J : Measure (Rec deletedPlane)} (H : SphereCut J) :
    P617.perimeterMix J ≠ 0 := by
  intro h0
  have hgood := ae_good hA hE H
  have h1 : ∫⁻ r, P617.cutWeight r ∂J = 0 := by
    have := mix_apply J MeasurableSet.univ
    rw [h0, preimage_univ, Measure.restrict_univ] at this
    exact this.symm
  let w : Rec deletedPlane → ℝ≥0∞ := fun r =>
    (gauge r.rim.core.1 / gaugeMean (len r)) * (gauge r.core.1 / gaugeMean (len r))
  have mk : Measurable fun r : Rec deletedPlane => gaugeMean (len r) :=
    measurable_gaugeMean.comp measurable_len
  have m1 : Measurable fun r : Rec deletedPlane => gauge r.rim.core.1 :=
    measurable_gauge.comp ((measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
  have m2 : Measurable fun r : Rec deletedPlane => gauge r.core.1 :=
    measurable_gauge.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hw : Measurable w := (m1.div mk).mul (m2.div mk)
  have hcw : P617.cutWeight =ᵐ[J] w := hgood.mono fun r hr => by
    show (_ / gaugeMass (perim 2 r.rim.core.1).toReal) * (_ / gaugeMass (len r)) = _
    rw [hr.len_eq, (hG _ hr.len_pos).2.2]; rfl
  rw [lintegral_congr_ae hcw, lintegral_eq_zero_iff hw] at h1
  have hF : ∀ᵐ r ∂J, False := by
    filter_upwards [h1, hgood] with r h2 h3
    have hlt := h3.area_lt
    rw [h3.area_eq, ENNReal.add_lt_top] at hlt
    have hk : gaugeMean (len r) ≠ ⊤ := by
      have h4 := (hG _ h3.len_pos).2
      exact fun h5 => h4.1.ne (h4.2.trans h5)
    have hg : ∀ x : ℝ≥0∞, x < ⊤ → (1 + x)⁻¹ / gaugeMean (len r) ≠ 0 := fun x hx =>
      (ENNReal.div_pos (ENNReal.inv_ne_zero.2 (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hx⟩).ne) hk).ne'
    exact mul_ne_zero (hg _ hlt.1) (hg _ hlt.2) h2
  exact cut_ne_zero h hE H (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF))

theorem mix_finite (hA : S49.E3_area) (hG : S49.E1_gauge) (hE : S49.E1_twoEnded)
    (hC : S49.E4_count) (hB : S49.E4_bound) {J : Measure (Rec deletedPlane)} (H : SphereCut J)
    {a b : ℝ} (ha : 0 < a) : P617.perimeterMix J (Icc a b) < ⊤ := by
  have hgood := ae_good hA hE H
  obtain ⟨m, hm, hle⟩ := gaugeMass_lower hG (b := b) ha
  have hL : MeasurableSet (len ⁻¹' Icc a b) := measurable_len measurableSet_Icc
  have hfin := gauge_finite hE hC hB H (hgood.mono fun r hr => hr.area_pos) (b := b) ha
  have hmi : m⁻¹ * m⁻¹ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 hm) (ENNReal.inv_lt_top.2 hm)
  rw [mix_apply J measurableSet_Icc]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hmi hfin)
  have hf : Measurable fun r => ENNReal.ofReal (1 + area r)⁻¹ :=
    (measurable_const.add measurable_area).inv.ennreal_ofReal
  rw [← lintegral_const_mul _ hf]
  refine lintegral_mono_ae ((ae_restrict_iff' hL).2 (hgood.mono fun r hr hr' => ?_))
  have hmr := ENNReal.inv_le_inv.2 (hle (len r) hr')
  have hgg : gauge r.rim.core.1 * gauge r.core.1 ≤ ENNReal.ofReal (1 + area r)⁻¹ := by
    refine (gauge_mul_le _ _).trans (le_of_eq ?_)
    have hp := hr.area_pos
    rw [← hr.area_eq, ENNReal.ofReal_inv_of_pos (by linarith),
      ENNReal.ofReal_add zero_le_one hp.le, ENNReal.ofReal_one, area, ENNReal.ofReal_toReal hr.area_lt.ne]
  calc P617.cutWeight r
      = (gauge r.rim.core.1 * (gaugeMass (len r))⁻¹) * (gauge r.core.1 * (gaugeMass (len r))⁻¹) := by
        rw [P617.cutWeight, hr.len_eq]; rfl
    _ ≤ (gauge r.rim.core.1 * m⁻¹) * (gauge r.core.1 * m⁻¹) := by gcongr
    _ = m⁻¹ * m⁻¹ * (gauge r.rim.core.1 * gauge r.core.1) := by ring
    _ ≤ _ := by gcongr

/-- **Gap6.** The one input outside the list of `Gap6`: the chain of the loops around 0 is not empty
(`E4_chain`, from which `E4_count` itself is proved). -/
theorem Gap6_of (h : S49.E4_chain) : P617.Gap6 := by
  intro hA _ hG hE hC hB J H _
  refine ⟨mix_ne_zero h hA hG hE H, ?_, fun a b ha => mix_finite hA hG hE hC hB H ha⟩
  rw [mix_apply J measurableSet_Iic]
  refine setLIntegral_measure_zero _ _ ?_
  have hg : ∀ᵐ r ∂J, r ∉ len ⁻¹' Iic 0 := (ae_good hA hE H).mono fun r hr => not_le.2 hr.len_pos
  exact measure_eq_zero_iff_ae_notMem.2 hg

#print axioms P796.sphereCut_shift
#print axioms Gap6_of
end CriticalFK.P795
