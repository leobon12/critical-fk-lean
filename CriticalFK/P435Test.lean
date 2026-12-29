import CriticalFK.P435Area
import CriticalFK.P284Tests
import CriticalFK.P284Factor

/-! P435, second cut, part 5: the countable family `tl l` of tests of a field, and what the readings determine: the readings by area determine a
bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.POIA (nexp nexp_add nexp_le_one measurable_nexp nexp_zero nexp_nsmul nexp_ne_top nexp_injective)
open scoped ENNReal NNReal Classical unitInterval

namespace CriticalFK.P435

abbrev Cj : Type := LQGMetric.CoordJ

/-- A coordinate of the field, with values in `[0,1]`. -/
def cf (c : Cj) (x : HField) : ℝ := Real.sigmoid (x (LQGMetric.comb hWin c))

theorem cf_mem (c : Cj) (x : HField) : cf c x ∈ I := ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

theorem measurable_cf (c : Cj) : Measurable (cf c) :=
  differentiable_sigmoid.continuous.measurable.comp (LQGMetric.measurable_distOn_apply _)

/-- A monomial in the coordinates. -/
def tr (l : List Cj) (x : HField) : ℝ := (l.map fun c => cf c x).prod

theorem tr_mem (l : List Cj) (x : HField) : tr l x ∈ I := by
  unfold tr
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons]; exact unitInterval.mul_mem (cf_mem a x) ih

theorem measurable_tr (l : List Cj) : Measurable (tr l) := by
  unfold tr
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons]; exact (measurable_cf a).mul ih

/-- **The tests.** -/
def tl (l : List Cj) (x : HField) : ℝ≥0∞ := ENNReal.ofReal (tr l x)

theorem measurable_tl (l : List Cj) : Measurable (tl l) := (measurable_tr l).ennreal_ofReal
theorem tl_le (l : List Cj) (x : HField) : tl l x ≤ 1 := ENNReal.ofReal_le_one.2 (tr_mem l x).2

theorem cf_inj {x y : HField} (h : ∀ c, cf c x = cf c y) : x = y :=
  LQGMetric.injective_pairJ hWin (funext fun c => Real.sigmoid_injective (h c))

/-! ## Measures on pairs (length, field) -/

/-- All coordinates of a pair. -/
def yy (q : ℝ≥0∞ × HField) : Option Cj → I
  | none => ⟨(nexp q.1).toReal, ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (nexp_le_one q.1)⟩
  | some c => ⟨cf c q.2, cf_mem _ _⟩

theorem yy_inj : Function.Injective yy := fun p q h => by
  have h1 := congrArg Subtype.val (congrFun h none)
  have h2 : ∀ c, cf c p.2 = cf c q.2 := fun c => congrArg Subtype.val (congrFun h (some c))
  exact Prod.ext (nexp_injective ((ENNReal.toReal_eq_toReal_iff' (nexp_ne_top _) (nexp_ne_top _)).1 h1)) (cf_inj h2)

theorem measurable_yy : Measurable yy := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i with
  | none => exact ((measurable_nexp.comp measurable_fst).ennreal_toReal).subtype_mk
  | some c => exact ((measurable_cf c).comp measurable_snd).subtype_mk

theorem prod_yy (l : List (Option Cj)) : ∃ (k : ℕ) (l' : List Cj), ∀ q : ℝ≥0∞ × HField,
    ENNReal.ofReal (l.map fun i => (yy q i : ℝ)).prod = nexp (k * q.1) * tl l' q.2 := by
  induction l with
  | nil => exact ⟨0, [], fun q => by simp [tl, tr]⟩
  | cons a l ih =>
    obtain ⟨k, l', h⟩ := ih
    cases a with
    | none =>
      refine ⟨k + 1, l', fun q => ?_⟩
      rw [List.map_cons, List.prod_cons, ENNReal.ofReal_mul (yy q none).2.1, h q]
      have : ENNReal.ofReal (yy q none : ℝ) = nexp q.1 := ENNReal.ofReal_toReal (nexp_ne_top _)
      rw [this, Nat.cast_add, Nat.cast_one, add_mul, one_mul, nexp_add]; ring
    | some c =>
      refine ⟨k, c :: l', fun q => ?_⟩
      rw [List.map_cons, List.prod_cons, ENNReal.ofReal_mul (yy q (some c)).2.1, h q]
      have : tl (c :: l') q.2 = ENNReal.ofReal (yy q (some c) : ℝ) * tl l' q.2 := by
        unfold tl tr
        rw [List.map_cons, List.prod_cons, ENNReal.ofReal_mul (cf_mem c q.2).1]; rfl
      rw [this]; ring

theorem std_field : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin

/-- **The tests determine a finite measure on pairs.** -/
theorem pair_ext {μ ν : Measure (ℝ≥0∞ × HField)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (k : ℕ) (l : List Cj), ∫⁻ q, nexp (k * q.1) * tl l q.2 ∂μ = ∫⁻ q, nexp (k * q.1) * tl l q.2 ∂ν) : μ = ν := by
  have := std_field
  have key : ∀ (ρ : Measure (ℝ≥0∞ × HField)) (l : List (Option Cj)), ∫ x, (l.map fun i => (x i : ℝ)).prod ∂ρ.map yy =
      (∫⁻ q, ENNReal.ofReal (l.map fun i => (yy q i : ℝ)).prod ∂ρ).toReal := fun ρ l => by
    have hc : Continuous fun x : Option Cj → I => (l.map fun i => (x i : ℝ)).prod := continuous_list_prod _ fun i _ => by fun_prop
    rw [integral_map measurable_yy.aemeasurable hc.measurable.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => List.prod_nonneg fun y hy => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact (yy q i).2.1) (hc.measurable.comp measurable_yy).aestronglyMeasurable]
  have h1 : μ.map yy = ν.map yy := by
    have := Measure.isFiniteMeasure_map μ yy
    have := Measure.isFiniteMeasure_map ν yy
    refine P284.cube_ext fun l => ?_
    obtain ⟨k, l', e⟩ := prod_yy l
    rw [key, key]; simp only [e]; rw [h k l']
  refine Measure.ext fun B hB => ?_
  have h2 := P284.lintegral_eq_of_factor (μ := μ) (ν := ν) (A := univ) MeasurableSet.univ (by simp) (by simp) measurable_yy h1
    (Φ := B.indicator 1) (measurable_one.indicator hB) fun x _ y _ e => by rw [yy_inj e]
  rwa [lintegral_indicator_one hB, lintegral_indicator_one hB] at h2

/-! ## The readings by area determine the bead -/

/-- The area of a half-disk. -/
def ad (g : HField) : ℝ≥0∞ := ar g (Metric.ball 0 1)

variable {g g' : HField}

theorem Af.ad_dl (A : Af g) {a : ℝ} (ha : 0 < a) : ad (dl a g) = ar g (Metric.ball 0 a) := by
  have hi : P87.Inj H H (mulChart (a : ℂ)) (src (mulChart (a : ℂ))) := P87.source_inj (conf_mul_half ha)
  have mB : MeasurableSet (Metric.ball (0 : ℂ) 1) := measurableSet_ball
  unfold ad
  rw [← lintegral_indicator_one mB, ← lintegral_indicator_one measurableSet_ball]
  show ∫⁻ w, _ ∂ar (chg 2 hWin (mulChart (a : ℂ)) g) = _
  rw [A.lint (conf_mul_half ha) (measurable_one.indicator mB), dil_onto ha, Measure.restrict_eq_self_of_ae_mem (ar_pos g)]
  refine lintegral_congr_ae ((ar_pos g).mono fun z hz => ?_)
  have h1 : z ∈ mulChart (a : ℂ) '' H := by rw [dil_onto ha]; exact hz
  obtain ⟨x, hx, rfl⟩ := h1
  have e : ‖mulChart (a : ℂ) x‖ = a * ‖x‖ := by
    show ‖(a : ℂ) * x‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have e2 : src (mulChart (a : ℂ)) (mulChart (a : ℂ) x) ∈ Metric.ball (0 : ℂ) 1 ↔ mulChart (a : ℂ) x ∈ Metric.ball (0 : ℂ) a := by
    rw [hi.left x hx, mem_ball_zero_iff, mem_ball_zero_iff, e]
    exact ⟨fun h => by nlinarith, fun h => by by_contra h'; push Not at h'; nlinarith⟩
  simp only [indicator, e2, Pi.one_apply]

/-- The dilations of a bead with an area are different fields. -/
theorem Af.dl_inj (A : Af g) : InjOn (fun a : ℝ => dl a g) (Ioi 0) := by
  have key : ∀ a b : ℝ, 0 < a → a < b → dl a g ≠ dl b g := fun a b ha hab e => by
    have h1 := A.ad_dl ha
    rw [e, A.ad_dl (ha.trans hab)] at h1
    have h2 : 0 < ar g (H ∩ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) := by
      rw [ar_eq A]
      have o : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      refine A.good.2.1.2.2 _ (hWin.isOpen.inter o) inter_subset_left ⟨((a + b) / 2 : ℝ) * Complex.I, ?_, ?_⟩
      · show 0 < (((a + b) / 2 : ℝ) * Complex.I).im
        simp; linarith
      · have : ‖(((a + b) / 2 : ℝ) : ℂ) * Complex.I‖ = (a + b) / 2 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        show a < ‖_‖ ∧ ‖_‖ < b
        rw [this]; constructor <;> linarith
    have h3 : ar g (Metric.ball 0 a) + ar g (H ∩ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) ≤ ar g (Metric.ball 0 b) := by
      have o : MeasurableSet (H ∩ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) := (hWin.isOpen.inter ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))).measurableSet
      rw [← measure_union (disjoint_left.2 fun z hz hz' => lt_asymm (mem_ball_zero_iff.1 hz) hz'.2.1) o]
      refine measure_mono (union_subset (Metric.ball_subset_ball hab.le) fun z hz => mem_ball_zero_iff.2 hz.2.2)
    rw [h1] at h3
    exact absurd h3 (not_le.2 (ENNReal.lt_add_right (measure_ne_top _ _) h2.ne'))
  intro a ha b hb e
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (key a b ha h)
  · exact h
  · exact absurd e.symm (key b a hb h)

/-- All fields of one bead. -/
def orb (g : HField) : Set HField := (fun a : ℝ => dp a g) '' Ioi 0

theorem measurable_dp1 (g : HField) : Measurable fun a : ℝ => dp a g :=
  Measurable.comp (g := fun q : HField × ℝ => dp q.2 q.1) (f := fun a : ℝ => (g, a)) measurable_dp measurable_prodMk_left

theorem Af.orb_meas (A : Af g) : MeasurableSet (orb g) := by
  have := std_field
  refine measurableSet_Ioi.image_of_measurable_injOn (measurable_dp1 g) fun a ha b hb e => A.dl_inj ha hb ?_
  simpa only [dp_eq (show 0 < a from ha), dp_eq (show 0 < b from hb)] using e

theorem orb_of {x : HField} (h : x ∈ orb g) : Bead.of 2 x = Bead.of 2 g := by
  obtain ⟨a, ha, rfl⟩ := h
  show Bead.of 2 (dp a g) = _
  rw [dp_eq ha, of_dl ha]

/-- **The readings by area determine the bead.** -/
theorem bead_ext (A : Af g) (A' : Af g') (h0 : at' g ≠ 0) (h : ∀ l, wr (tl l) g = wr (tl l) g') : Bead.of 2 g = Bead.of 2 g' := by
  have m : ∀ k : HField, Measurable fun w : ℂ => ((0 : ℝ≥0∞), dp ‖w‖ k) := fun k => measurable_const.prodMk ((measurable_dp1 k).comp measurable_norm)
  have e : (ar g).map (fun w : ℂ => ((0 : ℝ≥0∞), dp ‖w‖ g)) = (ar g').map fun w : ℂ => ((0 : ℝ≥0∞), dp ‖w‖ g') := by
    refine pair_ext fun k l => ?_
    have mt : Measurable fun q : ℝ≥0∞ × HField => nexp (k * q.1) * tl l q.2 :=
      (measurable_nexp.comp (measurable_fst.const_mul _)).mul ((measurable_tl l).comp measurable_snd)
    rw [lintegral_map mt (m g), lintegral_map mt (m g')]
    simpa [wr] using h l
  have hS : MeasurableSet (univ ×ˢ (orb g')ᶜ : Set (ℝ≥0∞ × HField)) := MeasurableSet.univ.prod A'.orb_meas.compl
  have h1 : (ar g').map (fun w : ℂ => ((0 : ℝ≥0∞), dp ‖w‖ g')) (univ ×ˢ (orb g')ᶜ) = 0 := by
    rw [Measure.map_apply (m g') hS]
    have h2 : (fun w : ℂ => ((0 : ℝ≥0∞), dp ‖w‖ g')) ⁻¹' (univ ×ˢ (orb g')ᶜ) ⊆ Hᶜ := fun w hw hw' => hw.2 ⟨‖w‖, norm_pos_of hw', rfl⟩
    exact measure_mono_null h2 (ar_off g')
  rw [← e, Measure.map_apply (m g) hS] at h1
  have h2 : ∀ᵐ w ∂ar g, dp ‖w‖ g ∈ orb g' ∧ w ∈ H := by
    have h3 : {w : ℂ | dp ‖w‖ g ∈ orb g'}ᶜ ⊆ (fun w : ℂ => ((0 : ℝ≥0∞), dp ‖w‖ g)) ⁻¹' (univ ×ˢ (orb g')ᶜ) := fun w hw => ⟨mem_univ _, hw⟩
    filter_upwards [show ∀ᵐ w ∂ar g, dp ‖w‖ g ∈ orb g' from mem_ae_iff.2 (measure_mono_null h3 h1), ar_pos g] with w a b
      using ⟨a, b⟩
  have : (ae (ar g)).NeBot := ae_neBot.2 fun h => h0 (by unfold at'; rw [h]; rfl)
  obtain ⟨w, hw, hw'⟩ := h2.exists
  rw [← orb_of hw, dp_eq (norm_pos_of hw'), of_dl (norm_pos_of hw')]

end CriticalFK.P435
