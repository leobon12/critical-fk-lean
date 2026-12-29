import CriticalFK.P107Cond
import CriticalFK.P105Lift
import CriticalFK.P101Select
import MoT.S03A2E

/-! P107: the reading of a lift before a level `N`: the path stopped at `N` and the field on the
part of the strip before `N`. The averages of a field near a place read the field there only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Real
namespace CriticalFK.P107
open CriticalFK.S05

instance (U : Window) : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn _
instance : Nonempty Lift := ⟨(0, 0)⟩

/-- The strip between the levels `a` and `b`. -/
def slab (a b : ℝ) : Window := quantumStrip ⊓ ⟨{z : ℂ | a < z.re ∧ z.re < b},
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)⟩
/-- The strip before the level `b`. -/
def low (b : ℝ) : Window := quantumStrip ⊓ ⟨{z : ℂ | z.re < b}, isOpen_lt Complex.continuous_re continuous_const⟩

theorem mem_slab {a b : ℝ} {z : ℂ} : z ∈ points (slab a b) ↔ z ∈ points quantumStrip ∧ a < z.re ∧ z.re < b := Iff.rfl
theorem mem_low {b : ℝ} {z : ℂ} : z ∈ points (low b) ↔ z ∈ points quantumStrip ∧ z.re < b := Iff.rfl
theorem slab_le (a b : ℝ) : slab a b ≤ quantumStrip := inf_le_left
theorem low_le (b : ℝ) : low b ≤ quantumStrip := inf_le_left

theorem tsupport_low {b : ℝ} (φ : Test (low b)) : tsupport (asTest quantumStrip φ) ⊆ {z : ℂ | z.re < b} := by
  have e : (asTest quantumStrip φ : ℂ → ℝ) = φ := funext (S03F1.asTest_apply (low_le b) φ)
  rw [e]
  exact fun z hz => (φ.tsupport_subset hz).2

/-! ### The past -/

def look (N : ℝ) (l : Lift) : C(ℝ, ℝ) × Fld (low N) := (P105.stop N l.1, restrictField (low N) (liftField l))

theorem measurable_look (N : ℝ) : Measurable (look N) :=
  ((P105.meas_stop N).comp measurable_fst).prodMk
    ((Lib.N2_3R.measurable_restrictField (low_le N)).comp P105.meas_liftField)

theorem cmap_meas {Z : Type*} (m : MeasurableSpace Z) {G : Z → C(ℝ, ℝ)} (h : ∀ x, Measurable[m] fun a => G a x) :
    Measurable[m] G := ContinuousMap.measurable_iff_eval.2 h

theorem look_past (N : ℝ) : Measurable[stripPast N] (look N) := by
  have h1 : Measurable[stripPast N] fun l : Lift => P105.stop N l.1 := by
    refine cmap_meas (stripPast N) fun t => ?_
    refine Measurable.mono ?_ (le_sup_left.trans' (le_iSup _ (⟨min t N, min_le_right _ _⟩ : {s : ℝ // s ≤ N}))) le_rfl
    exact comap_measurable _
  have h2 : Measurable[stripPast N] fun l : Lift => restrictField (low N) (liftField l) := by
    refine (@Lib.N2_3R.measurable_fld_iff _ _ (stripPast N) _).2 fun φ => ?_
    have e : (fun l => restrictField (low N) (liftField l) φ) = fun l => liftField l (asTest quantumStrip φ) :=
      funext fun l => S03F1.restrict_eval (low_le N) _ _
    rw [e]
    refine Measurable.mono ?_ (le_sup_right.trans' (le_iSup _ (⟨asTest quantumStrip φ, tsupport_low φ⟩ :
      {φ : Test quantumStrip // tsupport φ ⊆ {z : ℂ | z.re < N}}))) le_rfl
    exact comap_measurable _
  exact h1.prodMk h2

theorem look_eq {N : ℝ} {l l' : Lift} (h : look N l' = look N l) :
    l'.1 N = l.1 N ∧ restrictField (low N) (liftField l') = restrictField (low N) (liftField l) := by
  refine ⟨?_, congrArg Prod.snd h⟩
  have := congrArg (fun p : C(ℝ, ℝ) × Fld (low N) => p.1 N) h
  simpa [look, P105.stop_apply] using this

theorem stripPast_meas (N : ℝ) : stripPast N ≤ (inferInstance : MeasurableSpace Lift) :=
  (P105.stripPast_le N).trans (P105.meas_cutLift N).comap_le

/-- The likelihood on functions of the past. -/
theorem lintegral_likelihood {γ : ℝ} (hγ : Subcritical γ) (N : ℝ) {G : Lift → ℝ≥0∞} (hG : Measurable[stripPast N] G) :
    ∫⁻ l, G l ∂sigmaD γ = ∫⁻ l, G l * ENNReal.ofReal (Real.exp (-drift γ * l.1 N)) ∂sigmaW γ := by
  have hm := stripPast_meas N
  have mw : Measurable fun l : Lift => ENNReal.ofReal (Real.exp (-drift γ * l.1 N)) :=
    (P105.meas_wt (drift γ) N).comp measurable_fst
  have e : (sigmaD γ).trim hm = ((sigmaW γ).withDensity fun l => ENNReal.ofReal (Real.exp (-drift γ * l.1 N))).trim hm := by
    refine @Measure.ext _ (stripPast N) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm A hA)]
    exact P105.past_likelihood hγ N A hA
  rw [← lintegral_trim hm hG, e, lintegral_trim hm hG, lintegral_withDensity_eq_lintegral_mul _ mw (hG.mono hm le_rfl)]
  exact lintegral_congr fun l => mul_comm _ _

/-! ### Averages are local -/

theorem circle_local {V : Window} (hV : V ≤ quantumStrip) (h : S04.StripField) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : Metric.closedBall z r ⊆ points V) : quantumCircle h z r = quantumCircle (restrictField V h) z r := by
  obtain ⟨ρ, hρ, hb⟩ := Lib.N76_1Fin.exists_larger (V := V) ⟨hr, hz⟩
  have t : Tendsto (fun n : ℕ => r + ((n : ℝ) + 1)⁻¹) atTop (𝓝 r) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_add r
  refine S03A2.scalarLimit_congr ?_
  filter_upwards [t.eventually (gt_mem_nhds hρ)] with n hn
  have h1 : Metric.closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points V := (Metric.closedBall_subset_closedBall hn.le).trans hb
  have h2 : Metric.closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip := h1.trans hV
  unfold circleTerm
  rw [ite_eq_left ⟨hr, h2⟩, ite_eq_left ⟨hr, h1⟩, S03F1.restrict_eval hV]
  congr 1
  refine TestFunction.ext fun w => ?_
  rw [S03F1.asTest_apply hV, Lib.N76_1Fin.circleTest_apply hr h2, Lib.N76_1Fin.circleTest_apply hr h1]

/-- The transverse average of a field on a window. -/
def average (V : Window) (h : Fld V) (y : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ =>
    (Real.pi)⁻¹ * ∫ a in Ioo (1 / ((n : ℝ) + 1)) (Real.pi - 1 / ((n : ℝ) + 1)),
      quantumCircle h ((y : ℂ) + (a : ℂ) * Complex.I) (1 / (2 * ((n : ℝ) + 1)))

theorem ball_slab {a b y : ℝ} (hy : y ∈ Ioo a b) : ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ Ioo (1 / ((n : ℝ) + 1)) (Real.pi - 1 / ((n : ℝ) + 1)),
      Metric.closedBall ((y : ℂ) + (s : ℂ) * Complex.I) (1 / (2 * ((n : ℝ) + 1))) ⊆ points (slab a b) := by
  have t : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  filter_upwards [t.eventually (gt_mem_nhds (sub_pos.2 hy.1)), t.eventually (gt_mem_nhds (sub_pos.2 hy.2))]
    with n h1 h2 s hs w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have k1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hw)
  have k2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hw)
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at k1 k2
  have h3 : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact mem_slab.2 ⟨S06O2.mem_strip.2 ⟨by linarith [hs.1, k2.1], by linarith [hs.2, k2.2]⟩, by linarith [k1.1],
    by linarith [k1.2]⟩

theorem average_local {V : Window} (hV : V ≤ quantumStrip) {a b y : ℝ} (hy : y ∈ Ioo a b) (hs : slab a b ≤ V)
    (h : S04.StripField) : transverseAverage h y = average V (restrictField V h) y := by
  have e : (fun n : ℕ => (Real.pi)⁻¹ * ∫ a in Ioo (1 / ((n : ℝ) + 1)) (Real.pi - 1 / ((n : ℝ) + 1)),
      quantumCircle h ((y : ℂ) + (a : ℂ) * Complex.I) (1 / (2 * ((n : ℝ) + 1)))) =ᶠ[atTop]
      fun n : ℕ => (Real.pi)⁻¹ * ∫ a in Ioo (1 / ((n : ℝ) + 1)) (Real.pi - 1 / ((n : ℝ) + 1)),
        quantumCircle (restrictField V h) ((y : ℂ) + (a : ℂ) * Complex.I) (1 / (2 * ((n : ℝ) + 1))) := by
    filter_upwards [ball_slab hy] with n hn
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs' =>
      circle_local hV h (by positivity) ((hn s hs').trans hs)
  unfold transverseAverage average limUnder
  rw [Filter.map_congr e]

theorem average_congr {a b y : ℝ} (hy : y ∈ Ioo a b) {h h' : S04.StripField}
    (e : restrictField (slab a b) h = restrictField (slab a b) h') : transverseAverage h y = transverseAverage h' y := by
  rw [average_local (slab_le a b) hy le_rfl h, average_local (slab_le a b) hy le_rfl h', e]

theorem measurable_average (V : Window) (y : ℝ) : Measurable fun h : Fld V => average V h y := by
  have h : ∀ n : ℕ, Measurable fun h : Fld V => (Real.pi)⁻¹ * ∫ a in Ioo (1 / ((n : ℝ) + 1)) (Real.pi - 1 / ((n : ℝ) + 1)),
      quantumCircle h ((y : ℂ) + (a : ℂ) * Complex.I) (1 / (2 * ((n : ℝ) + 1))) := fun n => by
    have h1 : Measurable fun q : Fld V × ℝ => (y : ℂ) + (q.2 : ℂ) * Complex.I :=
      measurable_const.add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
    have h2 : Measurable fun q : Fld V × ℝ => (q.1, (y : ℂ) + (q.2 : ℂ) * Complex.I, 1 / (2 * ((n : ℝ) + 1))) :=
      measurable_fst.prodMk (h1.prodMk measurable_const)
    have h3 := (Lib.N76_1Readings.measurable_quantumCircle V).comp h2
    exact (P101.measurable_setIntegral h3 _).const_mul _
  exact measurable_limUnder h

/-- The average at `y` is a function of the field before any later level. -/
theorem average_past {y K : ℝ} (h : y < K) : Measurable[fieldPast K] fun k : S04.StripField => transverseAverage k y := by
  have e : (fun k : S04.StripField => transverseAverage k y) =
      (fun k => average (low K) k y) ∘ restrictField (low K) :=
    funext fun k => average_local (low_le K) (a := y - 1) ⟨by linarith, h⟩ (fun z hz => ⟨hz.1, hz.2.2⟩) k
  rw [e]
  refine (measurable_average _ y).comp ((@Lib.N2_3R.measurable_fld_iff _ _ (fieldPast K) _).2 fun φ => ?_)
  have e2 : (fun k : S04.StripField => restrictField (low K) k φ) = fun k => k (asTest quantumStrip φ) :=
    funext fun k => S03F1.restrict_eval (low_le K) _ _
  rw [e2]
  refine Measurable.mono ?_ (le_iSup _ (⟨asTest quantumStrip φ, tsupport_low φ⟩ :
      {φ : Test quantumStrip // tsupport φ ⊆ {z : ℂ | z.re < K}})) le_rfl
  exact comap_measurable _

theorem fieldPast_le (K : ℝ) : fieldPast K ≤ (inferInstance : MeasurableSpace S04.StripField) :=
  iSup_le fun φ => (Lib.N2_3R.measurable_fld_iff.1 measurable_id φ.val).comap_le

theorem fieldPast_mono {K L : ℝ} (h : K ≤ L) : fieldPast K ≤ fieldPast L :=
  iSup_le fun φ => le_iSup (fun φ : {φ : Test quantumStrip // tsupport φ ⊆ {z : ℂ | z.re < L}} =>
    MeasurableSpace.comap (fun h : S04.StripField => h φ.val) inferInstance)
    ⟨φ.val, φ.2.trans fun _ hz => lt_of_lt_of_le hz h⟩

/-- The field before `K` of a lift is a function of the past of the lift. -/
theorem liftField_past {K y : ℝ} (h : K ≤ y) : Measurable[stripPast y, fieldPast K] liftField := by
  refine Measurable.of_comap_le ?_
  unfold fieldPast
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun φ => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_sup_right.trans' (le_iSup (fun φ : {φ : Test quantumStrip // tsupport φ ⊆ {z : ℂ | z.re < y}} =>
    MeasurableSpace.comap (fun l : Lift => liftField l φ.val) inferInstance)
    ⟨φ.val, φ.2.trans fun _ hz => lt_of_lt_of_le hz h⟩)

end CriticalFK.P107
