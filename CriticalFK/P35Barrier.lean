import CriticalFK.P35Tail
import CriticalFK.S16StatementsGaussian

/-! P35: the tails below two barriers (page 155). The higher tail stays below the lower barrier with probability
`(lower-x)/(upper-x)`, and conditionally on this it is the lower tail. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S17_N17W MoT.Pf.S01_E2

/-- The path `x - w`. -/
def refl (x : ℝ) (w : HalfPath) : HalfPath := ⟨fun t => x - w t, by fun_prop⟩

theorem measurable_refl2 : Measurable fun p : ℝ × HalfPath => refl p.1 p.2 :=
  ContinuousMap.measurable_iff_eval.2 fun t => measurable_fst.sub ((measurable_eval t).comp measurable_snd)

theorem measurable_refl (x : ℝ) : Measurable (refl x) := measurable_refl2.comp measurable_prodMk_left

theorem tailLaw_eq (b x : ℝ) : S16.tailLaw b x = V3.map fun w => refl b (fullPath (axis (b - x)) w) := by
  unfold S16.tailLaw S01.vectorWiener
  congr 1
  funext w
  have h : S16.tailHeight b x w = refl b (fullPath (axis (b - x)) w) := by
    funext t
    change _ = b - nrm fun i => axis (b - x) i + w i t
    rw [nrm_eq]
    simp [S16.tailHeight, axis]
  have hc : Continuous (S16.tailHeight b x w) := by rw [h]; exact ContinuousMap.continuous _
  rw [S16.continuousHalfVersion, dif_pos hc]
  ext t
  exact congrFun h t

theorem measurable_tailMap (b x : ℝ) : Measurable fun w : Fin 3 → HalfPath => refl b (fullPath (axis (b - x)) w) :=
  (measurable_refl b).comp (measurable_fullPath _)

instance prob_tail (b x : ℝ) : IsProbabilityMeasure (S16.tailLaw b x) := by
  rw [tailLaw_eq]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_tailMap b x).aemeasurable).2 inferInstance

/-- The tail up to the time `T`, by the density formula. -/
theorem tail_stop {b x : ℝ} (hx : x < b) (T : ℝ≥0) {D : Set HalfPath} (hD : MeasurableSet D) :
    S16.tailLaw b x {w | stopPath T w ∈ D} =
      ∫⁻ w, dens (b - x) T w * D.indicator 1 (stopPath T (refl x w)) ∂MoT.wiener := by
  have hr : 0 < b - x := sub_pos.2 hx
  have hs : MeasurableSet {w : HalfPath | stopPath T w ∈ D} := measurable_stopPath T hD
  have hG : Measurable fun w : HalfPath => D.indicator (1 : HalfPath → ℝ≥0∞) (refl b w) :=
    (measurable_one.indicator hD).comp (measurable_refl b)
  have h := lintegral_stop_fullPath (axis_ne hr) T hG
  rw [nrm_axis hr.le] at h
  rw [tailLaw_eq, Measure.map_apply (measurable_tailMap b x) hs, ← lintegral_indicator_one (measurable_tailMap b x hs)]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · refine lintegral_congr fun w => ?_
    congr 2
    ext t
    change b - (b - x + √1 * w (min t T) + 0 * ((min t T : ℝ≥0) : ℝ)) = x - w (min t T)
    rw [Real.sqrt_one]; ring

/-- Brownian motion does not stay positive. -/
theorem wiener_aliveInf {r : ℝ} (hr : 0 < r) : MoT.wiener {w | ∀ t, 0 < r + w t} = 0 := by
  have hb : ∀ d : ℝ, 0 < d → MoT.wiener {w | ∀ t, 0 < r + w t} ≤ ENNReal.ofReal (1 - Real.exp (-2 * d * r / 1)) := by
    intro d hd
    have h := E1_aliveInf (v := 1) one_pos hd hr
    have hm : MeasurableSet {w : HalfPath | lin 1 d r w ∈ aliveInf} := measurable_lin_right 1 d r measurableSet_aliveInf
    have h2 : E1 1 d r (aliveInf.indicator 1) = Lev.wiener {w : HalfPath | lin 1 d r w ∈ aliveInf} := by
      rw [← lintegral_indicator_one hm]; rfl
    rw [← h, h2, wiener_eq]
    refine measure_mono fun w hw t => ?_
    change 0 < r + √1 * w t + d * t
    have h3 := hw t
    have h4 : 0 ≤ d * (t : ℝ) := mul_nonneg hd.le t.2
    rw [Real.sqrt_one]; linarith
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - Real.exp (-2 * (1 / ((n : ℝ) + 1)) * r / 1))) atTop (𝓝 0) := by
    have hc : Continuous fun d : ℝ => ENNReal.ofReal (1 - Real.exp (-2 * d * r / 1)) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have e : ENNReal.ofReal (1 - Real.exp (-2 * 0 * r / 1)) = 0 := by simp
    rw [e] at h
    exact h
  exact le_antisymm (ge_of_tendsto' hl fun n => hb _ (by positivity)) zero_le

theorem measurableSet_pos (r : ℝ) (T : ℝ≥0) : MeasurableSet {w : HalfPath | ∀ t ≤ T, 0 < r + w t} := by
  have h : {w : HalfPath | ∀ t ≤ T, 0 < r + w t} = lin 1 0 r ⁻¹' alive T := by
    ext w
    simp [alive, lin]
  rw [h]; exact measurable_lin_right 1 0 r (measurableSet_alive T)

theorem tendsto_alive {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => MoT.wiener {w | ∀ t ≤ (n : ℝ≥0), 0 < r + w t}) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := MoT.wiener) (s := fun n : ℕ => {w : HalfPath | ∀ t ≤ (n : ℝ≥0), 0 < r + w t})
    (fun n => (measurableSet_pos r n).nullMeasurableSet)
    (fun m n hmn w hw t ht => hw t (ht.trans (by exact_mod_cast hmn))) ⟨0, measure_ne_top _ _⟩
  have e : ⋂ n : ℕ, {w : HalfPath | ∀ t ≤ (n : ℝ≥0), 0 < r + w t} = {w | ∀ t, 0 < r + w t} := by
    ext w
    simp only [mem_iInter, mem_setOf_eq]
    exact ⟨fun h t => (exists_nat_ge t).elim fun n hn => h n t hn, fun h n t _ => h t⟩
  rwa [e, wiener_aliveInf hr] at h

theorem avoids_eq (b : ℝ) : S16.avoidsBarrier b = refl b ⁻¹' aliveInf := by
  ext w; exact forall_congr' fun t => sub_pos.symm

theorem measurableSet_avoids (b : ℝ) : MeasurableSet (S16.avoidsBarrier b) := by
  rw [avoids_eq]; exact measurable_refl b measurableSet_aliveInf

/-- The paths which are at most `b`. -/
def atMost (b : ℝ) : Set HalfPath := {w | ∀ t, w t ≤ b}

theorem measurableSet_atMost (b : ℝ) : MeasurableSet (atMost b) := by
  have h : atMost b = ⋂ t : ℝ≥0, (fun w : HalfPath => w t) ⁻¹' Iic b := by ext w; simp [atMost]
  rw [h]
  exact (isClosed_iInter fun t => isClosed_Iic.preimage (continuous_eval_const t)).measurableSet

theorem stop_stop {ℓ T : ℝ≥0} (h : ℓ ≤ T) (w : HalfPath) : stopPath ℓ (stopPath T w) = stopPath ℓ w := by
  ext t
  change w (min (min t ℓ) T) = w (min t ℓ)
  rw [min_eq_left ((min_le_right _ _).trans h)]

section Two
variable {x lower upper : ℝ} (h1 : x < lower) (h2 : lower < upper)
include h1 h2

theorem upper_le (ℓ : ℝ≥0) {E : Set HalfPath} (hE : MeasurableSet E) :
    S16.tailLaw upper x (S16.avoidsBarrier lower ∩ {w | stopPath ℓ w ∈ E}) ≤
      ENNReal.ofReal ((lower - x) / (upper - x)) * S16.tailLaw lower x {w | stopPath ℓ w ∈ E} := by
  have hr' : 0 < lower - x := sub_pos.2 h1
  have hr : 0 < upper - x := by linarith
  have hEs : MeasurableSet {w : HalfPath | stopPath ℓ w ∈ E} := measurable_stopPath ℓ hE
  let q : ℕ → ℝ≥0∞ := fun n => MoT.wiener {w | ∀ t ≤ (n : ℝ≥0), 0 < lower - x + w t}
  have key : ∀ n : ℕ, ℓ ≤ n → S16.tailLaw upper x (S16.avoidsBarrier lower ∩ {w | stopPath ℓ w ∈ E}) ≤
      ENNReal.ofReal ((lower - x) / (upper - x)) * S16.tailLaw lower x {w | stopPath ℓ w ∈ E} +
        ENNReal.ofReal ((upper - lower) / (upper - x)) * q n := by
    intro n hn
    obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, T = (n : ℝ≥0) := ⟨_, rfl⟩
    rw [← hT] at hn
    simp only [q]
    rw [← hT]
    have hA : MeasurableSet {w : HalfPath | refl lower w ∈ alive T} := measurable_refl lower (measurableSet_alive T)
    have hD := hA.inter hEs
    have s1 : S16.tailLaw upper x (S16.avoidsBarrier lower ∩ {w | stopPath ℓ w ∈ E}) ≤
        S16.tailLaw upper x {w | stopPath T w ∈ {w : HalfPath | refl lower w ∈ alive T} ∩ {w | stopPath ℓ w ∈ E}} := by
      refine measure_mono fun w hw => ⟨fun t ht => sub_pos.2 (hw.1 _), ?_⟩
      change stopPath ℓ (stopPath T w) ∈ E
      rw [stop_stop hn]; exact hw.2
    have s2 : S16.tailLaw lower x {w | stopPath ℓ w ∈ E} =
        ∫⁻ w, dens (lower - x) T w * {w : HalfPath | stopPath ℓ w ∈ E}.indicator 1 (stopPath T (refl x w)) ∂MoT.wiener := by
      rw [← tail_stop h1 T hEs]
      congr 1
      ext w
      change _ ↔ stopPath ℓ (stopPath T w) ∈ E
      rw [stop_stop hn]; rfl
    have m1 : Measurable fun w : HalfPath => dens (lower - x) T w *
        {w : HalfPath | stopPath ℓ w ∈ E}.indicator (1 : HalfPath → ℝ≥0∞) (stopPath T (refl x w)) :=
      (meas_dens _ T).mul ((measurable_one.indicator hEs).comp ((measurable_stopPath T).comp (measurable_refl x)))
    have m2 := measurableSet_pos (lower - x) T
    refine s1.trans ?_
    rw [tail_stop (h1.trans h2) T hD, s2, ← lintegral_const_mul _ m1]
    rw [← lintegral_indicator_one m2, ← lintegral_const_mul _ (measurable_one.indicator m2),
      ← lintegral_add_left (m1.const_mul _)]
    refine lintegral_mono fun w => ?_
    by_cases hw : stopPath T (refl x w) ∈ {w : HalfPath | refl lower w ∈ alive T} ∩ {w | stopPath ℓ w ∈ E}
    · have hpos : ∀ t ≤ T, 0 < lower - x + w t := fun t ht => by
        have h3 : 0 < lower - (x - w (min t T)) := hw.1 t ht
        rw [min_eq_left ht] at h3; linarith
      have d1 : dens (upper - x) T w = ENNReal.ofReal ((upper - x + w T) / (upper - x)) :=
        if_pos fun t ht => by have := hpos t ht; linarith
      have d2 : dens (lower - x) T w = ENNReal.ofReal ((lower - x + w T) / (lower - x)) :=
        if_pos fun t ht => (hpos t ht).le
      rw [indicator_of_mem hw, indicator_of_mem hw.2, indicator_of_mem (show w ∈ {w : HalfPath | ∀ t ≤ T, 0 < lower - x + w t} from hpos)]
      simp only [Pi.one_apply, mul_one]
      have hT0 := hpos T le_rfl
      rw [d1, d2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (div_nonneg (by linarith) hr.le)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp; ring
    · rw [indicator_of_notMem hw, mul_zero]; exact zero_le
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal ((lower - x) / (upper - x)) * S16.tailLaw lower x {w | stopPath ℓ w ∈ E} +
        ENNReal.ofReal ((upper - lower) / (upper - x)) * q n) atTop
      (𝓝 (ENNReal.ofReal ((lower - x) / (upper - x)) * S16.tailLaw lower x {w | stopPath ℓ w ∈ E} +
        ENNReal.ofReal ((upper - lower) / (upper - x)) * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (tendsto_alive hr') (Or.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at hl
  refine ge_of_tendsto hl ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ℓ
  filter_upwards [eventually_ge_atTop N] with n hn
  exact key n (hN.trans (by exact_mod_cast hn))

theorem le_upper (ℓ : ℝ≥0) {E : Set HalfPath} (hE : MeasurableSet E) :
    ENNReal.ofReal ((lower - x) / (upper - x)) * S16.tailLaw lower x {w | stopPath ℓ w ∈ E} ≤
      S16.tailLaw upper x (atMost lower ∩ {w | stopPath ℓ w ∈ E}) := by
  have hr' : 0 < lower - x := sub_pos.2 h1
  have hr : 0 < upper - x := by linarith
  have hEs : MeasurableSet {w : HalfPath | stopPath ℓ w ∈ E} := measurable_stopPath ℓ hE
  let A : ℕ → Set HalfPath := fun n => {w | stopPath (n : ℝ≥0) w ∈ atMost lower} ∩ {w | stopPath ℓ w ∈ E}
  have hAm : ∀ n, MeasurableSet (A n) := fun n => (measurable_stopPath _ (measurableSet_atMost lower)).inter hEs
  have key : ∀ n : ℕ, ℓ ≤ n → ENNReal.ofReal ((lower - x) / (upper - x)) * S16.tailLaw lower x {w | stopPath ℓ w ∈ E} ≤
      S16.tailLaw upper x (A n) := by
    intro n hn
    simp only [A]
    obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, T = (n : ℝ≥0) := ⟨_, rfl⟩
    rw [← hT] at hn
    rw [← hT]
    have hD := (measurableSet_atMost lower).inter hEs
    have s2 (b : ℝ) (F : Set HalfPath) : S16.tailLaw b x (F ∩ {w | stopPath ℓ w ∈ E}) =
        S16.tailLaw b x (F ∩ {w | stopPath ℓ (stopPath T w) ∈ E}) := by simp only [stop_stop hn]
    have s3 : S16.tailLaw lower x {w | stopPath ℓ w ∈ E} =
        ∫⁻ w, dens (lower - x) T w * {w : HalfPath | stopPath ℓ w ∈ E}.indicator 1 (stopPath T (refl x w)) ∂MoT.wiener := by
      rw [← tail_stop h1 T hEs]
      congr 1
      ext w
      change _ ↔ stopPath ℓ (stopPath T w) ∈ E
      rw [stop_stop hn]; rfl
    have s4 : S16.tailLaw upper x ({w | stopPath T w ∈ atMost lower} ∩ {w | stopPath ℓ w ∈ E}) = ∫⁻ w, dens (upper - x) T w *
        (atMost lower ∩ {w : HalfPath | stopPath ℓ w ∈ E}).indicator 1 (stopPath T (refl x w)) ∂MoT.wiener := by
      rw [← tail_stop (h1.trans h2) T hD]
      exact s2 upper _
    have m1 : Measurable fun w : HalfPath => dens (lower - x) T w *
        {w : HalfPath | stopPath ℓ w ∈ E}.indicator (1 : HalfPath → ℝ≥0∞) (stopPath T (refl x w)) :=
      (meas_dens _ T).mul ((measurable_one.indicator hEs).comp ((measurable_stopPath T).comp (measurable_refl x)))
    rw [s3, s4, ← lintegral_const_mul _ m1]
    refine lintegral_mono fun w => ?_
    by_cases hp : ∀ t ≤ T, 0 ≤ lower - x + w t
    · by_cases hw : stopPath T (refl x w) ∈ {w : HalfPath | stopPath ℓ w ∈ E}
      · have hw2 : stopPath T (refl x w) ∈ atMost lower ∩ {w : HalfPath | stopPath ℓ w ∈ E} := ⟨fun t => by
          change x - w (min t T) ≤ lower
          have := hp _ (min_le_right t T); linarith, hw⟩
        rw [indicator_of_mem hw, indicator_of_mem hw2]
        simp only [Pi.one_apply, mul_one]
        have d1 : dens (upper - x) T w = ENNReal.ofReal ((upper - x + w T) / (upper - x)) :=
          if_pos fun t ht => by have := hp t ht; linarith
        have d2 : dens (lower - x) T w = ENNReal.ofReal ((lower - x + w T) / (lower - x)) := if_pos hp
        rw [d1, d2, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_div_comm, mul_comm (upper - x), mul_div_mul_left _ _ hr'.ne']
        exact div_le_div_of_nonneg_right (by linarith) hr.le
      · rw [indicator_of_notMem hw, mul_zero, mul_zero]; exact zero_le
    · have d2 : dens (lower - x) T w = 0 := if_neg hp
      rw [d2, zero_mul, mul_zero]; exact zero_le
  have hmono : Antitone A := fun m n hmn w hw => ⟨fun t => by
    have h3 := hw.1 (min t (m : ℝ≥0))
    change w (min (min t (m : ℝ≥0)) (n : ℝ≥0)) ≤ lower at h3
    rwa [min_eq_left ((min_le_right _ _).trans (by exact_mod_cast hmn : (m : ℝ≥0) ≤ n))] at h3, hw.2⟩
  have hl := tendsto_measure_iInter_atTop (μ := S16.tailLaw upper x) (s := A) (fun n => (hAm n).nullMeasurableSet)
    hmono ⟨0, measure_ne_top _ _⟩
  have e : ⋂ n, A n = atMost lower ∩ {w | stopPath ℓ w ∈ E} := by
    ext w
    simp only [mem_iInter]
    constructor
    · intro h
      refine ⟨fun t => ?_, (h 0).2⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have h3 : w (min t (n : ℝ≥0)) ≤ lower := (h n).1 t
      rwa [min_eq_left hn] at h3
    · exact fun h n => ⟨fun t => h.1 _, h.2⟩
  rw [e] at hl
  refine ge_of_tendsto hl ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ℓ
  filter_upwards [eventually_ge_atTop N] with n hn
  exact key n (hN.trans (by exact_mod_cast hn))

end Two

theorem avoids_le {x lower upper : ℝ} (h1 : x < lower) (h2 : lower < upper) :
    S16.tailLaw upper x (S16.avoidsBarrier lower) ≤ ENNReal.ofReal ((lower - x) / (upper - x)) := by
  have h := upper_le h1 h2 0 MeasurableSet.univ
  simpa using h

theorem le_atMost {x lower upper : ℝ} (h1 : x < lower) (h2 : lower < upper) :
    ENNReal.ofReal ((lower - x) / (upper - x)) ≤ S16.tailLaw upper x (atMost lower) := by
  have h := le_upper h1 h2 0 MeasurableSet.univ
  simpa using h


theorem level_seq (x upper lower s : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal ((lower + s * (1 / ((n : ℝ) + 1)) - x) / (upper - x))) atTop
      (𝓝 (ENNReal.ofReal ((lower - x) / (upper - x)))) := by
  have hc : Continuous fun d : ℝ => ENNReal.ofReal ((lower + s * d - x) / (upper - x)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have e : lower + s * 0 - x = lower - x := by ring
  rw [e] at h
  exact h

theorem avoids_mass {x lower upper : ℝ} (h1 : x < lower) (h2 : lower < upper) :
    S16.tailLaw upper x (S16.avoidsBarrier lower) = ENNReal.ofReal ((lower - x) / (upper - x)) ∧
    S16.tailLaw upper x (atMost lower) = ENNReal.ofReal ((lower - x) / (upper - x)) := by
  have hu : 0 < upper - x := by linarith
  have a1 : S16.tailLaw upper x (atMost lower) ≤ ENNReal.ofReal ((lower - x) / (upper - x)) := by
    refine ge_of_tendsto' (level_seq x upper lower (upper - lower) |>.comp (tendsto_add_atTop_nat 1)) fun n => ?_
    have hp : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    have hp1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hd : 0 < upper - lower := sub_pos.2 h2
    refine (measure_mono fun w hw t => ?_).trans (avoids_le (x := x)
      (lower := lower + (upper - lower) * (1 / (((n + 1 : ℕ) : ℝ) + 1))) (upper := upper) ?_ ?_)
    · have := hw t; have := mul_pos hd hp; linarith
    · have := mul_pos hd hp; linarith
    · nlinarith
  have a2 : ENNReal.ofReal ((lower - x) / (upper - x)) ≤ S16.tailLaw upper x (S16.avoidsBarrier lower) := by
    refine le_of_tendsto' (level_seq x upper lower (-(lower - x)) |>.comp (tendsto_add_atTop_nat 1)) fun n => ?_
    have hp : (0 : ℝ) < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
    have hp1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hd : 0 < lower - x := sub_pos.2 h1
    have hm := mul_pos hd hp
    refine (le_atMost (x := x) (lower := lower + -(lower - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1))) (upper := upper) ?_ ?_).trans
      (measure_mono fun w hw t => ?_)
    · nlinarith
    · linarith
    · have := hw t; linarith
  have hsub : S16.avoidsBarrier lower ⊆ atMost lower := fun w hw t => (hw t).le
  exact ⟨le_antisymm ((measure_mono hsub).trans a1) a2, le_antisymm a1 (a2.trans (measure_mono hsub))⟩

theorem avoids_ae {x lower upper : ℝ} (h1 : x < lower) (h2 : lower < upper) :
    S16.avoidsBarrier lower =ᵐ[S16.tailLaw upper x] atMost lower := by
  obtain ⟨e1, e2⟩ := avoids_mass h1 h2
  exact ae_eq_of_subset_of_measure_ge (fun w hw t => (hw t).le) (e2.trans e1.symm).le
    (measurableSet_avoids lower).nullMeasurableSet (measure_ne_top _ _)

/-- **Page 155**: the comparison of the two barriers, on the full half paths. -/
theorem tail_barrier : S16.U8_9b := by
  intro x lower upper h1 h2
  have hr' : 0 < lower - x := sub_pos.2 h1
  have hr : 0 < upper - x := by linarith
  set p := ENNReal.ofReal ((lower - x) / (upper - x)) with hp
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hr' hr)).ne'
  have hpt : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmass := (avoids_mass h1 h2).1
  have hA := measurableSet_avoids lower
  have key : S16.samplingMeasure ((S16.tailLaw upper x).restrict (S16.avoidsBarrier lower)) = S16.tailLaw lower x := by
    have hu : (S16.tailLaw upper x).restrict (S16.avoidsBarrier lower) univ = p := by
      rw [Measure.restrict_apply_univ, hmass]
    have hprob : IsProbabilityMeasure (S16.samplingMeasure ((S16.tailLaw upper x).restrict (S16.avoidsBarrier lower))) := ⟨by
      rw [S16.samplingMeasure, Measure.smul_apply, hu, smul_eq_mul, ENNReal.inv_mul_cancel hp0 hpt]⟩
    refine ext_of_stop fun ℓ E hE => ?_
    have hs : MeasurableSet {w : HalfPath | stopPath ℓ w ∈ E} := measurable_stopPath ℓ hE
    have e1 : S16.tailLaw upper x (S16.avoidsBarrier lower ∩ {w | stopPath ℓ w ∈ E}) =
        p * S16.tailLaw lower x {w | stopPath ℓ w ∈ E} := by
      refine le_antisymm (upper_le h1 h2 ℓ hE) ((le_upper h1 h2 ℓ hE).trans_eq ?_)
      exact measure_congr ((avoids_ae h1 h2).symm.inter (ae_eq_refl _))
    rw [S16.samplingMeasure, Measure.smul_apply, hu, smul_eq_mul, Measure.restrict_apply hs, inter_comm, e1,
      ← mul_assoc, ENNReal.inv_mul_cancel hp0 hpt, one_mul]
  refine ⟨inferInstance, inferInstance, hA, div_pos hr' hr, (div_lt_one hr).2 (by linarith), hmass, key, ?_⟩
  rw [← key, S16.samplingMeasure, Measure.restrict_apply_univ, hmass, smul_smul, ENNReal.mul_inv_cancel hp0 hpt, one_smul]

end CriticalFK.P35
