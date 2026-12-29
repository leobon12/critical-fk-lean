import CriticalFK.P511Plan
import CriticalFK.P398Scales

/-! P1267: the oscillation part of dilation (gap 7 of P511).
The two observation radii agree exactly: `r_{h+1} = r_h / R` and the inner
radius number `R (j+1) - 1` is `1 / (R (j+1))`. Hence the finite oscillations
differ only by the ratio of the perimeters, which tends to `R`. Closed
inequalities between continuous `[0,∞]`-valued readings pass to weak limits. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1267

/-- An almost sure inequality of continuous readings passes to a weak limit. -/
lemma ae_le_of_weak {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → Measure X} {ν : Measure X} (hw : S03.WeakLimit μ ν)
    {F G : X → ℝ≥0∞} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, F x ≤ G x) : ∀ᵐ x ∂ν, F x ≤ G x := by
  have := hw.2.1
  let e := ENNReal.orderIsoUnitIntervalBirational
  have he : Continuous fun x : ℝ≥0∞ => (e x : ℝ) :=
    continuous_subtype_val.comp e.toHomeomorph.continuous
  let g : X → ℝ := fun x => max 0 ((e (F x) : ℝ) - e (G x))
  have hg : Continuous g := continuous_const.max ((he.comp hF).sub (he.comp hG))
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    rw [Real.norm_of_nonneg (hg0 x)]
    exact max_le zero_le_one (by linarith [(e (F x)).2.2, (e (G x)).2.1])
  have hgi : ∀ x, g x = 0 ↔ F x ≤ G x := by
    intro x
    have h1 : g x = 0 ↔ (e (F x) : ℝ) - e (G x) ≤ 0 := max_eq_left_iff
    rw [h1, sub_nonpos, Subtype.coe_le_coe, e.le_iff_le]
  let f : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg 1 hg1
  have ht := hw.2.2 f
  have hz : ∀ᶠ n in atTop, (∫ x, f x ∂μ n) = 0 := by
    filter_upwards [h] with n hn
    exact integral_eq_zero_of_ae (hn.mono fun x hx => (hgi x).2 hx)
  have h0 : (∫ x, f x ∂ν) = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => hg0 x) (f.integrable ν)).1 h0
  filter_upwards [h1] with x hx
  exact (hgi x).1 hx

/-- The exact identity between the finite oscillations. -/
lemma oscillation_dilate (X : S20.IntegerPath) (t : ℤ) {r P P' : ℝ} {R : ℕ}
    (hR : 0 < R) (hP : 0 < P) (hP' : 0 < P') (j : ℕ) :
    (S20.observeTangent X t (r / R) P').oscillation j =
      ENNReal.ofReal (P / P') *
        (S20.observeTangent X t r P).oscillation (R * (j + 1) - 1) := by
  have hw : S20.windowInner j * (r / R) = S20.windowInner (R * (j + 1) - 1) * r := by
    have h1 : 1 ≤ R * (j + 1) := Nat.mul_pos hR j.succ_pos
    have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    unfold S20.windowInner
    rw [Nat.cast_sub h1]
    push_cast
    rw [sub_add_cancel]
    field_simp
  simp only [S20.observeTangent, hw]
  rw [← ENNReal.ofReal_mul (div_pos hP hP').le]
  congr 1
  field_simp

/-- Each oscillation coordinate is continuous on the joint array. -/
lemma oscillation_cont {d : ℕ} (a : Fin d) (k : ℤ) (i : ℕ) :
    Continuous (fun w : I01.MainTangentArray d => (w k a).oscillation i) := by
  have h : Continuous (fun w : S20.TangentRecord => w.oscillation i) :=
    (continuous_apply i).comp
      (continuous_snd.comp (continuous_snd.comp P511.tangentCoordinates_inducing.continuous))
  exact h.comp ((continuous_apply a).comp (continuous_apply k))

/-- Under the finite laws the sampled level lies in the scale interval. -/
lemma ae_typical {c : S20.ScaleParameters} {E : P511.Experiment} {n : ℕ} :
    ∀ᵐ z ∂S20.typicalLaw c E n, z.2 ∈ S20.logLevels c (E.parameters n) := by
  have h : ∀ᵐ l ∂S20.uniformOn (S20.logLevels c (E.parameters n)),
      l ∈ S20.logLevels c (E.parameters n) := by
    rw [ae_iff, S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply]
    rw [Finset.sum_eq_zero, smul_zero]
    intro l hl
    rw [Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    simp [hl]
  exact Measure.quasiMeasurePreserving_snd.ae h

/-- For all large `n` and all levels, the perimeters at the shifts `h`, `h+1`
are positive and their ratio is close to `R`. -/
lemma levels_ratio {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) (h : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ l ∈ S20.logLevels c (s n),
      0 < S20.tangentPerimeter (s n) (Real.log c.shellRatio * ((l + h : ℤ) : ℝ)) ∧
      0 < S20.tangentPerimeter (s n) (Real.log c.shellRatio * ((l + (h + 1) : ℤ) : ℝ)) ∧
      |S20.tangentPerimeter (s n) (Real.log c.shellRatio * ((l + h : ℤ) : ℝ)) /
        S20.tangentPerimeter (s n) (Real.log c.shellRatio * ((l + (h + 1) : ℤ) : ℝ)) -
          c.shellRatio| < δ := by
  obtain ⟨hd, hb1, -, hs0, -, ha, hbm, hR⟩ := P398.valid_facts hs.1
  set g := Real.log c.shellRatio with hgdef
  have hR1 : (1 : ℝ) < c.shellRatio := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < c.shellRatio := by linarith
  have hg : 0 < g := Real.log_pos hR1
  set H : ℝ := g * (|(h : ℝ)| + 1) with hH
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hp : Tendsto (fun n => ((s n).p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.1
  -- the shift by `-g`, inverse ratio
  filter_upwards [P398.units hs H, P398.shifts hs (-g) H hδ, hN.eventually_ge_atTop H,
    hp.eventually_gt_atTop 0] with n hu hsh hNH hp0 l hl
  have hN0 : (0 : ℝ) ≤ (s n).N := Nat.cast_nonneg _
  have hl' := Finset.mem_Icc.mp hl
  have h1 : c.aPlus * (s n).N ≤ l * g := (div_le_iff₀ hg).1 (Int.ceil_le.1 hl'.1)
  have h2 : (l : ℝ) * g ≤ c.bMinus * (s n).N := (le_div_iff₀ hg).1 (Int.le_floor.1 hl'.2)
  have hh1 : g * -|(h : ℝ)| ≤ g * h := mul_le_mul_of_nonneg_left (neg_abs_le _) hg.le
  have hh2 : g * (h : ℝ) ≤ g * |(h : ℝ)| := mul_le_mul_of_nonneg_left (le_abs_self _) hg.le
  have hy : ∀ k : ℝ, k = 0 ∨ k = 1 →
      0 ≤ g * ((l : ℝ) + h + k) ∧ g * ((l : ℝ) + h + k) ≤ c.exponents.b * (s n).N + H := by
    intro k hk
    have hk0 : 0 ≤ g * k ∧ g * k ≤ g := by rcases hk with rfl | rfl <;> simp [hg.le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right ha.le hN0,
      mul_le_mul_of_nonneg_right hbm.le hN0]
  have hpos : ∀ k : ℝ, k = 0 ∨ k = 1 →
      0 < S20.tangentPerimeter (s n) (g * ((l : ℝ) + h + k)) := by
    intro k hk
    exact lt_of_lt_of_le (by positivity) (hu _ (hy k hk).1 (hy k hk).2).2.2.2.2.1
  have e0 : g * ((l + h : ℤ) : ℝ) = g * ((l : ℝ) + h + 0) := by push_cast; ring
  have e1 : g * ((l + (h + 1) : ℤ) : ℝ) = g * ((l : ℝ) + h + 1) := by push_cast; ring
  rw [e0, e1]
  refine ⟨hpos 0 (.inl rfl), hpos 1 (.inr rfl), ?_⟩
  have h3 := (hsh _ (hy 1 (.inr rfl))).1
  rw [neg_neg, hgdef, Real.exp_log hR0, ← hgdef] at h3
  have e2 : g * ((l : ℝ) + h + 1) + -g = g * ((l : ℝ) + h + 0) := by ring
  rwa [e2] at h3

/-- The two approximate inequalities for the finite laws. -/
lemma finite_bounds (c : S20.ScaleParameters) (buffers : S19.Buffers)
    {s : ℕ → S20.LargeParameters} (interval : ℕ → ℕ)
    (hs : S20.AdmissibleSequence c s) (a : Fin c.moment) (h : ℤ) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᵐ w ∂I01.mainShiftLaw c buffers s interval n,
      (w (h + 1) a).oscillation j ≤ ENNReal.ofReal (c.shellRatio + δ) *
        (w h a).oscillation (c.shellRatio * (j + 1) - 1) ∧
      ENNReal.ofReal (c.shellRatio - δ) *
        (w h a).oscillation (c.shellRatio * (j + 1) - 1) ≤ (w (h + 1) a).oscillation j := by
  have hR := (P398.valid_facts hs.1).2.2.2.2.2.2.2
  have hR0 : (0 : ℝ) < c.shellRatio := by exact_mod_cast (by omega : 0 < c.shellRatio)
  have hosc : ∀ (k : ℤ) (i : ℕ), Continuous
      (fun w : I01.MainTangentArray c.moment => (w k a).oscillation i) := oscillation_cont a
  filter_upwards [levels_ratio hs h hδ] with n hn
  have hset : MeasurableSet {w : I01.MainTangentArray c.moment |
      (w (h + 1) a).oscillation j ≤ ENNReal.ofReal (c.shellRatio + δ) *
        (w h a).oscillation (c.shellRatio * (j + 1) - 1) ∧
      ENNReal.ofReal (c.shellRatio - δ) *
        (w h a).oscillation (c.shellRatio * (j + 1) - 1) ≤ (w (h + 1) a).oscillation j} :=
    (measurableSet_le (hosc _ _).measurable ((hosc _ _).measurable.const_mul _)).inter
      (measurableSet_le ((hosc _ _).measurable.const_mul _) (hosc _ _).measurable)
  rw [I01.mainShiftLaw, ae_map_iff (measurable_of_countable _).aemeasurable hset]
  filter_upwards [ae_typical (c := c) (E := I01.mainExperiment c buffers s interval) (n := n)]
    with z hz
  obtain ⟨hP, hP', hr⟩ := hn z.2 hz
  have htime : S20.tangentTime (s n) (Real.log c.shellRatio * ((z.2 + (h + 1) : ℤ) : ℝ)) =
      S20.tangentTime (s n) (Real.log c.shellRatio * ((z.2 + h : ℤ) : ℝ)) / c.shellRatio := by
    have e : -(Real.log c.shellRatio * ((z.2 + (h + 1) : ℤ) : ℝ)) =
        -(Real.log c.shellRatio * ((z.2 + h : ℤ) : ℝ)) - Real.log c.shellRatio := by
      push_cast; ring
    rw [S20.tangentTime, S20.tangentTime, e, Real.exp_sub, Real.exp_log hR0, mul_div_assoc]
  have key := oscillation_dilate ((I01.mainExperiment c buffers s interval).path n z.1.1)
    (z.1.2 a) (r := S20.tangentTime (s n) (Real.log c.shellRatio * ((z.2 + h : ℤ) : ℝ)))
    (R := c.shellRatio) (by omega) hP hP' j
  rw [← htime] at key
  have hr' := abs_lt.1 hr
  change (S20.observeTangent _ _ (S20.tangentTime (s n) _)
      (S20.tangentPerimeter (s n) _)).oscillation j ≤ _ * (S20.observeTangent _ _
        (S20.tangentTime (s n) _) (S20.tangentPerimeter (s n) _)).oscillation _ ∧
    _ * (S20.observeTangent _ _ (S20.tangentTime (s n) _)
      (S20.tangentPerimeter (s n) _)).oscillation _ ≤ (S20.observeTangent _ _
        (S20.tangentTime (s n) _) (S20.tangentPerimeter (s n) _)).oscillation j
  rw [key]
  constructor <;> gcongr <;> linarith

/-- Two-sided approximate dilation for all tolerances is exact dilation. -/
lemma eq_of_approx {x y : ℝ≥0∞} {R : ℕ}
    (h : ∀ m : ℕ, x ≤ ENNReal.ofReal (R + 1 / (m + 1 : ℝ)) * y ∧
      ENNReal.ofReal (R - 1 / (m + 1 : ℝ)) * y ≤ x) (hR : 0 < R) :
    x = (R : ℝ≥0∞) * y := by
  have h0 : Tendsto (fun m : ℕ => 1 / (m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hne : ENNReal.ofReal (R : ℝ) ≠ 0 := by simpa using hR.ne'
  have hp : Tendsto (fun m : ℕ => ENNReal.ofReal (R + 1 / (m + 1 : ℝ)) * y) atTop
      (𝓝 (ENNReal.ofReal R * y)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (.inl hne)
    simpa using h0.const_add (R : ℝ)
  have hm : Tendsto (fun m : ℕ => ENNReal.ofReal (R - 1 / (m + 1 : ℝ)) * y) atTop
      (𝓝 (ENNReal.ofReal R * y)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (.inl hne)
    simpa using h0.const_sub (R : ℝ)
  rw [← ENNReal.ofReal_natCast]
  exact le_antisymm (ge_of_tendsto' hp fun m => (h m).1) (le_of_tendsto' hm fun m => (h m).2)

theorem Gap7_of : CriticalFK.P511.Gap7 := by
  intro c buffers s interval φ μ hs _ hx
  have hR := (P398.valid_facts hs.1).2.2.2.2.2.2.2
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro h
  rw [ae_all_iff]; intro j
  have hosc := oscillation_cont a
  have hm : ∀ m : ℕ, ∀ᵐ w ∂μ,
      (w (h + 1) a).oscillation j ≤ ENNReal.ofReal (c.shellRatio + 1 / (m + 1 : ℝ)) *
        (w h a).oscillation (c.shellRatio * (j + 1) - 1) ∧
      ENNReal.ofReal (c.shellRatio - 1 / (m + 1 : ℝ)) *
        (w h a).oscillation (c.shellRatio * (j + 1) - 1) ≤ (w (h + 1) a).oscillation j := by
    intro m
    have hb := hx.1.tendsto_atTop.eventually (finite_bounds c buffers interval hs a h j
      (δ := 1 / (m + 1 : ℝ)) (by positivity))
    have hc : ∀ C : ℝ, Continuous (fun w : I01.MainTangentArray c.moment =>
        ENNReal.ofReal C * (w h a).oscillation (c.shellRatio * (j + 1) - 1)) := fun C =>
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (hosc _ _)
    exact (ae_le_of_weak hx.2.2 (hosc _ _) (hc _)
      (hb.mono fun n hn => hn.mono fun w hw => hw.1)).and
      (ae_le_of_weak hx.2.2 (hc _) (hosc _ _)
        (hb.mono fun n hn => hn.mono fun w hw => hw.2))
  filter_upwards [ae_all_iff.2 hm] with w hw
  exact eq_of_approx hw (by omega)

end CriticalFK.P1267
