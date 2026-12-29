import CriticalFK.P05BallotTail

/-! P96. Brownian motion below an affine barrier of any slope `μ ≥ 0`, with an independent
residual at the end and an independent random start. Slope `√2` is the critical one for
semicircle averages on the line. The proofs follow `P05Ballot`, `P05BallotTail` (slope two). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open MinkowskiContent.Killed
open scoped NNReal ENNReal

namespace CriticalFK.P96
open CriticalFK.P05

/-- killed exponential moment, slope `μ`, exponent `μ + 1` -/
theorem ballot_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ≥0, ℝ)} (hB : Measurable B)
    (hlaw : P.map B = BouRabeeGwynne.realWienerLaw) (μ : ℝ)
    {L : ℝ} (hL : 0 ≤ L) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ ω in {ω | ∀ u ≤ t, 0 < L + μ * u + B ω u},
        ENNReal.ofReal (Real.exp (-((μ + 1) * (L + μ * t + B ω t)))) ∂P ≤
      ENNReal.ofReal (Real.exp (-μ * L - μ ^ 2 * t / 2) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
  rw [setLIntegral_survSet_drift_eq_of_map hB hlaw μ L ht
    (show Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-((μ + 1) * z)))) by fun_prop)]
  have ht' : 0 < (t : ℝ) := ht
  set A := Real.exp (-μ * L - μ ^ 2 * t / 2) *
    (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ENNReal.ofReal A *
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z * Real.exp (-z)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hA]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-((μ + 1) * z)) * Real.exp (μ * (z - L) - μ ^ 2 * t / 2) =
          Real.exp (-μ * L - μ ^ 2 * t / 2) * Real.exp (-z) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      unfold killedDriftDens
      rw [← mul_assoc, he]
      calc
        _ ≤ Real.exp (-μ * L - μ ^ 2 * t / 2) * Real.exp (-z) *
            ((Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L * z / t)) :=
          mul_le_mul_of_nonneg_left (killed_density_le ht' hL hz.le) (by positivity)
        _ = A * (z * Real.exp (-z)) := by dsimp [A]; ring
    _ ≤ ENNReal.ofReal A * 1 := mul_le_mul_right lintegral_x_exp_neg _
    _ = _ := mul_one _

/-- the weight of a path -/
def wt (μ L : ℝ) (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  (survSet L μ t).indicator
    (fun f => ENNReal.ofReal (Real.exp (-((μ + 1) * (L + μ * t + f t))))) f

lemma measurable_wt (μ L : ℝ) (t : ℝ≥0) : Measurable (wt μ L t) := by
  apply Measurable.indicator _ (measurableSet_survSet _ _ _)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_const.add (ContinuousMap.measurable_eval t)).const_mul (μ + 1)).neg))

lemma stop_surv (μ L : ℝ) (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) :
    stopPath t f ∈ survSet L μ t ↔ f ∈ survSet L μ t := by
  simp only [survSet, mem_ofPred_eq, stopPath, ContinuousMap.coe_mk]
  constructor <;> intro h u hu <;> simpa only [min_eq_left hu] using h u hu

lemma stop_end (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) : stopPath t f t = f t := by simp [stopPath]

lemma wt_stop (μ L : ℝ) (t : ℝ≥0) (f : C(ℝ≥0, ℝ)) : wt μ L t (stopPath t f) = wt μ L t f := by
  unfold wt
  by_cases hf : f ∈ survSet L μ t
  · rw [indicator_of_mem ((stop_surv μ L t f).2 hf), indicator_of_mem hf, stop_end]
  · rw [indicator_of_notMem (mt (stop_surv μ L t f).1 hf), indicator_of_notMem hf]

/-- the event of one cell, for a fixed start -/
def cellSet (μ L a : ℝ) (t : ℝ≥0) : Set (C(ℝ≥0, ℝ) × ℝ) :=
  {p | p.1 ∈ survSet L μ t ∧ a ≤ -p.1 t + p.2 - μ * t}

theorem cell_fixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(ℝ≥0, ℝ)} (hB : Measurable B)
    (hlaw : P.map B = BouRabeeGwynne.realWienerLaw) {μ : ℝ}
    (hμ : 0 ≤ μ) {V : Ω → ℝ} (hV : Measurable V) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∫⁻ ω, ENNReal.ofReal (Real.exp ((μ + 1) * V ω)) ∂P ≤ ENNReal.ofReal C)
    {L : ℝ} (hL : 0 ≤ L) {t : ℝ≥0} (ht : 0 < t) (a : ℝ)
    (hi : IndepFun V (fun ω => stopPath t (B ω)) P) :
    P {ω | (B ω, V ω) ∈ cellSet μ L a t} ≤
      ENNReal.ofReal (C * Real.exp (L - (μ + 1) * a - μ ^ 2 * t / 2) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
  set E := {ω | (B ω, V ω) ∈ cellSet μ L a t}
  let U := fun ω => ENNReal.ofReal (Real.exp ((μ + 1) * V ω))
  let W := fun ω => wt μ L t (B ω)
  have hEm : MeasurableSet E := (hB (measurableSet_survSet _ _ _)).inter
    (measurableSet_le measurable_const
      ((((ContinuousMap.measurable_eval t).comp hB).neg.add hV).sub_const _))
  have hUm : Measurable U := by dsimp [U]; fun_prop
  have hWm : Measurable W := (measurable_wt μ L t).comp hB
  have hUW : IndepFun U W P := by
    have hi' := hi.comp
      (show Measurable (fun v : ℝ => ENNReal.ofReal (Real.exp ((μ + 1) * v))) by fun_prop)
      (measurable_wt μ L t)
    simpa only [Function.comp_def, wt_stop] using hi'
  have hdom : ∀ ω, E.indicator (1 : Ω → ℝ≥0∞) ω ≤
      ENNReal.ofReal (Real.exp ((μ + 1) * (L - a))) * (U ω * W ω) := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      change 1 ≤ ENNReal.ofReal (Real.exp ((μ + 1) * (L - a))) *
        (ENNReal.ofReal (Real.exp ((μ + 1) * V ω)) * wt μ L t (B ω))
      rw [wt, indicator_of_mem (show B ω ∈ survSet L μ t from hω.1),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      apply ENNReal.one_le_ofReal.2
      apply Real.one_le_exp_iff.2
      have h2 : a ≤ -(B ω) t + V ω - μ * t := hω.2
      have h3 : 0 ≤ (μ + 1) * (-(B ω) t + V ω - μ * t - a) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [h3]
    · rw [indicator_of_notMem hω]
      exact zero_le
  have hWbound : ∫⁻ ω, W ω ∂P ≤ ENNReal.ofReal
      (Real.exp (-μ * L - μ ^ 2 * t / 2) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t)) := by
    change ∫⁻ ω, (B ⁻¹' survSet L μ t).indicator (fun ω => ENNReal.ofReal
      (Real.exp (-((μ + 1) * (L + μ * t + B ω t))))) ω ∂P ≤ _
    rw [lintegral_indicator (hB (measurableSet_survSet _ _ _))]
    exact ballot_moment hB hlaw μ hL ht
  calc
    P E = ∫⁻ ω, E.indicator (1 : Ω → ℝ≥0∞) ω ∂P := (lintegral_indicator_one hEm).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((μ + 1) * (L - a))) * (U ω * W ω) ∂P :=
      lintegral_mono hdom
    _ = ENNReal.ofReal (Real.exp ((μ + 1) * (L - a))) *
        ((∫⁻ ω, U ω ∂P) * ∫⁻ ω, W ω ∂P) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hUm.aemeasurable
          hWm.aemeasurable hUW]
    _ ≤ ENNReal.ofReal (Real.exp ((μ + 1) * (L - a))) *
        (ENNReal.ofReal C * ENNReal.ofReal
          (Real.exp (-μ * L - μ ^ 2 * t / 2) *
            (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t))) := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      calc
        _ = C * (Real.exp ((μ + 1) * (L - a)) * Real.exp (-μ * L - μ ^ 2 * t / 2)) *
            (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * L / t) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf

/-- One cell with an independent random start `I`. -/
theorem cell_random {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(ℝ≥0, ℝ)} (hB : Measurable B)
    (hlaw : P.map B = BouRabeeGwynne.realWienerLaw) {μ : ℝ}
    (hμ : 0 ≤ μ) {V : Ω → ℝ} (hV : Measurable V) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∫⁻ ω, ENNReal.ofReal (Real.exp ((μ + 1) * V ω)) ∂P ≤ ENNReal.ofReal C)
    {t : ℝ≥0} (ht : 0 < t) (hi : IndepFun V (fun ω => stopPath t (B ω)) P)
    {I : Ω → ℝ} (hI : Measurable I)
    (hiI : IndepFun I (fun ω => (stopPath t (B ω), V ω)) P) {D : ℝ}
    (hD : ∫⁻ ω, ENNReal.ofReal (Real.exp ((μ + 1) * |I ω|)) ∂P ≤ ENNReal.ofReal D)
    {b : ℝ} (hb : 0 ≤ b) :
    P {ω | (B ω, V ω) ∈ cellSet μ (b + 1 - I ω) (b - I ω) t} ≤
      ENNReal.ofReal (C * Real.exp (1 - μ * b - μ ^ 2 * t / 2) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * (b + 1) / t) * D) := by
  let Z : Ω → C(ℝ≥0, ℝ) × ℝ := fun ω => (stopPath t (B ω), V ω)
  have hZ : Measurable Z := ((measurable_stopPath t).comp hB).prodMk hV
  let S : Set (ℝ × (C(ℝ≥0, ℝ) × ℝ)) := {p | p.2 ∈ cellSet μ (b + 1 - p.1) (b - p.1) t}
  have hS : MeasurableSet S := by
    have m1 : Measurable fun p : ℝ × (C(ℝ≥0, ℝ) × ℝ) => (b + 1 - p.1, p.2.1) :=
      (measurable_const.sub measurable_fst).prodMk measurable_snd.fst
    have m2 : Measurable fun p : ℝ × (C(ℝ≥0, ℝ) × ℝ) => -p.2.1 t + p.2.2 - μ * t :=
      ((((ContinuousMap.measurable_eval t).comp measurable_snd.fst).neg).add
        measurable_snd.snd).sub_const _
    exact (m1 (measurableSet_survSet_uncurry μ t)).inter
      (measurableSet_le (measurable_const.sub measurable_fst) m2)
  have hstop : ∀ i ω, Z ω ∈ cellSet μ (b + 1 - i) (b - i) t ↔
      (B ω, V ω) ∈ cellSet μ (b + 1 - i) (b - i) t := by
    intro i ω
    simp only [Z, cellSet, mem_ofPred_eq, stop_surv, stop_end]
  set K := C * Real.exp (1 - μ * b - μ ^ 2 * t / 2) *
        (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * (b + 1) / t)
  have ht' : 0 < (t : ℝ) := ht
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfix : ∀ i : ℝ, P.map Z {z | (i, z) ∈ S} ≤
      ENNReal.ofReal (K * Real.exp ((μ + 1) * |i|)) := by
    intro i
    have hSi : MeasurableSet {z | (i, z) ∈ S} := measurable_prodMk_left hS
    rw [Measure.map_apply hZ hSi]
    have e : Z ⁻¹' {z | (i, z) ∈ S} =
        {ω | (B ω, V ω) ∈ cellSet μ (b + 1 - i) (b - i) t} := by
      ext ω; exact hstop i ω
    change P (Z ⁻¹' {z | (i, z) ∈ S}) ≤ _
    rw [e]
    have hsub : {ω | (B ω, V ω) ∈ cellSet μ (b + 1 - i) (b - i) t} ⊆
        {ω | (B ω, V ω) ∈ cellSet μ (max (b + 1 - i) 0) (b - i) t} := by
      rintro ω ⟨h1, h2⟩
      exact ⟨fun u hu => (h1 u hu).trans_le (by gcongr; exact le_max_left _ _), h2⟩
    refine (measure_mono hsub).trans ((cell_fixed hB hlaw hμ hV hC hM (le_max_right _ _) ht
      (b - i) hi).trans (ENNReal.ofReal_le_ofReal ?_))
    rcases le_total (b + 1 - i) 0 with h | h
    · rw [max_eq_right h]
      simp only [mul_zero, zero_div]
      positivity
    · rw [max_eq_left h]
      have h1 : Real.exp (b + 1 - i - (μ + 1) * (b - i) - μ ^ 2 * t / 2) =
          Real.exp (1 - μ * b - μ ^ 2 * t / 2) * Real.exp (μ * i) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : b + 1 - i ≤ (b + 1) * Real.exp |i| := by
        have a1 := Real.add_one_le_exp |i|
        have a2 := neg_abs_le i
        nlinarith [abs_nonneg i]
      have h3 : Real.exp (μ * i) * Real.exp |i| ≤ Real.exp ((μ + 1) * |i|) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [le_abs_self i]
      rw [h1]
      calc C * (Real.exp (1 - μ * b - μ ^ 2 * t / 2) * Real.exp (μ * i)) *
            (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * (b + 1 - i) / t)
          ≤ C * (Real.exp (1 - μ * b - μ ^ 2 * t / 2) * Real.exp (μ * i)) *
            (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * ((b + 1) * Real.exp |i|) / t) := by gcongr
        _ = K * (Real.exp (μ * i) * Real.exp |i|) := by dsimp [K]; ring
        _ ≤ _ := by gcongr
  have hg : Measurable fun i : ℝ => ENNReal.ofReal (K * Real.exp ((μ + 1) * |i|)) := by
    fun_prop
  have : IsProbabilityMeasure (P.map I) :=
    (Measure.isProbabilityMeasure_map_iff hI.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  calc P {ω | (B ω, V ω) ∈ cellSet μ (b + 1 - I ω) (b - I ω) t}
      = P.map (fun ω => (I ω, Z ω)) S := by
        rw [Measure.map_apply (hI.prodMk hZ) hS]
        congr 1
        ext ω; exact (hstop (I ω) ω).symm
    _ = ((P.map I).prod (P.map Z)) S := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hI.aemeasurable hZ.aemeasurable).1 hiI]
    _ = ∫⁻ i, P.map Z {z | (i, z) ∈ S} ∂P.map I := Measure.prod_apply hS
    _ ≤ ∫⁻ i, ENNReal.ofReal (K * Real.exp ((μ + 1) * |i|)) ∂P.map I := lintegral_mono hfix
    _ = ∫⁻ ω, ENNReal.ofReal K * ENNReal.ofReal (Real.exp ((μ + 1) * |I ω|)) ∂P := by
        rw [lintegral_map hg hI]
        simp only [ENNReal.ofReal_mul hK]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal D := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = _ := (ENNReal.ofReal_mul hK).symm

end CriticalFK.P96
