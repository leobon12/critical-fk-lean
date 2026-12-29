import CriticalFK.P156Walk
import CriticalFK.P156ExcessLimit

/-! Summing the discrete drift along a grid, stopped when the walk comes near the
axes: the terminal value is nonnegative and is dropped. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04

variable {P : Measure CadlagPath} {q η : ℝ}

/-- All grid points up to index `k` are away from the axes. -/
def gridIn (η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (k : ℕ) : Set CadlagPath :=
  {w | ∀ i ≤ k, z + w.val (i * δ) ∈ Bx η}

lemma gridIn_succ (η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (k : ℕ) :
    gridIn η z δ (k + 1) ⊆ gridIn η z δ k := fun _ h i hi => h i (hi.trans k.le_succ)

lemma measurableSet_gridIn (η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (k : ℕ) :
    MeasurableSet (gridIn η z δ k) := by
  simp only [gridIn, ofPred_forall]
  exact .iInter fun i => .iInter fun _ =>
    ((measurable_val _).const_add z) (isClosed_Bx η).measurableSet

/-- The same event read from the past. -/
def gridPast (η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (k : ℕ) : Set (Iic ((k : ℝ≥0) * δ) → ℝ × ℝ) :=
  {y | ∀ i, (hi : i ≤ k) →
    z + y ⟨i * δ, mul_le_mul_left (Nat.cast_le.2 hi) δ⟩ ∈ Bx η}

lemma measurableSet_gridPast (η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (k : ℕ) :
    MeasurableSet (gridPast η z δ k) := by
  simp only [gridPast, ofPred_forall]
  refine .iInter fun i => .iInter fun hi => ?_
  have : Measurable fun x : Iic ((k : ℝ≥0) * δ) → ℝ × ℝ =>
      z + x ⟨i * δ, mul_le_mul_left (Nat.cast_le.2 hi) δ⟩ := by fun_prop
  exact this (isClosed_Bx η).measurableSet

lemma past_mem (η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (k : ℕ) (w : CadlagPath) :
    past (k * δ) w ∈ gridPast η z δ k ↔ w ∈ gridIn η z δ k := Iff.rfl

/-- The stopped value and the drift, as integrals over the event. -/
def valA (P : Measure CadlagPath) (q η : ℝ) (z : ℝ × ℝ) (δ : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ w in gridIn η z δ k, ENNReal.ofReal (GG q (z + w.val (k * δ))) ∂P

lemma measurable_drift (q : ℝ) (δ : ℝ≥0) : Measurable (drift q δ) := by
  have : StronglyMeasurable fun z => ∫ ξ, GG q (z + ξ) ∂mu2 δ :=
    StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => GG q (p.1 + p.2))
      ((measurable_GG q).comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact (measurable_GG q).sub this.measurable

lemma integrable_GG_shift (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) {δ : ℝ≥0} (hδ : 0 < δ)
    {z : ℝ × ℝ} (hz : z ∈ Bx η) : Integrable (fun ξ => GG q (z + ξ)) (mu2 δ) := by
  have i1 : Integrable (fun ξ => GM q η (z + ξ)) (mu2 δ) :=
    .of_bound ((measurable_GM q η).comp (measurable_const_add z)).aestronglyMeasurable (η ^ q)
      (.of_forall fun _ => by
        rw [Real.norm_of_nonneg (GM_nonneg h _)]; exact min_le_right _ _)
  have := i1.add (rest_bound h0 hq h hδ hz).1
  refine this.congr (.of_forall fun ξ => ?_)
  simp

/-- One step. -/
lemma step_drift (hP : IsCauchyPairLaw P) (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) (h1 : η ≤ 1)
    {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ × ℝ) (k : ℕ) :
    valA P q η z δ k ≠ ⊤ ∧ (valA P q η z δ (k + 1)).toReal +
      ∫ w in gridIn η z δ k, drift q δ (z + w.val (k * δ)) ∂P ≤ (valA P q η z δ k).toReal := by
  have := hP.1
  have hA := measurableSet_gridIn η z δ k
  have hmX : Measurable fun w : CadlagPath => z + w.val (k * δ) := (measurable_val _).const_add z
  have hmem : ∀ᵐ w ∂P.restrict (gridIn η z δ k), z + w.val (k * δ) ∈ Bx η := by
    filter_upwards [ae_restrict_mem hA] with w hw using hw k le_rfl
  have hGb : ∀ y ∈ Bx η, GG q y ≤ η ^ q := fun y hy => GG_le hq h (by linarith [hy.1, hy.2])
  have iG : Integrable (fun w => GG q (z + w.val (k * δ))) (P.restrict (gridIn η z δ k)) := by
    refine .of_bound ((measurable_GG q).comp hmX).aestronglyMeasurable (η ^ q) ?_
    filter_upwards [hmem] with w hw
    rw [Real.norm_of_nonneg (GG_nonneg q _)]; exact hGb _ hw
  have iD : Integrable (fun w => drift q δ (z + w.val (k * δ))) (P.restrict (gridIn η z δ k)) := by
    refine .of_bound ((measurable_drift q δ).comp hmX).aestronglyMeasurable (δ * Cb q η) ?_
    filter_upwards [hmem] with w hw
    exact drift_bound h0 hq h h1 hδ hδ1 hw
  have eA : valA P q η z δ k = ENNReal.ofReal (∫ w in gridIn η z δ k, GG q (z + w.val (k * δ)) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal iG (.of_forall fun _ => GG_nonneg q _)).symm
  have hAtop : valA P q η z δ k ≠ ⊤ := by rw [eA]; exact ENNReal.ofReal_ne_top
  refine ⟨hAtop, ?_⟩
  -- the next value
  have step : valA P q η z δ (k + 1) ≤
      ENNReal.ofReal (∫ w in gridIn η z δ k, (GG q (z + w.val (k * δ)) -
        drift q δ (z + w.val (k * δ))) ∂P) := by
    have hk0 : Measurable fun x : (Iic ((k : ℝ≥0) * δ) → ℝ × ℝ) × (ℝ × ℝ) =>
        z + x.1 ⟨k * δ, mem_Iic.2 le_rfl⟩ + x.2 :=
      (measurable_const.add ((measurable_pi_apply
        (⟨k * δ, mem_Iic.2 le_rfl⟩ : Iic ((k : ℝ≥0) * δ))).comp measurable_fst)).add measurable_snd
    have hF : Measurable fun x : (Iic ((k : ℝ≥0) * δ) → ℝ × ℝ) × (ℝ × ℝ) =>
        (gridPast η z δ k).indicator (fun _ => (1 : ℝ≥0∞)) x.1 *
          ENNReal.ofReal (GG q (z + x.1 ⟨k * δ, mem_Iic.2 le_rfl⟩ + x.2)) :=
      ((measurable_const.indicator (measurableSet_gridPast η z δ k)).comp measurable_fst).mul
        ((measurable_GG q).comp hk0).ennreal_ofReal
    have hs := step_lint hP (k * δ) δ hF
    have hind : ∀ w, (gridPast η z δ k).indicator (fun _ => (1 : ℝ≥0∞)) (past (k * δ) w) =
        (gridIn η z δ k).indicator (fun _ => 1) w := fun w => by
      by_cases hw : w ∈ gridIn η z δ k
      · rw [indicator_of_mem hw, indicator_of_mem ((past_mem η z δ k w).2 hw)]
      · rw [indicator_of_notMem hw, indicator_of_notMem fun h => hw ((past_mem η z δ k w).1 h)]
    have hk1 : ((k + 1 : ℕ) : ℝ≥0) * δ = k * δ + δ := by push_cast; ring
    calc valA P q η z δ (k + 1)
        ≤ ∫⁻ w in gridIn η z δ k, ENNReal.ofReal (GG q (z + w.val ((k + 1 : ℕ) * δ))) ∂P :=
          lintegral_mono_set (gridIn_succ η z δ k)
      _ = ∫⁻ w, (gridIn η z δ k).indicator (fun _ => 1) w *
            ENNReal.ofReal (GG q (z + w.val (k * δ) + (w.val (k * δ + δ) - w.val (k * δ)))) ∂P := by
          rw [← lintegral_indicator hA]
          refine lintegral_congr fun w => ?_
          rw [hk1]
          by_cases hw : w ∈ gridIn η z δ k
          · have e : z + w.val (k * δ) + (w.val (k * δ + δ) - w.val (k * δ)) = z + w.val (k * δ + δ) := by
              abel
            simp only [indicator_of_mem hw, one_mul, e]
          · simp only [indicator_of_notMem hw, zero_mul]
      _ = ∫⁻ w, (gridIn η z δ k).indicator (fun _ => 1) w *
            ∫⁻ ξ, ENNReal.ofReal (GG q (z + w.val (k * δ) + ξ)) ∂mu2 δ ∂P := by
          refine Eq.trans (lintegral_congr fun w => ?_) (hs.trans (lintegral_congr fun w => ?_))
          · rw [hind]; rfl
          · simp only [hind]
            exact lintegral_const_mul' _ _ (by
              by_cases hw : w ∈ gridIn η z δ k
              · rw [indicator_of_mem hw]; exact ENNReal.one_ne_top
              · rw [indicator_of_notMem hw]; exact ENNReal.zero_ne_top)
      _ = ∫⁻ w in gridIn η z δ k, ∫⁻ ξ, ENNReal.ofReal (GG q (z + w.val (k * δ) + ξ)) ∂mu2 δ ∂P := by
          rw [← lintegral_indicator hA]
          refine lintegral_congr fun w => ?_
          by_cases hw : w ∈ gridIn η z δ k
          · simp only [indicator_of_mem hw, one_mul]
          · simp only [indicator_of_notMem hw, zero_mul]
      _ = ∫⁻ w in gridIn η z δ k, ENNReal.ofReal (GG q (z + w.val (k * δ)) -
            drift q δ (z + w.val (k * δ))) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hmem] with w hw
          rw [drift, sub_sub_cancel, ofReal_integral_eq_lintegral_ofReal
            (integrable_GG_shift h0 hq h hδ hw) (.of_forall fun _ => GG_nonneg q _)]
      _ = _ := by
          refine (ofReal_integral_eq_lintegral_ofReal (iG.sub iD) (.of_forall fun w => ?_)).symm
          simp only [Pi.zero_apply, Pi.sub_apply, drift, sub_sub_cancel]
          exact integral_nonneg fun _ => GG_nonneg q _
  have hnn : 0 ≤ ∫ w in gridIn η z δ k, (GG q (z + w.val (k * δ)) -
      drift q δ (z + w.val (k * δ))) ∂P := by
    refine integral_nonneg fun w => ?_
    simp only [Pi.zero_apply, drift, sub_sub_cancel]
    exact integral_nonneg fun _ => GG_nonneg q _
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top step
  rw [ENNReal.toReal_ofReal hnn, integral_sub iG iD] at h2
  rw [eA, ENNReal.toReal_ofReal (integral_nonneg fun _ => GG_nonneg q _)]
  linarith

/-- The sum of the drifts is at most the starting value. -/
theorem sum_drift (hP : IsCauchyPairLaw P) (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) (h1 : η ≤ 1)
    {δ : ℝ≥0} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ × ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∫ w in gridIn η z δ k, drift q δ (z + w.val (k * δ)) ∂P ≤ GG q z := by
  have := hP.1
  have key : ∀ N, (∑ k ∈ Finset.range N,
      ∫ w in gridIn η z δ k, drift q δ (z + w.val (k * δ)) ∂P) + (valA P q η z δ N).toReal ≤
        (valA P q η z δ 0).toReal := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [(step_drift hP h0 hq h h1 hδ hδ1 z N).2]
  have hz : valA P q η z δ 0 ≤ ENNReal.ofReal (GG q z) := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (GG q z))]
    · simp
    · filter_upwards [start_zero hP] with w hw
      simp [hw]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
  rw [ENNReal.toReal_ofReal (GG_nonneg q z)] at this
  linarith [key N, ENNReal.toReal_nonneg (a := valA P q η z δ N)]

end CriticalFK.P156
