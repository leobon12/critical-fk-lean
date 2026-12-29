import CriticalFK.P1757Cut

/-! P1757: the limit law of one retained sweep (duration, scaled endpoint, path) with free endpoint.
The cut law is an integral over endpoints of `P1298.sweepLayer`, whose limits are `P1426.Gap1_of`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P1757
open I01 P1298

/-- Duration, scaled endpoint and path of one sweep. -/
abbrev SweepRead := ℝ × ((ℝ × ℝ) × S12.SidePath)

def readW (P : ℝ) (w : List S08.RawMove) : SweepRead :=
  ((w.length : ℝ) / F05.peelingTime P, (S12.scaledEndpoint P (wordEndpoint w), stepWordPath P w))

def sweepMass (P : ℝ) (w : List S08.RawMove) : ℝ≥0∞ :=
  S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w

/-- 1 on the ball of radius B, 0 outside of the ball of radius 2B. -/
def endCut (B : ℝ) (ζ : ℝ × ℝ) : ℝ := max 0 (min 1 (2 - ‖ζ‖ / B))

theorem endCut_continuous (B : ℝ) : Continuous (endCut B) := by unfold endCut; fun_prop

theorem endCut_mem (B : ℝ) (ζ : ℝ × ℝ) : endCut B ζ ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem endCut_one {B : ℝ} (hB : 0 < B) {ζ : ℝ × ℝ} (h : ‖ζ‖ ≤ B) : endCut B ζ = 1 := by
  have : ‖ζ‖ / B ≤ 1 := (div_le_one hB).2 h
  rw [endCut, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem endCut_zero {B : ℝ} (hB : 0 < B) {ζ : ℝ × ℝ} (h : 2 * B ≤ ‖ζ‖) : endCut B ζ = 0 := by
  have : 2 ≤ ‖ζ‖ / B := (le_div_iff₀ hB).2 h
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

def cutMass (m : ℕ) (B P : ℝ) (w : List S08.RawMove) : ℝ≥0∞ :=
  sweepMass P w * (ENNReal.ofReal (timeCut m (readW P w).1) * ENNReal.ofReal (endCut B (readW P w).2.1))

theorem layer_lintegral (m : ℕ) (P : ℝ) (z : ℤ × ℤ) (g : ℝ × S12.SidePath → ℝ≥0∞)
    (hg : Measurable g) : ∫⁻ x, g x ∂sweepLayer m P z = ∑' w : List S08.RawMove,
      (if wordEndpoint w = z then ENNReal.ofReal (P ^ 2 / F05.peelingTime P) * (sweepMass P w *
        ENNReal.ofReal (timeCut m (readW P w).1)) else 0) *
          g ((readW P w).1, (readW P w).2.2) := by
  rw [sweepLayer, lintegral_sum_measure]
  refine tsum_congr fun w => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul]
  congr 1
  split_ifs
  · simp only [sweepMass, readW, mul_assoc]
  · rfl

/-- Integrand over the endpoint cell. -/
def cellTerm (m : ℕ) (B P : ℝ) (g : SweepRead → ℝ≥0∞) (z : ℤ × ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (endCut B (S12.scaledEndpoint P z)) *
    ∫⁻ x, g (x.1, (S12.scaledEndpoint P z, x.2)) ∂sweepLayer m P z

/-- **The cut words as an integral over the endpoint.** -/
theorem cut_words (m : ℕ) (B P : ℝ) (hP : 1 < P) (g : SweepRead → ℝ≥0∞) (hg : Measurable g) :
    ∑' w, (ENNReal.ofReal (F05.peelingTime P)⁻¹ * cutMass m B P w) * g (readW P w) =
      ∫⁻ u, cellTerm m B P g (cell P u) := by
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos hP
  rw [cell_lintegral hP0]
  have hm : ∀ z : ℤ × ℤ, Measurable fun x : ℝ × S12.SidePath =>
      g (x.1, (S12.scaledEndpoint P z, x.2)) := fun z =>
    hg.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have e1 : ∀ z, cellTerm m B P g z = ∑' w : List S08.RawMove,
      if z = wordEndpoint w then ENNReal.ofReal (P ^ 2 / F05.peelingTime P) *
        (cutMass m B P w * g (readW P w)) else 0 := by
    intro z
    rw [cellTerm, layer_lintegral m P z _ (hm z), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    by_cases h : wordEndpoint w = z
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      change _ * (_ * (_ * _) * g (readW P w)) = _ * (_ * (_ * _) * g (readW P w))
      change ENNReal.ofReal (endCut B (readW P w).2.1) * _ = _
      ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul, mul_zero]
  simp only [e1]
  rw [ENNReal.tsum_comm]
  simp only [tsum_ite_eq]
  rw [ENNReal.tsum_mul_left, ← mul_assoc]
  simp only [mul_assoc (ENNReal.ofReal (F05.peelingTime P)⁻¹)]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-! ### The limit of the cut law -/

/-- The cut law of one sweep at duration scale 1/T. -/
def cutRead (m : ℕ) (B P : ℝ) : Measure SweepRead :=
  (ENNReal.ofReal (F05.peelingTime P)⁻¹ • S13.atomicLaw (cutMass m B P)).map (readW P)

theorem readW_measurable (P : ℝ) : Measurable (readW P) := measurable_of_countable _

theorem cutRead_lintegral (m : ℕ) (B P : ℝ) (hP : 1 < P) (g : SweepRead → ℝ≥0∞)
    (hg : Measurable g) : ∫⁻ x, g x ∂cutRead m B P = ∫⁻ u, cellTerm m B P g (cell P u) := by
  rw [← cut_words m B P hP g hg, cutRead, lintegral_map hg (readW_measurable P),
    lintegral_smul_measure, P1405.atomic_lintegral, smul_eq_mul, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => (mul_assoc _ _ _).symm

theorem sweepMass_total {P : ℝ} (hP : 1 < P) : ∑' w, sweepMass P w ≠ ∞ := by
  have h := P1405.word_total (F05.peelingTime P)
  change ∑' w, sweepMass P w = _ at h
  rw [h]
  exact ((P1431.count_upper _ (P1431.one_lt_peeling hP).le).trans_lt ENNReal.ofReal_lt_top).ne

theorem cutMass_le (m : ℕ) (B P : ℝ) (w : List S08.RawMove) : cutMass m B P w ≤ sweepMass P w :=
  mul_le_of_le_one_right zero_le (mul_le_one' (ENNReal.ofReal_le_one.2 (timeCut_mem _ _).2)
    (ENNReal.ofReal_le_one.2 (endCut_mem _ _).2))

theorem cutRead_finite (m : ℕ) (B P : ℝ) (hP : 1 < P) : IsFiniteMeasure (cutRead m B P) := by
  have : IsFiniteMeasure (S13.atomicLaw (cutMass m B P)) := ⟨by
    rw [P309.atomicLaw_univ]
    exact (ENNReal.tsum_le_tsum (cutMass_le m B P)).trans_lt (sweepMass_total hP).lt_top⟩
  have : IsFiniteMeasure (ENNReal.ofReal (F05.peelingTime P)⁻¹ • S13.atomicLaw (cutMass m B P)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold cutRead; infer_instance

theorem cut_limit (m : ℕ) (B : ℝ) (hB : 0 < B) : ∃ Θ : Measure SweepRead, IsFiniteMeasure Θ ∧
    Θ univ ≠ 0 ∧ ∀ P : ℕ → ℝ, (∀ j, 1 < P j) → Tendsto P atTop atTop →
      S03.WeakLimit (fun j => cutRead m B (P j)) Θ := by
  obtain ⟨κ, hκ⟩ : ∃ κ, P1429.IsSweepLimit m κ := P1426.Gap1_of m
  obtain ⟨C, P₀, hC0, hC⟩ := P1429.layer_bound P1427.Gap2_of m
  have hκC := P1429.limit_bound hκ hC hC0
  let K : Kernel (ℝ × ℝ) (ℝ × S12.SidePath) := famKernel κ hκ.2.1
  have : IsFiniteKernel K := ⟨⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, hκC⟩⟩
  have hcm : Measurable fun u : ℝ × ℝ => ENNReal.ofReal (endCut B u) :=
    (endCut_continuous B).measurable.ennreal_ofReal
  let base : Measure (ℝ × ℝ) := volume.withDensity fun u => ENNReal.ofReal (endCut B u)
  have hbb : Metric.closedBall (0 : ℝ × ℝ) (2 * B + 1) = {u | ‖u‖ ≤ 2 * B + 1} := by
    ext u; simp
  have hvol : volume {u : ℝ × ℝ | ‖u‖ ≤ 2 * B + 1} < ∞ := by
    rw [← hbb]; exact measure_closedBall_lt_top
  have hms : MeasurableSet {u : ℝ × ℝ | ‖u‖ ≤ 2 * B + 1} :=
    measurableSet_le measurable_norm measurable_const
  have : IsFiniteMeasure base := by
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono (g := {u : ℝ × ℝ | ‖u‖ ≤ 2 * B + 1}.indicator
      fun _ => 1) fun u => ?_) (by rw [lintegral_indicator_const hms, one_mul]; exact hvol)
    by_cases h : ‖u‖ ≤ 2 * B + 1
    · rw [indicator_of_mem (show u ∈ {u : ℝ × ℝ | ‖u‖ ≤ 2 * B + 1} from h)]
      exact ENNReal.ofReal_le_one.2 (endCut_mem _ _).2
    · rw [endCut_zero hB (by linarith), ENNReal.ofReal_zero]; exact zero_le
  let ψ : (ℝ × ℝ) × (ℝ × S12.SidePath) → SweepRead := fun x => (x.2.1, (x.1, x.2.2))
  have hψ : Measurable ψ := by fun_prop
  let Θ : Measure SweepRead := (base ⊗ₘ K).map ψ
  have hΘ : IsFiniteMeasure Θ := inferInstance
  have hint : ∀ g : SweepRead → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂Θ =
      ∫⁻ u, ENNReal.ofReal (endCut B u) * ∫⁻ x, g (x.1, (u, x.2)) ∂κ u := by
    intro g hg
    have h1 : Measurable fun u : ℝ × ℝ => ∫⁻ x, g (x.1, (u, x.2)) ∂K u :=
      Measurable.lintegral_kernel_prod_right' (κ := K) (f := fun x => g (ψ x)) (hg.comp hψ)
    rw [lintegral_map hg hψ]
    refine (Measure.lintegral_compProd (μ := base) (κ := K) (f := fun x => g (ψ x))
      (hg.comp hψ)).trans ?_
    exact lintegral_withDensity_eq_lintegral_mul _ hcm h1
  refine ⟨Θ, hΘ, ?_, fun P hP1 hP => ?_⟩
  · have h1 := hint (fun _ => 1) measurable_const
    simp only [lintegral_one] at h1
    rw [h1]
    have h2 : Measurable fun u : ℝ × ℝ => κ u univ := Kernel.measurable_coe K .univ
    intro h0
    have h3 := (lintegral_eq_zero_iff (hcm.mul h2)).1 h0
    have h4 : Metric.ball (0 : ℝ × ℝ) B ⊆ {u | ¬ (ENNReal.ofReal (endCut B u) * κ u univ =
        (0 : ℝ × ℝ → ℝ≥0∞) u)} := by
      intro u hu
      have hu' : ‖u‖ ≤ B := by simpa using (mem_ball_zero_iff.1 hu).le
      change ¬ _ = _
      rw [endCut_one hB hu', ENNReal.ofReal_one, one_mul]
      exact hκ.1 u
    exact (Metric.measure_ball_pos volume (0 : ℝ × ℝ) hB).ne'
      (measure_mono_null h4 (ae_iff.1 h3))
  · refine weak_of_lintegral _ _ (fun j => cutRead_finite m B _ (hP1 j)) hΘ fun f => ?_
    have hg : Measurable fun x : SweepRead => (f x : ℝ≥0∞) :=
      f.continuous.measurable.coe_nnreal_ennreal
    rw [hint _ hg]
    simp only [cutRead_lintegral m B _ (hP1 _) _ hg]
    let c : ℝ≥0 := nndist f 0
    have hf : ∀ x, (f x : ℝ≥0∞) ≤ c := fun x => by
      exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f x
    refine tendsto_lintegral_filter_of_dominated_convergence
      ({u : ℝ × ℝ | ‖u‖ ≤ 2 * B + 1}.indicator fun _ => c * ENNReal.ofReal C)
      (Eventually.of_forall fun j => (measurable_of_countable (cellTerm m B (P j)
        fun x => (f x : ℝ≥0∞))).comp (cell_measurable _)) ?_ ?_ ?_
    · filter_upwards [hP.eventually_ge_atTop P₀, hP.eventually_ge_atTop 2] with j h1 h2
      refine ae_of_all _ fun u => ?_
      by_cases h : ‖u‖ ≤ 2 * B + 1
      · rw [indicator_of_mem (show u ∈ {u : ℝ × ℝ | ‖u‖ ≤ 2 * B + 1} from h)]
        refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 (endCut_mem _ _).2)).trans ?_
        refine (lintegral_mono fun x => hf _).trans ?_
        rw [lintegral_const]
        gcongr
        exact hC _ h1 h2 _
      · have h3 := cell_near (by linarith : 1 ≤ P j) u
        rw [cellTerm, endCut_zero hB (by linarith), ENNReal.ofReal_zero, zero_mul]
        exact zero_le
    · rw [lintegral_indicator_const hms]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hvol.ne
    · refine ae_of_all _ fun u => ?_
      have hz := cell_tendsto hP u
      refine ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (((endCut_continuous B).tendsto u).comp hz))
        (.inr ?_) ?_ (.inr ENNReal.ofReal_ne_top)
      · have := (hκ.2.1 (fun _ => u) u tendsto_const_nhds).2.1
        exact ((lintegral_mono fun x => hf _).trans_lt (by
          rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _))).ne
      · have hw := hκ.2.2 P (fun j => cell (P j) u) u hP1 hP hz
        let G : (ℝ × ℝ) × (ℝ × S12.SidePath) →ᵇ ℝ :=
          BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (f (ψ x) : ℝ))
            (NNReal.continuous_coe.comp (f.continuous.comp (by fun_prop))) c (fun x =>
              (NNReal.norm_eq _).le.trans (by
                exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f _))
        have hr : ∀ (z : ℝ × ℝ) (ρ : Measure (ℝ × S12.SidePath)) [IsFiniteMeasure ρ],
            ∫⁻ x, (f (x.1, (z, x.2)) : ℝ≥0∞) ∂ρ = ENNReal.ofReal (∫ x, G (z, x) ∂ρ) := by
          intro z ρ _
          exact lintegral_real ρ (f.compContinuous ⟨fun x => (x.1, (z, x.2)), by fun_prop⟩)
        have := hw.1
        have := hw.2.1
        simp only [hr]
        exact ENNReal.tendsto_ofReal (moving_limit _ _ hw (hκ.1 u) _ u hz G)

/-! ### Loss of the cut and the limit law -/

theorem end_sum (P : ℝ) (E : Set (ℤ × ℤ)) :
    ∑' w, (if wordEndpoint w ∈ E then sweepMass P w else 0) =
      ∑' n : ℕ, S13.positiveCountMass (F05.peelingTime P) n * S12.endpointLaw n E := by
  have h1 : ∀ n : ℕ, S12.endpointLaw n E = ∑' w : List S08.RawMove,
      if w.length = n ∧ w ∈ {w | wordEndpoint w ∈ E} then P1297.rawWordWeight w else 0 := by
    intro n
    rw [P1506.word_event_sum, S12.endpointLaw, Measure.map_apply Measurable.of_discrete
      (Set.to_countable _).measurableSet]
    congr 1; ext w
    simp only [mem_preimage, mem_ofPred_eq, P1297.wordEndpoint_ofFn]
  simp only [h1, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_eq_single w.length fun n hn => by simp [Ne.symm hn]]
  by_cases h : wordEndpoint w ∈ E <;> simp [h, sweepMass]

theorem cut_loss (m : ℕ) (B P : ℝ) (hB : 0 < B) (hP : 1 < P) :
    ∑' w, sweepMass P w ≤ ∑' w, cutMass m B P w +
      (∑' w : List S08.RawMove, (if w ∈ {w : List S08.RawMove |
          P1405.touched m (F05.peelingTime P) w.length} then sweepMass P w else 0) +
        ∑' w, if wordEndpoint w ∈ P1406.farEnds (B * P) then sweepMass P w else 0) := by
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos hP
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases h1 : P1405.touched m (F05.peelingTime P) w.length
  · rw [ite_eq_left (show w ∈ {w : List S08.RawMove |
      P1405.touched m (F05.peelingTime P) w.length} from h1)]
    exact le_self_add.trans le_add_self
  by_cases h2 : wordEndpoint w ∈ P1406.farEnds (B * P)
  · rw [ite_eq_left h2]
    exact le_add_self.trans le_add_self
  · refine le_trans (le_of_eq ?_) le_self_add
    have e1 : timeCut m (readW P w).1 = 1 := by
      simp only [P1405.touched, not_or, not_lt] at h1
      exact P1405.timeCut_one ((le_div_iff₀ hT).2 h1.1) ((div_le_iff₀ hT).2 h1.2)
    have e2 : endCut B (readW P w).2.1 = 1 := by
      simp only [P1406.farEnds, mem_ofPred_eq, not_or, not_lt] at h2
      refine endCut_one hB ?_
      change ‖(((wordEndpoint w).1 : ℝ) / P, ((wordEndpoint w).2 : ℝ) / P)‖ ≤ B
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hP0]
      exact max_le ((div_le_iff₀ hP0).2 h2.1) ((div_le_iff₀ hP0).2 h2.2)
    rw [cutMass, e1, e2]; simp

/-- For every ε a cut loses eventually at most the fraction ε. -/
theorem cut_small (ε : ℝ) (hε : 0 < ε) : ∃ (m : ℕ) (B P₀ : ℝ), 0 < B ∧ ∀ P ≥ P₀, 1 < P →
    ∑' w, sweepMass P w ≤ ∑' w, cutMass m B P w + ENNReal.ofReal ε * ∑' w, sweepMass P w := by
  obtain ⟨B, P₀, hB, hend⟩ := P1406.green_tail (ε / 2) (by positivity)
  let A : ℝ := 2 * Real.exp 1 * (2 + 8 * Real.exp (3 / 2))
  have hA : 0 < A := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * A / ε)
  have hm0 : (0:ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨m, B, P₀, by linarith, fun P hP h1 => ?_⟩
  have hT := P1431.one_lt_peeling h1
  have hT0 : 0 < F05.peelingTime P := by linarith
  refine (cut_loss m B P (by linarith) h1).trans (add_le_add le_rfl ?_)
  have hw := P1405.word_total (F05.peelingTime P)
  change ∑' w, sweepMass P w = _ at hw
  rw [end_sum, hw]
  refine (add_le_add (b := ENNReal.ofReal (ε / 2) *
    ∑' n, S13.positiveCountMass (F05.peelingTime P) n) ?_ (hend P hP h1)).trans (le_of_eq ?_)
  · refine (P1405.touched_words _ hT.le m).trans ?_
    have h2 := P1405.one_le_count hT
    calc _ ≤ ENNReal.ofReal ((2 + 8 * Real.exp (3 / 2)) / ((m : ℝ) + 1) * F05.peelingTime P) *
          (ENNReal.ofReal (2 * Real.exp 1 / F05.peelingTime P) *
            ∑' n, S13.positiveCountMass (F05.peelingTime P) n) := le_mul_of_one_le_right zero_le h2
      _ ≤ _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          have e : (2 + 8 * Real.exp (3 / 2)) / ((m : ℝ) + 1) * F05.peelingTime P *
              (2 * Real.exp 1 / F05.peelingTime P) = A / ((m : ℝ) + 1) := by
            simp only [A]; field_simp
          rw [e, div_le_iff₀ hm0]
          have h3 : 2 * A < m * ε := (div_lt_iff₀ hε).1 hm
          nlinarith
  · rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The normalized law of the word of one retained sweep. -/
def wordLaw (P : ℝ) : Measure (List S08.RawMove) := unit (S13.atomicLaw (sweepMass P))

theorem wordLaw_facts {P : ℝ} (hP : 1 < P) : IsFiniteMeasure (S13.atomicLaw (sweepMass P)) ∧
    S13.atomicLaw (sweepMass P) univ ≠ 0 := by
  refine ⟨⟨by rw [P309.atomicLaw_univ]; exact (sweepMass_total hP).lt_top⟩, ?_⟩
  rw [P309.atomicLaw_univ]
  have h := P1405.word_total (F05.peelingTime P)
  change ∑' w, sweepMass P w = _ at h
  rw [h]
  intro h0
  have := P1405.one_le_count (P1431.one_lt_peeling hP)
  rw [h0, mul_zero] at this
  exact not_lt.2 this one_pos

theorem wordLaw_probability {P : ℝ} (hP : 1 < P) : IsProbabilityMeasure (wordLaw P) := by
  have := (wordLaw_facts hP).1
  exact unit_probability _ (wordLaw_facts hP).2

/-- **Limit law of one sweep.** -/
theorem sweep_limit (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) :
    ∃ R : Measure SweepRead, IsProbabilityMeasure R ∧
      S03.WeakLimit (fun j => (wordLaw (P j)).map (readW (P j))) R := by
  have hw := fun j => wordLaw_probability (hP1 j)
  refine soft_limit _ (fun j => (Measure.isProbabilityMeasure_map_iff
    (readW_measurable _).aemeasurable).2 (hw j)) fun ε hε => ?_
  obtain ⟨m, B, P₀, hB, hloss⟩ := cut_small ε hε
  obtain ⟨Θ, hΘ, hΘ0, hlim⟩ := cut_limit m B hB
  have hl := hlim P hP1 hP
  have hu := unit_probability Θ hΘ0
  have hfin := hl.1
  refine ⟨fun j => unitOr (unit Θ) (cutRead m B (P j)), unit Θ,
    fun j => unitOr_probability _ _, hu, unitOr_limit _ (fun _ => hu) hl hΘ0, ?_⟩
  filter_upwards [mass_eventually hl hΘ0, hP.eventually_ge_atTop P₀] with j h1 h2 S hS
  have hT := peelingTime_pos (hP1 j)
  have hc0 : ENNReal.ofReal (F05.peelingTime (P j))⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have := (wordLaw_facts (hP1 j)).1
  have hle : S13.atomicLaw (cutMass m B (P j)) ≤ S13.atomicLaw (sweepMass (P j)) :=
    Measure.le_iff.2 fun S _ => by
      rw [P1402.atomic_apply, P1402.atomic_apply]
      refine ENNReal.tsum_le_tsum fun w => ?_
      split_ifs
      · exact cutMass_le _ _ _ _
      · exact le_rfl
  have : IsFiniteMeasure (S13.atomicLaw (cutMass m B (P j))) := isFiniteMeasure_of_le _ hle
  have h3 : S13.atomicLaw (cutMass m B (P j)) univ ≠ 0 := by
    intro h0
    refine h1 ?_
    rw [cutRead, Measure.map_apply (readW_measurable _) .univ, preimage_univ, Measure.smul_apply, h0,
      smul_zero]
  have h4 := cut_compare _ _ hle h3 (ENNReal.ofReal ε) (by
    simp only [P309.atomicLaw_univ]; exact hloss _ h2 (hP1 j)) _ ((readW_measurable (P j)) hS)
  rw [Measure.map_apply (readW_measurable _) hS, unitOr, ite_eq_right h1, cutRead,
    unit_map _ (readW_measurable _), unit_smul _ hc0 ENNReal.ofReal_ne_top,
    Measure.map_apply (readW_measurable _) hS]
  exact h4

end CriticalFK.P1757
