import CriticalFK.P1870Mul
import MoT.S03A10BC

/-! P1870: the shift formula with a random place. For every fixed place the formula is known; the place is a function of the
sample, so it is approximated by simple functions: Fatou gives one inequality, the inverse shift the other one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1870
open S01 MoT.S03S2 P54

instance stdCyl : StandardBorelSpace CylinderField := LQGMetric.standardBorelSpace_distOn deletedPlane

abbrev Lik (E L : ℝ) : ℝ≥0∞ := S16.gaussianLikelihood E L

theorem continuous_lik (E : ℝ) : Continuous (Lik E) := by
  change Continuous fun L : ℝ => ENNReal.ofReal (Real.exp (L - E / 2))
  exact ENNReal.continuous_ofReal.comp (by fun_prop)
theorem lik_ne_zero (E L : ℝ) : Lik E L ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
theorem lik_ne_top (E L : ℝ) : Lik E L ≠ ∞ := ENNReal.ofReal_ne_top

/-- Continuity along weakly convergent sequences of fields. -/
def SeqCont (Φ : CylinderField × ℂ → ℝ≥0∞) : Prop :=
  ∀ (k : ℕ → CylinderField) (k₀ : CylinderField) (u : ℂ), u ≠ 0 → (∀ φ, Tendsto (fun n => k n φ) atTop (𝓝 (k₀ φ))) →
    Tendsto (fun n => Φ (k n, u)) atTop (𝓝 (Φ (k₀, u)))

abbrev regS (f : Test deletedPlane) (u : ℂ) : CylinderField := regular deletedPlane (seen f u)

theorem mul_zero_field {u : ℂ} (hu : u ≠ 0) : mulField ((0 : CylinderField), u) = 0 := by
  rw [mulField_eq _ hu]
  refine MoT.S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push (conf_mul_deleted hu).diff (conf_mul_deleted hu).inj (conf_mul_deleted hu).maps φ
  exact MoT.S06P3.comp_eval (conf_mul_deleted hu) hψ 0

theorem regS_eq (f : Test deletedPlane) {u : ℂ} (hu : u ≠ 0) : regS f u = mulField (regular deletedPlane f, u⁻¹) := by
  have h := P1433.mul_add 0 f.continuous (inv_ne_zero hu)
  rw [zero_add, mul_zero_field (inv_ne_zero hu), zero_add] at h
  exact h.symm

theorem tendsto_regS (f φ : Test deletedPlane) {u : ℕ → ℂ} {u₀ : ℂ} (h0 : u₀ ≠ 0) (hn : ∀ n, u n ≠ 0)
    (hu : Tendsto u atTop (𝓝 u₀)) : Tendsto (fun n => regS f (u n) φ) atTop (𝓝 (regS f u₀ φ)) := by
  rw [regS_eq f h0]
  have h := tendsto_mul (regular deletedPlane f) φ (inv_ne_zero h0) (hu.inv₀ h0)
  refine h.congr fun n => ?_
  rw [regS_eq f (hn n)]

theorem measurable_regS (f : Test deletedPlane) : Measurable (regS f) :=
  meas_reg (u := fun u w => f (u⁻¹ * w)) (f.continuous.measurable.comp ((measurable_inv.comp measurable_fst).mul measurable_snd))
    fun u => (seen_smooth f u).continuous.locallyIntegrable.locallyIntegrableOn _

theorem measurable_shifted (f : Test deletedPlane) : Measurable fun p : CylinderField × ℂ => (p.1 + regS f p.2, p.2) :=
  (meas_add measurable_fst ((measurable_regS f).comp measurable_snd)).prodMk measurable_snd

/-- The pairing of f with the field seen from the place. -/
def pr (f : Test deletedPlane) (p : CylinderField × ℂ) : ℝ := mulField p (dirTest f)
theorem measurable_pr (f : Test deletedPlane) : Measurable (pr f) := (MoT.S03F1.measurable_eval _).comp measurable_mulField

theorem pr_shift (f : Test deletedPlane) (k : CylinderField) {u : ℂ} (hu : u ≠ 0) :
    pr f (k + regS f u, u) = pr f (k, u) + S16.shiftEnergy f := by
  unfold pr
  rw [mul_seen k f hu, energy_reg]
  rfl

theorem pr_seen (f : Test deletedPlane) (k : CylinderField) {u : ℂ} (hu : u ≠ 0) :
    pr f (k, u) = k (dirTest (seenTest f hu)) := pair_seen k f hu

section
variable {P : Measure (CylinderField × ℂ)} [IsFiniteMeasure P] {B : Set ℂ} (hB0 : (0 : ℂ) ∉ B)
  (hP : ∀ᵐ p ∂P, p.2 ∈ B)

/-- The formula for the fixed places c in B. -/
def Fixed (P : Measure (CylinderField × ℂ)) (B : Set ℂ) (f : Test deletedPlane) : Prop :=
  ∀ c ∈ B, ∀ Φ : CylinderField × ℂ → ℝ≥0∞, Measurable Φ →
    ∫⁻ p, Φ (p.1 + regS f c, p.2) ∂P = ∫⁻ p, Φ p * Lik (S16.shiftEnergy f) (pr f (p.1, c)) ∂P

omit [IsFiniteMeasure P] in
theorem lintegral_simple (σ : SimpleFunc ℂ ℂ) {J : ℂ → CylinderField × ℂ → ℝ≥0∞} (hJ : ∀ c, Measurable (J c)) :
    ∫⁻ p, J (σ p.2) p ∂P = ∑ c ∈ σ.range, ∫⁻ p, {p : CylinderField × ℂ | σ p.2 = c}.indicator (J c) p ∂P := by
  have hm : ∀ c, MeasurableSet {p : CylinderField × ℂ | σ p.2 = c} := fun c =>
    measurable_snd (σ.measurableSet_fiber c)
  rw [← lintegral_finsetSum _ fun c _ => (hJ c).indicator (hm c)]
  refine lintegral_congr fun p => ?_
  rw [Finset.sum_eq_single_of_mem (σ p.2) (σ.mem_range_self _) fun c _ hc => indicator_of_notMem (fun h => hc h.symm) _]
  have h : p ∈ {q : CylinderField × ℂ | σ q.2 = σ p.2} := rfl
  exact (indicator_of_mem h (J (σ p.2))).symm

omit [IsFiniteMeasure P] in
theorem simple_eq {f : Test deletedPlane} (H : Fixed P B f) (σ : SimpleFunc ℂ ℂ) (hσ : ∀ u, σ u ∈ B)
    {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (p.1 + regS f (σ p.2), p.2) ∂P = ∫⁻ p, Φ p * Lik (S16.shiftEnergy f) (pr f (p.1, σ p.2)) ∂P := by
  have m1 : ∀ c, Measurable fun p : CylinderField × ℂ => Φ (p.1 + regS f c, p.2) := fun c =>
    hΦ.comp ((meas_add measurable_fst measurable_const).prodMk measurable_snd)
  have m2 : ∀ c, Measurable fun p : CylinderField × ℂ => Φ p * Lik (S16.shiftEnergy f) (pr f (p.1, c)) := fun c =>
    hΦ.mul ((continuous_lik _).measurable.comp ((measurable_pr f).comp (measurable_fst.prodMk measurable_const)))
  rw [lintegral_simple σ (J := fun c p => Φ (p.1 + regS f c, p.2)) m1,
    lintegral_simple σ (J := fun c p => Φ p * Lik (S16.shiftEnergy f) (pr f (p.1, c))) m2]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨u, rfl⟩ := SimpleFunc.mem_range.1 hc
  have hm : MeasurableSet {p : CylinderField × ℂ | σ p.2 = σ u} := measurable_snd (σ.measurableSet_fiber _)
  refine Eq.trans ?_ ((H _ (hσ u) ({p : CylinderField × ℂ | σ p.2 = σ u}.indicator Φ) (hΦ.indicator hm)).trans ?_)
  · refine lintegral_congr fun p => ?_
    by_cases h : σ p.2 = σ u
    · rw [indicator_of_mem (show p ∈ {p : CylinderField × ℂ | σ p.2 = σ u} from h),
        indicator_of_mem (show (p.1 + regS f (σ u), p.2) ∈ {p : CylinderField × ℂ | σ p.2 = σ u} from h)]
    · rw [indicator_of_notMem (show p ∉ {p : CylinderField × ℂ | σ p.2 = σ u} from h),
        indicator_of_notMem (show (p.1 + regS f (σ u), p.2) ∉ {p : CylinderField × ℂ | σ p.2 = σ u} from h)]
  · refine lintegral_congr fun p => ?_
    by_cases h : p ∈ {p : CylinderField × ℂ | σ p.2 = σ u}
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]

include hB0 hP

/-- One inequality, for bounded functions. -/
theorem le_bounded {f : Test deletedPlane} (H : Fixed P B f) {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ)
    (hc : SeqCont Φ) {M : ℝ≥0∞} (hM : M ≠ ∞) (hb : ∀ p, Φ p ≤ M) :
    ∫⁻ p, Φ p * Lik (S16.shiftEnergy f) (pr f p) ∂P ≤ ∫⁻ p, Φ (p.1 + regS f p.2, p.2) ∂P := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · have : P = 0 := by
      rw [← ae_eq_bot, ← Filter.empty_mem_iff_bot]
      filter_upwards [hP] with p hp using hp
    rw [this]; simp
  let σ : ℕ → SimpleFunc ℂ ℂ := fun n => SimpleFunc.approxOn id measurable_id B y0 hy0 n
  have hσ : ∀ n u, σ n u ∈ B := fun n u => SimpleFunc.approxOn_mem measurable_id hy0 n u
  have hlim : ∀ u ∈ B, Tendsto (fun n => σ n u) atTop (𝓝 u) := fun u hu =>
    SimpleFunc.tendsto_approxOn measurable_id hy0 (subset_closure hu)
  have hne : ∀ u ∈ B, u ≠ 0 := fun u hu h => hB0 (h ▸ hu)
  have e := fun n => simple_eq H (σ n) (hσ n) hΦ
  have mσ : ∀ n, Measurable fun p : CylinderField × ℂ => σ n p.2 := fun n => (σ n).measurable.comp measurable_snd
  have mL : ∀ n, Measurable fun p : CylinderField × ℂ => Φ p * Lik (S16.shiftEnergy f) (pr f (p.1, σ n p.2)) := fun n =>
    hΦ.mul ((continuous_lik _).measurable.comp ((measurable_pr f).comp (measurable_fst.prodMk (mσ n))))
  have mR : ∀ n, Measurable fun p : CylinderField × ℂ => Φ (p.1 + regS f (σ n p.2), p.2) := fun n =>
    hΦ.comp ((meas_add measurable_fst ((measurable_regS f).comp (mσ n))).prodMk measurable_snd)
  have lim1 : Tendsto (fun n => ∫⁻ p, Φ (p.1 + regS f (σ n p.2), p.2) ∂P) atTop (𝓝 (∫⁻ p, Φ (p.1 + regS f p.2, p.2) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => M) mR (fun n => ae_of_all _ fun p => hb _) ?_ ?_
    · rw [lintegral_const]; exact ENNReal.mul_ne_top hM (measure_ne_top _ _)
    · filter_upwards [hP] with p hp
      refine hc _ _ _ (hne _ hp) fun φ => ?_
      exact (tendsto_const_nhds (x := p.1 φ)).add (tendsto_regS f φ (hne _ hp) (fun n => hne _ (hσ n _)) (hlim _ hp))
  have lim2 : ∀ᵐ p ∂P, Φ p * Lik (S16.shiftEnergy f) (pr f p) =
      liminf (fun n => Φ p * Lik (S16.shiftEnergy f) (pr f (p.1, σ n p.2))) atTop := by
    filter_upwards [hP] with p hp
    refine (Tendsto.liminf_eq ?_).symm
    refine ENNReal.Tendsto.const_mul ?_ (Or.inl (lik_ne_zero _ _))
    exact ((continuous_lik _).tendsto _).comp (tendsto_mul p.1 (dirTest f) (hne _ hp) (hlim _ hp))
  rw [lintegral_congr_ae lim2]
  refine (lintegral_liminf_le mL).trans ?_
  simp only [← e]
  exact lim1.liminf_eq.le

theorem le_general {f : Test deletedPlane} (H : Fixed P B f) {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ)
    (hc : SeqCont Φ) : ∫⁻ p, Φ p * Lik (S16.shiftEnergy f) (pr f p) ∂P ≤ ∫⁻ p, Φ (p.1 + regS f p.2, p.2) ∂P := by
  have mL : Measurable fun p => Lik (S16.shiftEnergy f) (pr f p) := (continuous_lik _).measurable.comp (measurable_pr f)
  have sup : ∀ x : ℝ≥0∞, ⨆ j : ℕ, min x j = x := fun x => by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have e : ∫⁻ p, Φ p * Lik (S16.shiftEnergy f) (pr f p) ∂P =
      ⨆ j : ℕ, ∫⁻ p, min (Φ p) j * Lik (S16.shiftEnergy f) (pr f p) ∂P := by
    have mj : ∀ j : ℕ, Measurable fun p => min (Φ p) j * Lik (S16.shiftEnergy f) (pr f p) := fun j =>
      (hΦ.min measurable_const).mul mL
    have mono : Monotone fun (j : ℕ) p => min (Φ p) j * Lik (S16.shiftEnergy f) (pr f p) := fun i j hij p =>
      mul_le_mul_left (min_le_min le_rfl (Nat.cast_le.2 hij)) _
    rw [← lintegral_iSup mj mono]
    refine lintegral_congr fun p => ?_
    rw [← ENNReal.iSup_mul, sup]
  rw [e]
  refine iSup_le fun j => ?_
  refine (le_bounded hB0 hP H (Φ := fun p => min (Φ p) j) (hΦ.min measurable_const)
    (fun k k₀ u h0 h => (hc k k₀ u h0 h).min tendsto_const_nhds) (ENNReal.natCast_ne_top j) fun p => min_le_right _ _).trans ?_
  exact lintegral_mono fun p => min_le_left _ _

omit [IsFiniteMeasure P] hB0 hP in
theorem regS_neg (f : Test deletedPlane) (u : ℂ) : regS (-f) u = -regS f u := by
  have hl : ∀ g : Test deletedPlane, LocallyIntegrableOn (seen g u) (points deletedPlane) := fun g =>
    (seen_smooth g u).continuous.locallyIntegrable.locallyIntegrableOn _
  have h := reg_add (hl (-f)) (hl f)
  have e : (fun z => seen (-f) u z + seen f u z) = fun _ => 0 := by
    funext z; change -(f (u⁻¹ * z)) + f (u⁻¹ * z) = 0; ring
  rw [e, Lib.N25_2.regular_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

omit [IsFiniteMeasure P] hB0 hP in
theorem dirTest_negate (f : Test deletedPlane) : dirTest (-f) = -dirTest f := by
  ext z
  change dirTest (-f) z = -(dirTest f z)
  rw [MoT.S03J1.dirTest_neg, MoT.S03J1.dirTest_neg]
  have h : ∀ v w : ℂ, fderiv ℝ (fun z => -(f z)) w v = -(fderiv ℝ (f : ℂ → ℝ) w v) := fun v w => by
    rw [fderiv_fun_neg]; rfl
  change negLap (fun z => -(f z)) z = _
  unfold negLap d2
  simp only [h]
  rw [fderiv_fun_neg, fderiv_fun_neg, neg_apply, neg_apply]
  ring

omit [IsFiniteMeasure P] hB0 hP in
theorem pr_neg (f : Test deletedPlane) (p : CylinderField × ℂ) : pr (-f) p = -pr f p := by
  unfold pr; rw [dirTest_negate, map_neg]

omit [IsFiniteMeasure P] hB0 hP in
theorem energy_neg (f : Test deletedPlane) : S16.shiftEnergy (-f : Test deletedPlane) = S16.shiftEnergy f := P355.energy_neg f

theorem eq_cont {f : Test deletedPlane} (H : Fixed P B f) (H' : Fixed P B (-f)) {Φ : CylinderField × ℂ → ℝ≥0∞}
    (hΦ : Measurable Φ) (hc : SeqCont Φ) :
    ∫⁻ p, Φ (p.1 + regS f p.2, p.2) ∂P = ∫⁻ p, Φ p * Lik (S16.shiftEnergy f) (pr f p) ∂P := by
  refine le_antisymm ?_ (le_general hB0 hP H hΦ hc)
  set E := S16.shiftEnergy f with hE
  let Ψ : CylinderField × ℂ → ℝ≥0∞ := fun p => Φ (p.1 + regS f p.2, p.2) * Lik (-E) (pr f p)
  have mΨ : Measurable Ψ := (hΦ.comp (measurable_shifted f)).mul ((continuous_lik _).measurable.comp (measurable_pr f))
  have cΨ : SeqCont Ψ := fun k k₀ u hu h => by
    refine ENNReal.Tendsto.mul (hc _ _ _ hu fun φ => (h φ).add tendsto_const_nhds) (Or.inr (lik_ne_top _ _)) ?_
      (Or.inl (lik_ne_zero _ _))
    refine ((continuous_lik _).tendsto _).comp ?_
    simp only [pr_seen f _ hu]
    exact h _
  have h := le_general hB0 hP H' mΨ cΨ
  rw [energy_neg] at h
  refine Eq.trans_le ?_ (h.trans_eq ?_)
  · refine lintegral_congr fun p => ?_
    change _ = Φ _ * Lik (-E) (pr f p) * Lik E (pr (-f) p)
    rw [pr_neg, mul_assoc]
    have e : Lik (-E) (pr f p) * Lik E (-pr f p) = 1 := by
      change ENNReal.ofReal _ * ENNReal.ofReal _ = 1
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have : pr f p - -E / 2 + (-pr f p - E / 2) = 0 := by ring
      rw [this, Real.exp_zero, ENNReal.ofReal_one]
    rw [e, mul_one]
  · refine lintegral_congr_ae ?_
    filter_upwards [hP] with p hp
    have hne : p.2 ≠ 0 := fun h => hB0 (h ▸ hp)
    have e1 := pr_shift (-f) p.1 hne
    rw [pr_neg, pr_neg, energy_neg] at e1
    have e2 : p.1 + regS (-f) p.2 + regS f p.2 = p.1 := by rw [regS_neg, neg_add_cancel_right]
    change Φ (p.1 + regS (-f) p.2 + regS f p.2, p.2) * Lik (-E) (pr f (p.1 + regS (-f) p.2, p.2)) = _
    rw [e2]
    change Φ p * ENNReal.ofReal (Real.exp _) = Φ p * ENNReal.ofReal (Real.exp _)
    congr 3
    change _ = pr f (p.1, p.2) - E / 2
    linarith

/-- **The formula at the random place**, for all measurable functions. -/
theorem eq_all {f : Test deletedPlane} (H : Fixed P B f) (H' : Fixed P B (-f)) {Φ : CylinderField × ℂ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ p, Φ (p.1 + regS f p.2, p.2) ∂P = ∫⁻ p, Φ p * Lik (S16.shiftEnergy f) (pr f p) ∂P := by
  obtain ⟨e, he⟩ := MoT.S03A10B.exists_sep deletedPlane
  let ι : CylinderField × ℂ → (ℕ × ℕ → ℝ) × ℂ := fun p => (fun i => p.1 (e i), p.2)
  have mι : Measurable ι :=
    (measurable_pi_iff.2 fun i => (MoT.S03F1.measurable_eval (e i)).comp measurable_fst).prodMk measurable_snd
  have iι : Function.Injective ι := fun p q h =>
    Prod.ext (he _ _ fun i => congrFun (Prod.ext_iff.1 h).1 i) (Prod.ext_iff.1 h).2
  have hι := mι.measurableEmbedding iι
  have ms := measurable_shifted f
  have mL : Measurable fun p => Lik (S16.shiftEnergy f) (pr f p) := (continuous_lik _).measurable.comp (measurable_pr f)
  let ν₁ : Measure (CylinderField × ℂ) := P.map fun p => (p.1 + regS f p.2, p.2)
  let ν₂ : Measure (CylinderField × ℂ) := P.withDensity fun p => Lik (S16.shiftEnergy f) (pr f p)
  have i1 : ∀ {Φ : CylinderField × ℂ → ℝ≥0∞}, Measurable Φ → ∫⁻ p, Φ p ∂ν₁ = ∫⁻ p, Φ (p.1 + regS f p.2, p.2) ∂P :=
    fun h => lintegral_map h ms
  have i2 : ∀ {Φ : CylinderField × ℂ → ℝ≥0∞}, Measurable Φ →
      ∫⁻ p, Φ p ∂ν₂ = ∫⁻ p, Φ p * Lik (S16.shiftEnergy f) (pr f p) ∂P := fun h => by
    rw [lintegral_withDensity_eq_lintegral_mul _ mL h]
    exact lintegral_congr fun p => mul_comm _ _
  have f1 : IsFiniteMeasure ν₁ := inferInstance
  have key : ∀ {Φ : CylinderField × ℂ → ℝ≥0∞}, Measurable Φ → SeqCont Φ → ∫⁻ p, Φ p ∂ν₁ = ∫⁻ p, Φ p ∂ν₂ :=
    fun h hc => by rw [i1 h, i2 h]; exact eq_cont hB0 hP H H' h hc
  have f2 : IsFiniteMeasure ν₂ := ⟨by
    have h := key (Φ := fun _ => 1) measurable_const fun _ _ _ _ _ => tendsto_const_nhds
    rw [lintegral_one, lintegral_one] at h
    rw [← h]; exact measure_lt_top _ _⟩
  have hν : ν₁.map ι = ν₂.map ι := by
    have g1 : IsFiniteMeasure (ν₁.map ι) := inferInstance
    have g2 : IsFiniteMeasure (ν₂.map ι) := inferInstance
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun G => ?_
    have mG : Measurable fun x => (G x : ℝ≥0∞) := (ENNReal.continuous_coe.comp G.continuous).measurable
    rw [lintegral_map mG mι, lintegral_map mG mι]
    refine key (mG.comp mι) fun k k₀ u _ h => ?_
    have h2 : Tendsto (fun n => ι (k n, u)) atTop (𝓝 (ι (k₀, u))) :=
      (tendsto_pi_nhds.2 fun i => h (e i)).prodMk_nhds tendsto_const_nhds
    exact ((ENNReal.continuous_coe.comp G.continuous).tendsto _).comp h2
  have hν2 : ν₁ = ν₂ := by rw [← hι.comap_map ν₁, hν, hι.comap_map]
  rw [← i1 hΦ, ← i2 hΦ, hν2]

end

end CriticalFK.P1870
