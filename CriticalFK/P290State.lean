import CriticalFK.P290Code
import CriticalFK.P290Fun
import CriticalFK.P283State

/-! P290, 20: the state of a piece converges, when the fields converge, the outer length does not vanish, and the codes stay near a
compact set of good states. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.S04 (DiskState StripField finiteVersion)
open CriticalFK.P283 (disc)
open CriticalFK.P99 (Conv)

/-! ## The parts of a state -/

theorem state_len (γ : ℝ) (h : HField) : (state γ h).2.2 = finiteVersion (disc γ (canon γ h)) := by
  show finiteVersion ((S04.stripLength γ (chg γ quantumStrip Complex.exp (canon γ h))).map S04.compactify) = _
  rw [P283.strip_len]
  congr 2
  exact S06P9.ofStrip_toStrip γ _

theorem fv_null {μ : Measure ℂ} {A : Set ℂ} (h : μ A = 0) : (finiteVersion μ : Measure ℂ) A = 0 := by
  by_cases hf : IsFiniteMeasure μ
  · rw [show finiteVersion μ = ⟨μ, hf⟩ from dite_eq_left hf]; exact h
  · rw [show finiteVersion μ = 0 from dite_eq_right hf]; simp

theorem ball_meas : MeasurableSet {w : ℂ | ‖w‖ ≤ 1} := measurableSet_le measurable_norm measurable_const

theorem state_ball {γ : ℝ} (hγ : γ ≤ 2) (h : HField) :
    ((state γ h).2.1 : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0 ∧ ((state γ h).2.2 : Measure ℂ) {w | ‖w‖ ≤ 1}ᶜ = 0 := by
  constructor
  · refine fv_null ?_
    rw [Measure.map_apply P98.measurable_compactify ball_meas.compl]
    refine measure_mono_null (fun z hz => ?_) (P98.area_off γ _ hγ)
    exact fun hzs => hz (P283.cayley_norm (P98.exp_im_pos hzs).le)
  · rw [state_len]
    refine fv_null ?_
    rw [P283.disc_set γ _ ball_meas.compl (T := ∅) fun x _ => ?_, measure_empty]
    exact iff_of_false (fun h => h (P283.cayley_norm (by simp))) (notMem_empty x)

theorem canon_eq_dil (γ : ℝ) (h : HField) : canon γ h = dil γ (medianRadius γ h) h := rfl

theorem canon_mem {γ : ℝ} (M : NSet γ) {h : HField} (hh : h ∈ M.N) : canon γ h ∈ M.N := by
  rw [canon_eq_dil]; exact (M.inv _ (P285.med_pos (M.reg _ hh).2) h).2 hh

theorem conv_dil {γ a : ℕ → ℝ} {a₀ : ℝ} (hγ : Tendsto γ atTop (𝓝 2)) (ha : ∀ n, 0 < a n) (ha₀ : 0 < a₀) (h : Tendsto a atTop (𝓝 a₀))
    {k : ℕ → HField} {k₀ : HField} (hk : Conv k k₀) : Conv (fun n => dil (γ n) (a n) (k n)) (dil 2 a₀ k₀) := by
  have c2 := P99.conv_aff (k := fun _ => 0) (k₀ := 0) hγ two_ne_zero (h.log ha₀.ne') tendsto_const_nhds hk
  have e : ∀ {r : ℝ}, 0 < r → For.affChart (Real.exp (Real.log r)) 0 = mulChart (r : ℂ) := fun h => by
    funext z; simp [For.affChart, mulChart, Real.exp_log h]
  simp only [e ha₀, fun n => e (ha n)] at c2
  exact c2

/-! ## The scale of the piece stays bounded -/

/-- The window `1 ≤ |x| ≤ 2`. -/
def Wn : Set ℝ := {x | 1 ≤ |x| ∧ |x| ≤ 2}

/-- The window in the canonical chart. -/
theorem win_canon {γ : ℝ} {h : HField} (H : Reg γ h) : lenM γ h Wn = lenM γ (canon γ h) {x | 1 ≤ medianRadius γ h * |x| ∧ medianRadius γ h * |x| ≤ 2} := by
  have hr := P285.med_pos H.2
  rw [show canon γ h = chg γ hWin (mulChart (medianRadius γ h)) h from rfl, H.1 _ hr, Measure.map_apply (measurable_const_mul _)]
  · congr 1
    ext x
    show _ ↔ 1 ≤ medianRadius γ h * |(medianRadius γ h)⁻¹ * x| ∧ medianRadius γ h * |(medianRadius γ h)⁻¹ * x| ≤ 2
    rw [abs_mul, abs_of_pos (inv_pos.2 hr), ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]; rfl
  · have : Continuous fun x : ℝ => medianRadius γ h * |x| := continuous_const.mul continuous_abs
    exact ((isClosed_le continuous_const this).inter (isClosed_le this continuous_const)).measurableSet

variable {γ : ℕ → ℝ} {k : ℕ → HField} {k₀ : HField} {M : ∀ n, NSet (γ n)} {M₂ : NSet 2}

theorem scale_bdd (hM : ∀ n, k n ∈ (M n).N) (hat : ∀ h ∈ M₂.N, ∀ x, lenM 2 h {x} = 0) {η : ℝ≥0∞} (hη : 0 < η)
    (hw : ∀ n, η ≤ lenM (γ n) (k n) Wn) {h : HField} (hh : h ∈ M₂.N) (hL : Tendsto (fun n => (state (γ n) (k n)).2.2) atTop (𝓝 (state 2 h).2.2)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop, medianRadius (γ n) (k n) ∈ Icc R⁻¹ R := by
  simp only [state_len] at hL
  have g : ∀ n, P285.Good (γ n) (canon (γ n) (k n)) := fun n => ((M n).reg _ (canon_mem _ (hM n))).2
  have hc := canon_mem M₂ hh
  have g₀ : P285.Good 2 (canon 2 h) := (M₂.reg _ hc).2
  have ha := hat _ hc
  have pr := fun n => P285.med_pos ((M n).reg _ (hM n)).2
  set μ := lenM 2 (canon 2 h) with hμ
  have fin : IsFiniteMeasure μ := ⟨by rw [hμ, P285.lenM_univ]; exact ENNReal.add_lt_top.2 ⟨(g₀ _).2, (g₀ _).2⟩⟩
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  -- small intervals about 0
  obtain ⟨a, ha0, hsm⟩ : ∃ a : ℝ, 0 < a ∧ μ (Icc (-a) a) < η := by
    have h1 : Tendsto (fun n : ℕ => μ (Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (⋂ n : ℕ, Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))))) :=
      tendsto_measure_iInter_atTop (fun n => measurableSet_Icc.nullMeasurableSet)
        (fun m n hmn => Icc_subset_Icc (neg_le_neg (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)))
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn))) ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ n : ℕ, Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) = {0} := by
      ext x
      simp only [mem_iInter, mem_singleton_iff]
      refine ⟨fun H => ?_, fun H n => by rw [H]; exact ⟨by simp; positivity, by positivity⟩⟩
      by_contra hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
      exact absurd (abs_le.2 (H n)) (not_le.2 hn)
    rw [h2, ha 0] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hη)).exists
    exact ⟨_, by positivity, hn⟩
  -- small intervals about ∞
  obtain ⟨b, hb0, hbg⟩ : ∃ b : ℝ, 0 < b ∧ μ univ < μ (Icc (-b) b) + η := by
    have h1 : Tendsto (fun n : ℕ => μ (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))) atTop (𝓝 (μ (⋃ n : ℕ, Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)))) :=
      tendsto_measure_iUnion_atTop fun m n hmn => Icc_subset_Icc (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                                                                     linarith) (by have : (m : ℝ) ≤ n := by exact_mod_cast hmn
                                                                                   linarith)
    have h2 : (⋃ n : ℕ, Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact mem_iUnion.2 ⟨n, abs_le.1 (by linarith)⟩
    rw [h2] at h1
    have h3 := (h1.add_const η).eventually (lt_mem_nhds (ENNReal.lt_add_right (measure_ne_top μ univ) hη.ne'))
    obtain ⟨n, hn⟩ := h3.exists
    exact ⟨_, by positivity, hn⟩
  have ta := P283.icc_tendsto g g₀ hL ha ha0
  have tb := P283.icc_tendsto g g₀ hL ha hb0
  have tu : Tendsto (fun n => lenM (γ n) (canon (γ n) (k n)) univ) atTop (𝓝 (μ univ)) := by
    have := P283.univ_tendsto g g₀ hL (A := univ) (by simp)
    simpa only [P283.disc_univ] using this
  have ub : ∀ᶠ n in atTop, lenM (γ n) (canon (γ n) (k n)) univ < lenM (γ n) (canon (γ n) (k n)) (Icc (-b) b) + η := by
    exact tu.eventually_lt (tb.add_const η) hbg
  refine ⟨max 1 (max (2 / a) b), le_max_left _ _, ?_⟩
  have hR : (0 : ℝ) < max 1 (max (2 / a) b) := one_pos.trans_le (le_max_left _ _)
  filter_upwards [ta.eventually (gt_mem_nhds hsm), ub] with n h1 h2
  have hw' := hw n
  rw [win_canon ((M n).reg _ (hM n))] at hw'
  have hp := pr n
  set r := medianRadius (γ n) (k n)
  constructor
  · by_contra hr
    have hr1 : r < b⁻¹ := (not_le.1 hr).trans_le (inv_anti₀ hb0 ((le_max_right _ _).trans (le_max_right _ _)))
    have hd : Disjoint (Icc (-b) b) {x : ℝ | 1 ≤ r * |x| ∧ r * |x| ≤ 2} := disjoint_left.2 fun x hx hx' => by
      have : |x| ≤ b := abs_le.2 hx
      have h5 : r * |x| < 1 := by
        calc r * |x| ≤ r * b := by gcongr
          _ < b⁻¹ * b := by gcongr
          _ = 1 := inv_mul_cancel₀ hb0.ne'
      exact absurd hx'.1 (not_le.2 h5)
    have h4 := measure_union (μ := lenM (γ n) (canon (γ n) (k n))) hd ((isClosed_le continuous_const (continuous_const.mul continuous_abs)).inter
      (isClosed_le (continuous_const.mul continuous_abs) continuous_const)).measurableSet
    have h5 := measure_mono (μ := lenM (γ n) (canon (γ n) (k n))) (subset_univ (Icc (-b) b ∪ {x : ℝ | 1 ≤ r * |x| ∧ r * |x| ≤ 2}))
    rw [h4] at h5
    exact absurd ((add_le_add le_rfl hw').trans h5) (not_le.2 h2)
  · by_contra hr
    have hr1 : 2 / a < r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (not_le.1 hr)
    refine absurd (hw'.trans (measure_mono fun x hx => ?_)) (not_le.2 h1)
    refine abs_le.1 (le_of_mul_le_mul_left ?_ hp)
    have := (div_lt_iff₀ ha0).1 hr1
    exact hx.2.trans this.le

/-- **The state of a piece converges.** -/
theorem piece_state (hγ : ∀ n, γ n ≤ 2) (lim : Tendsto γ atTop (𝓝 2)) (hk : Conv k k₀) (hM : ∀ n, k n ∈ (M n).N)
    (hat : ∀ h ∈ M₂.N, ∀ x, lenM 2 h {x} = 0) {η : ℝ≥0∞} (hη : 0 < η) (hw : ∀ n, η ≤ lenM (γ n) (k n) Wn)
    (hc : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ h ∈ M₂.N, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m => code (state (γ (ns (φ m))) (k (ns (φ m))))) atTop (𝓝 (code (state 2 h)))) :
    k₀ ∈ M₂.N ∧ Tendsto (fun n => state (γ n) (k n)) atTop (𝓝 (state 2 k₀)) := by
  have key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → k₀ ∈ M₂.N ∧ ∃ ms : ℕ → ℕ, Tendsto (fun m => state (γ (ns (ms m))) (k (ns (ms m)))) atTop (𝓝 (state 2 k₀)) := by
    intro ns hns
    obtain ⟨h, hh, φ, hφ, h1⟩ := hc ns hns
    have hj : Tendsto (fun m => ns (φ m)) atTop atTop := hns.comp hφ.tendsto_atTop
    have h2 := conv_of_code (fun m => state_ball (hγ _) _) (state_ball le_rfl _) h1
    obtain ⟨R, hR, hb⟩ := scale_bdd (γ := fun m => γ (ns (φ m))) (k := fun m => k (ns (φ m))) (M := fun m => M (ns (φ m))) (fun m => hM _) hat hη
      (fun m => hw _) hh ((continuous_snd.tendsto _).comp h2.2)
    obtain ⟨a, ha, χ, hχ, h3⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
    have ha0 : 0 < a := (inv_pos.2 (one_pos.trans_le hR)).trans_le ha.1
    have hi : Tendsto (fun m => ns (φ (χ m))) atTop atTop := hj.comp hχ.tendsto_atTop
    have pr : ∀ n, 0 < medianRadius (γ n) (k n) := fun n => P285.med_pos ((M n).reg _ (hM n)).2
    -- the canonical fields converge
    have c1 : Conv (fun m => canon (γ (ns (φ (χ m)))) (k (ns (φ (χ m))))) (dil 2 a k₀) :=
      conv_dil (a := fun m => medianRadius (γ (ns (φ (χ m)))) (k (ns (φ (χ m))))) (lim.comp hi) (fun m => pr _) ha0 h3 (fun ψ => (hk ψ).comp hi)
    have c2 : Conv (fun m => (state (γ (ns (φ (χ m)))) (k (ns (φ (χ m))))).1) (chg 2 quantumStrip Complex.exp (dil 2 a k₀)) :=
      P99.conv_chg S06O2.conf_exp (lim.comp hi) two_ne_zero c1
    have e1 : chg 2 quantumStrip Complex.exp (dil 2 a k₀) = (state 2 h).1 := by
      refine LQGMetric.injective_pairJ quantumStrip (funext fun c => ?_)
      exact tendsto_nhds_unique (c2 (LQGMetric.comb quantumStrip c)) ((h2.1 c).comp hχ.tendsto_atTop)
    have e2 : dil 2 a k₀ = canon 2 h := by
      have := congrArg (chg 2 hWin Complex.log) e1
      have r1 : chg 2 hWin Complex.log (chg 2 quantumStrip Complex.exp (dil 2 a k₀)) = dil 2 a k₀ := S06P9.ofStrip_toStrip 2 _
      have r2 : chg 2 hWin Complex.log (state 2 h).1 = canon 2 h := S06P9.ofStrip_toStrip 2 _
      rwa [r1, r2] at this
    have hk0 : k₀ ∈ M₂.N := (M₂.inv a ha0 k₀).1 (by rw [e2]; exact canon_mem _ hh)
    have e3 : state 2 k₀ = state 2 h := by
      rw [← (M₂.reg _ hk0).state_dil le_rfl ha0, e2, canon_eq_dil, (M₂.reg _ hh).state_dil le_rfl (P285.med_pos (M₂.reg _ hh).2)]
    refine ⟨hk0, φ ∘ χ, ?_⟩
    rw [e3]
    refine Tendsto.prodMk_nhds ?_ (h2.2.comp hχ.tendsto_atTop)
    rw [e1] at c2
    exact (P99.tendsto_dist_iff quantumStrip).2 c2
  exact ⟨(key id tendsto_id).1, tendsto_of_subseq_tendsto fun ns hns => (key ns hns).2⟩

end CriticalFK.P290
