import CriticalFK.P290Lim
import CriticalFK.P290Code
import CriticalFK.P290Fun
import CriticalFK.P290Inten

/-! P290, 22: three kinds of beads which are rare for the intensity, uniformly for `γ → 2`: large perimeter with one short bank, and
states whose code is not near a compact set of good states. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.S04 (DiskState)
open CriticalFK.P287 (lim2 near_lim per)
open CriticalFK.P285 (pr st)

theorem lim2_seq {p : ℝ → Prop} (h : ∀ γ : ℕ → ℝ, (∀ n, Near (γ n)) → Tendsto γ atTop (𝓝 2) → ∀ᶠ n in atTop, p (γ n)) : ∀ᶠ γ in lim2, p γ := by
  have : lim2.IsCountablyGenerated := by unfold lim2; infer_instance
  by_contra hc
  obtain ⟨x, hx, h1⟩ := Filter.exists_seq_forall_of_frequently (not_eventually.1 hc |>.and_eventually near_lim)
  obtain ⟨n, hn⟩ := (h x (fun n => (h1 n).2) (hx.mono_right P287.lim2_le)).exists
  exact (h1 n).1 hn

theorem per_toReal {γ : ℝ} {h : HField} (H : P285.Good γ h) : (per γ h).toReal = (len γ .left h).toReal + (len γ .right h).toReal :=
  ENNReal.toReal_add (H _).2.ne (H _).2.ne

theorem measurable_per (γ : ℝ) : Measurable (per γ) := (P287.measurable_len γ .left).add (P287.measurable_len γ .right)
theorem meas_big (γ c : ℝ) : MeasurableSet {h : HField | ENNReal.ofReal c ≤ per γ h} := measurableSet_le measurable_const (measurable_per γ)

/-- Beads with large perimeter have finite mass. -/
theorem per_fin (hL : Q3_lengths) (hQ : Q3_limit) {c : ℝ} (hc : 0 < c) : Bd 2 {h | ENNReal.ofReal c ≤ per 2 h} < ⊤ := by
  obtain ⟨d, -, h1⟩ := expo_bounds hL hQ
  obtain ⟨Φ, -, h2⟩ := (h1.self_of_nhdsWithin (show (2 : ℝ) ∈ {γ | Near γ} from P285.near_two) : _)
  have hm : Measurable fun h : HField => 1 - POIA.nexp (per 2 h) := measurable_const.sub (measurable_nexp.comp ((P287.measurable_len 2 .left).add (P287.measurable_len 2 .right)))
  have h3 := mul_meas_ge_le_lintegral₀ (μ := Bd 2) hm.aemeasurable (1 - POIA.nexp (ENNReal.ofReal c))
  rw [h2] at h3
  have hp : 0 < 1 - POIA.nexp (ENNReal.ofReal c) := by
    rw [POIA.nexp_ofReal hc.le, tsub_pos_iff_lt, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by simpa using hc)
  have h4 : Bd 2 {h | ENNReal.ofReal c ≤ per 2 h} ≤ Bd 2 {x | 1 - POIA.nexp (ENNReal.ofReal c) ≤ 1 - POIA.nexp (per 2 x)} :=
    measure_mono fun h hh => tsub_le_tsub_left (POIA.nexp_antitone hh) _
  refine h4.trans_lt (lt_top_iff_ne_top.2 fun h5 => ?_)
  rw [h5, ENNReal.mul_top hp.ne'] at h3
  exact absurd (top_le_iff.1 h3) ENNReal.ofReal_ne_top

/-- **Large perimeter and one short bank.** -/
theorem small_side (hL : Q3_lengths) (hQ : Q3_limit) {c : ℝ} (hc : 0 < c) {ε : ℝ≥0∞} (hε : 0 < ε) (s : Side) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ γ in lim2, Bd γ {h | c ≤ (per γ h).toReal ∧ (len γ s h).toReal ≤ η} ≤ ε := by
  let ψ : ℕ → ℝ → ℝ := fun n x => max 0 (min 1 (2 - ((n : ℝ) + 1) * x))
  have hψ : ∀ n, Continuous (ψ n) := fun n => by fun_prop
  have ψ0 : ∀ n x, 0 ≤ ψ n x := fun n x => le_max_left _ _
  have ψ1 : ∀ n x, ψ n x ≤ 1 := fun n x => max_le zero_le_one (min_le_left _ _)
  let f : ℕ → DiskState × (ℝ × ℝ) → ℝ := fun n q => ramp c (pr s.opp q.2) * ψ n (pr s q.2)
  have f0 : ∀ n q, 0 ≤ f n q := fun n q => mul_nonneg (ramp_mem _ _).1 (ψ0 _ _)
  have f1 : ∀ n q, f n q ≤ 1 := fun n q => mul_le_one₀ (ramp_mem _ _).2 (ψ0 _ _) (ψ1 _ _)
  have cf : ∀ n, Continuous (f n) := fun n =>
    ((ramp_cont c).comp ((P285.continuous_pr _).comp continuous_snd)).mul ((hψ n).comp ((P285.continuous_pr _).comp continuous_snd))
  have mf : ∀ n, Measurable (f n) := fun n =>
    (((ramp_cont c).comp (P285.continuous_pr _)).measurable.comp measurable_snd).mul (((hψ n).comp (P285.continuous_pr _)).measurable.comp measurable_snd)
  have mF : ∀ n, Measurable fun x : HField => ENNReal.ofReal (f n (st 2 x, sideLens 2 x)) := fun n =>
    ((mf n).comp ((P285.measurable_st 2).prodMk (P285.measurable_sideLens 2))).ennreal_ofReal
  -- the limit law
  have t0 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n (st 2 x, sideLens 2 x)) ∂Bd 2) atTop (𝓝 (∫⁻ _, 0 ∂Bd 2)) := by
    refine tendsto_lintegral_of_dominated_convergence ({h | ENNReal.ofReal (c / 4) ≤ per 2 h}.indicator 1) mF (fun n => ?_) ?_ ?_
    · filter_upwards [P285.ae_good hL P285.near_two] with x hx
      by_cases h : x ∈ {h | ENNReal.ofReal (c / 4) ≤ per 2 h}
      · rw [indicator_of_mem h]; exact ENNReal.ofReal_le_one.2 (f1 _ _)
      · rw [indicator_of_notMem h]
        have h1 : (len 2 s.opp x).toReal ≤ c / 4 := by
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (not_le.1 h).le)
          cases s
          · exact self_le_add_left _ _
          · exact self_le_add_right _ _
        show ENNReal.ofReal (ramp c (pr s.opp (sideLens 2 x)) * _) ≤ 0
        rw [P285.pr_sideLens, ramp_zero hc h1, zero_mul]; simp
    · rw [lintegral_indicator_one (meas_big 2 (c / 4))]
      exact (per_fin hL hQ (by positivity)).ne
    · filter_upwards [P285.ae_good hL P285.near_two] with x hx
      have hp : 0 < (len 2 s x).toReal := ENNReal.toReal_pos (hx s).1.ne' (hx s).2.ne
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (len 2 s x).toReal)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h2 : 2 - ((n : ℝ) + 1) * (len 2 s x).toReal ≤ 0 := by
        have h3 := (div_lt_iff₀ hp).1 hN
        have h4 : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      show 0 = ENNReal.ofReal (_ * max 0 (min 1 (2 - ((n : ℝ) + 1) * pr s (sideLens 2 x))))
      rw [P285.pr_sideLens, P285.pr_sideLens, max_eq_left ((min_le_right _ _).trans h2), mul_zero]; simp
  rw [lintegral_zero] at t0
  obtain ⟨n, hn⟩ := ((t0.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop ⌈2 / c⌉₊)).exists
  have hn2 : 1 / ((n : ℝ) + 1) ≤ c / 2 := by
    have := (Nat.le_ceil (2 / c)).trans (show ((⌈2 / c⌉₊ : ℕ) : ℝ) ≤ n by exact_mod_cast hn.2)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := (div_le_iff₀ hc).1 this
    nlinarith
  refine ⟨1 / ((n : ℝ) + 1), by positivity, lim2_seq fun γ hγ h => ?_⟩
  have t1 := lint_limit_side hL hQ hγ h s.opp (cf n) (mf n) (f0 n) (f1 n) (a := c / 4) (by positivity) fun d p hp => by
    show ramp c (pr s.opp p) * _ = 0
    rw [ramp_zero hc hp, zero_mul]
  filter_upwards [t1.eventually (gt_mem_nhds hn.1)] with m hm
  refine le_trans ?_ hm.le
  rw [← lintegral_indicator_one (by
    exact (measurableSet_le measurable_const ((P287.measurable_len _ .left).add (P287.measurable_len _ .right)).ennreal_toReal).inter
      (measurableSet_le (P287.measurable_len _ s).ennreal_toReal measurable_const))]
  refine lintegral_mono_ae ((P285.ae_good hL (hγ m)).mono fun x hx => ?_)
  by_cases hh : x ∈ {h | c ≤ (per (γ m) h).toReal ∧ (len (γ m) s h).toReal ≤ 1 / ((n : ℝ) + 1)}
  swap
  · rw [indicator_of_notMem hh]; exact zero_le
  rw [indicator_of_mem hh]
  obtain ⟨a, b⟩ := hh
  rw [per_toReal hx] at a
  have a' : c / 2 ≤ (len (γ m) s.opp x).toReal := by
    have := b.trans hn2
    cases s
    · show _ ≤ (len (γ m) .right x).toReal; linarith
    · show _ ≤ (len (γ m) .left x).toReal; linarith
  have b' : 1 ≤ 2 - ((n : ℝ) + 1) * (len (γ m) s x).toReal := by
    have := (le_div_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)).1 b
    linarith
  show 1 ≤ ENNReal.ofReal (ramp c (pr s.opp (sideLens (γ m) x)) * max 0 (min 1 (2 - ((n : ℝ) + 1) * pr s (sideLens (γ m) x))))
  rw [P285.pr_sideLens, P285.pr_sideLens, ramp_one hc a', min_eq_left b', max_eq_right zero_le_one]; simp

/-- **Codes near a compact set of good states.** -/
theorem near_code (hL : Q3_lengths) (hQ : Q3_limit) (hC : Q3_chain) (M₂ : NSet 2) (hM₂ : ∀ᵐ h ∂Bd 2, h ∈ M₂.N) {c : ℝ} (hc : 0 < c) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set Code, IsCompact K ∧ K ⊆ (fun h => code (state 2 h)) '' M₂.N ∧ ∀ κ : Code → ℝ, Continuous κ → (∀ y, 0 ≤ κ y) → (∀ y ∈ K, κ y = 0) →
      ∀ j : ℕ, ∀ᶠ γ in lim2, Bd γ {h | c ≤ (per γ h).toReal ∧ 1 / ((j : ℝ) + 1) ≤ κ (code (st γ h))} ≤ ε := by
  have mS : MeasurableSet {h : HField | ENNReal.ofReal (c / 4) ≤ per 2 h} :=
    measurableSet_le measurable_const ((P287.measurable_len 2 .left).add (P287.measurable_len 2 .right))
  let μ := (Bd 2).restrict {h : HField | ENNReal.ofReal (c / 4) ≤ per 2 h}
  have hμ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact per_fin hL hQ (by positivity)⟩
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have mT : Measurable fun h : HField => code (st 2 h) := measurable_code.comp (P285.measurable_st 2)
  obtain ⟨ε', h0, h1⟩ := exists_between hε
  obtain ⟨K, hK, hKN, hKμ⟩ := exists_compact μ mT M₂.meas h0.ne'
  refine ⟨K, hK, fun y hy => ?_, fun κ hκ κ0 κK j => lim2_seq fun γ hγ h => ?_⟩
  · obtain ⟨h, hh, e⟩ := hKN hy
    exact ⟨h, hh, by rw [← e]; exact congrArg code (P285.state_eq_st (M₂.reg _ hh).2)⟩
  let m : DiskState → ℝ := fun d => (d.2.2 : Measure ℂ).real univ
  have cm : Continuous m := by
    have : Continuous fun μ : FiniteMeasure ℂ => (μ.mass : ℝ) := NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
    exact this.comp continuous_snd.snd
  let G : DiskState → ℝ := fun d => ramp c (m d) * min 1 (((j : ℝ) + 1) * κ (code d))
  have hG : Continuous G := ((ramp_cont c).comp cm).mul (continuous_const.min (continuous_const.mul (hκ.comp code_cont)))
  have g0 : ∀ d, 0 ≤ min 1 (((j : ℝ) + 1) * κ (code d)) := fun d => le_min zero_le_one (mul_nonneg (by positivity) (κ0 _))
  have G0 : ∀ d, 0 ≤ G d := fun d => mul_nonneg (ramp_mem _ _).1 (g0 d)
  have G1 : ∀ d, G d ≤ 1 := fun d => mul_le_one₀ (ramp_mem _ _).2 (g0 d) (min_le_left _ _)
  have mm : ∀ {γ : ℝ}, Near γ → ∀ᵐ x ∂Bd γ, P285.Good γ x ∧ m (st γ x) = (per γ x).toReal := fun hγ => by
    filter_upwards [P285.ae_good hL hγ, P285.ae_per hL hC hγ] with x a b
    refine ⟨a, ?_⟩
    show (((st _ x).2.2 : Measure ℂ) univ).toReal = _
    exact congrArg ENNReal.toReal b
  have t1 := lint_limit hL hQ hC hγ h hG G0 G1 (c := c / 4) (by positivity) fun d hd => by
    show ramp c (m d) * _ = 0
    rw [ramp_zero hc hd, zero_mul]
  have h2 : ∫⁻ x, ENNReal.ofReal (G (st 2 x)) ∂Bd 2 ≤ ε' := by
    refine le_trans ?_ hKμ
    have mE : MeasurableSet (M₂.N \ (fun h => code (st 2 h)) ⁻¹' K) := M₂.meas.diff (mT hK.measurableSet)
    rw [Measure.restrict_apply mE, ← lintegral_indicator_one (mE.inter mS)]
    refine lintegral_mono_ae ?_
    filter_upwards [hM₂, mm P285.near_two] with x a b
    by_cases k : x ∈ (M₂.N \ (fun h => code (st 2 h)) ⁻¹' K) ∩ {h | ENNReal.ofReal (c / 4) ≤ per 2 h}
    · rw [indicator_of_mem k]; exact ENNReal.ofReal_le_one.2 (G1 _)
    · rw [indicator_of_notMem k]
      have : G (st 2 x) = 0 := by
        by_cases k1 : code (st 2 x) ∈ K
        · show _ * min 1 (_ * κ (code (st 2 x))) = 0
          rw [κK _ k1, mul_zero, min_eq_right zero_le_one, mul_zero]
        · have k2 : ¬ ENNReal.ofReal (c / 4) ≤ per 2 x := fun h => k ⟨⟨a, k1⟩, h⟩
          show ramp c (m (st 2 x)) * _ = 0
          rw [b.2, ramp_zero hc (ENNReal.toReal_le_of_le_ofReal (by positivity) (not_le.1 k2).le), zero_mul]
      rw [this]; simp
  filter_upwards [t1.eventually (gt_mem_nhds (h2.trans_lt h1))] with n hn
  refine le_trans ?_ hn.le
  have mE : MeasurableSet {h | c ≤ (per (γ n) h).toReal ∧ 1 / ((j : ℝ) + 1) ≤ κ (code (st (γ n) h))} :=
    (measurableSet_le measurable_const ((P287.measurable_len _ .left).add (P287.measurable_len _ .right)).ennreal_toReal).inter
      (measurableSet_le measurable_const (hκ.measurable.comp (measurable_code.comp (P285.measurable_st _))))
  rw [← lintegral_indicator_one mE]
  refine lintegral_mono_ae ((mm (hγ n)).mono fun x hx => ?_)
  by_cases hh : x ∈ {h | c ≤ (per (γ n) h).toReal ∧ 1 / ((j : ℝ) + 1) ≤ κ (code (st (γ n) h))}
  swap
  · rw [indicator_of_notMem hh]; exact zero_le
  rw [indicator_of_mem hh]
  obtain ⟨a, b⟩ := hh
  have b' : 1 ≤ ((j : ℝ) + 1) * κ (code (st (γ n) x)) := by
    have := (div_le_iff₀ (show (0 : ℝ) < (j : ℝ) + 1 by positivity)).1 b
    linarith
  show 1 ≤ ENNReal.ofReal (ramp c (m (st (γ n) x)) * min 1 _)
  rw [hx.2, ramp_one hc (by linarith), min_eq_left b']; simp

end CriticalFK.P290
