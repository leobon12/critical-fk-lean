import CriticalFK.P287Mass
import CriticalFK.P287Moment
import MoT.S04C3A
import MoT.S15O1C

/-! P287, 10: `S41.Q4_tail` from `Q3_lengths` and `Q3_limit`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P287
open CriticalFK.S41

/-- The index `2/κ` of the lengths of the chains of the first cut. -/
def ix (γ : ℝ) : ℝ := rate γ (beadWeight γ)

theorem ix_eq {γ : ℝ} (hγ : Near γ) : ix γ = 2 / γ ^ 2 := rate_bead (near_pos hγ).ne'

theorem ix_half {γ : ℝ} (hγ : Near γ) : 1 / 2 ≤ ix γ := by
  have := near_pos hγ
  rw [ix_eq hγ, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [hγ.2]

theorem ix_tendsto : Tendsto ix lim2 (𝓝 (1 / 2)) := by
  have h : Tendsto (fun γ : ℝ => 2 / γ ^ 2) lim2 (𝓝 (2 / 2 ^ 2)) :=
    (tendsto_const_nhds.div (tendsto_id.pow 2) (by norm_num)).mono_left lim2_le
  norm_num at h
  exact h.congr' (near_lim.mono fun γ hγ => (ix_eq hγ).symm)

/-- The constant of the Laplace exponent. -/
def cs (s : Side) (γ : ℝ) : ℝ := 2 / γ * (mom γ (beadWeight γ) (len γ s)).toReal * (Real.Gamma (1 - ix γ) / ix γ)

theorem near_two : Near 2 := ⟨sqrt_lt, le_rfl⟩

/-- The constants stay in a compact part of `(0,∞)`. -/
theorem cs_bounds (h1 : Q3_lengths) (h2 : Q3_limit) : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ ∀ᶠ γ in lim2, ∀ s, c₀ ≤ cs s γ ∧ cs s γ ≤ C₀ := by
  have h : ∀ s, ∃ y : ℝ, 0 < y ∧ Tendsto (cs s) lim2 (𝓝 y) := by
    intro s
    have hm : 0 < (mom 2 (beadWeight 2) (len 2 s)).toReal :=
      ENNReal.toReal_pos (mom_ne (measurable_len 2 s) (shape_pos h1 beadW_bead near_two s)) (mom_lt h1 beadW_bead near_two s).ne
    have t1 : Tendsto (fun γ : ℝ => 2 / γ) lim2 (𝓝 (2 / 2)) := ((tendsto_const_nhds (x := (2 : ℝ))).div tendsto_id (by norm_num)).mono_left lim2_le
    have t3 : Tendsto (fun γ => Real.Gamma (1 - ix γ)) lim2 (𝓝 (Real.Gamma (1 - 1 / 2))) := by
      refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt.tendsto.comp (ix_tendsto.const_sub 1)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      norm_num; linarith
    refine ⟨_, ?_, (t1.mul (mom_tendsto h1 h2 beadW_bead s)).mul (t3.div ix_tendsto (by norm_num))⟩
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 - 1 / 2 by norm_num)
    positivity
  obtain ⟨y, hy, hy'⟩ := h .left
  obtain ⟨z, hz, hz'⟩ := h .right
  have hm := lt_min hy hz
  refine ⟨min y z / 2, max y z + 1, half_pos hm, ?_⟩
  have i1 : min y z / 2 < y := (half_lt_self hm).trans_le (min_le_left _ _)
  have i2 : min y z / 2 < z := (half_lt_self hm).trans_le (min_le_right _ _)
  filter_upwards [hy' (Icc_mem_nhds i1 (show y < max y z + 1 by linarith [le_max_left y z])),
    hz' (Icc_mem_nhds i2 (show z < max y z + 1 by linarith [le_max_right y z]))] with γ h3 h4 s
  cases s
  · exact h3
  · exact h4

/-- The law of the infinite chain. -/
theorem chain_eq (γ : ℝ) : chainLaw γ (chainWeight γ) = PC (beadLaw γ (beadWeight γ)) := by
  have : γ ^ 2 - chainWeight γ = beadWeight γ := by unfold chainWeight beadWeight; ring
  unfold chainLaw PC; simp only [this]

/-- The length at local time 1. -/
def tau (γ : ℝ) (s : Side) (r : RawChain HField) : ℝ≥0∞ := chainLen γ s (upTo 1 r)

theorem measurable_tau (γ : ℝ) (s : Side) : Measurable (tau γ s) :=
  (measurable_tot (measurable_len γ s)).comp (measurable_upTo.comp (measurable_const.prodMk measurable_id))

theorem lap_tau (h1 : Q3_lengths) {γ : ℝ} (hγ : Near γ) (hb : ix γ < 1) (s : Side) {l : ℝ} (hl : 0 < l) :
    ∫⁻ r, POIA.nexp (ENNReal.ofReal l * tau γ s r) ∂chainLaw γ (chainWeight γ) = POIA.nexp (ENNReal.ofReal (cs s γ * l ^ ix γ)) := by
  have hg := near_pos hγ
  have hb0 : 0 < ix γ := by linarith [ix_half hγ]
  have hm := mom_lt h1 beadW_bead hγ s
  have hs := shape_pos h1 beadW_bead hγ s
  have : SigmaFinite (beadLaw γ (beadWeight γ)) := sigmaFinite_bead hg (hom_len γ s) hs hb0 hm
  rw [chain_eq]
  have e : ∀ r, ENNReal.ofReal l * tau γ s r = tot (fun y => ENNReal.ofReal l * len γ s y) (upTo 1 r) := by
    intro r
    show _ * tot _ _ = _
    unfold tot
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    cases upTo 1 r n <;> simp
  simp_rw [e]
  rw [lap_tot (p := fun y => ENNReal.ofReal l * len γ s y) (measurable_const.mul (measurable_len γ s)), ENNReal.ofReal_one, one_mul]
  have h3 := expo_eq (W := beadWeight γ) hg (hom_len γ s) hs hb0 hb hl
  rw [← ENNReal.ofReal_toReal hm.ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h3
  refine congrArg _ (h3.trans (congrArg _ ?_))
  unfold cs; change _ * (l ^ ix γ * (Real.Gamma (1 - ix γ) / ix γ)) = _; ring

/-! ## The bound for one factor -/

/-- What dominates both powers. -/
def dom (x y : ℝ≥0∞) : ℝ≥0∞ := 2 + x ^ (-2 : ℝ) + y ^ (-2 : ℝ) + y ^ (1 / 4 : ℝ)

theorem pow_neg_le {x q : ℝ} (hx : 0 < x) (h0 : 0 ≤ q) (h2 : q ≤ 2) : x ^ (-q) ≤ 1 + x ^ (-2 : ℝ) := by
  have h3 := Real.rpow_pos_of_pos hx (-2)
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx h (show (-2 : ℝ) ≤ -q by linarith)]
  · linarith [Real.rpow_le_one_of_one_le_of_nonpos h (show -q ≤ 0 by linarith)]

/-- In real numbers: `t` the length of the prescribed bank, `u` the other one. -/
theorem real_dom {b t u T α β : ℝ} (hb : 1 / 2 ≤ b) (hb1 : b ≤ 9 / 16) (ht : 0 < t) (hu : 0 < u) (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β)
    (h1 : α ≤ T / t * u) (h2 : T / t * u ≤ β) :
    t ^ (-b) ≤ min ((T / α) ^ (1 / 8 : ℝ)) ((β / T) ^ (1 / 8 : ℝ)) * (2 + t ^ (-2 : ℝ) + u ^ (-2 : ℝ) + u ^ (1 / 4 : ℝ)) := by
  have p1 := Real.rpow_pos_of_pos ht (-2)
  have p2 := Real.rpow_pos_of_pos hu (-2)
  have p3 := Real.rpow_pos_of_pos hu (1 / 4)
  have sq : ∀ {x : ℝ} (q : ℝ), 0 < x → (x ^ q) ^ 2 = x ^ (2 * q) := fun q hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  rw [min_mul_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · -- `1 ≤ (T u/(α t))^{1/8}`
    have k : 1 ≤ T / α * (u / t) := by
      rw [show T / α * (u / t) = T / t * u / α by field_simp, le_div_iff₀ hα]; linarith
    have k1 : 1 ≤ (T / α) ^ (1 / 8 : ℝ) * (u / t) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; exact Real.one_le_rpow k (by norm_num)
    have k2 : t ^ (-b) * (u / t) ^ (1 / 8 : ℝ) = t ^ (-(b + 1 / 8)) * u ^ (1 / 8 : ℝ) := by
      rw [Real.div_rpow hu.le ht.le, neg_add, Real.rpow_add ht, Real.rpow_neg ht.le (1 / 8)]; field_simp
    have k3 : t ^ (-(b + 1 / 8)) * u ^ (1 / 8 : ℝ) ≤ 1 + t ^ (-2 : ℝ) + u ^ (1 / 4 : ℝ) := by
      have e1 := sq (-(b + 1 / 8)) ht
      have e2 := sq (1 / 8) hu
      rw [show 2 * (-(b + 1 / 8)) = -(2 * b + 1 / 4) by ring] at e1
      rw [show (2 * (1 / 8) : ℝ) = 1 / 4 by norm_num] at e2
      have e3 := pow_neg_le ht (q := 2 * b + 1 / 4) (by linarith) (by linarith)
      nlinarith [sq_nonneg (t ^ (-(b + 1 / 8)) - u ^ (1 / 8 : ℝ)), sq_nonneg (t ^ (-(b + 1 / 8)) + u ^ (1 / 8 : ℝ))]
    calc t ^ (-b) ≤ t ^ (-b) * ((T / α) ^ (1 / 8 : ℝ) * (u / t) ^ (1 / 8 : ℝ)) := le_mul_of_one_le_right (by positivity) k1
      _ = (T / α) ^ (1 / 8 : ℝ) * (t ^ (-b) * (u / t) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ _ := by rw [k2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have k : 1 ≤ β / T * (t / u) := by
      rw [show β / T * (t / u) = β / (T / t * u) by field_simp, le_div_iff₀ (by positivity)]; linarith
    have k1 : 1 ≤ (β / T) ^ (1 / 8 : ℝ) * (t / u) ^ (1 / 8 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; exact Real.one_le_rpow k (by norm_num)
    have k2 : t ^ (-b) * (t / u) ^ (1 / 8 : ℝ) = t ^ (-(b - 1 / 8)) * u ^ (-(1 / 8) : ℝ) := by
      rw [Real.div_rpow ht.le hu.le, neg_sub, sub_eq_add_neg (1 / 8 : ℝ) b, Real.rpow_add ht, Real.rpow_neg hu.le (1 / 8)]; field_simp
    have k3 : t ^ (-(b - 1 / 8)) * u ^ (-(1 / 8) : ℝ) ≤ (1 + t ^ (-2 : ℝ)) + (1 + u ^ (-2 : ℝ)) := by
      have e1 := sq (-(b - 1 / 8)) ht
      have e2 := sq (-(1 / 8)) hu
      rw [show 2 * (-(b - 1 / 8)) = -(2 * b - 1 / 4) by ring] at e1
      rw [show (2 * (-(1 / 8)) : ℝ) = -(1 / 4) by norm_num] at e2
      have e3 := pow_neg_le ht (q := 2 * b - 1 / 4) (by linarith) (by linarith)
      have e4 := pow_neg_le hu (q := 1 / 4) (by norm_num) (by norm_num)
      nlinarith [sq_nonneg (t ^ (-(b - 1 / 8)) - u ^ (-(1 / 8) : ℝ)), sq_nonneg (t ^ (-(b - 1 / 8)) + u ^ (-(1 / 8) : ℝ))]
    calc t ^ (-b) ≤ t ^ (-b) * ((β / T) ^ (1 / 8 : ℝ) * (t / u) ^ (1 / 8 : ℝ)) := le_mul_of_one_le_right (by positivity) k1
      _ = (β / T) ^ (1 / 8 : ℝ) * (t ^ (-b) * (t / u) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ _ := by rw [k2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The scale factor. -/
def fac (α β T : ℝ) : ℝ := min ((T / α) ^ (1 / 8 : ℝ)) ((β / T) ^ (1 / 8 : ℝ))
theorem fac_pos {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) : 0 < fac α β T := lt_min (by positivity) (by positivity)

theorem scaled_len {γ : ℝ} (hγ : 0 < γ) (s t : Side) {T : ℝ} (hT : 0 < T) (r : RawChain HField) (h0 : tau γ s r ≠ 0) (ht : tau γ s r ≠ ⊤) :
    chainLen γ t (setChainLen γ s T (upTo 1 r)) = ENNReal.ofReal (T / (tau γ s r).toReal) * tau γ t r := by
  have hp := ENNReal.toReal_pos h0 ht
  unfold tau at *
  unfold setChainLen
  set c := 2 / γ * Real.log (T / (chainLen γ s (upTo 1 r)).toReal) with hc
  have e : Real.exp (γ / 2 * c) = T / (chainLen γ s (upTo 1 r)).toReal := by
    rw [hc, show ∀ x : ℝ, γ / 2 * (2 / γ * x) = x by intro x; field_simp, Real.exp_log (div_pos hT hp)]
  rw [← e]
  unfold chainLen
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [RawChain.map]
  cases upTo 1 r n with
  | none => simp
  | some q => simp only [Option.map_some, Option.elim_some]; exact len_shift γ t q.2 c

/-- The scaled chain is a Borel function of the chain. (The image under a map which is not measurable would be a Dirac mass.) -/
theorem measurable_scaled (γ : ℝ) (s : Side) (T : ℝ) : Measurable fun r : RawChain HField => setChainLen γ s T (upTo 1 r) := by
  have hu : Measurable fun r : RawChain HField => upTo 1 r := measurable_upTo.comp (measurable_const.prodMk measurable_id)
  have hc : Measurable fun r : RawChain HField => 2 / γ * Real.log (T / (tau γ s r).toReal) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.div (measurable_tau γ s).ennreal_toReal))
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun q : (ℝ × HField) × ℝ => (q.1.1, shift q.1.2 q.2) :=
    measurable_fst.fst.prodMk (S04C3.meas_shift measurable_fst.snd measurable_snd)
  have h0 : Measurable fun r : RawChain HField => ((upTo 1 r n, 2 / γ * Real.log (T / (tau γ s r).toReal)) : Option (ℝ × HField) × ℝ) :=
    Measurable.prodMk ((measurable_pi_apply n).comp hu) hc
  have h2 := (measurable_option_map h1).comp ((S15O1.measurable_option_pair (X := ℝ × HField) (Y := ℝ)).comp h0)
  convert h2 using 1
  funext r
  simp only [Function.comp_apply, setChainLen, RawChain.map, tau]
  cases upTo 1 r n <;> rfl

/-- The integrand of `chainBy` on a window of the other length. -/
theorem point_dom {γ : ℝ} (hγ : Near γ) (hb1 : ix γ ≤ 9 / 16) (s : Side) {T α β : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) (r : RawChain HField)
    (h : (chainLen γ s.opp (setChainLen γ s T (upTo 1 r))).toReal ∈ Icc α β) :
    tau γ s r ^ (-ix γ) ≤ ENNReal.ofReal (fac α β T) * dom (tau γ s r) (tau γ s.opp r) := by
  have hf := fac_pos hα hβ hT
  have hb := ix_half hγ
  have top : dom (tau γ s r) (tau γ s.opp r) = ⊤ → tau γ s r ^ (-ix γ) ≤ ENNReal.ofReal (fac α β T) * dom (tau γ s r) (tau γ s.opp r) := fun h => by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hf).ne']; exact le_top
  by_cases x0 : tau γ s r = 0
  · exact top (by simp [dom, x0])
  by_cases xt : tau γ s r = ⊤
  · rw [xt, ENNReal.top_rpow_of_neg (by linarith)]; exact zero_le
  by_cases y0 : tau γ s.opp r = 0
  · exact top (by simp [dom, y0])
  by_cases yt : tau γ s.opp r = ⊤
  · exact top (by simp [dom, yt])
  rw [scaled_len (near_pos hγ) s s.opp hT r x0 xt] at h
  have ht := ENNReal.toReal_pos x0 xt
  have hu := ENNReal.toReal_pos y0 yt
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have k := real_dom hb hb1 ht hu hT hα hβ h.1 h.2
  have e1 : ∀ {x : ℝ≥0∞} (q : ℝ), x ≠ 0 → x ≠ ⊤ → x ^ q = ENNReal.ofReal (x.toReal ^ q) := fun {x} q h0 ht => by
    rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht]
  unfold dom
  rw [e1 _ x0 xt, e1 _ x0 xt, e1 _ y0 yt, e1 _ y0 yt, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hf.le]
  exact ENNReal.ofReal_le_ofReal k

/-- Uniform moments. -/
theorem dom_bound (h1 : Q3_lengths) (h2 : Q3_limit) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ γ in lim2, ∀ s : Side,
    ∫⁻ r, dom (tau γ s r) (tau γ s.opp r) ∂chainLaw γ (chainWeight γ) ≤ ENNReal.ofReal K := by
  obtain ⟨c₀, C₀, hc, hev⟩ := cs_bounds h1 h2
  set K₁ := 1 + 720 / c₀ ^ 6
  set K₂ := (|C₀| * 4 + 4) / (Real.Gamma (1 - 1 / 4) / (1 / 4))
  have hκ : 0 < Real.Gamma (1 - 1 / 4) / (1 / 4) := div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by norm_num)
  have k1 : 0 < K₁ := by positivity
  have k2 : 0 < K₂ := by positivity
  refine ⟨2 + K₁ + K₁ + K₂, by positivity, ?_⟩
  filter_upwards [near_lim, hev, ix_tendsto (Iio_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with γ hγ hcs hb s
  have mn : ∀ t, ∫⁻ r, tau γ t r ^ (-2 : ℝ) ∂chainLaw γ (chainWeight γ) ≤ ENNReal.ofReal K₁ := fun t =>
    moment_neg (measurable_tau γ t) hc (ix_half hγ) (hcs t).1 fun l hl => lap_tau h1 hγ hb t hl
  have mp : ∫⁻ r, tau γ s.opp r ^ (1 / 4 : ℝ) ∂chainLaw γ (chainWeight γ) ≤ ENNReal.ofReal K₂ :=
    moment_pos (measurable_tau γ s.opp) (ix_half hγ) (hc.le.trans (hcs _).1) ((hcs _).2.trans (le_abs_self _)) fun l hl => lap_tau h1 hγ hb s.opp hl
  unfold dom
  rw [lintegral_add_right _ ((measurable_tau γ _).pow_const _), lintegral_add_right _ ((measurable_tau γ _).pow_const _),
    lintegral_add_right _ ((measurable_tau γ _).pow_const _), lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add (by positivity) k2.le, ENNReal.ofReal_add (by positivity) k1.le, ENNReal.ofReal_add (by norm_num) k1.le,
    show ENNReal.ofReal 2 = 2 by simp]
  exact add_le_add (add_le_add (add_le_add le_rfl (mn _)) (mn _)) mp

/-- **One factor.** -/
theorem factor_le {γ : ℝ} (hγ : Near γ) (hb1 : ix γ ≤ 9 / 16) (s : Side) {T α β K : ℝ} (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K)
    (hd : ∫⁻ r, dom (tau γ s r) (tau γ s.opp r) ∂chainLaw γ (chainWeight γ) ≤ ENNReal.ofReal K) :
    chainBy γ (chainWeight γ) s T {r | (chainLen γ s.opp r).toReal ∈ Icc α β} ≤ ENNReal.ofReal (T ^ (ix γ - 1) * fac α β T * K) := by
  have hf := fac_pos hα hβ hT
  have hb := ix_half hγ
  have ew : rate γ (γ ^ 2 - chainWeight γ) = ix γ := by
    unfold ix; congr 1; unfold chainWeight beadWeight; ring
  have mS : MeasurableSet {r : RawChain HField | (chainLen γ s.opp r).toReal ∈ Icc α β} :=
    (measurable_tot (measurable_len γ s.opp)).ennreal_toReal measurableSet_Icc
  have hle : ((chainLaw γ (chainWeight γ)).withDensity fun r => tau γ s r ^ (-ix γ)).map (fun r => setChainLen γ s T (upTo 1 r))
      {r | (chainLen γ s.opp r).toReal ∈ Icc α β} ≤ ENNReal.ofReal (fac α β T * K) := by
    · rw [Measure.map_apply (measurable_scaled γ s T) mS, withDensity_apply']
      set D := (fun r => setChainLen γ s T (upTo 1 r)) ⁻¹' {r | (chainLen γ s.opp r).toReal ∈ Icc α β}
      calc ∫⁻ r in D, tau γ s r ^ (-ix γ) ∂chainLaw γ (chainWeight γ)
          ≤ ∫⁻ r in D, ENNReal.ofReal (fac α β T) * dom (tau γ s r) (tau γ s.opp r) ∂chainLaw γ (chainWeight γ) := by
            refine setLIntegral_mono ?_ fun r hr => point_dom hγ hb1 s hT hα hβ r hr
            exact measurable_const.mul ((((measurable_const.add ((measurable_tau γ _).pow_const _)).add ((measurable_tau γ _).pow_const _)).add
              ((measurable_tau γ _).pow_const _)))
        _ ≤ ∫⁻ r, ENNReal.ofReal (fac α β T) * dom (tau γ s r) (tau γ s.opp r) ∂chainLaw γ (chainWeight γ) := setLIntegral_le_lintegral _ _
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hf.le]; exact mul_le_mul_right hd _
  unfold chainBy
  rw [ew, Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right hle _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have p := Real.rpow_pos_of_pos hT (ix γ - 1)
  have q : 0 ≤ T ^ (ix γ - 1) * (fac α β T * K) := by positivity
  nlinarith

/-! ## The integral over the trunk length -/

theorem small_T {b α β K T : ℝ} (hb : 1 / 2 ≤ b) (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hT1 : T ≤ 1) :
    (T ^ (b - 1) * fac α β T * K) * (T ^ (b - 1) * fac α β T * K) ≤ K ^ 2 * (α ^ (-(1 / 8) : ℝ)) ^ 2 * T ^ ((1 / 4 : ℝ) - 1) := by
  have hf := fac_pos hα hβ hT
  have h1 : fac α β T ≤ T ^ (1 / 8 : ℝ) * α ^ (-(1 / 8) : ℝ) := by
    refine (min_le_left _ _).trans (le_of_eq ?_)
    rw [Real.div_rpow hT.le hα.le, Real.rpow_neg hα.le]; rfl
  have h2 : T ^ (b - 1) ≤ T ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hT hT1 (by linarith)
  have h3 : T ^ (b - 1) * fac α β T ≤ T ^ (-(3 / 8) : ℝ) * α ^ (-(1 / 8) : ℝ) := by
    refine (mul_le_mul h2 h1 hf.le (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.rpow_add hT]; norm_num
  have h4 : (T ^ (b - 1) * fac α β T) ^ 2 ≤ (T ^ (-(3 / 8) : ℝ) * α ^ (-(1 / 8) : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (T ^ (-(3 / 8) : ℝ)) ^ 2 = T ^ ((1 / 4 : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  rw [mul_pow (T ^ _) (_ ^ _), h5] at h4
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg K)]

theorem large_T {b α β K T : ℝ} (hb : b ≤ 9 / 16) (hα : 0 < α) (hβ : 0 < β) (hT1 : 1 ≤ T) :
    (T ^ (b - 1) * fac α β T * K) * (T ^ (b - 1) * fac α β T * K) ≤ K ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2 * T ^ (-1 - 1 / 8 : ℝ) := by
  have hT : 0 < T := one_pos.trans_le hT1
  have hf := fac_pos hα hβ hT
  have h1 : fac α β T ≤ T ^ (-(1 / 8) : ℝ) * β ^ (1 / 8 : ℝ) := by
    refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [Real.div_rpow hβ.le hT.le, Real.rpow_neg hT.le, mul_comm]; rfl
  have h2 : T ^ (b - 1) ≤ T ^ (-(7 / 16) : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have h3 : T ^ (b - 1) * fac α β T ≤ T ^ (-(9 / 16) : ℝ) * β ^ (1 / 8 : ℝ) := by
    refine (mul_le_mul h2 h1 hf.le (by positivity)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.rpow_add hT]; norm_num
  have h4 : (T ^ (b - 1) * fac α β T) ^ 2 ≤ (T ^ (-(9 / 16) : ℝ) * β ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h5 : (T ^ (-(9 / 16) : ℝ)) ^ 2 = T ^ (-1 - 1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  rw [mul_pow (T ^ _) (_ ^ _), h5] at h4
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg K)]

/-- **Q4, no mass at trunk length 0 or ∞.** -/
theorem Q4_tail_of (h1 : CriticalFK.S41.Q3_lengths) (h2 : CriticalFK.S41.Q3_limit) : CriticalFK.S41.Q4_tail := by
  intro α β hα hαβ ε hε
  have hβ := hα.trans hαβ
  obtain ⟨K, hK, hev⟩ := dom_bound h1 h2
  set A := K ^ 2 * (α ^ (-(1 / 8) : ℝ)) ^ 2
  set B := K ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  -- the choice of `δ`
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ A * (δ ^ (1 / 4 : ℝ) / (1 / 4)) + B * (δ⁻¹ ^ (-(1 / 8) : ℝ) / (1 / 8)) ≤ ε := by
    have t : Tendsto (fun δ : ℝ => A * (δ ^ (1 / 4 : ℝ) / (1 / 4)) + B * (δ ^ (1 / 8 : ℝ) / (1 / 8))) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun δ : ℝ => A * (δ ^ (1 / 4 : ℝ) / (1 / 4)) + B * (δ ^ (1 / 8 : ℝ) / (1 / 8)) := by
        have c1 := Real.continuous_rpow_const (q := 1 / 4) (by norm_num)
        have c2 := Real.continuous_rpow_const (q := 1 / 8) (by norm_num)
        fun_prop
      have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, A * (δ ^ (1 / 4 : ℝ) / (1 / 4)) + B * (δ ^ (1 / 8 : ℝ) / (1 / 8)) ≤ ε := t (Iic_mem_nhds hε)
    have e2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    have e3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
    obtain ⟨δ, h4, h5, h6⟩ := (e1.and (e2.and e3)).exists
    refine ⟨δ, h5, h6, ?_⟩
    rw [Real.inv_rpow (le_of_lt h5), Real.rpow_neg (le_of_lt h5), inv_inv]
    exact h4
  have hev2 : ∀ᶠ γ in lim2, ∫⁻ T in Ioi 0 \ Icc δ δ⁻¹,
      chainBy γ (chainWeight γ) .right T {r | (chainLen γ .left r).toReal ∈ Icc α β} *
        chainBy γ (chainWeight γ) .left T {r | (chainLen γ .right r).toReal ∈ Icc α β} ≤ ENNReal.ofReal ε := by
    filter_upwards [near_lim, hev, ix_tendsto (Iic_mem_nhds (show (1 / 2 : ℝ) < 9 / 16 by norm_num))] with γ hγ hd hb
    have hb' : ix γ ≤ 9 / 16 := hb
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
    have key : ∀ T : ℝ, 0 < T → chainBy γ (chainWeight γ) .right T {r | (chainLen γ .left r).toReal ∈ Icc α β} *
        chainBy γ (chainWeight γ) .left T {r | (chainLen γ .right r).toReal ∈ Icc α β} ≤
          ENNReal.ofReal ((T ^ (ix γ - 1) * fac α β T * K) * (T ^ (ix γ - 1) * fac α β T * K)) := fun T hT => by
      have hf := fac_pos hα hβ hT
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (factor_le hγ hb' .right hT hα hβ hK (hd .right)) (factor_le hγ hb' .left hT hα hβ hK (hd .left))
    have hsub : Ioi (0 : ℝ) \ Icc δ δ⁻¹ ⊆ Ioc 0 δ ∪ Ioi δ⁻¹ := fun T hT => by
      by_cases h : T ≤ δ
      · exact Or.inl ⟨hT.1, h⟩
      · exact Or.inr (not_le.1 fun h3 => hT.2 ⟨(not_le.1 h).le, h3⟩)
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    calc _ ≤ (∫⁻ T in Ioc 0 δ, ENNReal.ofReal A * ENNReal.ofReal (T ^ ((1 / 4 : ℝ) - 1))) + ∫⁻ T in Ioi δ⁻¹, ENNReal.ofReal B * ENNReal.ofReal (T ^ (-1 - 1 / 8 : ℝ)) := by
          refine add_le_add (setLIntegral_mono' measurableSet_Ioc fun T hT => ?_) (setLIntegral_mono' measurableSet_Ioi fun T hT => ?_)
          · rw [← ENNReal.ofReal_mul hA.le]
            exact (key T hT.1).trans (ENNReal.ofReal_le_ofReal (small_T (ix_half hγ) hα hβ hT.1 (hT.2.trans hδ1)))
          · have hT' : δ⁻¹ < T := hT
            rw [← ENNReal.ofReal_mul hB.le]
            exact (key T (by linarith)).trans (ENNReal.ofReal_le_ofReal (large_T hb' hα hβ (by linarith)))
      _ = ENNReal.ofReal (A * (δ ^ (1 / 4 : ℝ) / (1 / 4)) + B * (δ⁻¹ ^ (-(1 / 8) : ℝ) / (1 / 8))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_head (by norm_num) hδ.le,
            lint_tail (by norm_num) (by positivity), ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul hB.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hδ2
  obtain ⟨g, hg, h3⟩ := exists_of_lim hev2
  exact ⟨g, hg, δ, hδ, h3⟩

end CriticalFK.P287
