import CriticalFK.P287Limit
import CriticalFK.P287Chain

/-! P287, 5: weight 2. `a² ∫ u du Law(lengths of the chain up to u)` tends to the unit mass at 0 on compact sets, and the bounds for the
law of one length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P287
open CriticalFK.S41

/-- `γ ↑ 2`. -/
def limB : Filter ℝ := 𝓝[{γ | NearBelow γ}] 2
theorem limB_le : limB ≤ lim2 := nhdsWithin_mono _ fun _ h => ⟨h.1, h.2.le⟩
theorem below_lim : ∀ᶠ γ in limB, NearBelow γ := self_mem_nhdsWithin
theorem below_near {γ : ℝ} (h : NearBelow γ) : Near γ := ⟨h.1, h.2.le⟩

theorem exists_of_limB {P : ℝ → Prop} (h : ∀ᶠ γ in limB, P γ) : ∃ γ₀ < 2, ∀ γ, γ₀ < γ → NearBelow γ → P γ := by
  obtain ⟨u, hu, h1⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨e, he, h2⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨2 - e, by linarith, fun γ h3 h4 => h1 ⟨h2 ?_, h4⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [h4.2]⟩

/-! ## The exponent -/

/-- The Lévy exponent of a size. -/
def expo (ν : Measure HField) (p : HField → ℝ≥0∞) (l : ℝ) : ℝ≥0∞ := ∫⁻ h, (1 - POIA.nexp (ENNReal.ofReal l * p h)) ∂ν

theorem expo_eq {γ W : ℝ} (hγ : 0 < γ) {p : HField → ℝ≥0∞} (hp : Hom γ p)
    (h0 : ∀ᵐ ω ∂noise, 0 < p (beadShape γ W ω) ∧ p (beadShape γ W ω) < ⊤) (hb : 0 < rate γ W) (hb1 : rate γ W < 1) {l : ℝ} (hl : 0 < l) :
    expo (beadLaw γ W) p l = ENNReal.ofReal (2 / γ) * mom γ W p * ENNReal.ofReal (l ^ rate γ W * (Real.Gamma (1 - rate γ W) / rate γ W)) := by
  have hF : Measurable fun x : ℝ≥0∞ => 1 - POIA.nexp (ENNReal.ofReal l * x) :=
    measurable_const.sub (POIA.continuous_nexp.measurable.comp (measurable_const.mul measurable_id))
  rw [expo, lint_hom hγ hp h0 hF, ← lint_levy hb hb1 hl]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have hz' : (0 : ℝ) < z := hz
  rw [← ENNReal.ofReal_mul hl.le, POIA.nexp_ofReal (by positivity), ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ (Real.exp_pos _).le]

/-- A length of positive index makes the law of the beads σ-finite. -/
theorem sigmaFinite_bead {γ W : ℝ} (hγ : 0 < γ) {p : HField → ℝ≥0∞} (hp : Hom γ p)
    (h0 : ∀ᵐ ω ∂noise, 0 < p (beadShape γ W ω) ∧ p (beadShape γ W ω) < ⊤) (hb : 0 < rate γ W) (hm : mom γ W p < ⊤) :
    SigmaFinite (beadLaw γ W) := by
  refine Measure.sigmaFinite_of_countable (S := insert {h | p h = 0} (range fun n : ℕ => {h | ENNReal.ofReal (1 / (n + 1 : ℝ)) < p h}))
    ((countable_range _).insert _) ?_ ?_
  · rintro s (rfl | ⟨n, rfl⟩)
    · have hs : MeasurableSet ({0} : Set ℝ≥0∞) := measurableSet_singleton 0
      have h := lint_hom hγ hp h0 (F := indicator {0} 1) (measurable_one.indicator hs)
      have e : ∫⁻ z in Ioi (0 : ℝ), ({0} : Set ℝ≥0∞).indicator 1 (ENNReal.ofReal z) * ENNReal.ofReal (z ^ (-1 - rate γ W)) = 0 := by
        rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun z hz => ?_, lintegral_zero]
        have : ENNReal.ofReal z ≠ 0 := (ENNReal.ofReal_pos.2 hz).ne'
        simp [this]
      rw [e, mul_zero, show (fun h => ({0} : Set ℝ≥0∞).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (p h)) = (p ⁻¹' {0}).indicator 1 from rfl,
        lintegral_indicator_one (hp.meas hs)] at h
      have h' : beadLaw γ W {h | p h = 0} = 0 := h
      rw [h']; exact ENNReal.zero_lt_top
    · have hx : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hs : MeasurableSet (Ioi (ENNReal.ofReal (1 / (n + 1 : ℝ)))) := measurableSet_Ioi
      have h := lint_hom hγ hp h0 (F := indicator (Ioi (ENNReal.ofReal (1 / (n + 1 : ℝ)))) 1) (measurable_one.indicator hs)
      have e : ∫⁻ z in Ioi (0 : ℝ), (Ioi (ENNReal.ofReal (1 / (n + 1 : ℝ)))).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (ENNReal.ofReal z) *
          ENNReal.ofReal (z ^ (-1 - rate γ W)) ≤ ∫⁻ z in Ioi (1 / (n + 1 : ℝ)), ENNReal.ofReal (z ^ (-1 - rate γ W)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_mono fun z => ?_
        by_cases h1 : 1 / (n + 1 : ℝ) < z
        · have h2 : 0 < z := hx.trans h1
          have h3 : ENNReal.ofReal (1 / (n + 1 : ℝ)) < ENNReal.ofReal z := (ENNReal.ofReal_lt_ofReal_iff h2).2 h1
          rw [indicator_of_mem (mem_Ioi.2 h2), indicator_of_mem (mem_Ioi.2 h1), indicator_of_mem (mem_Ioi.2 h3)]; simp
        · have h3 : ¬ ENNReal.ofReal (1 / (n + 1 : ℝ)) < ENNReal.ofReal z := not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 h1))
          by_cases h2 : 0 < z
          · rw [indicator_of_mem (mem_Ioi.2 h2), indicator_of_notMem (by simpa using h3)]; simp
          · rw [indicator_of_notMem (by simpa using h2)]; simp
      rw [show (fun h => (Ioi (ENNReal.ofReal (1 / (n + 1 : ℝ)))).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (p h)) =
        (p ⁻¹' Ioi (ENNReal.ofReal (1 / (n + 1 : ℝ)))).indicator 1 from rfl, lintegral_indicator_one (hp.meas hs)] at h
      show beadLaw γ W (p ⁻¹' Ioi _) < ⊤
      rw [h]
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm) (e.trans_lt ?_)
      rw [lint_tail hb hx]
      exact ENNReal.ofReal_lt_top
  · refine eq_univ_of_forall fun h => ?_
    by_cases hz : p h = 0
    · exact ⟨_, mem_insert _ _, hz⟩
    · by_cases ht : p h = ⊤
      · exact ⟨_, mem_insert_of_mem _ ⟨0, rfl⟩, by show _ < p h; rw [ht]; exact ENNReal.ofReal_lt_top⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hz ht)
        refine ⟨_, mem_insert_of_mem _ ⟨n, rfl⟩, ?_⟩
        show _ < p h
        rwa [← ENNReal.ofReal_toReal ht, ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hz ht)]

/-! ## The square of the renewal measure -/

/-- Both lengths of a bead. -/
def two (γ : ℝ) (h : HField) : E2 := (len γ .left h, len γ .right h)
theorem measurable_two (γ : ℝ) : Measurable (two γ) := (measurable_len γ _).prodMk (measurable_len γ _)
def sm (z : E2) : ℝ≥0∞ := z.1 + z.2
theorem measurable_sm : Measurable sm := measurable_fst.add measurable_snd

theorem tot_const {X : Type} (c : ℝ≥0∞) (p q : X → ℝ≥0∞) (r : RawChain X) :
    c * (tot p r + tot q r) = tot (fun x => c * (p x + q x)) r := by
  unfold tot
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  cases r n <;> simp

theorem lint_u {φ : ℝ} (hφ : 0 < φ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-(φ * u))) = ENNReal.ofReal ((φ ^ 2)⁻¹) := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hφ
  have h2 : ∫ u in Ioi (0 : ℝ), u * Real.exp (-(φ * u)) = (φ ^ 2)⁻¹ := by
    rw [show (φ ^ 2)⁻¹ = (1 / φ) ^ (2 : ℝ) * Real.Gamma 2 by
      rw [Real.Gamma_two, mul_one, Real.rpow_two, one_div, inv_pow], ← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    norm_num
  have hi : IntegrableOn (fun u : ℝ => u * Real.exp (-(φ * u))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at h2
    exact absurd h2.symm (by positivity)
  rw [← h2, ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
    mul_nonneg (le_of_lt hu) (Real.exp_pos _).le)]
  exact setLIntegral_congr_fun measurableSet_Ioi fun u hu => (ENNReal.ofReal_mul (le_of_lt hu)).symm

theorem lap_mass {γ : ℝ} {ν : Measure HField} [SigmaFinite ν] {l φ : ℝ} (hφ : 0 < φ) (h : expo ν (per γ) l = ENNReal.ofReal φ) :
    ∫⁻ z, POIA.nexp (ENNReal.ofReal l * sm z) ∂massZ ν (two γ) = ENNReal.ofReal ((φ ^ 2)⁻¹) := by
  rw [lint_massZ (measurable_two γ) (h := fun z => POIA.nexp (ENNReal.ofReal l * sm z)) (POIA.continuous_nexp.measurable.comp (measurable_const.mul measurable_sm)), ← lint_u hφ]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  congr 1
  have e : ∀ r, ENNReal.ofReal l * sm (Z (two γ) (u, r)) = tot (fun y => ENNReal.ofReal l * per γ y) (upTo u r) := fun r =>
    tot_const (ENNReal.ofReal l) (len γ .left) (len γ .right) (upTo u r)
  simp_rw [e]
  rw [lap_tot (p := fun y => ENNReal.ofReal l * per γ y) (measurable_const.mul (hom_per γ).meas), show ∫⁻ y, (1 - POIA.nexp (ENNReal.ofReal l * per γ y)) ∂ν = _ from h,
    ← ENNReal.ofReal_mul hu'.le, POIA.nexp_ofReal (by positivity), mul_comm u]

instance (γ W : ℝ) : SFinite (beadLaw γ W) := by unfold beadLaw; infer_instance

/-- `a² ∫ u du Law(lengths up to u)`. -/
def Qm (γ : ℝ) : Measure E2 := ENNReal.ofReal (rate γ 2 ^ (-2 : ℝ)) • massZ (beadLaw γ 2) (two γ)

/-- What holds for all `γ < 2` in the range. -/
theorem sf_two (h1 : Q3_lengths) {γ : ℝ} (hγ : NearBelow γ) : SigmaFinite (beadLaw γ 2) :=
  sigmaFinite_bead (near_pos (below_near hγ)) (hom_len γ .left) (shape_pos h1 beadW_two (below_near hγ) .left) (rate_two_pos hγ)
    (mom_lt h1 beadW_two (below_near hγ) .left)

/-- **Its Laplace transform tends to 1.** -/
theorem lap_Qm (h1 : Q3_lengths) (h2 : Q3_limit) {l θ : ℝ} (hl : 0 < l) (hθ : 0 < θ) :
    ∀ᶠ γ in limB, ∃ x : ℝ, 1 - θ ≤ x ∧ x ≤ 1 + θ ∧ ∫⁻ z, POIA.nexp (ENNReal.ofReal l * sm z) ∂Qm γ = ENNReal.ofReal x := by
  have ha := rate_two_tendsto.mono_left limB_le
  have hM := (mom_per_one h1 h2).1.mono_left limB_le
  let ψ : ℝ → ℝ := fun γ => 2 / γ * (mom γ 2 (per γ)).toReal * (l ^ rate γ 2 * Real.Gamma (1 - rate γ 2))
  have hψ : Tendsto ψ limB (𝓝 1) := by
    have t1 : Tendsto (fun γ : ℝ => 2 / γ) limB (𝓝 (2 / 2)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).div tendsto_id (by norm_num)).mono_left (limB_le.trans lim2_le)
    have t2 : Tendsto (fun γ => l ^ rate γ 2) limB (𝓝 (l ^ (0 : ℝ))) := (Real.continuousAt_const_rpow hl.ne').tendsto.comp ha
    have t3 : Tendsto (fun γ => Real.Gamma (1 - rate γ 2)) limB (𝓝 (Real.Gamma (1 - 0))) := by
      refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt.tendsto.comp (ha.const_sub 1)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have := (t1.mul hM).mul (t2.mul t3)
    simpa using this
  have hψ2 : Tendsto (fun γ => (ψ γ ^ 2)⁻¹) limB (𝓝 1) := by simpa using (hψ.pow 2).inv₀ (by norm_num)
  filter_upwards [below_lim, hψ (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hψ2 (Icc_mem_nhds (show 1 - θ < 1 by linarith) (show 1 < 1 + θ by linarith)),
    ha (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)), limB_le (mom_per_one h1 h2).2] with γ hγ h3 h4 h5 h6
  have hg := near_pos (below_near hγ)
  have hr := rate_two_pos hγ
  have := sf_two h1 hγ
  have h3' : 0 < ψ γ := h3
  refine ⟨(ψ γ ^ 2)⁻¹, h4.1, h4.2, ?_⟩
  have e : expo (beadLaw γ 2) (per γ) l = ENNReal.ofReal (ψ γ / rate γ 2) := by
    rw [expo_eq hg (hom_per γ) (per_pos h1 beadW_two (below_near hγ)) hr h5 hl]
    rw [← ENNReal.ofReal_toReal h6.ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [ψ]; ring
  rw [Qm, lintegral_smul_measure, lap_mass (div_pos h3' hr) e, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.rpow_neg hr.le, Real.rpow_two]
  field_simp

/-- **`Q → δ_0`** on compact sets of lengths. -/
theorem Qm_lim (h1 : Q3_lengths) (h2 : Q3_limit) {ε B η : ℝ} (hε : 0 < ε) (hB : 0 < B) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ γ in limB, Qm γ {z | sm z ≤ ENNReal.ofReal ε} ≤ ENNReal.ofReal (1 + η) ∧
      ENNReal.ofReal (1 - η) ≤ Qm γ {z | sm z ≤ ENNReal.ofReal ε} ∧
      Qm γ {z | ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal B} ≤ ENNReal.ofReal η := by
  -- the parameter of the transform
  set l := Real.log (1 + η / 2) / ε with hl'
  have hl : 0 < l := div_pos (Real.log_pos (by linarith)) hε
  have hle : Real.exp (l * ε) = 1 + η / 2 := by rw [hl', div_mul_cancel₀ _ hε.ne', Real.exp_log (by linarith)]
  set c := 1 - Real.exp (-(l / 2 * ε)) with hc'
  have hc : 0 < c := by rw [hc', sub_pos, Real.exp_lt_one_iff]; nlinarith [mul_pos hl hε]
  have hc1 : c ≤ 1 := by rw [hc']; linarith [Real.exp_pos (-(l / 2 * ε))]
  set b := Real.exp (l / 2 * B) with hb'
  have hb : 1 ≤ b := Real.one_le_exp (by positivity)
  set θ := η * c / (8 * b) with hθ'
  have hθ : 0 < θ := by positivity
  have hθ1 : θ ≤ η / 8 := by
    rw [hθ', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos hη hc, mul_le_mul_of_nonneg_left hc1 hη.le, mul_le_mul_of_nonneg_left hb hη.le]
  have hθ2 : 2 * θ / c * b = η / 4 := by rw [hθ']; field_simp; norm_num
  filter_upwards [lap_Qm h1 h2 hl hθ, lap_Qm h1 h2 (half_pos hl) hθ] with γ ⟨x, hx1, hx2, hx⟩ ⟨y, hy1, hy2, hy⟩
  have hx0 : 0 ≤ x := by linarith
  have ms : ∀ e : ℝ, MeasurableSet {z : E2 | sm z ≤ ENNReal.ofReal e} := fun e => measurableSet_le measurable_sm measurable_const
  have mn : ∀ l : ℝ, Measurable fun z : E2 => POIA.nexp (ENNReal.ofReal l * sm z) := fun l =>
    POIA.continuous_nexp.measurable.comp (measurable_const.mul measurable_sm)
  let t : E2 → ℝ≥0∞ := fun z => POIA.nexp (ENNReal.ofReal (l / 2) * sm z)
  have t2 : ∀ z, POIA.nexp (ENNReal.ofReal l * sm z) = t z * t z := fun z => by
    simp only [t]
    rw [← POIA.nexp_add, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have tle : ∀ z {e : ℝ}, 0 ≤ e → ENNReal.ofReal e ≤ sm z → t z ≤ ENNReal.ofReal (Real.exp (-(l / 2 * e))) := fun z e he h => by
    rw [← POIA.nexp_ofReal (by positivity), ENNReal.ofReal_mul (by positivity)]
    exact POIA.nexp_antitone (mul_le_mul_right h _)
  have tge : ∀ z {e l : ℝ}, 0 ≤ e → 0 ≤ l → sm z ≤ ENNReal.ofReal e → ENNReal.ofReal (Real.exp (-(l * e))) ≤ POIA.nexp (ENNReal.ofReal l * sm z) :=
    fun z e l he hl h => by
      rw [← POIA.nexp_ofReal (by positivity), ENNReal.ofReal_mul (by positivity)]
      exact POIA.nexp_antitone (mul_le_mul_right h _)
  -- the part outside
  set R := ∫⁻ z in {z | sm z ≤ ENNReal.ofReal ε}ᶜ, t z ∂Qm γ with hR'
  have hR : R ≤ ENNReal.ofReal (2 * θ / c) := by
    have h3 : ENNReal.ofReal x + ENNReal.ofReal c * R ≤ ENNReal.ofReal y := by
      rw [← hx, ← hy, hR', ← lintegral_indicator (ms ε).compl, ← lintegral_const_mul _ ((mn _).indicator (ms ε).compl),
        ← lintegral_add_left (mn _)]
      refine lintegral_mono fun z => ?_
      show _ ≤ t z
      rw [t2 z]
      by_cases hz : sm z ≤ ENNReal.ofReal ε
      · rw [indicator_of_notMem (by simpa using hz), mul_zero, add_zero]
        exact (mul_le_mul_right (POIA.nexp_le_one _) _).trans (mul_one _).le
      · rw [indicator_of_mem (by simpa using hz), ← add_mul]
        refine (mul_le_mul_left (?_ : t z + ENNReal.ofReal c ≤ 1) _).trans (one_mul _).le
        refine (add_le_add_left (tle z hε.le (not_le.1 hz).le) _).trans ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le hc.le, hc', add_sub_cancel, ENNReal.ofReal_one]
    have h4 : ENNReal.ofReal c * R ≤ ENNReal.ofReal (2 * θ) := by
      have h5 : ENNReal.ofReal c * R ≤ ENNReal.ofReal y - ENNReal.ofReal x := ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top h3
      rw [← ENNReal.ofReal_sub _ hx0] at h5
      exact h5.trans (ENNReal.ofReal_le_ofReal (by linarith))
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h4
  refine ⟨?_, ?_, ?_⟩
  · -- the mass near 0 is at most `e^{lε} x`
    have h3 : ENNReal.ofReal (Real.exp (-(l * ε))) * Qm γ {z | sm z ≤ ENNReal.ofReal ε} ≤ ENNReal.ofReal x := by
      rw [← hx, ← lintegral_indicator_const (ms ε)]
      refine lintegral_mono fun z => ?_
      by_cases hz : sm z ≤ ENNReal.ofReal ε
      · rw [indicator_of_mem (by simpa using hz)]; exact tge z hε.le hl.le hz
      · rw [indicator_of_notMem (by simpa using hz)]; exact zero_le
    have h4 : Qm γ {z | sm z ≤ ENNReal.ofReal ε} = ENNReal.ofReal (Real.exp (l * ε)) *
        (ENNReal.ofReal (Real.exp (-(l * ε))) * Qm γ {z | sm z ≤ ENNReal.ofReal ε}) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    rw [h4]
    refine (mul_le_mul_right h3 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hle]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left (hx2.trans (by linarith : 1 + θ ≤ 1 + η / 8)) (by linarith : 0 ≤ 1 + η / 2)]
  · have h3 : ENNReal.ofReal x ≤ Qm γ {z | sm z ≤ ENNReal.ofReal ε} + R := by
      rw [← hx, ← lintegral_add_compl _ (ms ε)]
      refine add_le_add ?_ (lintegral_mono fun z => ?_)
      · refine (lintegral_mono (g := fun _ => 1) fun z => POIA.nexp_le_one _).trans ?_
        rw [lintegral_one, Measure.restrict_apply_univ]
      · rw [t2 z]; exact (mul_le_mul_right (POIA.nexp_le_one _) _).trans (mul_one _).le
    have h4 : ENNReal.ofReal x ≤ Qm γ {z | sm z ≤ ENNReal.ofReal ε} + ENNReal.ofReal (2 * θ / c) := h3.trans (add_le_add_right hR _)
    have h5 := tsub_le_iff_right.2 h4
    rw [← ENNReal.ofReal_sub _ (by positivity)] at h5
    refine (ENNReal.ofReal_le_ofReal ?_).trans h5
    have : 2 * θ / c ≤ 2 * θ / c * b := le_mul_of_one_le_right (by positivity) hb
    linarith
  · have h3 : ENNReal.ofReal b⁻¹ * Qm γ {z | ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal B} ≤ R := by
      have m3 : MeasurableSet {z : E2 | ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal B} :=
        (measurableSet_lt measurable_const measurable_sm).inter (ms B)
      rw [← lintegral_indicator_const m3, hR', ← lintegral_indicator (ms ε).compl]
      refine lintegral_mono fun z => ?_
      by_cases hz : ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal B
      · rw [indicator_of_mem (by exact hz), indicator_of_mem (by simpa using hz.1), hb', ← Real.exp_neg]
        exact tge z hB.le (by positivity) hz.2
      · rw [indicator_of_notMem (by exact hz)]; exact zero_le
    have h4 : Qm γ {z | ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal B} = ENNReal.ofReal b *
        (ENNReal.ofReal b⁻¹ * Qm γ {z | ENNReal.ofReal ε < sm z ∧ sm z ≤ ENNReal.ofReal B}) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    rw [h4]
    refine (mul_le_mul_right (h3.trans hR) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm, hθ2]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end CriticalFK.P287
