import CriticalFK.P287Scale
import CriticalFK.P287Integral

/-! P287, 3: the moments `E[p^b]` of the shapes as `γ → 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P287
open CriticalFK.S41

/-- `γ → 2` inside the range of the statements, 2 included. -/
def lim2 : Filter ℝ := 𝓝[{γ | Near γ}] 2

theorem near_lim : ∀ᶠ γ in lim2, Near γ := self_mem_nhdsWithin
theorem lim2_le : lim2 ≤ 𝓝 2 := nhdsWithin_le_nhds

theorem sqrt_lt : Real.sqrt 3 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- From the filter to the form of the statements. -/
theorem exists_of_lim {P : ℝ → Prop} (h : ∀ᶠ γ in lim2, P γ) : ∃ γ₀ < 2, ∀ γ, γ₀ < γ → Near γ → P γ := by
  obtain ⟨u, hu, h1⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨e, he, h2⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨2 - e, by linarith, fun γ h3 h4 => h1 ⟨h2 ?_, h4⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [h4.2]⟩

theorem lim_of_exists {P : ℝ → Prop} (h : ∃ γ₀ < 2, ∀ γ, γ₀ < γ → Near γ → P γ) : ∀ᶠ γ in lim2, P γ := by
  obtain ⟨g, hg, h1⟩ := h
  filter_upwards [near_lim, lim2_le (Ioi_mem_nhds hg)] with γ h2 h3 using h1 γ h3 h2

/-- Sequences in the range suffice. -/
theorem tendsto_lim2 {f : ℝ → ℝ} {y : ℝ}
    (h : ∀ γ : ℕ → ℝ, (∀ n, Near (γ n)) → Tendsto γ atTop (𝓝 2) → Tendsto (fun n => f (γ n)) atTop (𝓝 y)) :
    Tendsto f lim2 (𝓝 y) := by
  have : lim2.IsCountablyGenerated := by unfold lim2; infer_instance
  refine tendsto_of_seq_tendsto fun x hx => ?_
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hx.eventually near_lim)
  have h1 := h (fun k => x (k + n)) (fun k => hn _ (by omega)) ((hx.mono_right lim2_le).comp (tendsto_add_atTop_nat n))
  exact (tendsto_add_atTop_iff_nat (f := fun k => f (x k)) n).1 h1

theorem near_pos {γ : ℝ} (h : Near γ) : 0 < γ := (Real.sqrt_nonneg 3).trans_lt h.1
theorem near_sq {γ : ℝ} (h : Near γ) : 3 < γ ^ 2 := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [h.1, Real.sqrt_nonneg 3]

variable {W : ℝ → ℝ}

/-- What `Q3_lengths` says of the shapes. -/
theorem shape_pos (h1 : Q3_lengths) (hW : BeadW W) {γ : ℝ} (hγ : Near γ) (s : Side) :
    ∀ᵐ ω ∂noise, 0 < len γ s (beadShape γ (W γ) ω) ∧ len γ s (beadShape γ (W γ) ω) < ⊤ := (h1 W hW γ hγ s).1

theorem per_pos (h1 : Q3_lengths) (hW : BeadW W) {γ : ℝ} (hγ : Near γ) :
    ∀ᵐ ω ∂noise, 0 < per γ (beadShape γ (W γ) ω) ∧ per γ (beadShape γ (W γ) ω) < ⊤ := by
  filter_upwards [shape_pos h1 hW hγ .left, shape_pos h1 hW hγ .right] with ω h h'
  exact ⟨h.1.trans_le le_self_add, ENNReal.add_lt_top.2 ⟨h.2, h'.2⟩⟩

theorem mom_lt (h1 : Q3_lengths) (hW : BeadW W) {γ : ℝ} (hγ : Near γ) (s : Side) : mom γ (W γ) (len γ s) < ⊤ := (h1 W hW γ hγ s).2.2.1

theorem aem_shape (γ V : ℝ) : AEMeasurable (beadShape γ V) noise := S04C3.aem_zero latH γ (by norm_num) (wedgeDrift γ V)

theorem mom_ne {γ V : ℝ} {p : HField → ℝ≥0∞} (hp : Measurable p)
    (h : ∀ᵐ ω ∂noise, 0 < p (beadShape γ V ω) ∧ p (beadShape γ V ω) < ⊤) : mom γ V p ≠ 0 := by
  intro hm
  have h5 : ∀ᵐ ω ∂noise, False := by
    filter_upwards [(lintegral_eq_zero_iff' ((hp.comp_aemeasurable (aem_shape γ V)).pow_const _)).1 hm, h] with ω h6 h7
    exact (ENNReal.rpow_pos h7.1 h7.2.ne).ne' h6
  exact absurd (measure_univ (μ := noise)) (by rw [ae_iff] at h5; simp at h5)

/-- The moments of order `rate` converge. -/
theorem mom_tendsto (h1 : Q3_lengths) (h2 : Q3_limit) (hW : BeadW W) (s : Side) :
    Tendsto (fun γ => (mom γ (W γ) (len γ s)).toReal) lim2 (𝓝 (mom 2 (W 2) (len 2 s)).toReal) := by
  have e : ∀ γ, Near γ → ∫ h, (1 : ℝ) ∂beadBy γ (W γ) s 1 = 2 / γ * (mom γ (W γ) (len γ s)).toReal := by
    intro γ hγ
    have hm := ((h1 W hW γ hγ s).2.2.2.2.1 1 one_pos).1
    have hg := near_pos hγ
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, beadBy, Measure.smul_apply,
      Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul, ENNReal.toReal_mul, Real.one_rpow, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have n2 : Near 2 := ⟨sqrt_lt, le_rfl⟩
  refine tendsto_lim2 fun γ hγ hl => ?_
  have h3 := (h2 W hW).2 γ hγ hl s (fun _ => 1) 1 one_pos tendsto_const_nhds (fun _ => 1) continuous_const ⟨1, fun _ => by simp⟩
  simp only [e _ (hγ _), e _ n2] at h3
  have h4 := (hl.div_const 2).mul h3
  refine (h4.congr fun n => ?_).trans (by norm_num)
  have := near_pos (hγ n)
  field_simp

/-- Bernoulli: `x^a ≤ 1 + (4a/3) x^{3/4}` for `0 ≤ a ≤ 3/4`. -/
theorem rpow_le_one_add {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 3 / 4) {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    x ^ a ≤ 1 + ENNReal.ofReal (4 * a / 3) * x ^ (3 / 4 : ℝ) := by
  lift x to ℝ≥0 using hx
  have hx0 : (0 : ℝ) ≤ x := x.2
  have hy : (0 : ℝ) ≤ (x : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have h2 := rpow_one_add_le_one_add_mul_self (s := (x : ℝ) ^ (3 / 4 : ℝ) - 1) (by linarith) (p := 4 * a / 3) (by linarith) (by linarith)
  rw [add_sub_cancel, ← Real.rpow_mul hx0, show (3 / 4 * (4 * a / 3) : ℝ) = a by ring] at h2
  have h3 : (x : ℝ) ^ a ≤ 1 + 4 * a / 3 * (x : ℝ) ^ (3 / 4 : ℝ) := by nlinarith
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg hx0 h0, ENNReal.ofReal_rpow_of_nonneg hx0 (by norm_num),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add zero_le_one (by positivity)]
  exact ENNReal.ofReal_le_ofReal h3

/-! ## Weight 2: the index tends to 0 -/

theorem beadW_two : BeadW (fun _ => 2) := Or.inl rfl
theorem beadW_bead : BeadW beadWeight := Or.inr rfl

theorem rate_two_tendsto : Tendsto (fun γ => rate γ 2) lim2 (𝓝 0) := by
  have h : Tendsto (fun γ : ℝ => 4 / γ ^ 2 - 1) lim2 (𝓝 (4 / 2 ^ 2 - 1)) :=
    ((tendsto_const_nhds.div (tendsto_id.pow 2) (by norm_num)).sub_const 1).mono_left lim2_le
  norm_num at h
  exact h.congr' (near_lim.mono fun γ hγ => (rate_disk (near_pos hγ).ne').symm)

theorem rate_two_nonneg {γ : ℝ} (hγ : Near γ) : 0 ≤ rate γ 2 := by
  have := near_pos hγ
  rw [rate_disk this.ne', sub_nonneg, le_div_iff₀ (by positivity)]
  nlinarith [hγ.2]

theorem rate_two_pos {γ : ℝ} (hγ : NearBelow γ) : 0 < rate γ 2 := by
  have : 0 < γ := (Real.sqrt_nonneg 3).trans_lt hγ.1
  rw [rate_disk this.ne', sub_pos, lt_div_iff₀ (by positivity)]
  nlinarith [hγ.2]

theorem mom_two_two (s : Side) : mom 2 2 (len 2 s) = 1 := by
  simp [mom, rate_two_two]

theorem mom_len_one (h1 : Q3_lengths) (h2 : Q3_limit) (s : Side) : Tendsto (fun γ => (mom γ 2 (len γ s)).toReal) lim2 (𝓝 1) := by
  simpa [mom_two_two] using mom_tendsto h1 h2 beadW_two s

/-- `E[perimeter^a] → 1`. -/
theorem mom_per_one (h1 : Q3_lengths) (h2 : Q3_limit) :
    Tendsto (fun γ => (mom γ 2 (per γ)).toReal) lim2 (𝓝 1) ∧ ∀ᶠ γ in lim2, mom γ 2 (per γ) < ⊤ := by
  obtain ⟨C, g, hg, hC⟩ := (h2 _ beadW_two).1
  have ev : ∀ᶠ γ in lim2, mom γ 2 (per γ) ≤ ENNReal.ofReal (1 + 4 * rate γ 2 / 3 * (2 * |C|)) ∧
      (mom γ 2 (len γ .left)).toReal ≤ (mom γ 2 (per γ)).toReal := by
    filter_upwards [near_lim, lim2_le (Ioi_mem_nhds hg), rate_two_tendsto (Iio_mem_nhds (show (0 : ℝ) < 3 / 4 by norm_num))] with γ hγ h3 h4
    have ha := rate_two_nonneg hγ
    have ha' : rate γ 2 ≤ 3 / 4 := le_of_lt h4
    have hm : ∀ s, AEMeasurable (fun ω => len γ s (beadShape γ 2 ω) ^ (3 / 4 : ℝ)) noise := fun s =>
      ((measurable_len γ s).comp_aemeasurable (aem_shape γ 2)).pow_const _
    have hu : mom γ 2 (per γ) ≤ ENNReal.ofReal (1 + 4 * rate γ 2 / 3 * (2 * |C|)) := by
      calc mom γ 2 (per γ) ≤ ∫⁻ ω, (1 + ENNReal.ofReal (4 * rate γ 2 / 3) *
              (len γ .left (beadShape γ 2 ω) ^ (3 / 4 : ℝ) + len γ .right (beadShape γ 2 ω) ^ (3 / 4 : ℝ))) ∂noise := by
            refine lintegral_mono_ae ((per_pos h1 beadW_two hγ).mono fun ω hω => (rpow_le_one_add ha ha' hω.2.ne).trans ?_)
            gcongr
            exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
        _ = 1 + ENNReal.ofReal (4 * rate γ 2 / 3) * (∫⁻ ω, len γ .left (beadShape γ 2 ω) ^ (3 / 4 : ℝ) ∂noise +
              ∫⁻ ω, len γ .right (beadShape γ 2 ω) ^ (3 / 4 : ℝ) ∂noise) := by
            rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hm _)]
            simp
        _ ≤ 1 + ENNReal.ofReal (4 * rate γ 2 / 3) * (ENNReal.ofReal |C| + ENNReal.ofReal |C|) := by
            gcongr <;> exact (hC γ h3 hγ _).trans (ENNReal.ofReal_le_ofReal (le_abs_self C))
        _ = _ := by
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (by positivity)]
            congr 1; ring
    refine ⟨hu, ENNReal.toReal_mono (hu.trans_lt ENNReal.ofReal_lt_top).ne ?_⟩
    exact lintegral_mono fun ω => ENNReal.rpow_le_rpow le_self_add ha
  refine ⟨?_, ev.mono fun γ h => h.1.trans_lt ENNReal.ofReal_lt_top⟩
  have hl : Tendsto (fun γ => 1 + 4 * rate γ 2 / 3 * (2 * |C|)) lim2 (𝓝 1) := by
    have h := ((((rate_two_tendsto.const_mul 4).div_const 3).mul_const (2 * |C|)).const_add 1)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (mom_len_one h1 h2 .left) hl (ev.mono fun γ h => h.2) ?_
  filter_upwards [ev, near_lim] with γ h hγ
  have := rate_two_nonneg hγ
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h.1

end CriticalFK.P287
