import CriticalFK.P283State
import CriticalFK.P283Pack
import CriticalFK.P280Lengths
import CriticalFK.P149BoundaryLaw

/-! P283: almost every bead shape converges along subsequences: canonical state and both lengths; uniform moment of order 3/4. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P283
open CriticalFK.S41
open CriticalFK.S04 (stripNoiseLaw StripNoise boundaryScale finiteVersion)
open CriticalFK.P98 (hat_continuous)

/-! ## Parameters -/

theorem near_gt {γ : ℝ} (h : Near γ) : 3 < γ ^ 2 ∧ 1 < γ := by
  have h0 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have h1 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (3 : ℝ) < γ ^ 2 := by nlinarith [h.1]
  exact ⟨h2, by nlinarith [h.1]⟩

theorem near_sub {γ : ℝ} (h : Near γ) (h2 : γ < 2) : S04.Subcritical γ :=
  ⟨(Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans h.1, h2⟩

theorem near_or {γ : ℝ} (h : Near γ) : γ ∈ Ioo (0 : ℝ) 2 ∨ γ = 2 := by
  rcases h.2.lt_or_eq with h1 | h1
  · exact Or.inl ⟨one_pos.trans (near_gt h).2, h1⟩
  · exact Or.inr h1

theorem near_two : Near 2 := ⟨by rw [Real.sqrt_lt' (by norm_num)]; norm_num, le_rfl⟩

/-- The drift of a bead. -/
def dr (W : ℝ → ℝ) (γ : ℝ) : ℝ := wedgeDrift γ (W γ)

theorem dr_mem {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (h : Near γ) : dr W γ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := near_gt h
  have h0 : 0 < γ := one_pos.trans h2
  have h3 : γ ^ 2 ≤ 4 := by nlinarith [h.2]
  unfold dr wedgeDrift
  rw [mem_Icc, div_le_one h0]
  rcases hW with rfl | rfl
  · exact ⟨div_nonneg (by linarith) h0.le, by linarith⟩
  · unfold beadWeight
    exact ⟨div_nonneg (by linarith) h0.le, by linarith⟩

theorem dr_cont {W : ℝ → ℝ} (hW : BeadW W) : ContinuousAt (dr W) 2 := by
  have hc : ContinuousAt W 2 := by
    rcases hW with rfl | rfl
    · exact continuousAt_const
    · unfold beadWeight; fun_prop
  unfold dr wedgeDrift
  exact (hc.sub (by fun_prop)).div continuousAt_id two_ne_zero

theorem rate_eq (W : ℝ → ℝ) (γ : ℝ) : rate γ (W γ) = 2 * dr W γ / γ := rfl

theorem rate_cont {W : ℝ → ℝ} (hW : BeadW W) : ContinuousAt (fun γ => rate γ (W γ)) 2 := by
  simp only [rate_eq]
  exact (continuousAt_const.mul (dr_cont hW)).div continuousAt_id two_ne_zero

theorem rate_nonneg {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (h : Near γ) : 0 ≤ rate γ (W γ) := by
  rw [rate_eq]
  exact div_nonneg (mul_nonneg zero_le_two (dr_mem hW h).1) (one_pos.trans (near_gt h).2).le

theorem rate_two_le {W : ℝ → ℝ} (hW : BeadW W) : rate 2 (W 2) ≤ 1 / 2 := by
  rcases hW with rfl | rfl
  · rw [rate_two_two]; norm_num
  · rw [show beadWeight 2 = 3 by norm_num [beadWeight], rate_two_three]

theorem scale_pos {γ : ℝ} (h : Near γ) : 0 < boundaryScale γ :=
  P99.scale_pos P149.untilted_limit P149.vanishing_tilt (h.2.lt_or_eq.imp_left (near_sub h))

theorem scale_within : Tendsto boundaryScale (𝓝[≤] (2 : ℝ)) (𝓝 (boundaryScale 2)) := by
  have h : Tendsto boundaryScale (𝓝[<] (2 : ℝ)) (𝓝 (boundaryScale 2)) := by
    rw [P99.scale_two]
    refine (P99.scale_critical P149.untilted_limit P149.vanishing_tilt).2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [boundaryScale, ite_eq_right (ne_of_lt hγ)]
  exact continuousWithinAt_Iio_iff_Iic.1 h

/-! ## Moments -/

theorem len_le (γ c : ℝ) (s : Side) (ω : StripNoise) : len γ s (hl c γ ω) ≤ ENNReal.ofReal (boundaryScale γ) * leM γ c ω univ :=
  measure_mono (μ := lenM γ (hl c γ ω)) (subset_univ s.ray)

/-- **The uniform moment of order 3/4**, for both weights and both banks. -/
theorem len_moment : ∃ C γ₀ : ℝ, 0 ≤ C ∧ γ₀ < 2 ∧ ∀ W, BeadW W → ∀ γ, γ₀ < γ → Near γ → ∀ s,
    ∫⁻ ω, len γ s (beadShape γ (W γ) ω) ^ (3 / 4 : ℝ) ∂noise ≤ ENNReal.ofReal C := by
  obtain ⟨g₁, hg₁, ⟨C, hC, h1⟩, -⟩ := pack P149.local_chaos 1
  have h2 := scale_within.eventually_lt_const (lt_add_one (boundaryScale 2))
  obtain ⟨g₂, hg₂, h3⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' (show (1 : ℝ) < 2 by norm_num)).1 h2
  set B := boundaryScale 2 + 1
  have hCB : ENNReal.ofReal B ^ (3 / 4 : ℝ) * C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hC
  refine ⟨(ENNReal.ofReal B ^ (3 / 4 : ℝ) * C).toReal, max g₁ g₂, ENNReal.toReal_nonneg, max_lt hg₁.2 hg₂, fun W hW γ hγ hN s => ?_⟩
  rw [ENNReal.ofReal_toReal hCB.ne]
  have hB : boundaryScale γ < B := h3 ⟨(le_max_right _ _).trans_lt hγ, hN.2⟩
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal B ^ (3 / 4 : ℝ) * leM γ (dr W γ) ω univ ^ (3 / 4 : ℝ) ∂stripNoiseLaw := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), beadShape_eq]
        refine ENNReal.rpow_le_rpow ((len_le γ _ s ω).trans ?_) (by norm_num)
        gcongr
        exact le_rfl
    _ = ENNReal.ofReal B ^ (3 / 4 : ℝ) * ∫⁻ ω, leM γ (dr W γ) ω univ ^ (3 / 4 : ℝ) ∂stripNoiseLaw :=
        lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne
    _ ≤ _ := by gcongr; exact h1 γ ⟨(le_max_left _ _).trans_lt hγ, hN.2⟩ _ (dr_mem hW hN)

/-! ## Almost every sample -/

theorem good_ae {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hN : Near γ) : ∀ᵐ ω ∂stripNoiseLaw, P285.Good γ (hl (dr W γ) γ ω) := by
  have h := fun s => (P280.Q3_lengths_of W hW γ hN s).1
  have h1 : ∀ᵐ ω ∂stripNoiseLaw, 0 < len γ .left (beadShape γ (W γ) ω) ∧ len γ .left (beadShape γ (W γ) ω) < ⊤ := h .left
  have h2 : ∀ᵐ ω ∂stripNoiseLaw, 0 < len γ .right (beadShape γ (W γ) ω) ∧ len γ .right (beadShape γ (W γ) ω) < ⊤ := h .right
  filter_upwards [h1, h2] with ω a b s
  rw [show hl (dr W γ) γ ω = beadShape γ (W γ) ω from (beadShape_eq _ _ _).symm]
  cases s
  · exact a
  · exact b

theorem fine_ae {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hN : Near γ)
    (hf : ∀ᵐ ω ∂stripNoiseLaw, dA γ (dr W γ) ω univ < ⊤ ∧ dB γ (dr W γ) ω univ < ⊤) :
    ∀ᵐ ω ∂stripNoiseLaw, Fine γ (dr W γ) ω := by
  filter_upwards [hl_chart, st_chart, st_good (near_or hN), hl_good P149.local_chaos (near_or hN), good_ae hW hN, hf] with ω a b c d e f
  exact ⟨a _ _, b _ _, c _, d _, e, f.1, f.2⟩

/-- No atoms and full support at the critical value, for every drift. -/
theorem crit_ae (c₀ : ℝ) : ∀ᵐ ω ∂stripNoiseLaw, (∀ x, lenM 2 (hl c₀ 2 ω) {x} = 0) ∧
    ∀ a b : ℝ, 0 < a → a < b → 0 < lenM 2 (hl c₀ 2 ω) (Ioo a b) := by
  have hC := P149.local_chaos
  filter_upwards [P98.edge_critical hC, le_ratio hC (Or.inr rfl), st_chart] with ω h1 h2 h3
  have e : leM 2 (S04.drift 2) ω = S04.boundaryCritical hWin {0}ᶜ (P98.hlf 2 ω) := by
    rw [leM, initial_two, ← h3]; rfl
  have d1 : leM 2 c₀ ω ≪ leM 2 (S04.drift 2) ω := by rw [h2 c₀ (S04.drift 2)]; exact withDensity_absolutelyContinuous _ _
  have d2 : leM 2 (S04.drift 2) ω ≪ leM 2 c₀ ω := by rw [h2 (S04.drift 2) c₀]; exact withDensity_absolutelyContinuous _ _
  have hs : ENNReal.ofReal (boundaryScale 2) ≠ 0 := (ENNReal.ofReal_pos.2 (scale_pos near_two)).ne'
  refine ⟨fun x => ?_, fun a b ha hab => ?_⟩
  · show ENNReal.ofReal (boundaryScale 2) * leM 2 c₀ ω {x} = 0
    rw [d1 (by rw [e]; exact h1.2.1 x), mul_zero]
  · refine pos_iff_ne_zero.2 (mul_ne_zero hs fun h0 => ?_)
    have h4 := h1.2.2 (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hab) fun x hx h => (ha.trans hx.1).ne' h
    rw [← e, d2 h0] at h4
    exact lt_irrefl _ h4

theorem fin_two {W : ℝ → ℝ} (hW : BeadW W) : ∀ᵐ ω ∂stripNoiseLaw, dA 2 (dr W 2) ω univ < ⊤ ∧ dB 2 (dr W 2) ω univ < ⊤ := by
  obtain ⟨g, hg, -, H⟩ := pack P149.local_chaos 1
  obtain ⟨u, -, hu, hu2⟩ := exists_seq_strictMono_tendsto' hg.2
  obtain ⟨ms, -, h⟩ := H u hu hu2 (fun _ => dr W 2) (dr W 2) (fun _ => dr_mem hW near_two) tendsto_const_nhds
  exact h.mono fun ω h => ⟨h.2.1, h.2.2.1⟩

/-- **The shapes converge** along a subsequence, almost surely; parameters equal to 2 are allowed. -/
theorem shape_limit {W : ℝ → ℝ} (hW : BeadW W) {θ : ℕ → ℝ} (hN : ∀ n, Near (θ n)) (hθ : Tendsto θ atTop (𝓝 2)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂stripNoiseLaw,
      Tendsto (fun n => state (θ (ms n)) (beadShape (θ (ms n)) (W (θ (ms n))) ω)) atTop (𝓝 (state 2 (beadShape 2 (W 2) ω))) ∧
      ∀ s, Tendsto (fun n => len (θ (ms n)) s (beadShape (θ (ms n)) (W (θ (ms n))) ω)) atTop (𝓝 (len 2 s (beadShape 2 (W 2) ω))) := by
  by_cases hfr : ∃ᶠ n in atTop, θ n < 2
  · obtain ⟨g, hg, -, H⟩ := pack P149.local_chaos 1
    obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (hfr.and_eventually (hθ.eventually (lt_mem_nhds hg.2)))
    have hu : ∀ n, θ (φ n) ∈ Ioo g 2 := fun n => ⟨(h1 n).2, (h1 n).1⟩
    have hu2 : Tendsto (fun n => θ (φ n)) atTop (𝓝 2) := hθ.comp hφ.tendsto_atTop
    have hc : Tendsto (fun n => dr W (θ (φ n))) atTop (𝓝 (dr W 2)) := (dr_cont hW).tendsto.comp hu2
    obtain ⟨ms, hms, h2⟩ := H _ hu hu2 _ _ (fun n => dr_mem hW (hN _)) hc
    refine ⟨φ ∘ ms, hφ.comp hms, ?_⟩
    have hF : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, Fine (θ (φ n)) (dr W (θ (φ n))) ω := ae_all_iff.2 fun n =>
      fine_ae hW (hN _) (h2.mono fun ω h => h.1 n)
    filter_upwards [h2, hF, fine_ae hW near_two (fin_two hW), crit_ae (dr W 2), hat_continuous] with ω a b c d e
    have hbt : Tendsto (fun n => boundaryScale (θ (φ (ms n)))) atTop (𝓝 (boundaryScale 2)) :=
      scale_within.comp (tendsto_nhdsWithin_iff.2 ⟨hu2.comp hms.tendsto_atTop, Eventually.of_forall fun n => (hN _).2⟩)
    have h3 := state_tendsto (u := fun n => θ (φ (ms n))) (c := fun n => dr W (θ (φ (ms n)))) (hu2.comp hms.tendsto_atTop)
      (fun n => (hN _).2) (hc.comp hms.tendsto_atTop) (fun n => scale_pos (hN _)) (scale_pos near_two) hbt e (fun n => b (ms n)) c
      a.2.2.2.1 a.2.2.2.2 d.1 d.2
    simp only [beadShape_eq]
    exact h3
  · have h1 : ∀ᶠ n in atTop, θ n = 2 := (not_frequently.1 hfr).mono fun n h => le_antisymm (hN n).2 (not_lt.1 h)
    obtain ⟨N, hN'⟩ := eventually_atTop.1 h1
    refine ⟨fun n => n + N, fun a b h => Nat.add_lt_add_right h N, ae_of_all _ fun ω => ?_⟩
    simp only [fun n : ℕ => hN' (n + N) (Nat.le_add_left N n)]
    exact ⟨tendsto_const_nhds, fun s => tendsto_const_nhds⟩

end CriticalFK.P283
