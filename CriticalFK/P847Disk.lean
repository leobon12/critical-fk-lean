import CriticalFK.P36Scale
import CriticalFK.P93Prob
import CriticalFK.P08AreaTransfer
import CriticalFK.P619AreaLow

/-! P847, negative moments uniform in the parameter near 2: along a sequence `g → 2` the infimum of the masses has all negative moments.
First the middle of one disk, for the field with zero boundary values. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.Anc (ballW)
open MoT.S03A9A MoT.Sk03
open scoped ENNReal NNReal
namespace CriticalFK.P847
open S01

/-- Mass of the middle of a disk. -/
def mid (γ : ℝ) (z : ℂ) (r : ℝ) (T : Fld (ballW z r)) : ℝ≥0∞ := normalizedChaos γ T (Metric.ball z (r / 2))
/-- Its infimum along a sequence. -/
def imid (g : ℕ → ℝ) (z : ℂ) (r : ℝ) (T : Fld (ballW z r)) : ℝ≥0∞ := ⨅ n, mid (g n) z r T

variable {z : ℂ} {r : ℝ} {g : ℕ → ℝ}

theorem normalized_apply (γ : ℝ) {U : Window} (h : Fld U) (S : Set ℂ) :
    normalizedChaos γ h S = (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ h S := rfl

theorem measurable_mid (γ : ℝ) (z : ℂ) (r : ℝ) : Measurable (mid γ z r) := by
  change Measurable fun T : Fld (ballW z r) => (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * qArea γ T (Metric.ball z (r / 2))
  exact ((Measure.measurable_coe measurableSet_ball).comp ((S03A2M.choice_borel γ).1 _).1).const_mul _

theorem measurable_imid (g : ℕ → ℝ) (z : ℂ) (r : ℝ) : Measurable (imid g z r) := Measurable.iInf fun n => measurable_mid (g n) z r

/-- Inequalities with a common factor pass to the infimum. -/
theorem mul_iInf_le {a b : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ n, c * a n ≤ b n) : c * ⨅ n, a n ≤ ⨅ n, b n :=
  le_iInf fun n => (mul_le_mul_right (iInf_le _ n) c).trans (h n)

theorem iInf_pos_of {a : ℕ → ℝ≥0∞} {x : ℕ → ℝ} {y : ℝ} (h0 : ∀ n, a n ≠ 0) (hx : Tendsto x atTop (𝓝 y)) (hy : 0 < y)
    (hle : ∀ n, ENNReal.ofReal (x n) ≤ a n) : ⨅ n, a n ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (lt_mem_nhds (half_lt_self hy)))
  have key : ∀ N : ℕ, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ n < N, c ≤ a n := fun N => by
    induction N with
    | zero => exact ⟨1, one_ne_zero, fun n hn => absurd hn (by omega)⟩
    | succ N ih =>
      obtain ⟨c, hc, h⟩ := ih
      refine ⟨min c (a N), (lt_min (pos_iff_ne_zero.2 hc) (pos_iff_ne_zero.2 (h0 N))).ne', fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h1 | rfl
      · exact (min_le_left _ _).trans (h n h1)
      · exact min_le_right _ _
  obtain ⟨c, hc, hcn⟩ := key N
  have h2 : 0 < min c (ENNReal.ofReal (y / 2)) := lt_min (pos_iff_ne_zero.2 hc) (ENNReal.ofReal_pos.2 (by positivity))
  refine (h2.trans_le (le_iInf fun n => ?_)).ne'
  rcases lt_or_ge n N with h3 | h3
  · exact (min_le_left _ _).trans (hcn n h3)
  · exact (min_le_right _ _).trans ((ENNReal.ofReal_le_ofReal (hN n h3).le).trans (hle n))

/-! ## Positivity along a subsequence -/

def bump (z : ℂ) (hr : 0 < r) : ContDiffBump z := ⟨r / 4, r / 2, by positivity, by linarith⟩
def bumpC (z : ℂ) (hr : 0 < r) : C(ℂ, ℝ) := ⟨bump z hr, (bump z hr).continuous⟩

theorem bump_test (hr : 0 < r) : TestIn (diskWindow z r) (bumpC z hr) := by
  refine ⟨(bump z hr).hasCompactSupport, ?_⟩
  change tsupport (bump z hr) ⊆ Metric.ball z r
  rw [(bump z hr).tsupport_eq]
  exact Metric.closedBall_subset_ball (by simp only [bump]; linarith)

theorem bump_le (hr : 0 < r) (ν : Measure ℂ) : ENNReal.ofReal (∫ w, bumpC z hr w ∂ν) ≤ ν (Metric.ball z (r / 2)) := by
  by_cases hi : Integrable (fun w => bumpC z hr w) ν
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => (bump z hr).nonneg), ← lintegral_indicator_one measurableSet_ball]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ Metric.ball z (r / 2)
    · rw [indicator_of_mem hw]; exact ENNReal.ofReal_le_one.2 (bump z hr).le_one
    · have : bump z hr w = 0 := (bump z hr).zero_of_le_dist (not_lt.1 hw)
      show ENNReal.ofReal (bump z hr w) ≤ _
      rw [this]; simp
  · rw [integral_undef hi]; simp

theorem bump_pos (hr : 0 < r) {ν : Measure ℂ} (h : GoodChaos (diskWindow z r) ν) : 0 < ∫ w, bumpC z hr w ∂ν := by
  have ht := bump_test (z := z) hr
  have hfin := h.1.2 _ ht.1 ht.2
  have hi : Integrable (fun w => bumpC z hr w) ν :=
    (integrableOn_iff_integrable_of_support_subset (subset_tsupport (bumpC z hr))).1
      ((bumpC z hr).continuous.continuousOn.integrableOn_of_subset_isCompact ht.1 (isClosed_tsupport _).measurableSet Subset.rfl hfin.ne)
  refine (integral_pos_iff_support_of_nonneg (fun w => (bump z hr).nonneg) hi).2 ?_
  have hs : Function.support (fun w => bump z hr w) = Metric.ball z (r / 2) := (bump z hr).support_eq
  rw [hs]
  exact h.2.2 _ Metric.isOpen_ball (Metric.ball_subset_ball (by linarith)) ⟨z, Metric.mem_ball_self (by positivity)⟩

theorem ne_zero_mid {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hr : 0 < r) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld (ballW z r)}
    (hZ : GFF P Z fun _ => 0) : ∀ᵐ ω ∂P, mid γ z r (Z ω) ≠ 0 := by
  filter_upwards [area_pos hγ hr hZ] with ω hω
  exact mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) hω

/-- A subsequence with positive infimum. -/
theorem exists_sub (hr : 0 < r) (hg : ∀ n, g n ∈ Ioo (0 : ℝ) 2) (hlim : Tendsto g atTop (𝓝[<] (2 : ℝ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)),
      GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, imid (g ∘ φ) z r (Z ω) ≠ 0 := by
  have hG : GFF (diskLaw z r) (id : Fld (ballW z r) → _) (fun _ => 0) :=
    Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) (S03S2.zero_loc _)
  obtain ⟨-, hgood, hconv, -⟩ := P94.E2_1_proved.2 z r hr
  obtain ⟨-, -, hc⟩ := hconv (bumpC z hr) (bump_test hr)
  obtain ⟨φ, hφ, hae⟩ := (show TendstoInMeasure (diskLaw z r) (fun n h => ∫ w, bumpC z hr w ∂normalizedChaos (g n) h) atTop
    (fun h => ∫ w, bumpC z hr w ∂criticalChaos h) from fun ε hε => (hc ε hε).comp hlim).exists_seq_tendsto_ae
  refine ⟨φ, hφ, fun Ω _ P Z hZ => ?_⟩
  have h1 : ∀ᵐ h ∂diskLaw z r, imid (g ∘ φ) z r h ≠ 0 := by
    filter_upwards [hae, hgood, ae_all_iff.2 fun n => ne_zero_mid (hg (φ n)) hr hG] with h h1 h2 h3
    exact iInf_pos_of h3 h1 (bump_pos hr h2) fun n => bump_le hr _
  obtain ⟨hP, hz⟩ := S03S2.gff_iff_zb.1 hZ
  have hl : P.map Z = diskLaw z r := Lib.N25_2.map_eq_gffLaw_zero (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hz
  rw [← hl] at h1
  exact ae_of_ae_map hz.measurable.aemeasurable h1

/-! ## Negative moments -/

theorem mid_neg (hr : 0 < r) (hg : ∀ n, g n ∈ Ioo (0 : ℝ) 2)
    (hpos : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z r)),
      GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, imid g z r (Z ω) ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, imid g z r (Z ω) ^ (-p) ∂P < ⊤ := by
  have hs : 0 < r / 8 := by positivity
  let ζ : Fin 2 → ℂ := fun i => z + ((r * off i : ℝ) : ℂ)
  obtain ⟨hζ, hd⟩ := geom hr (ζ := ζ) fun _ => rfl
  have hle : ∀ i, ballW (ζ i) (r / 8) ≤ ballW z r := fun i => Metric.ball_subset_ball' (by rw [hζ]; linarith)
  refine neg_of_low (lam := 2) hr hs hle hd (F := imid g z r) (measurable_imid g z r) hp
    (Real.exp_pos (-(4 * |Real.log (r / 8 / r)|))) hpos (fun i Ω _ P Z Z' h h' => ?_) hZ
  filter_upwards [ae_all_iff.2 fun n => ae_area (hg n) h, ae_all_iff.2 fun n => ae_area (hg n) h'] with ω h1 h2 f M hf he hM
  refine mul_iInf_le fun n => ?_
  have h3 := low_area (hg n) hr hs (hle i) (Metric.ball_subset_ball' (by rw [hζ]; linarith)) (h1 n) (h2 n) hf he hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (Metric.mem_closedBall_self (by positivity)))
  simp only [mid, normalized_apply]
  rw [mul_left_comm]
  refine mul_le_mul_right ((mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _).trans h3) _
  have hq := P08.gamma_charge (hg n)
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  · rw [← mul_assoc]
    have h4 := neg_abs_le (g n * Q (g n) * Real.log (r / 8 / r))
    rw [abs_mul, abs_of_nonneg hq.1] at h4
    nlinarith [abs_nonneg (Real.log (r / 8 / r)), hq.2]
  · nlinarith [(hg n).2]

end CriticalFK.P847
