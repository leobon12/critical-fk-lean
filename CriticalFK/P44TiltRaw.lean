import CriticalFK.S01StatementsCylinder
import MoT.Pf.S27_F1c

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44

/-- A smaller nonnegative power is controlled by one plus the larger power. -/
theorem rpow_le_one_add {x q s : ℝ} (hx : 0 < x) (hq : 0 ≤ q) (hqs : q ≤ s) :
    x ^ q ≤ 1 + x ^ s := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx.le h hq).trans (le_add_of_nonneg_right (Real.rpow_pos_of_pos hx s).le)
  · exact (Real.rpow_le_rpow_of_exponent_le h hqs).trans (le_add_of_nonneg_left zero_le_one)

/-- The square of the error has a common integrable power bound. -/
theorem power_error_sq_le {x q s : ℝ} (hx : 0 < x) (hq : 0 ≤ q) (hqs : 2 * q ≤ s) :
    |x ^ q - 1| ^ 2 ≤ 2 + x ^ s := by
  have h := rpow_le_one_add hx (by positivity : 0 ≤ q * 2) (by linarith : q * 2 ≤ s)
  have he : x ^ (q * 2) = (x ^ q) ^ (2 : ℕ) := by
    simpa using Real.rpow_mul_natCast hx.le q 2
  rw [he] at h
  rw [sq_abs]
  nlinarith [Real.rpow_pos_of_pos hx q]

/-- A positive-moment bound implies integrability of smaller powers and their errors. -/
theorem integrable_power_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {q s : ℝ}
    (hm : Measurable X) (hx : ∀ᵐ ω ∂P, 0 < X ω) (hq : 0 ≤ q) (hqs : 2 * q ≤ s)
    {C : ℝ≥0∞} (hC : C < ⊤) (hM : ∫⁻ ω, ENNReal.ofReal (X ω ^ s) ∂P ≤ C) :
    Integrable (fun ω => X ω ^ q) P ∧
    Integrable (fun ω => |X ω ^ q - 1| ^ 2) P ∧
    (∫ ω, |X ω ^ q - 1| ^ 2 ∂P) ≤ 2 + C.toReal := by
  have hs0 : 0 ≤ᵐ[P] (fun ω => X ω ^ s) := hx.mono fun ω h => (Real.rpow_pos_of_pos h s).le
  have hsi : Integrable (fun ω => X ω ^ s) P :=
    ⟨(hm.pow_const s).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hs0).2 (hM.trans_lt hC)⟩
  have hsiC : (∫ ω, X ω ^ s ∂P) ≤ C.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hs0 (hm.pow_const s).aestronglyMeasurable]
    exact ENNReal.toReal_mono hC.ne hM
  have hbound := hx.mono fun ω h => power_error_sq_le h hq hqs
  have hi : Integrable (fun ω => |X ω ^ q - 1| ^ 2) P :=
    ((integrable_const 2).add hsi).mono'
      (((hm.pow_const q).sub measurable_const).abs.pow_const 2).aestronglyMeasurable
      (hbound.mono fun ω h => by
        change ‖(|X ω ^ q - 1| ^ (2 : ℕ))‖ ≤ 2 + X ω ^ s
        rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] )
  have hXi : Integrable (fun ω => X ω ^ q) P :=
    ((integrable_const 1).add hsi).mono' (hm.pow_const q).aestronglyMeasurable
      (hx.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h q)]
        exact rpow_le_one_add h hq (by linarith))
  refine ⟨hXi, hi, (integral_mono_ae hi ((integrable_const 2).add hsi) hbound).trans ?_⟩
  change (∫ ω, 2 + X ω ^ s ∂P) ≤ 2 + C.toReal
  rw [integral_add (integrable_const 2) hsi]
  simpa using add_le_add_left hsiC 2

/-- The vanishing-power error tends to zero in L¹. Initial exponents can be
arbitrarily large; only the eventual second-moment bound is used. -/
theorem power_error_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (p : ℕ → ℝ)
    (hX : ∀ n, Measurable (X n) ∧ ∀ᵐ ω ∂P, 0 < X n ω)
    (hY : ∀ᵐ ω ∂P, 0 < Y ω) (hlim : TendstoInMeasure P X atTop Y)
    (hp : ∀ n, 0 ≤ p n) (hp0 : Tendsto p atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) {C : ℝ≥0∞} (hC : C < ⊤)
    (hM : ∀ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ s) ∂P ≤ C) :
    Tendsto (fun n => ∫ ω, |X n ω ^ p n - 1| ∂P) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, Integrable (fun ω => X n ω ^ p n) P := by
  let q : ℕ → ℝ := fun n => min (p n) (s / 2)
  have hq : ∀ n, 0 ≤ q n := fun n => le_min (hp n) (by positivity)
  have hqs : ∀ n, 2 * q n ≤ s := fun n => by have := min_le_right (p n) (s / 2); dsimp [q]; linarith
  have he : p =ᶠ[atTop] q := (hp0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < s / 2))).mono
    fun n hn => (min_eq_left hn.le).symm
  have hq0 : Tendsto q atTop (𝓝 0) := hp0.congr' he
  have hi := fun n => integrable_power_error (hX n).1 (hX n).2 (hq n) (hqs n) hC (hM n)
  have ht : Tendsto (fun n => ∫ ω, |X n ω ^ q n - 1| ∂P) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, hms, hAe⟩ := (hlim.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have ha : ∀ᵐ ω ∂P, Tendsto (fun n => |X (ns (ms n)) ω ^ q (ns (ms n)) - 1|) atTop (𝓝 0) := by
      filter_upwards [hAe, hY] with ω hω hYω
      simpa using ((hω.rpow (hq0.comp (hns.comp hms.tendsto_atTop)) (Or.inl hYω.ne')).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
    simpa using MoT.Pf.S27_F1.tendsto_integral_of_sq
      (fun n => (((hX (ns (ms n))).1.pow_const _).sub measurable_const).abs)
      (fun n ω => abs_nonneg _) (fun n => (hi (ns (ms n))).2.1)
      (fun n => (hi (ns (ms n))).2.2) ha
  exact ⟨ht.congr' (he.mono fun n hn => by dsimp only; rw [hn]), he.mono fun n hn => by rw [hn]; exact (hi n).1⟩

end CriticalFK.P44
