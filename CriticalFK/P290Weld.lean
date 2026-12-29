import CriticalFK.P285Main
import CriticalFK.P287FinalTail

/-! P290, 11: the welding integral of two chains, tested by windows and Laplace functionals, is continuous at `γ = 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41 CriticalFK.P285

/-- One chain with trunk length `T` on the bank `s`, window for the other bank. -/
def Aw (γ : ℝ) (s : Side) (φ : ℝ → ℝ) (g : BeadTest) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal (φ (chainLen γ s.opp r).toReal * laplace γ s g r) ∂chainBy γ (chainWeight γ) s T

theorem lap_mem (γ : ℝ) (s : Side) (g : BeadTest) (r : RawChain HField) : 0 ≤ laplace γ s g r ∧ laplace γ s g r ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (tsum_nonneg fun m => ?_))⟩
  cases r m with
  | none => exact le_rfl
  | some p => exact g.nonneg _

theorem by_finite (hC : Q3_chain) {γ : ℝ} (hγ : Near γ) (s : Side) {T : ℝ} (hT : 0 < T) :
    IsFiniteMeasure (chainBy γ (chainWeight γ) s T) := ((hC γ hγ).2.2.1 s T hT).1

theorem Aw_eq (hL : Q3_lengths) (hC : Q3_chain) {γ : ℝ} (hγ : Near γ) (s : Side) {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) {B : ℝ}
    (hB : ∀ x, φ x ≤ B) (g : BeadTest) {T : ℝ} (hT : 0 < T) :
    Aw γ s φ g T = ENNReal.ofReal (∫ r, φ (chainLen γ s.opp r).toReal * laplace γ s g r ∂chainBy γ (chainWeight γ) s T) := by
  have := by_finite hC hγ s hT
  unfold Aw
  rw [ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun r => mul_nonneg (h0 _) (lap_mem γ s g r).1)]
  refine Integrable.of_bound ((hφ.measurable.comp (measurable_chainLen γ _).ennreal_toReal).aestronglyMeasurable.mul (aesm_laplace hL hγ s s g T)) B
    (ae_of_all _ fun r => ?_)
  have h1 := lap_mem γ s g r
  rw [Real.norm_of_nonneg (mul_nonneg (h0 _) h1.1)]
  calc _ ≤ B * 1 := mul_le_mul (hB _) h1.2 h1.1 ((h0 0).trans (hB 0))
    _ = B := mul_one B

theorem Aw_tendsto (hL : Q3_lengths) (hC : Q3_chain) (hCL : Q3_chain_limit) {γ : ℕ → ℝ} (hγ : ∀ n, Near (γ n)) (h : Tendsto γ atTop (𝓝 2)) (s : Side)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) {B : ℝ} (hB : ∀ x, φ x ≤ B) (g : BeadTest) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => Aw (γ n) s φ g T) atTop (𝓝 (Aw 2 s φ g T)) := by
  rw [Aw_eq hL hC near_two s hφ h0 hB g hT, funext fun n => Aw_eq hL hC (hγ n) s hφ h0 hB g hT]
  have := hCL.2 γ hγ h s s (fun _ => T) T hT tendsto_const_nhds g φ hφ ⟨B, fun x => by rw [abs_of_nonneg (h0 x)]; exact hB x⟩
  rw [weight_two]
  exact ENNReal.tendsto_ofReal this

/-- The scaled chain, jointly in the chain and the length. -/
theorem measurable_fit₂ (γ : ℝ) (s : Side) : Measurable fun q : ℝ × RawChain HField => setChainLen γ s q.1 (upTo 1 q.2) := by
  have hu : Measurable fun q : ℝ × RawChain HField => upTo 1 q.2 := P287.measurable_upTo.comp (measurable_const.prodMk measurable_snd)
  have hc : Measurable fun q : ℝ × RawChain HField => 2 / γ * Real.log (q.1 / (P287.tau γ s q.2).toReal) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_fst.div ((P287.measurable_tau γ s).comp measurable_snd).ennreal_toReal))
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun q : (ℝ × HField) × ℝ => (q.1.1, shift q.1.2 q.2) :=
    measurable_fst.fst.prodMk (S04C3.meas_shift measurable_fst.snd measurable_snd)
  have h0 : Measurable fun q : ℝ × RawChain HField => ((upTo 1 q.2 n, 2 / γ * Real.log (q.1 / (P287.tau γ s q.2).toReal)) : Option (ℝ × HField) × ℝ) :=
    Measurable.prodMk ((measurable_pi_apply n).comp hu) hc
  have h2 := (measurable_option_map h1).comp ((S15O1.measurable_option_pair (X := ℝ × HField) (Y := ℝ)).comp h0)
  convert h2 using 1
  funext r
  simp only [Function.comp_apply, setChainLen, RawChain.map, P287.tau]
  cases upTo 1 r.2 n <;> rfl

/-- Integrals over `chainBy` are measurable in the length. -/
theorem measurable_by {γ : ℝ} (hγ : Near γ) (s : Side) {F : RawChain HField → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun T : ℝ => ∫⁻ r, F r ∂chainBy γ (chainWeight γ) s T := by
  have e : ∀ T : ℝ, ∫⁻ r, F r ∂chainBy γ (chainWeight γ) s T = ENNReal.ofReal (P285.ix γ * T ^ (P285.ix γ - 1)) *
      ∫⁻ r, F (setChainLen γ s T (upTo 1 r)) ∂(chainLaw γ (chainWeight γ)).withDensity (P285.den γ s) := fun T => by
    rw [chainBy_eq hγ, lintegral_smul_measure, lintegral_map hF (measurable_fit γ s T), smul_eq_mul]; rfl
  simp only [e]
  refine Measurable.mul (by fun_prop) ?_
  exact Measurable.lintegral_prod_right' (ν := (chainLaw γ (chainWeight γ)).withDensity (P285.den γ s)) (hF.comp (measurable_fit₂ γ s))

theorem Aw_lapl (hL : Q3_lengths) {γ : ℝ} (hγ : Near γ) (s : Side) (φ : ℝ → ℝ) (g : BeadTest) (T : ℝ) :
    Aw γ s φ g T = ∫⁻ r, ENNReal.ofReal (φ (chainLen γ s.opp r).toReal * lapl γ s g r) ∂chainBy γ (chainWeight γ) s T :=
  lintegral_congr_ae ((ae_nic_by hL hγ s T).mono fun r H => by simp only [laplace_eq H s g])

theorem Aw_meas (hL : Q3_lengths) {γ : ℝ} (hγ : Near γ) (s : Side) {φ : ℝ → ℝ} (hφ : Continuous φ) (g : BeadTest) : Measurable (Aw γ s φ g) := by
  rw [funext (Aw_lapl hL hγ s φ g)]
  exact measurable_by hγ s ((hφ.measurable.comp (measurable_chainLen γ _).ennreal_toReal).mul (measurable_lapl γ s g)).ennreal_ofReal

/-- The bound by the mass of a window. -/
theorem Aw_le {γ : ℝ} (s : Side) {φ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ φ x) {B α β : ℝ} (hB : ∀ x, φ x ≤ B) (hs : ∀ x, x ∉ Icc α β → φ x = 0) (g : BeadTest) (T : ℝ) :
    Aw γ s φ g T ≤ ENNReal.ofReal B * chainBy γ (chainWeight γ) s T {r | (chainLen γ s.opp r).toReal ∈ Icc α β} := by
  have mS : MeasurableSet {r : RawChain HField | (chainLen γ s.opp r).toReal ∈ Icc α β} := (measurable_chainLen γ s.opp).ennreal_toReal measurableSet_Icc
  rw [← lintegral_indicator_one mS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun r => ?_
  by_cases h : r ∈ {r : RawChain HField | (chainLen γ s.opp r).toReal ∈ Icc α β}
  · rw [indicator_of_mem h, Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := lap_mem γ s g r
    calc _ ≤ B * 1 := mul_le_mul (hB _) h1.2 h1.1 ((h0 0).trans (hB 0))
      _ = B := mul_one B
  · rw [hs _ h, zero_mul, ENNReal.ofReal_zero]; exact zero_le

/-- The welding integral. -/
def Wd (γ : ℝ) (φ χ : ℝ → ℝ) (g g' : BeadTest) : ℝ≥0∞ := ∫⁻ T in Ioi 0, Aw γ .right φ g T * Aw γ .left χ g' T

/-- The integrable bound of the product. -/
def bnd (α β K T : ℝ) : ℝ := if T ≤ 1 then K ^ 2 * (α ^ (-(1 / 8) : ℝ)) ^ 2 * T ^ ((1 / 4 : ℝ) - 1) else K ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2 * T ^ (-1 - 1 / 8 : ℝ)

theorem bnd_int (α β K : ℝ) : ∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (bnd α β K T) < ⊤ := by
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · have i : IntegrableOn (fun T : ℝ => K ^ 2 * (α ^ (-(1 / 8) : ℝ)) ^ 2 * T ^ ((1 / 4 : ℝ) - 1)) (Ioc 0 1) := by
      refine Integrable.const_mul ?_ _
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine (setLIntegral_mono' measurableSet_Ioc fun T hT => ?_).trans_lt i.lintegral_lt_top
    unfold bnd; rw [ite_eq_left hT.2]
  · have i : IntegrableOn (fun T : ℝ => K ^ 2 * (β ^ (1 / 8 : ℝ)) ^ 2 * T ^ (-1 - 1 / 8 : ℝ)) (Ioi 1) :=
      Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos) _
    refine (setLIntegral_mono' measurableSet_Ioi fun T hT => ?_).trans_lt i.lintegral_lt_top
    unfold bnd; rw [ite_eq_right (not_le.2 hT)]

theorem prod_le {γ : ℝ} (hγ : Near γ) (hb : P287.ix γ ≤ 9 / 16) {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K)
    (hd : ∀ s : Side, ∫⁻ r, P287.dom (P287.tau γ s r) (P287.tau γ s.opp r) ∂chainLaw γ (chainWeight γ) ≤ ENNReal.ofReal K) {T : ℝ} (hT : 0 < T) :
    chainBy γ (chainWeight γ) .right T {r | (chainLen γ .left r).toReal ∈ Icc α β} * chainBy γ (chainWeight γ) .left T {r | (chainLen γ .right r).toReal ∈ Icc α β}
      ≤ ENNReal.ofReal (bnd α β K T) := by
  have h1 := P287.factor_le hγ hb .right hT hα hβ hK (hd _)
  have h2 := P287.factor_le hγ hb .left hT hα hβ hK (hd _)
  refine (mul_le_mul' h1 h2).trans ?_
  have hf := P287.fac_pos hα hβ hT
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold bnd
  split_ifs with h
  · exact P287.small_T (P287.ix_half hγ) hα hβ hT h
  · exact P287.large_T hb hα hβ (not_le.1 h).le

/-- A window in numbers. -/
theorem window (φ : Window1) : ∃ α β B : ℝ, 0 < α ∧ α < β ∧ (∀ x, φ.fn x ≤ B) ∧ ∀ x, x ∉ Icc α β → φ.fn x = 0 := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, φ.fn x ≤ B := by
    obtain ⟨B, hB⟩ := φ.compact.exists_bound_of_continuous φ.cont
    exact ⟨B, fun x => (le_abs_self _).trans (hB x)⟩
  have hc : IsCompact (tsupport φ.fn) := φ.compact
  rcases (tsupport φ.fn).eq_empty_or_nonempty with h | h
  · exact ⟨1, 2, B, one_pos, by norm_num, hB, fun x _ => image_eq_zero_of_notMem_tsupport (by rw [h]; exact notMem_empty x)⟩
  · obtain ⟨a, ha, ha'⟩ := hc.exists_isLeast h
    obtain ⟨b, hb, hb'⟩ := hc.exists_isGreatest h
    refine ⟨a, b + 1, B, φ.inside ha, by linarith [ha' hb], hB, fun x hx => image_eq_zero_of_notMem_tsupport fun hx' => hx ⟨ha' hx', by linarith [hb' hx']⟩⟩

theorem windows (φ χ : Window1) : ∃ α β B : ℝ, 0 < α ∧ α < β ∧ 0 < B ∧ (∀ x, φ.fn x ≤ B ∧ χ.fn x ≤ B) ∧ ∀ x, x ∉ Icc α β → φ.fn x = 0 ∧ χ.fn x = 0 := by
  obtain ⟨a, b, B, h1, h2, h3, h4⟩ := window φ
  obtain ⟨a', b', B', h1', h2', h3', h4'⟩ := window χ
  refine ⟨min a a', max b b', max (max B B') 1, lt_min h1 h1', (min_le_left _ _).trans_lt (h2.trans_le (le_max_left _ _)), lt_max_of_lt_right one_pos,
    fun x => ⟨(h3 x).trans ((le_max_left _ _).trans (le_max_left _ _)), (h3' x).trans ((le_max_right _ _).trans (le_max_left _ _))⟩, fun x hx => ⟨h4 x fun h => hx ?_, h4' x fun h => hx ?_⟩⟩
  · exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩

theorem to_lim2 {γ : ℕ → ℝ} (hγ : ∀ n, Near (γ n)) (h : Tendsto γ atTop (𝓝 2)) : Tendsto γ atTop P287.lim2 :=
  tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hγ⟩

/-- The common bound. -/
theorem Aw_prod_le {γ : ℝ} (hγ : Near γ) (hb : P287.ix γ ≤ 9 / 16) {α β K B : ℝ} (hα : 0 < α) (hβ : 0 < β) (hK : 0 < K) (hB : 0 < B)
    (hd : ∀ s : Side, ∫⁻ r, P287.dom (P287.tau γ s r) (P287.tau γ s.opp r) ∂chainLaw γ (chainWeight γ) ≤ ENNReal.ofReal K) {φ χ : Window1}
    (h1 : ∀ x, φ.fn x ≤ B ∧ χ.fn x ≤ B) (h2 : ∀ x, x ∉ Icc α β → φ.fn x = 0 ∧ χ.fn x = 0) (g g' : BeadTest) {T : ℝ} (hT : 0 < T) :
    Aw γ .right φ.fn g T * Aw γ .left χ.fn g' T ≤ ENNReal.ofReal (B * B) * ENNReal.ofReal (bnd α β K T) := by
  refine (mul_le_mul' (Aw_le .right φ.nonneg (fun x => (h1 x).1) (fun x hx => (h2 x hx).1) g T)
    (Aw_le .left χ.nonneg (fun x => (h1 x).2) (fun x hx => (h2 x hx).2) g' T)).trans ?_
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul hB.le]
  exact mul_le_mul' le_rfl (prod_le hγ hb hα hβ hK hd hT)

/-- **The welding integral is continuous.** -/
theorem Wd_tendsto (hL : Q3_lengths) (hQ : Q3_limit) (hC : Q3_chain) (hCL : Q3_chain_limit) {γ : ℕ → ℝ} (hγ : ∀ n, Near (γ n)) (h : Tendsto γ atTop (𝓝 2))
    (φ χ : Window1) (g g' : BeadTest) :
    Tendsto (fun n => Wd (γ n) φ.fn χ.fn g g') atTop (𝓝 (Wd 2 φ.fn χ.fn g g')) := by
  obtain ⟨α, β, B, hα, hαβ, hB, h1, h2⟩ := windows φ χ
  obtain ⟨K, hK, hd⟩ := P287.dom_bound hL hQ
  have ev := (to_lim2 hγ h).eventually (hd.and (P287.ix_tendsto (Iic_mem_nhds (show (1 / 2 : ℝ) < 9 / 16 by norm_num))))
  refine tendsto_lintegral_filter_of_dominated_convergence (fun T => ENNReal.ofReal (B * B) * ENNReal.ofReal (bnd α β K T)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => ((Aw_meas hL (hγ n) .right φ.cont g).mul (Aw_meas hL (hγ n) .left χ.cont g'))
  · filter_upwards [ev] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    exact Aw_prod_le (hγ n) hn.2 hα (hα.trans hαβ) hK hB hn.1 h1 h2 g g' hT
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (bnd_int α β K).ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    have fin : ∀ (s : Side) (ψ : Window1) (g : BeadTest), (∀ x, ψ.fn x ≤ B) → Aw 2 s ψ.fn g T ≠ ⊤ := fun s ψ g hψ => by
      rw [Aw_eq hL hC near_two s ψ.cont ψ.nonneg hψ g hT]; exact ENNReal.ofReal_ne_top
    exact ENNReal.Tendsto.mul (Aw_tendsto hL hC hCL hγ h .right φ.cont φ.nonneg (fun x => (h1 x).1) g hT) (Or.inr (fin .left χ g' fun x => (h1 x).2))
      (Aw_tendsto hL hC hCL hγ h .left χ.cont χ.nonneg (fun x => (h1 x).2) g' hT) (Or.inr (fin .right φ g fun x => (h1 x).1))

theorem Wd_fin (hL : Q3_lengths) (hQ : Q3_limit) (φ χ : Window1) (g g' : BeadTest) : Wd 2 φ.fn χ.fn g g' ≠ ⊤ := by
  obtain ⟨α, β, B, hα, hαβ, hB, h1, h2⟩ := windows φ χ
  obtain ⟨K, hK, hd⟩ := P287.dom_bound hL hQ
  have ev := (to_lim2 (fun _ : ℕ => near_two) tendsto_const_nhds).eventually (hd.and (P287.ix_tendsto (Iic_mem_nhds (show (1 / 2 : ℝ) < 9 / 16 by norm_num))))
  obtain ⟨n, hn⟩ := ev.exists
  refine ne_top_of_le_ne_top (b := ∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal (B * B) * ENNReal.ofReal (bnd α β K T)) ?_
    (setLIntegral_mono' measurableSet_Ioi fun T hT => Aw_prod_le near_two hn.2 hα (hα.trans hαβ) hK hB hn.1 h1 h2 g g' hT)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (bnd_int α β K).ne

end CriticalFK.P290
