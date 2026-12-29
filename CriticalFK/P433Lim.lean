import CriticalFK.P433Pos
import CriticalFK.P433WW

/-! P433, part L: the limit when the length goes to zero, at `γ = 2`: the constant, its finiteness and positivity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}

/-! ## Fixed length -/

/-- The whole integral over the left lengths converges. -/
theorem tt_tend {η : ℕ → ℝ} (h0 : ∀ n, η n ∈ Ioo (0 : ℝ) 2) (T : Tq χ G B δ) {M : ℝ≥0∞} (hM : M < ⊤) (bd : ∀ n f, NN χ G (η n) (1 / η n) f ≤ M)
    (h : ∀ f, 0 < f → Tendsto (fun n => NN χ G (η n) (1 / η n) f) atTop (𝓝 (NN χ G 2 (1 / 2) f))) {φ : ℝ → ℝ} (W : Wq φ) {l : ℝ} (hl0 : 0 < l) :
    Tendsto (fun n => TT φ χ G (η n) (1 / η n) l) atTop (𝓝 (TT φ χ G 2 (1 / 2) l)) ∧ TT φ χ G 2 (1 / 2) l < ⊤ := by
  have mw : Measurable fun x : ℝ => ENNReal.ofReal (φ x / (l * x)) := (W.w.cont.measurable.div (measurable_id.const_mul l)).ennreal_ofReal
  have hd : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x / (l * x)) * M < ⊤ := by
    rw [lintegral_mul_const' _ _ hM.ne]; exact ENNReal.mul_lt_top (W.fin hl0) hM
  simp only [TT_NN]
  constructor
  · refine tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal (φ x / (l * x)) * M) (fun n => ?_) (fun n => ae_of_all _ fun x => mul_le_mul_right (bd n _) _) hd.ne ?_
    · exact mw.mul ((mNN (h0 n) (one_div_pos.2 (h0 n).1) T.cχ.measurable (cont_meas T.cG)).comp (measurable_id.const_mul l))
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ENNReal.Tendsto.const_mul (h _ (mul_pos hl0 hx)) (Or.inr ENNReal.ofReal_ne_top))
  · refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun x hx => mul_le_mul_right ?_ _) hd
    exact le_of_tendsto' (h _ (mul_pos hl0 hx)) fun n => bd n _

/-! ## Small lengths, uniformly in `η` -/

/-- The remainder of the comparison. -/
def Rm (c : Cpl) (η : ℝ) (H : Hlf (dDr η)) (l : ℝ) (φ : ℝ → ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) * ∫⁻ M', Dl c H l χ G x M'

theorem rm_small {c : Cpl} {g : ℝ} {φ : ℝ → ℝ} (k : ∀ S : Sq g, Tendsto (fun n => Rm c (S.η n) (S.H n) (S.l n) φ χ G) atTop (𝓝 0))
    {η : ℕ → ℝ} (H : ∀ n, Hlf (dDr (η n))) (hη : ∀ n, η n ∈ Ioo g 2) (h2 : Tendsto η atTop (𝓝 2)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ᶠ n in atTop, ∀ l ∈ Ioo 0 l₀, Rm c (η n) (H n) l φ χ G ≤ ε := by
  by_contra hn
  have hn' : ∀ l₀ : ℝ, 0 < l₀ → ∃ᶠ n in atTop, ∃ l ∈ Ioo 0 l₀, ε < Rm c (η n) (H n) l φ χ G := fun l₀ h0 h => hn ⟨l₀, h0, h.mono fun n h l hl => by
    by_contra h1; exact h ⟨l, hl, not_le.1 h1⟩⟩
  have hs : ∀ j : ℕ, ∃ n, j ≤ n ∧ ∃ l ∈ Ioo (0 : ℝ) (1 / (j + 1)), ε < Rm c (η n) (H n) l φ χ G := fun j =>
    ((frequently_atTop.1 (hn' (1 / (j + 1)) (by positivity))) j).imp fun n h => h
  choose n hn1 l hl1 hl2 using hs
  have tn : Tendsto n atTop atTop := tendsto_atTop_mono hn1 tendsto_id
  let S : Sq g := ⟨fun j => η (n j), l, fun j => H (n j), fun j => hη _, h2.comp tn, fun j => (hl1 j).1,
    squeeze_zero (fun j => (hl1 j).1.le) (fun j => (hl1 j).2.le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  obtain ⟨j, hj⟩ := ((k S).eventually (gt_mem_nhds hε)).exists
  exact lt_asymm hj (hl2 j)

/-! ## The passage to the limit, as a statement about numbers -/

section Num
variable {K W s P I : ℕ → ℝ≥0∞} {κ w Φ J : ℝ≥0∞}

theorem K_le (hw : 0 < w) (hwt : w ≠ ⊤) (n : ℕ) (hW : w ≤ W n) : K n ≤ K n * W n * w⁻¹ := by
  calc K n = K n * (w * w⁻¹) := by rw [ENNReal.mul_inv_cancel hw.ne' hwt, mul_one]
    _ ≤ K n * (W n * w⁻¹) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm

/-- Both bounds pass to the limit. -/
theorem num_lim (hw : 0 < w) (hwt : w ≠ ⊤) (hW : ∀ n, w ≤ W n) (hκ : Tendsto (fun n => K n * W n) atTop (𝓝 κ)) (ht : κ ≠ ⊤) (hs : Tendsto s atTop (𝓝 1))
    (hP : Tendsto P atTop (𝓝 Φ)) (hΦ : Φ ≠ ⊤) (hI : Tendsto I atTop (𝓝 J)) (hJ : J ≠ ⊤) {T b : ℕ → ℝ≥0∞} {T₀ ε : ℝ≥0∞} (hε : ε ≠ ⊤) (hT : Tendsto T atTop (𝓝 T₀))
    (eT : ∀ n, T n = K n * (s n * b n)) (h1 : ∀ᶠ n in atTop, b n ≤ P n * (W n * I n) + ε) (h2 : ∀ᶠ n in atTop, P n * (W n * I n) ≤ b n + ε) :
    T₀ ≤ κ * (Φ * J) + κ * w⁻¹ * ε ∧ κ * (Φ * J) ≤ T₀ + κ * w⁻¹ * ε := by
  have hwi : w⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hw.ne'
  have hPJ : Tendsto (fun n => P n * I n) atTop (𝓝 (Φ * J)) := ENNReal.Tendsto.mul hP (Or.inr hJ) hI (Or.inr hΦ)
  have a1 : Tendsto (fun n => K n * W n * (P n * I n)) atTop (𝓝 (κ * (Φ * J))) := ENNReal.Tendsto.mul hκ (Or.inr (ENNReal.mul_ne_top hΦ hJ)) hPJ (Or.inr ht)
  have a2 : Tendsto (fun n => K n * W n * w⁻¹ * ε) atTop (𝓝 (κ * w⁻¹ * ε)) :=
    ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul_const hκ (Or.inr hwi)) (Or.inr hε)
  have a3 : Tendsto (fun n => s n * (K n * W n * (P n * I n))) atTop (𝓝 (κ * (Φ * J))) := by
    simpa using ENNReal.Tendsto.mul hs (Or.inr (ENNReal.mul_ne_top ht (ENNReal.mul_ne_top hΦ hJ))) a1 (Or.inr ENNReal.one_ne_top)
  have a4 : Tendsto (fun n => s n * (K n * W n * w⁻¹ * ε)) atTop (𝓝 (κ * w⁻¹ * ε)) := by
    simpa using ENNReal.Tendsto.mul hs (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ht hwi) hε)) a2 (Or.inr ENNReal.one_ne_top)
  have kl := fun n => K_le (K := K) hw hwt n (hW n)
  constructor
  · refine le_of_tendsto_of_tendsto hT (a3.add a4) (h1.mono fun n h => ?_)
    show T n ≤ s n * (K n * W n * (P n * I n)) + s n * (K n * W n * w⁻¹ * ε)
    rw [eT]
    calc K n * (s n * b n) ≤ K n * (s n * (P n * (W n * I n) + ε)) := by gcongr
      _ = s n * (K n * W n * (P n * I n)) + s n * (K n * ε) := by ring
      _ ≤ _ := by gcongr; exact kl n
  · refine le_of_tendsto_of_tendsto a3 (hT.add a4) (h2.mono fun n h => ?_)
    show s n * (K n * W n * (P n * I n)) ≤ T n + s n * (K n * W n * w⁻¹ * ε)
    rw [eT]
    calc s n * (K n * W n * (P n * I n)) = K n * (s n * (P n * (W n * I n))) := by ring
      _ ≤ K n * (s n * (b n + ε)) := by gcongr
      _ = K n * (s n * b n) + s n * (K n * ε) := by ring
      _ ≤ _ := by gcongr; exact kl n

/-- The constants stay bounded. -/
theorem num_fin (hw : 0 < w) (hwt : w ≠ ⊤) (hW : ∀ n, w ≤ W n) (hκ : Tendsto (fun n => K n * W n) atTop (𝓝 κ)) (hs : Tendsto s atTop (𝓝 1))
    (hP : Tendsto P atTop (𝓝 Φ)) (hΦ : Φ ≠ ⊤) (hΦ0 : Φ ≠ 0) (hI : Tendsto I atTop (𝓝 J)) (hJ : J ≠ ⊤) (hJ0 : J ≠ 0) {T b : ℕ → ℝ≥0∞} {T₀ : ℝ≥0∞} (hT : Tendsto T atTop (𝓝 T₀))
    (hT0 : T₀ ≠ ⊤) (hK : ∀ n, K n ≠ ⊤) (hWI : ∀ᶠ n in atTop, W n * I n ≠ ⊤)
    (eT : ∀ n, T n = K n * (s n * b n)) (h2 : ∀ᶠ n in atTop, P n * (W n * I n) ≤ b n + w * (Φ * J) / 4) : κ ≠ ⊤ := by
  have hPJ : Tendsto (fun n => P n * I n) atTop (𝓝 (Φ * J)) := ENNReal.Tendsto.mul hP (Or.inr hJ) hI (Or.inr hΦ)
  have hq0 : Φ * J ≠ 0 := mul_ne_zero hΦ0 hJ0
  have hqt : Φ * J ≠ ⊤ := ENNReal.mul_ne_top hΦ hJ
  have half : Φ * J / 2 < Φ * J := ENNReal.half_lt_self hq0 hqt
  set q := Φ * J / 4 with hq
  have q0 : q ≠ 0 := ENNReal.div_ne_zero.2 ⟨hq0, by norm_num⟩
  have qt : q ≠ ⊤ := ENNReal.div_ne_top hqt (by norm_num)
  have q2 : Φ * J / 2 = q + q := by
    rw [hq, ← ENNReal.add_div, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  have key : ∀ᶠ n in atTop, K n * W n * q ≤ 2 * T n := by
    have hsh : ∀ᶠ n in atTop, (2 : ℝ≥0∞)⁻¹ < s n := hs.eventually (lt_mem_nhds (by simp))
    filter_upwards [h2, hPJ.eventually (lt_mem_nhds half), hsh, hWI, hI.eventually (lt_mem_nhds (pos_iff_ne_zero.2 hJ0))] with n a1 a2 a3 a4 a5
    have Wt : W n ≠ ⊤ := fun e => a4 (by rw [e, ENNReal.top_mul a5.ne'])
    have fin : K n * W n * q ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (hK n) Wt) qt
    have b1 : K n * W n * q + K n * W n * q ≤ K n * b n + K n * W n * q := by
      calc K n * W n * q + K n * W n * q = K n * W n * (Φ * J / 2) := by rw [q2]; ring
        _ ≤ K n * W n * (P n * I n) := by gcongr
        _ = K n * (P n * (W n * I n)) := by ring
        _ ≤ K n * (b n + w * (Φ * J) / 4) := by gcongr
        _ = K n * b n + K n * w * q := by rw [mul_add, hq, mul_div_assoc]; ring
        _ ≤ _ := by gcongr; exact hW n
    have b2 := (ENNReal.add_le_add_iff_right fin).1 b1
    refine b2.trans ?_
    rw [eT]
    calc K n * b n = 2 * (K n * ((2 : ℝ≥0∞)⁻¹ * b n)) := by
          rw [mul_left_comm (K n), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := by gcongr
  have l1 : Tendsto (fun n => K n * W n * q) atTop (𝓝 (κ * q)) := ENNReal.Tendsto.mul_const hκ (Or.inr qt)
  have l2 : Tendsto (fun n => 2 * T n) atTop (𝓝 (2 * T₀)) := ENNReal.Tendsto.const_mul hT (Or.inr (by norm_num))
  have l3 := le_of_tendsto_of_tendsto l1 l2 key
  intro e
  rw [e, ENNReal.top_mul q0] at l3
  exact (ENNReal.mul_lt_top (by norm_num) hT0.lt_top).not_ge l3

/-- The bound, uniform in the length. -/
theorem num_bd (hw : 0 < w) (hwt : w ≠ ⊤) (hW : ∀ n, w ≤ W n) (hκ : Tendsto (fun n => K n * W n) atTop (𝓝 κ)) (ht : κ ≠ ⊤) (hs : Tendsto s atTop (𝓝 1))
    (hP : Tendsto P atTop (𝓝 Φ)) (hΦ : Φ ≠ ⊤) {T b : ℕ → ℝ≥0∞} {T₀ D : ℝ≥0∞} (hD : D ≠ ⊤) (hT : Tendsto T atTop (𝓝 T₀))
    (eT : ∀ n, T n = K n * (s n * b n)) (h1 : ∀ n, b n ≤ P n * D) : T₀ ≤ κ * w⁻¹ * (Φ * D) := by
  have hwi : w⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hw.ne'
  have a1 : Tendsto (fun n => K n * W n * w⁻¹ * (P n * D)) atTop (𝓝 (κ * w⁻¹ * (Φ * D))) :=
    ENNReal.Tendsto.mul (ENNReal.Tendsto.mul_const hκ (Or.inr hwi)) (Or.inr (ENNReal.mul_ne_top hΦ hD)) (ENNReal.Tendsto.mul_const hP (Or.inr hD))
      (Or.inr (ENNReal.mul_ne_top ht hwi))
  have a2 : Tendsto (fun n => s n * (K n * W n * w⁻¹ * (P n * D))) atTop (𝓝 (κ * w⁻¹ * (Φ * D))) := by
    simpa using ENNReal.Tendsto.mul hs (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top ht hwi) (ENNReal.mul_ne_top hΦ hD))) a1 (Or.inr ENNReal.one_ne_top)
  refine le_of_tendsto_of_tendsto' hT a2 fun n => ?_
  rw [eT]
  calc K n * (s n * b n) ≤ K n * W n * w⁻¹ * (s n * (P n * D)) := by gcongr; exacts [K_le hw hwt n (hW n), h1 n]
    _ = _ := by ring
end Num

end CriticalFK.P433
