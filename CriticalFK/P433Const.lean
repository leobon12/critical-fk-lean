import CriticalFK.P433Lim

/-! P433, part Co: **the constant**: at `γ = 2` the integrals with small length on the left go to a multiple of the integral over the
beads with two free lengths; and a bound which holds for all lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

/-- The integral of a window. -/
def Iw (φ : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x)

theorem iw_fin {φ : ℝ → ℝ} (W : Wq φ) : Iw φ ≠ ⊤ :=
  ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt (W.w.cont.integrable_of_hasCompactSupport W.w.cpt).lintegral_lt_top).ne

theorem iw_pos : Iw ph0 ≠ 0 := by
  have h : (1 : ℝ≥0∞) ≤ Iw ph0 := by
    calc (1 : ℝ≥0∞) = ∫⁻ _ in Icc (1 : ℝ) 2, 1 := by rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
      _ ≤ ∫⁻ x in Icc (1 : ℝ) 2, ENNReal.ofReal (ph0 x) := setLIntegral_mono' measurableSet_Icc fun x hx => by rw [ph0_one hx, ENNReal.ofReal_one]
      _ ≤ _ := lintegral_mono_set fun x hx => (zero_lt_one.trans_le hx.1 : (0 : ℝ) < x)
  exact fun e => by rw [e] at h; exact absurd h (by norm_num)

/-- The powers of the length. -/
theorem pow_one {η : ℕ → ℝ} (h32 : ∀ n, η n ∈ Ioo (3 / 2 : ℝ) 2) (h2 : Tendsto η atTop (𝓝 2)) {l : ℝ} (hl0 : 0 < l) :
    Tendsto (fun n => ENNReal.ofReal (l ^ (2 * dDr (η n) / η n))) atTop (𝓝 1) := by
  have h3 : Tendsto (fun n => 2 * dDr (η n) / η n) atTop (𝓝 0) := by
    have := Tendsto.div ((dDr_tend h32 h2).const_mul 2) h2 two_ne_zero
    rw [mul_zero, zero_div] at this
    exact this
  have h4 : Tendsto (fun n => l ^ (2 * dDr (η n) / η n)) atTop (𝓝 (l ^ (0 : ℝ))) := (Real.continuousAt_const_rpow hl0.ne').tendsto.comp h3
  rw [Real.rpow_zero] at h4
  have := ENNReal.tendsto_ofReal h4
  rwa [ENNReal.ofReal_one] at this

/-- **The constant.** -/
theorem const : ∃ κ C : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ), Tq χ G B δ → ∀ φ, Wq φ →
    (∀ l, 0 < l → TT φ χ G 2 (1 / 2) l ≤ C * (Iw φ * KD B δ)) ∧ I2 χ G ≠ ⊤ ∧
      Tendsto (fun l => TT φ χ G 2 (1 / 2) l) (𝓝[>] 0) (𝓝 (κ * (Iw φ * I2 χ G))) := by
  obtain ⟨c⟩ := exists_cpl
  obtain ⟨g₁, C₁, hg₁, hC₁, k1, k2⟩ := c.key
  obtain ⟨g₂, w, hg₂, hw0, hwt, hW⟩ := c.ww_low
  obtain ⟨g₃, hg₃, k3⟩ := ii_tend
  obtain ⟨g₄, hg₄, k4⟩ := nn_tend
  obtain ⟨g₅, C₅, hg₅, hC₅, k5⟩ := nn_bd
  set g := max (max g₁ g₂) (max (max g₃ g₄) g₅) with hg
  have g2 : g < 2 := max_lt (max_lt hg₁.2 hg₂.2) (max_lt (max_lt hg₃.2 hg₄.2) hg₅.2)
  have l1 : g₁ ≤ g := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : g₂ ≤ g := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : g₃ ≤ g := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have l4 : g₄ ≤ g := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have l5 : g₅ ≤ g := (le_max_right _ _).trans (le_max_right _ _)
  -- the sequence
  let e0 : ℕ → ℝ := fun n => 2 - (2 - g) * (1 / ((n + 1 : ℕ) + 1))
  have e0m : ∀ n, e0 n ∈ Ioo g 2 := fun n => by
    have h1 : (0 : ℝ) < 1 / ((n + 1 : ℕ) + 1) := by positivity
    have h2 : (1 : ℝ) / ((n + 1 : ℕ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast; linarith
    have h3 : 0 < 2 - g := by linarith
    refine ⟨?_, ?_⟩
    · show g < 2 - (2 - g) * _
      nlinarith
    · show 2 - (2 - g) * _ < 2
      nlinarith [mul_pos h3 h1]
  have e0t : Tendsto e0 atTop (𝓝 2) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) + 1)) atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := (h1.const_mul (2 - g)).const_sub 2
    rwa [mul_zero, sub_zero] at h2
  obtain ⟨ms, hms, k4'⟩ := k4 e0 (fun n => ⟨l4.trans_lt (e0m n).1, (e0m n).2⟩) e0t
  have m32 : ∀ n, e0 n ∈ Ioo (19 / 10 : ℝ) 2 := fun n => ⟨hg₅.1.trans_lt (l5.trans_lt (e0m n).1), (e0m n).2⟩
  have m02 : ∀ n, e0 n ∈ Ioo (0 : ℝ) 2 := fun n => ⟨by linarith [(m32 n).1], (m32 n).2⟩
  let H0 : ∀ n, Hlf (dDr (e0 n)) := fun n => (exists_hlf (dDr_pos (m02 n))).some
  have hb := fun n => c.bb_form (m02 n) (one_div_pos.2 (m02 n).1) (H0 n)
  choose K0 K0p K0t hK0 using hb
  obtain ⟨κ, -, θ, hθ, hκ⟩ := isCompact_univ.tendsto_subseq (x := fun j => K0 (ms j) * c.WW (e0 (ms j)) (1 / e0 (ms j))) (fun _ => mem_univ _)
  let i : ℕ → ℕ := fun j => ms (θ j)
  have ti : Tendsto i atTop atTop := hms.tendsto_atTop.comp hθ.tendsto_atTop
  let η : ℕ → ℝ := fun j => e0 (i j)
  let W : ℕ → ℝ≥0∞ := fun j => c.WW (η j) (1 / η j)
  have ηm : ∀ n, η n ∈ Ioo g 2 := fun n => e0m _
  have η0 : ∀ n, η n ∈ Ioo (0 : ℝ) 2 := fun n => m02 _
  have η32 : ∀ n, η n ∈ Ioo (3 / 2 : ℝ) 2 := fun n => ⟨by linarith [(m32 (i n)).1], (m32 (i n)).2⟩
  have η2 : Tendsto η atTop (𝓝 2) := e0t.comp ti
  have hκ' : Tendsto (fun n => K0 (i n) * W n) atTop (𝓝 κ) := hκ
  have hW' : ∀ n, w ≤ W n := fun n => hW _ ⟨l2.trans_lt (ηm n).1, (ηm n).2⟩
  have TTl : ∀ {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}, Tq χ G B δ → ∀ {φ : ℝ → ℝ}, Wq φ → ∀ {l : ℝ}, 0 < l →
      Tendsto (fun n => TT φ χ G (η n) (1 / η n) l) atTop (𝓝 (TT φ χ G 2 (1 / 2) l)) ∧ TT φ χ G 2 (1 / 2) l < ⊤ := fun {χ G B δ} T {φ} Wφ {l} hl0 =>
    tt_tend η0 T (ENNReal.mul_lt_top hC₅ (dom_fin T)) (fun n f => (k5 _ ⟨l5.trans_lt (ηm n).1, (ηm n).2⟩ χ G B δ T f).1)
      (fun f hf => (k4' χ G B δ T f hf).comp hθ.tendsto_atTop) Wφ hl0
  have IIl : ∀ {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}, Tq χ G B δ → Tendsto (fun n => II χ G (η n)) atTop (𝓝 (I2 χ G)) ∧ I2 χ G < ⊤ :=
    fun {χ G B δ} T => k3 η (fun n => ⟨l3.trans_lt (ηm n).1, (ηm n).2⟩) η2 χ G B δ T.t T.cχ T.cG T.fχ T.fG
  have Pl : ∀ {φ : ℝ → ℝ}, Wq φ → Tendsto (fun n => Ph φ (η n)) atTop (𝓝 (Iw φ)) := fun {φ} Wφ => Wφ.w.ph_tend η32 η2
  have η1 : ∀ n, η n ∈ Ioo g₁ 2 := fun n => ⟨l1.trans_lt (ηm n).1, (ηm n).2⟩
  have eT : ∀ {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}, Tq χ G B δ → ∀ {φ : ℝ → ℝ}, Wq φ → ∀ {l : ℝ}, 0 < l → ∀ n,
      TT φ χ G (η n) (1 / η n) l = K0 (i n) * (ENNReal.ofReal (l ^ (2 * dDr (η n) / η n)) * c.BB (H0 (i n)) φ χ G (1 / η n) l) := fun {χ G B δ} T {φ} Wφ {l} hl0 n =>
    hK0 (i n) φ χ G l Wφ.w.cont.measurable Wφ.w.nn T.cχ.measurable (cont_meas T.cG) hl0
  have cU : ∀ {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}, Tq χ G B δ → ∀ {φ : ℝ → ℝ}, Wq φ → ∀ {ε : ℝ≥0∞}, 0 < ε →
      ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ᶠ n in atTop, ∀ l ∈ Ioo 0 l₀, c.BB (H0 (i n)) φ χ G (1 / η n) l ≤ Ph φ (η n) * (W n * II χ G (η n)) + ε ∧
        Ph φ (η n) * (W n * II χ G (η n)) ≤ c.BB (H0 (i n)) φ χ G (1 / η n) l + ε := fun {χ G B δ} T {φ} Wφ {ε} hε => by
    obtain ⟨l₀, h0, h1⟩ := rm_small (c := c) (g := g₁) (φ := φ) (χ := χ) (G := G) (fun S => k2 S χ G B δ T.t T.cχ T.cG T.fχ T.fG φ Wφ.w) (fun n => H0 (i n)) η1 η2 hε
    refine ⟨l₀, h0, h1.mono fun n hn l hl => ?_⟩
    obtain ⟨p1, p2⟩ := cmp c (H0 (i n)) (η0 n) l T.cχ.measurable (cont_meas T.cG) φ Wφ.w
    exact ⟨p1.trans (add_le_add le_rfl (hn l hl)), p2.trans (add_le_add le_rfl (hn l hl))⟩
  -- the constant is finite
  have κt : κ ≠ ⊤ := by
    obtain ⟨k, hk⟩ := pos_I
    have T := ch_tq (dl_pos k) (dl_le k)
    have hε : 0 < w * (Iw ph0 * I2 (ch (dl k)) (fun _ => 1)) / 4 := ENNReal.div_pos (mul_ne_zero hw0.ne' (mul_ne_zero iw_pos hk)) (by norm_num)
    obtain ⟨l₀, h0, h1⟩ := cU T ph0_wq hε
    have hl0 : 0 < l₀ / 2 := half_pos h0
    refine num_fin (K := fun n => K0 (i n)) (W := W) hw0 hwt hW' hκ' (pow_one η32 η2 hl0) (Pl ph0_wq) (iw_fin ph0_wq) iw_pos (IIl T).1 (IIl T).2.ne hk (TTl T ph0_wq hl0).1
      (TTl T ph0_wq hl0).2.ne (fun n => (K0t _).ne) (Eventually.of_forall fun n => ?_) (eT T ph0_wq hl0) (h1.mono fun n hn => (hn _ ⟨hl0, half_lt_self h0⟩).2)
    exact ((k1 _ _ _ _ T.t T.cχ.measurable (cont_meas T.cG) _ (η1 n)).2.trans_lt (ENNReal.mul_lt_top (KD_lt T.t.St _) hC₁)).ne
  -- the uniform bound
  have bdd : ∀ {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}, Tq χ G B δ → ∀ {φ : ℝ → ℝ}, Wq φ → ∀ {l : ℝ}, 0 < l →
      TT φ χ G 2 (1 / 2) l ≤ κ * w⁻¹ * (Iw φ * (KD B δ * C₁)) := fun {χ G B δ} T {φ} Wφ {l} hl0 =>
    num_bd (K := fun n => K0 (i n)) (W := W) hw0 hwt hW' hκ' κt (pow_one η32 η2 hl0) (Pl Wφ) (iw_fin Wφ) (ENNReal.mul_lt_top (KD_lt T.t.St _) hC₁).ne
      (TTl T Wφ hl0).1 (eT T Wφ hl0) fun n => (k1 _ _ _ _ T.t T.cχ.measurable (cont_meas T.cG) _ (η1 n)).1 (H0 (i n)) φ Wφ.w l hl0
  have hwi : w⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hw0.ne'
  refine ⟨κ, κ * w⁻¹ * C₁, ?_, κt, ENNReal.mul_ne_top (ENNReal.mul_ne_top κt hwi) hC₁.ne, fun χ G B δ T φ Wφ => ⟨fun l hl0 => ?_, (IIl T).2.ne, ?_⟩⟩
  · -- the constant is positive
    intro e
    obtain ⟨k, hk⟩ := pos_T
    have h := bdd (ch_tq (dl_pos k) (dl_le k)) ph0_wq one_pos
    rw [e, zero_mul, zero_mul] at h
    exact hk (le_antisymm h zero_le)
  · refine (bdd T Wφ hl0).trans (le_of_eq ?_)
    ring
  · -- the limit
    have hA : κ * (Iw φ * I2 χ G) ≠ ⊤ := ENNReal.mul_ne_top κt (ENNReal.mul_ne_top (iw_fin Wφ) (IIl T).2.ne)
    refine (ENNReal.tendsto_nhds hA).2 fun ε hε => ?_
    set q := κ * w⁻¹ with hq
    have qt : q + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top κt hwi, ENNReal.one_ne_top⟩
    let ε' : ℝ≥0∞ := min 1 (ε / (q + 1))
    have e1 : 0 < ε' := lt_min one_pos (ENNReal.div_pos hε.ne' qt)
    have e2 : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    have e3 : q * ε' ≤ ε := (mul_le_mul' le_self_add (min_le_right _ _)).trans ENNReal.mul_div_le
    obtain ⟨l₀, h0, h1⟩ := cU T Wφ e1
    filter_upwards [Ioo_mem_nhdsGT h0] with l hl
    obtain ⟨p1, p2⟩ := num_lim (K := fun n => K0 (i n)) (W := W) hw0 hwt hW' hκ' κt (pow_one η32 η2 hl.1) (Pl Wφ) (iw_fin Wφ) (IIl T).1 (IIl T).2.ne e2 (TTl T Wφ hl.1).1
      (eT T Wφ hl.1) (h1.mono fun n hn => (hn l hl).1) (h1.mono fun n hn => (hn l hl).2)
    exact ⟨tsub_le_iff_right.2 (p2.trans (add_le_add le_rfl e3)), p1.trans (add_le_add le_rfl e3)⟩

end CriticalFK.P433
