import CriticalFK.P290Rare

/-! P290, 15: rare beads, for the big chain and for one cut disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (lim2 near_lim)
open MoT.S13V (sumOf)

variable {γ : ℝ} {M : NSet γ}

/-- `1 - e^{-x}`. -/
def ne1 (x : ℝ≥0∞) : ℝ≥0∞ := 1 - POIA.nexp x
theorem measurable_ne1 : Measurable ne1 := measurable_const.sub measurable_nexp
theorem ne1_le (x : ℝ≥0∞) : ne1 x ≤ 1 := tsub_le_self
theorem ne1_mono {x y : ℝ≥0∞} (h : x ≤ y) : ne1 x ≤ ne1 y := tsub_le_tsub_left (POIA.nexp_antitone h) _

/-- The factor of the side with the rare beads. -/
def rareX (M : NSet γ) (α β : ℝ) (s : Side) (G : Bead γ → ℝ≥0∞) (C : Chain (Bead γ)) : ℝ≥0∞ :=
  {x : ℝ≥0∞ | x.toReal ∈ Icc α β}.indicator 1 (sumOf (lenB M s) C) * ne1 (sumOf G C)
/-- The window of the other side. -/
def winY (M : NSet γ) (α β : ℝ) (s : Side) (C : Chain (Bead γ)) : ℝ≥0∞ := {x : ℝ≥0∞ | x.toReal ∈ Icc α β}.indicator 1 (sumOf (lenB M s) C)

theorem measurable_winY (α β : ℝ) (s : Side) : Measurable (winY M α β s) :=
  (measurable_one.indicator (ENNReal.measurable_toReal measurableSet_Icc)).comp (S13V.meas_sumOf (measurable_lenB M s))
theorem measurable_rareX (α β : ℝ) (s : Side) {G : Bead γ → ℝ≥0∞} (hG : Measurable G) : Measurable (rareX M α β s G) :=
  (measurable_winY α β s).mul (measurable_ne1.comp (S13V.meas_sumOf hG))

theorem winY_int {α β : ℝ} {s : Side} {μ : Measure (RawChain HField)} (h : ∀ᵐ r ∂μ, AllIn M r) :
    ∫⁻ r, winY M α β s (plainBeads γ r) ∂μ = μ {r | (chainLen γ s r).toReal ∈ Icc α β} := by
  have mS : MeasurableSet {r : RawChain HField | (chainLen γ s r).toReal ∈ Icc α β} := (P287.measurable_tot (P287.measurable_len γ s)).ennreal_toReal measurableSet_Icc
  rw [← lintegral_indicator_one mS]
  exact lintegral_congr_ae (h.mono fun r hr => by unfold winY; simp only [sum_len hr]; rfl)

theorem rareX_le {α β : ℝ} {s : Side} {G : Bead γ → ℝ≥0∞} {μ : Measure (RawChain HField)} (h : ∀ᵐ r ∂μ, AllIn M r) :
    ∫⁻ r, rareX M α β s G (plainBeads γ r) ∂μ ≤ μ {r | (chainLen γ s r).toReal ∈ Icc α β} := by
  rw [← winY_int (M := M) h]
  exact lintegral_mono fun r => (mul_le_mul' le_rfl (ne1_le _)).trans (mul_one _).le

/-- **One chain**, trunk length in a compact set. -/
theorem side_bound (hL : Q3_lengths) (hC : Q3_chain) (hγ : Near γ) (hM : ∀ᵐ h ∂Bd γ, h ∈ M.N) {α β δ Φ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hΦ : 0 < Φ)
    (hp : ∫⁻ y, (1 - POIA.nexp (P287.per γ y)) ∂Bd γ = ENNReal.ofReal Φ) (s : Side) {G : Bead γ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ T in Icc δ δ⁻¹, ∫⁻ r, rareX M α β s G (plainBeads γ r) ∂chainBy γ (chainWeight γ) s.opp T ≤
      ENNReal.ofReal (Real.exp (β + δ⁻¹)) * (ENNReal.ofReal ((Φ ^ 2)⁻¹) * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ) := by
  have := sf hL hγ
  let F : ℝ≥0∞ × Chain (Bead γ) → ℝ≥0∞ := fun q => {x : ℝ≥0∞ | x.toReal ∈ Icc δ δ⁻¹}.indicator 1 q.1 * rareX M α β s G q.2
  have mF : Measurable F := ((measurable_one.indicator (ENNReal.measurable_toReal measurableSet_Icc)).comp measurable_fst).mul ((measurable_rareX α β s hG).comp measurable_snd)
  have h1 := lint_upTo hL hC hγ hM s.opp mF
  have h2 : ∫⁻ T in Icc δ δ⁻¹, ∫⁻ r, rareX M α β s G (plainBeads γ r) ∂chainBy γ (chainWeight γ) s.opp T ≤
      ∫⁻ T in Ioi 0, ∫⁻ r, F (ENNReal.ofReal T, plainBeads γ r) ∂chainBy γ (chainWeight γ) s.opp T := by
    have hsub : Icc δ δ⁻¹ ⊆ Ioi (0 : ℝ) := fun x hx => hδ.trans_le hx.1
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    refine setLIntegral_congr_fun measurableSet_Icc fun T hT => lintegral_congr fun r => ?_
    show _ = {x : ℝ≥0∞ | x.toReal ∈ Icc δ δ⁻¹}.indicator 1 (ENNReal.ofReal T) * rareX M α β s G (plainBeads γ r)
    rw [indicator_of_mem (show ENNReal.ofReal T ∈ {x : ℝ≥0∞ | x.toReal ∈ Icc δ δ⁻¹} from by
      show (ENNReal.ofReal T).toReal ∈ Icc δ δ⁻¹; rwa [ENNReal.toReal_ofReal (hδ.le.trans hT.1)]), Pi.one_apply, one_mul]
  refine h2.trans (h1.symm.le.trans ?_)
  have h3 := chainUpTo_bound (γ := γ) (p := P287.per γ) (φ := fun h => G (Bead.of γ h)) ((P287.measurable_len γ .left).add (P287.measurable_len γ .right))
    (hG.comp (Bead.measurable_of γ)) hΦ hp
  refine le_trans ?_ (mul_le_mul' le_rfl h3)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_upTo hL hγ hM).mono fun r hr => ?_)
  show {x : ℝ≥0∞ | x.toReal ∈ Icc δ δ⁻¹}.indicator 1 (chainLen γ s.opp r) * ({x : ℝ≥0∞ | x.toReal ∈ Icc α β}.indicator 1 (sumOf (lenB M s) (plainBeads γ r)) * ne1 (sumOf G (plainBeads γ r))) ≤ _
  rw [sum_len hr, sum_beads]
  by_cases a : (chainLen γ s.opp r).toReal ∈ Icc δ δ⁻¹
  swap
  · rw [indicator_of_notMem (s := {x : ℝ≥0∞ | x.toReal ∈ Icc δ δ⁻¹}) a, zero_mul]; exact zero_le
  by_cases b : (chainLen γ s r).toReal ∈ Icc α β
  swap
  · rw [indicator_of_notMem (s := {x : ℝ≥0∞ | x.toReal ∈ Icc α β}) b, zero_mul, mul_zero]; exact zero_le
  rw [indicator_of_mem (s := {x : ℝ≥0∞ | x.toReal ∈ Icc δ δ⁻¹}) a, indicator_of_mem (s := {x : ℝ≥0∞ | x.toReal ∈ Icc α β}) b, Pi.one_apply, Pi.one_apply, one_mul, one_mul, ← mul_assoc]
  refine le_mul_of_one_le_left zero_le ?_
  have fin : ∀ {x : ℝ≥0∞} {u v : ℝ}, 0 < u → x.toReal ∈ Icc u v → x ≤ ENNReal.ofReal v := fun {x u v} hu hx => by
    have : x ≠ ⊤ := fun h => by rw [h] at hx; exact absurd hx.1 (not_le.2 (by simpa using hu))
    exact (ENNReal.le_ofReal_iff_toReal_le this (hu.le.trans (hx.1.trans hx.2))).2 hx.2
  have a' := fin hδ a
  have b' := fin hα b
  have hβ : 0 ≤ β := hα.le.trans (b.1.trans b.2)
  have e : P287.tot (P287.per γ) r = chainLen γ s r + chainLen γ s.opp r := by
    have : P287.tot (P287.per γ) r = P287.tot (len γ .left) r + P287.tot (len γ .right) r := tot_add _ _ r
    rw [this]
    cases s
    · rfl
    · exact add_comm _ _
  have h5 : P287.tot (P287.per γ) r ≤ ENNReal.ofReal (β + δ⁻¹) := by
    rw [e, ENNReal.ofReal_add hβ (inv_pos.2 hδ).le]; exact add_le_add b' a'
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (β + δ⁻¹)) * POIA.nexp (ENNReal.ofReal (β + δ⁻¹)) := by
        rw [POIA.nexp_ofReal (by have := inv_pos.2 hδ; linarith), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    _ ≤ _ := mul_le_mul' le_rfl (POIA.nexp_antitone h5)

/-- The other chain has bounded mass. -/
theorem other_bound (hL : Q3_lengths) (hQ : Q3_limit) {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ γ in lim2, ∀ s : Side, ∀ T ∈ Icc δ δ⁻¹,
    chainBy γ (chainWeight γ) s T {r | (chainLen γ s.opp r).toReal ∈ Icc α β} ≤ B := by
  obtain ⟨K, hK, hd⟩ := P287.dom_bound hL hQ
  refine ⟨ENNReal.ofReal ((δ⁻¹ + 1) * (δ⁻¹ / α) ^ (1 / 8 : ℝ) * K), ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [hd, near_lim, P287.ix_tendsto (Iic_mem_nhds (show (1 / 2 : ℝ) < 9 / 16 by norm_num))] with γ h1 hγ hb s T hT
  have hT0 : 0 < T := hδ.trans_le hT.1
  refine (P287.factor_le hγ hb s hT0 hα hβ hK (h1 s)).trans (ENNReal.ofReal_le_ofReal ?_)
  have i1 := P287.ix_half hγ
  have hb' : P287.ix γ ≤ 9 / 16 := hb
  have a1 : T ^ (P287.ix γ - 1) ≤ δ⁻¹ + 1 := by
    have h2 := inv_pos.2 hδ
    calc T ^ (P287.ix γ - 1) ≤ δ ^ (P287.ix γ - 1) := Real.rpow_le_rpow_of_nonpos hδ hT.1 (by linarith)
      _ ≤ δ⁻¹ + 1 := by
        rcases le_total δ 1 with k | k
        · have := Real.rpow_le_rpow_of_exponent_ge hδ k (show (-1 : ℝ) ≤ P287.ix γ - 1 by linarith)
          rw [Real.rpow_neg_one] at this; linarith
        · have := Real.rpow_le_one_of_one_le_of_nonpos k (show P287.ix γ - 1 ≤ 0 by linarith); linarith
  have a2 : P287.fac α β T ≤ (δ⁻¹ / α) ^ (1 / 8 : ℝ) := (min_le_left _ _).trans (Real.rpow_le_rpow (by positivity) (by gcongr; exact hT.2) (by norm_num))
  have a3 := P287.fac_pos hα hβ hT0
  have a4 := inv_pos.2 hδ
  gcongr

/-- **Rare beads in the big chain.** -/
theorem rare_chain (hL : Q3_lengths) (hQ : Q3_limit) (hC : Q3_chain) (hCL : Q3_chain_limit) (h1 : Q1) (hm : Q1_match) (h4 : Q4_one) (ht : Q4_tail)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ γ in lim2, NearBelow γ → ∀ (s : Side) (G : Bead γ → ℝ≥0∞), Measurable G →
      kap γ * ∫⁻ r in Sq γ α β, ne1 (sumOf G (sector γ (sideOf s) r)) ∂disksUpTo γ ≤ δ + C * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ := by
  obtain ⟨K, hK, ev1⟩ := const_bound hL hQ hC hCL hm h4
  obtain ⟨Φ₀, hΦ₀, ev2⟩ := expo_bounds hL hQ
  -- the trunk lengths near 0 and ∞
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ K * ENNReal.ofReal ε ≤ δ := by
    have t : Tendsto (fun e : ℝ => K * ENNReal.ofReal e) (𝓝[>] 0) (𝓝 (K * ENNReal.ofReal 0)) :=
      ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inr hK.ne)
    rw [ENNReal.ofReal_zero, mul_zero] at t
    obtain ⟨e, h5, h6⟩ := ((t.eventually (ge_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    exact ⟨e, h6, h5⟩
  obtain ⟨γ₀, hγ₀, d, hd, h5⟩ := ht α β hα hαβ ε hε
  obtain ⟨B, hB, ev3⟩ := other_bound hL hQ hα (hα.trans hαβ) hd
  refine ⟨K * (B * (ENNReal.ofReal (Real.exp (β + d⁻¹)) * ENNReal.ofReal ((Φ₀ ^ 2)⁻¹))), by finiteness, ?_⟩
  filter_upwards [ev1, ev2, ev3, P287.lim2_le (Ioi_mem_nhds hγ₀)] with γ e1 ⟨Φ, e2, e2'⟩ e3 e4 hγ s G hG
  have hn := below_near hγ
  obtain ⟨c, hW⟩ := exists_weld h1 hγ
  obtain ⟨M, -, hM⟩ := exists_NSet hL hn (p := fun _ => True) (fun _ _ _ => Iff.rfl) (ae_of_all _ fun _ => trivial)
  have hby := ae_by hL hC hn hM
  -- the product of the two factors
  have key : ∫⁻ r in Sq γ α β, ne1 (sumOf G (sector γ (sideOf s) r)) ∂disksUpTo γ ≤
      c * ∫⁻ T in Ioi 0, (∫⁻ r, rareX M α β s G (plainBeads γ r) ∂chainBy γ (chainWeight γ) s.opp T) *
        chainBy γ (chainWeight γ) s T {r | (chainLen γ s.opp r).toReal ∈ Icc α β} := by
    have a1 : ∫⁻ r in Sq γ α β, ne1 (sumOf G (sector γ (sideOf s) r)) ∂disksUpTo γ ≤
        ∫⁻ r, rareX M α β s G (sector γ (sideOf s) r) * winY M α β s.opp (sector γ (sideOf s.opp) r) ∂disksUpTo γ := by
      rw [← lintegral_indicator (measurableSet_Sq γ α β)]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_lens hW hL hC hm hγ hM] with r hr
      by_cases hs : r ∈ Sq γ α β
      · have hs' : ∀ t, (chainLen γ t (fields r)).toReal ∈ Icc α β := fun t => by cases t; exacts [hs.1, hs.2]
        rw [indicator_of_mem hs]
        unfold rareX winY
        rw [(hr.2.2 s).2, (hr.2.2 s.opp).2, indicator_of_mem (s := {x : ℝ≥0∞ | x.toReal ∈ Icc α β}) (hs' s), indicator_of_mem (s := {x : ℝ≥0∞ | x.toReal ∈ Icc α β}) (hs' s.opp)]
        simp
      · rw [indicator_of_notMem hs]; exact zero_le
    refine a1.trans ?_
    have mx := measurable_rareX (M := M) α β s hG
    have my := measurable_winY (M := M) α β s.opp
    cases s
    · have h := hW.eq (fun q => rareX M α β .left G q.1 * winY M α β .right q.2) ((mx.comp measurable_fst).mul (my.comp measurable_snd))
      refine (le_of_eq h).trans (mul_le_mul' le_rfl (le_of_eq ?_))
      refine (weld_prod _ _ mx my).trans (lintegral_congr_ae ?_)
      filter_upwards [hby .left] with T h2
      exact congrArg _ (winY_int h2)
    · have h := hW.eq (fun q => winY M α β .left q.1 * rareX M α β .right G q.2) ((my.comp measurable_fst).mul (mx.comp measurable_snd))
      refine (le_of_eq ((lintegral_congr fun r => mul_comm _ _).trans h)).trans (mul_le_mul' le_rfl (le_of_eq ?_))
      refine (weld_prod _ _ my mx).trans (lintegral_congr_ae ?_)
      filter_upwards [hby .right] with T h2
      exact (congrArg (· * _) (winY_int h2)).trans (mul_comm _ _)
  -- the two regions of the trunk length
  have hU : ∫⁻ T in Ioi (0 : ℝ), (∫⁻ r, rareX M α β s G (plainBeads γ r) ∂chainBy γ (chainWeight γ) s.opp T) * chainBy γ (chainWeight γ) s T {r | (chainLen γ s.opp r).toReal ∈ Icc α β} ≤
      ENNReal.ofReal ε + B * (ENNReal.ofReal (Real.exp (β + d⁻¹)) * (ENNReal.ofReal ((Φ ^ 2)⁻¹) * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ)) := by
    rw [show Ioi (0 : ℝ) = (Ioi 0 \ Icc d d⁻¹) ∪ Icc d d⁻¹ from (sdiff_union_of_subset fun x hx => hd.trans_le hx.1).symm]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
    · refine le_trans ?_ (h5 γ e4 hn)
      refine lintegral_mono_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono_set _ sdiff_subset) (hby s.opp)] with T h2
      have h3 := rareX_le (α := α) (β := β) (s := s) (G := G) h2
      cases s
      · exact mul_le_mul' h3 le_rfl
      · exact (mul_le_mul' h3 le_rfl).trans (mul_comm _ _).le
    · refine le_trans ?_ (mul_le_mul' (le_refl B) (side_bound hL hC hn hM (α := α) (β := β) hα hd (hΦ₀.trans_le e2) e2' s hG))
      rw [← lintegral_const_mul' _ _ hB.ne]
      refine setLIntegral_mono' measurableSet_Icc fun T hT => ?_
      rw [mul_comm]
      exact mul_le_mul' (e3 s T hT) le_rfl
  have hΦ : ENNReal.ofReal ((Φ ^ 2)⁻¹) ≤ ENNReal.ofReal ((Φ₀ ^ 2)⁻¹) := ENNReal.ofReal_le_ofReal (by gcongr)
  calc _ ≤ kap γ * (c * _) := mul_le_mul' le_rfl key
    _ = kap γ * c * _ := (mul_assoc _ _ _).symm
    _ ≤ K * (ENNReal.ofReal ε + B * (ENNReal.ofReal (Real.exp (β + d⁻¹)) * (ENNReal.ofReal ((Φ₀ ^ 2)⁻¹) * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ))) := by
        refine mul_le_mul' (e1 hγ c hW) (hU.trans ?_); gcongr
    _ = K * ENNReal.ofReal ε + K * (B * (ENNReal.ofReal (Real.exp (β + d⁻¹)) * ENNReal.ofReal ((Φ₀ ^ 2)⁻¹))) * ∫⁻ h, ne1 (G (Bead.of γ h)) ∂Bd γ := by ring
    _ ≤ _ := add_le_add hε' le_rfl

end CriticalFK.P290
