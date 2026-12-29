import CriticalFK.P290Tran

/-! P290, 14: a rare kind of beads is rare among the pieces of the big chain, uniformly as `γ → 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (lim2 near_lim)
open MoT.S13V (sumOf)

variable {γ : ℝ} {M : NSet γ}

/-- The factor `a^{-2}`. -/
def kap (γ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (rate γ 2 ^ (-2 : ℝ))

/-- The chains with lengths in the square. -/
def Sq (γ α β : ℝ) : Set (RawChain (Dec hWin 1)) := {r | chainLens γ (fields r) ∈ square α β}
/-- The disks with lengths in the square. -/
def SqD (γ α β : ℝ) : Set Cut := {p | sideLens γ p.1 ∈ square α β}

theorem measurableSet_Sq (γ α β : ℝ) : MeasurableSet (Sq γ α β) := by
  have ml : Measurable (chainLens γ) := (P287.measurable_tot (P287.measurable_len γ .left)).ennreal_toReal.prodMk (P287.measurable_tot (P287.measurable_len γ .right)).ennreal_toReal
  exact (ml.comp P287.measurable_fields) (measurableSet_Icc.prod measurableSet_Icc)

theorem measurableSet_SqD (γ α β : ℝ) : MeasurableSet (SqD γ α β) :=
  ((P285.measurable_sideLens γ).comp measurable_fst) (measurableSet_Icc.prod measurableSet_Icc)

/-- The welding integral of a product. -/
theorem weld_prod (K K' : ℝ → Measure (RawChain HField)) {a b : Chain (Bead γ) → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    weldInt K K' (fun r r' => a (plainBeads γ r) * b (plainBeads γ r')) =
      ∫⁻ T in Ioi 0, (∫⁻ r, a (plainBeads γ r) ∂K T) * ∫⁻ r, b (plainBeads γ r) ∂K' T := by
  unfold weldInt
  refine lintegral_congr fun T => ?_
  have h1 : ∀ r, ∫⁻ r', a (plainBeads γ r) * b (plainBeads γ r') ∂K' T = a (plainBeads γ r) * ∫⁻ r', b (plainBeads γ r') ∂K' T := fun r =>
    lintegral_const_mul _ (hb.comp (measurable_plainBeads γ))
  simp only [h1]
  exact lintegral_mul_const _ (ha.comp (measurable_plainBeads γ))

/-- **The tests of the two sides** of the big chain. -/
theorem weld_win {c : ℝ≥0∞} (hW : Weld γ c) (hL : Q3_lengths) (hC : Q3_chain) (hγ : NearBelow γ) (hM : ∀ᵐ h ∂Bd γ, h ∈ M.N) (φ χ : Window1) (g g' : BeadTest) :
    ∫⁻ r, winB M φ.fn .left .right g (sector γ 0 r) * winB M χ.fn .right .left g' (sector γ 1 r) ∂disksUpTo γ = c * Wd γ φ.fn χ.fn g g' := by
  have ma := measurable_winB (M := M) φ.cont .left .right g
  have mb := measurable_winB (M := M) χ.cont .right .left g'
  have h := hW.eq (fun q => winB M φ.fn .left .right g q.1 * winB M χ.fn .right .left g' q.2) ((ma.comp measurable_fst).mul (mb.comp measurable_snd))
  refine h.trans (congrArg _ ?_)
  refine (weld_prod _ _ ma mb).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_by hL hC (below_near hγ) hM .right, ae_by hL hC (below_near hγ) hM .left] with T h1 h2
  congr 1
  · exact lintegral_congr_ae (h1.mono fun r hr => winB_eq φ.nonneg hr _ _ _)
  · exact lintegral_congr_ae (h2.mono fun r hr => winB_eq χ.nonneg hr _ _ _)

/-- A window which is positive on `(1,2)`. -/
def hatW : Window1 where
  fn x := max 0 (min (x - 1) (2 - x))
  cont := by fun_prop
  compact := HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun x hx => by
    refine max_eq_left ?_
    by_contra h
    push Not at h
    exact hx ⟨by linarith [h.trans_le (min_le_left _ _)], by linarith [h.trans_le (min_le_right _ _)]⟩
  inside := by
    have : tsupport (fun x : ℝ => max 0 (min (x - 1) (2 - x))) ⊆ Icc 1 2 := closure_minimal (fun x hx => by
      by_contra h
      refine hx (max_eq_left ?_)
      by_contra h'
      push Not at h'
      exact h ⟨by linarith [h'.trans_le (min_le_left _ _)], by linarith [h'.trans_le (min_le_right _ _)]⟩) isClosed_Icc
    exact this.trans fun x hx => one_pos.trans_le hx.1
  nonneg x := le_max_left _ _

theorem hatW_pos : ∀ x ∈ Ioo (1 : ℝ) 2, 0 < hatW.fn x := fun x hx => lt_max_of_lt_right (lt_min (by linarith [hx.1]) (by linarith [hx.2]))

/-- The test 0. -/
def zeroT : BeadTest := ⟨fun _ => 0, continuous_const, ⟨0, fun _ => le_rfl⟩, fun _ => le_rfl, 1, one_pos, fun _ _ _ => rfl⟩

theorem lapB_le (s : Side) (g : BeadTest) (C : Chain (Bead γ)) : lapB M s g C ≤ 1 := by
  unfold lapB
  exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 ENNReal.toReal_nonneg))

/-- Limits along the filter. -/
theorem tendsto_lim2' {f : ℝ → ℝ≥0∞} {y : ℝ≥0∞} (h : ∀ γ : ℕ → ℝ, (∀ n, Near (γ n)) → Tendsto γ atTop (𝓝 2) → Tendsto (fun n => f (γ n)) atTop (𝓝 y)) :
    Tendsto f lim2 (𝓝 y) := by
  have : lim2.IsCountablyGenerated := by unfold lim2; infer_instance
  refine tendsto_of_seq_tendsto fun x hx => ?_
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hx.eventually near_lim)
  refine (tendsto_add_atTop_iff_nat n).1 ?_
  exact h (fun k => x (k + n)) (fun k => hn _ (Nat.le_add_left _ _)) ((hx.comp (tendsto_add_atTop_nat n)).mono_right P287.lim2_le)

/-- The mass of the disks with a length in a window is bounded. -/
theorem disk_mass (hL : Q3_lengths) (hQ : Q3_limit) {α β : ℝ} (hα : 0 < α) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ γ in lim2, NearBelow γ →
    ((beadLaw γ 2).prod (trunkLaw γ)) (SqD γ α β) ≤ C := by
  have n2 : Near 2 := P285.near_two
  set m := (P287.mom 2 2 (len 2 .left)).toReal
  refine ⟨ENNReal.ofReal 4 * ENNReal.ofReal (m + 1) * ∫⁻ z in Icc α β, ENNReal.ofReal (α ^ (-1 : ℝ) + α ^ (-2 : ℝ)), ?_, ?_⟩
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp))
  filter_upwards [P287.mom_tendsto hL hQ P287.beadW_two .left (Iic_mem_nhds (lt_add_one m))] with γ hm hγ
  have hn := below_near hγ
  have hg := gpos hn
  have := P287.trunk_prob hγ
  have hlt := P287.mom_lt hL P287.beadW_two hn .left
  have hs := hL (fun _ => 2) (Or.inl rfl) γ hn .left
  have mI : Measurable ((Icc (ENNReal.ofReal α) (ENNReal.ofReal β)).indicator (1 : ℝ≥0∞ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Icc
  have h0 : ((beadLaw γ 2).prod (trunkLaw γ)) (SqD γ α β) ≤ ∫⁻ h, (Icc (ENNReal.ofReal α) (ENNReal.ofReal β)).indicator 1 (len γ .left h) ∂beadLaw γ 2 := by
    have hsub : SqD γ α β ⊆ ({h | len γ .left h ∈ Icc (ENNReal.ofReal α) (ENNReal.ofReal β)} : Set HField) ×ˢ (univ : Set Curve) := fun p hp => by
      have h1 : (len γ .left p.1).toReal ∈ Icc α β := hp.1
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · exact ENNReal.ofReal_le_of_le_toReal h1.1
      · have : len γ .left p.1 ≠ ⊤ := fun h => by rw [h] at h1; exact absurd h1.1 (not_le.2 (by simpa using hα))
        exact (ENNReal.le_ofReal_iff_toReal_le this (hα.le.trans (h1.1.trans h1.2))).2 h1.2
    refine (measure_mono hsub).trans ?_
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact (lintegral_indicator_one (μ := beadLaw γ 2) (P287.measurable_len γ .left (measurableSet_Icc (a := ENNReal.ofReal α) (b := ENNReal.ofReal β)))).symm.le
  refine h0.trans ?_
  rw [P287.lint_hom hg (P287.hom_len γ .left) hs.1 mI]
  have hr1 : 0 ≤ rate γ 2 := by
    rw [rate_disk hg.ne', sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith [hγ.2]
  have hr2 : rate γ 2 ≤ 1 := by
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [rate_disk hg.ne', sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith [hγ.1, Real.sqrt_nonneg 3]
  refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_) ?_
  · rw [div_le_iff₀ hg]
    have : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt] <;> norm_num
    linarith [hγ.1]
  · rw [← ENNReal.ofReal_toReal hlt.ne]; exact ENNReal.ofReal_le_ofReal hm
  · rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Ioi (0 : ℝ)
    swap
    · rw [indicator_of_notMem hz]; exact zero_le
    have hz0 : (0 : ℝ) < z := hz
    rw [indicator_of_mem hz]
    by_cases hz' : z ∈ Icc α β
    · rw [indicator_of_mem hz']
      refine (mul_le_mul' (indicator_le_self' (fun _ _ => zero_le) _) le_rfl).trans ?_
      rw [Pi.one_apply, one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have a1 : z ^ (-1 - rate γ 2) ≤ α ^ (-1 - rate γ 2) := Real.rpow_le_rpow_of_nonpos hα hz'.1 (by linarith)
      have p1 := Real.rpow_pos_of_pos hα (-1)
      have p2 := Real.rpow_pos_of_pos hα (-2)
      rcases le_total α 1 with k | k
      · linarith [Real.rpow_le_rpow_of_exponent_ge hα k (show (-2 : ℝ) ≤ -1 - rate γ 2 by linarith)]
      · linarith [Real.rpow_le_rpow_of_exponent_le k (show -1 - rate γ 2 ≤ (-1 : ℝ) by linarith)]
    · rw [indicator_of_notMem, zero_mul]
      · exact zero_le
      · rintro ⟨k1, k2⟩
        exact hz' ⟨(ENNReal.ofReal_le_ofReal_iff hz0.le).1 k1, by
          by_contra k
          exact absurd k2 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff hz0).2 (not_le.1 k)))⟩

theorem eventually_of (p : ℝ → Prop) (h : ∃ γ₀ < 2, ∀ γ, γ₀ < γ → NearBelow γ → p γ) : ∀ᶠ γ in lim2, NearBelow γ → p γ := by
  obtain ⟨γ₀, h1, h2⟩ := h
  filter_upwards [P287.lim2_le (Ioi_mem_nhds h1)] with γ hγ hn using h2 γ hγ hn

/-- **The constant of the cut stays bounded** after the factor `a^{-2}`. -/
theorem const_bound (hL : Q3_lengths) (hQ : Q3_limit) (hC : Q3_chain) (hCL : Q3_chain_limit) (hm : Q1_match) (h4 : Q4_one) : ∃ K : ℝ≥0∞, K < ⊤ ∧
    ∀ᶠ γ in lim2, NearBelow γ → ∀ c, Weld γ c → kap γ * c ≤ K := by
  obtain ⟨α, β, B, hα, hαβ, hB, h1, h2⟩ := windows hatW hatW
  have hpos : 0 < Wd 2 hatW.fn hatW.fn zeroT zeroT := Wd_pos hL hC one_pos one_lt_two (fun x hx => ⟨hatW_pos x hx, hatW_pos x hx⟩) _ _
  have hfin := Wd_fin hL hQ hatW hatW zeroT zeroT
  have ht : Tendsto (fun γ => Wd γ hatW.fn hatW.fn zeroT zeroT) lim2 (𝓝 (Wd 2 hatW.fn hatW.fn zeroT zeroT)) :=
    tendsto_lim2' fun γ hγ h => Wd_tendsto hL hQ hC hCL hγ h _ _ _ _
  obtain ⟨m, hm0, hm1⟩ := exists_between hpos
  obtain ⟨Cm, hCm, h5⟩ := disk_mass hL hQ (β := β) hα
  have hm' : m ≠ ⊤ := (hm1.trans (lt_top_iff_ne_top.2 hfin)).ne
  refine ⟨ENNReal.ofReal (B * B) * (Cm + ENNReal.ofReal 1) / m, ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hCm.ne, ENNReal.ofReal_ne_top⟩)) hm0.ne', ?_⟩
  filter_upwards [ht (Ioi_mem_nhds hm1), h5, eventually_of _ (h4 α β hα hαβ 1 one_pos)] with γ e1 e2 e3 hγ c hW
  have e1 : m < Wd γ hatW.fn hatW.fn zeroT zeroT := e1
  rw [ENNReal.le_div_iff_mul_le (Or.inl hm0.ne') (Or.inl hm')]
  obtain ⟨M, -, hM⟩ := exists_NSet hL (below_near hγ) (p := fun _ => True) (fun _ _ _ => Iff.rfl) (ae_of_all _ fun _ => trivial)
  have e4 := weld_win hW hL hC hγ hM hatW hatW zeroT zeroT
  have e5 : ∫⁻ r, winB M hatW.fn .left .right zeroT (sector γ 0 r) * winB M hatW.fn .right .left zeroT (sector γ 1 r) ∂disksUpTo γ ≤
      ENNReal.ofReal (B * B) * disksUpTo γ (Sq γ α β) := by
    rw [← lintegral_indicator_one (measurableSet_Sq γ α β), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_lens hW hL hC hm hγ hM] with r hr
    have a1 := (hr.2.2 .left).2
    have a2 := (hr.2.2 .right).2
    unfold winB
    rw [show sumOf (lenB M .left) (sector γ 0 r) = chainLen γ .left (fields r) from a1, show sumOf (lenB M .right) (sector γ 1 r) = chainLen γ .right (fields r) from a2]
    by_cases hs : r ∈ Sq γ α β
    · rw [indicator_of_mem hs, Pi.one_apply, mul_one, ENNReal.ofReal_mul hB.le]
      refine mul_le_mul' ?_ ?_
      · exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (h1 _).1) (lapB_le _ _ _)).trans (mul_one _).le
      · exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (h1 _).1) (lapB_le _ _ _)).trans (mul_one _).le
    · have : (chainLen γ .left (fields r)).toReal ∉ Icc α β ∨ (chainLen γ .right (fields r)).toReal ∉ Icc α β := by
        by_contra k
        push Not at k
        exact hs ⟨k.1, k.2⟩
      rcases this with k | k
      · rw [(h2 _ k).1]; simp
      · rw [(h2 _ k).1]; simp
  have e6 := ((e3 hγ).2 (fun _ => 1) measurable_const fun _ => le_rfl).1
  rw [lintegral_one, lintegral_one, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at e6
  calc kap γ * c * m ≤ kap γ * (c * Wd γ hatW.fn hatW.fn zeroT zeroT) := by rw [mul_assoc]; gcongr
    _ ≤ kap γ * (ENNReal.ofReal (B * B) * disksUpTo γ (Sq γ α β)) := by rw [← e4]; gcongr
    _ = ENNReal.ofReal (B * B) * (kap γ * disksUpTo γ (Sq γ α β)) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (e6.trans (add_le_add (e2 hγ) le_rfl))

end CriticalFK.P290
