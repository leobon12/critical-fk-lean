import CriticalFK.P435Mass
import CriticalFK.P435LhsLim

/-! P435, second cut, part 30: the limit of the right-hand side of `Q7_R`, and the identity of the readings. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens beadBy quadrant chainBy chainUpTo chainLen chainLens chainDensity rate consBead viewInput viewCut lineTouching weldInt diskBy)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable (w₁ w w' : Win) (Ls : List Tst) (Rs : List (ℕ × Tst))

/-- The functional is measurable in the two lengths of the chain. -/
theorem measurable_UUp {B : HField → ℝ≥0∞} (hB : Measurable B) (l : ℝ) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable fun p : ℝ × ℝ => UU w₁ B l (kk p.1) fun m => ψ (m + l * p.2) := by
  have s3 := sig3
  have mI : MeasurableSet {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd ((meas_rl .right).comp measurable_fst))
  let A : HField × ℝ → ℝ≥0∞ := {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal}.indicator fun q => w₁.fn (ENNReal.ofReal q.2) * B (moveStart 2 .right q.2 q.1)
  have mA : Measurable A := (meas_mv w₁ hB).indicator mI
  let c : (ℝ × ℝ) × HField → ℝ≥0∞ := fun q => ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left q.2).toReal ^ (1 / 2 : ℝ)) * kk q.1.1 ((len 2 .left q.2).toReal / l))
  have mc : Measurable c := by
    refine measurable_const.mul ((ENNReal.measurable_ofReal.comp (((meas_rl .left).comp measurable_snd).pow_const _)).mul ?_)
    exact Measurable.comp (g := fun p : ℝ × ℝ => kk p.1 p.2) (f := fun q : (ℝ × ℝ) × HField => (q.1.1, (len 2 .left q.2).toReal / l)) measurable_kk₂
      (measurable_fst.fst.prodMk (((meas_rl .left).comp measurable_snd).div_const _))
  let N : ((ℝ × ℝ) × HField) × ℝ → ℝ≥0∞ := fun q => A (q.1.2, q.2) * ψ ((len 2 .right q.1.2).toReal - q.2 + l * q.1.1.2)
  have mN : Measurable N := (Measurable.comp (g := A) (f := fun q : ((ℝ × ℝ) × HField) × ℝ => (q.1.2, q.2)) mA (measurable_fst.snd.prodMk measurable_snd)).mul
    (hψ.comp ((((meas_rl .right).comp measurable_fst.snd).sub measurable_snd).add (measurable_fst.fst.snd.const_mul _)))
  have m2 : Measurable fun q : (ℝ × ℝ) × HField => c q * ∫⁻ t, N (q, t) := mc.mul (mN.lintegral_prod_right' (ν := (volume : Measure ℝ)))
  refine (congrArg Measurable (funext fun p => ?_)).mp (m2.lintegral_prod_right' (ν := D3))
  refine lintegral_congr fun h => ?_
  show c (p, h) * _ = c (p, h) * _
  congr 1
  unfold Wt
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  show {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal}.indicator _ (h, t) * _ = _
  by_cases ht : t ∈ Ioo 0 (len 2 .right h).toReal
  · rw [indicator_of_mem ht, indicator_of_mem (show (h, t) ∈ {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} from ht)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (show (h, t) ∉ {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} from ht), zero_mul]

variable {w₁ w w' Rs}

/-- **The limit of the right-hand side.** -/
theorem rhs_limit {C₀ : ℝ} (hC₀ : 0 < C₀) (hZ : Q8at C₀) (h8 : CriticalFK.S41.Q8_bound) (Qs : List (ℕ × List Cj))
    {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h0 : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ p in quadrant, chainDensity 2 1 p * UU w₁ (Ag w (Qs.map smt)) (l n) (kk p.1) fun m => Hf w' Rs (m + l n * p.2)) atTop
      (𝓝 (ENNReal.ofReal C₀ * Kc * WW w₁ (Ag w (Qs.map smt)) (Hf w' Rs))) := by
  have mn : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  have h := P434.q3_chain 2 P291.near_two
  rw [P291.weight_two] at h
  obtain ⟨-, -, -, -, -, k6, -⟩ := h
  set B := Ag w (Qs.map smt)
  have hB : Measurable B := measurable_Ag _ _
  have hb : ∀ g, B g ≤ pb w (Qs.map smt).length := Ag_le _ _
  obtain ⟨C, hC, hU⟩ := UU_le w₁ h8 hB hb (pb_ne _ _)
  have mH := measurable_Hf w' Rs
  have fH := Hf_fin w' Rs
  have fk : ∀ {y : ℝ}, 0 < y → nn (kk y) ≠ ⊤ := fun {y} hy => by
    refine ne_top_of_le_ne_top (half_int 2) ((kk_le hy).trans ?_)
    calc _ ≤ _ * (1 : ℝ≥0∞) := mul_le_mul_right (indicator_le_self' (fun _ _ => zero_le) y) _
      _ = _ := mul_one _
  have e : ENNReal.ofReal C₀ * Kc * WW w₁ B (Hf w' Rs) = ∫⁻ p in quadrant, chainDensity 2 1 p * (ENNReal.ofReal C₀ * nn (kk p.1) * WW w₁ B (Hf w' Rs)) := by
    have m1 : Measurable fun p : ℝ × ℝ => chainDensity 2 1 p * nn (kk p.1) := mn.mul (measurable_nnkk.comp measurable_fst)
    unfold Kc
    rw [mul_right_comm, ← lintegral_const_mul _ m1]
    exact lintegral_congr fun p => by ring
  rw [e]
  refine tendsto_lintegral_of_dominated_convergence (fun p => chainDensity 2 1 p * nn (kk p.1) * (C * nn (Hf w' Rs)))
    (fun n => mn.mul (measurable_UUp w₁ hB (l n) mH)) (fun n => ?_) ?_ ?_
  · refine (ae_restrict_mem quad_meas).mono fun p hp => ?_
    calc _ ≤ chainDensity 2 1 p * (C * nn (kk p.1) * nn fun m => Hf w' Rs (m + l n * p.2)) :=
          mul_le_mul_right (hU (l n) (hl n) _ _ (measurable_kk _) (mH.comp (measurable_id.add_const _))) _
      _ ≤ chainDensity 2 1 p * (C * nn (kk p.1) * nn (Hf w' Rs)) := by gcongr; exact nn_shift _ (mul_nonneg (hl n).le (le_of_lt hp.2))
      _ = _ := by ring
  · rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top hC fH)]
    exact ENNReal.mul_ne_top Kc_ne (ENNReal.mul_ne_top hC fH)
  · filter_upwards [k6, ae_restrict_mem quad_meas] with p p1 p2
    exact ENNReal.Tendsto.const_mul (q8_ext hC₀ hZ h8 w Qs (measurable_kk _) mH (fk p2.1) fH hl h0 (le_of_lt p2.2)) (Or.inr p1.2.1.ne)

/-- One good bead is a good chain. -/
theorem Bd.gc {h : HField} (B : Bd h) : Gc (RawChain.single h) := by
  have e : ∀ s, chainLen 2 s (RawChain.single h) = len 2 s h := fun s => by
    unfold S41.chainLen
    rw [tsum_eq_single 0 fun n hn => by simp [RawChain.single, hn]]; simp [RawChain.single]
  refine ⟨fun i => ?_, fun s => by rw [e s]; exact B.fin s, fun m n hm hn _ => ?_⟩
  · have e2 : h = ob (RawChain.single h) i := (S13C0.single_eq (S05M5.eq_some (RawChain.single h) i)).2
    rw [← e2]; exact B
  · have z : ∀ k, ((RawChain.single h) k).isSome → k = 0 := fun k hk => by
      by_contra h0; simp [RawChain.single, h0] at hk
    rw [z m hm, z n hn]

theorem len_single (h : HField) (s : Side) : chainLen 2 s (RawChain.single h) = len 2 s h := by
  unfold S41.chainLen
  rw [tsum_eq_single 0 fun n hn => by simp [RawChain.single, hn]]; simp [RawChain.single]

theorem ae_by2 {T : ℝ} (hT : 0 < T) : ∀ᵐ h ∂beadBy 2 2 .right T, Bd h ∧ len 2 .right h = ENNReal.ofReal T := by
  obtain ⟨G, g1, g2, -, g4⟩ := exists_bd
  exact (P434.disk_bead g1 g2 .right hT).mono fun h hh => ⟨g4 _ hh.1, hh.2⟩

/-- **The limit as an integral over the welding.** -/
theorem WW_weld (Ls : List Tst) : WW w₁ (Ag w Ls) (Hf w' Rs) = weldInt (diskBy 2 2 .right) (chainBy 2 1 .left) fun r r' =>
    w₁.fn (bb .left (0, one) (plainBeads 2 r)) * (lf w Ls (plainBeads 2 r) * rt w' Rs (plainBeads 2 r')) := by
  have h3 := P280.Q3_lengths_of (fun _ => 2) (Or.inl rfl) 2 P291.near_two .right
  have mH := measurable_Hf w' Rs
  have k := h3.2.2.2.2.2 _ (measurable_WWF (w₁ := w₁) (measurable_Ag w Ls) mH)
  have mr : Measurable fun r : RawChain HField => rt w' Rs (plainBeads 2 r) := (measurable_rt w' Rs).comp (measurable_plainBeads 2)
  have mq : Measurable fun r : RawChain HField => w₁.fn (bb .left (0, one) (plainBeads 2 r)) * lf w Ls (plainBeads 2 r) :=
    ((w₁.cont.measurable.comp (measurable_bb .left _)).mul (measurable_lf w Ls)).comp (measurable_plainBeads 2)
  refine k.trans (setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_)
  have hT : 0 < T := hT
  have e1 : ∀ r : RawChain HField, ∫⁻ r', w₁.fn (bb .left (0, one) (plainBeads 2 r)) * (lf w Ls (plainBeads 2 r) * rt w' Rs (plainBeads 2 r')) ∂chainBy 2 1 .left T =
      w₁.fn (bb .left (0, one) (plainBeads 2 r)) * lf w Ls (plainBeads 2 r) * Hf w' Rs T := fun r => by
    simp only [← mul_assoc]; exact lintegral_const_mul _ mr
  show _ = ∫⁻ r, (∫⁻ r', _ ∂chainBy 2 1 .left T) ∂diskBy 2 2 .right T
  rw [lintegral_congr e1]
  unfold diskBy
  rw [lintegral_map (mq.mul_const _) RawChain.measurable_single]
  refine lintegral_congr_ae ((ae_by2 hT).mono fun h hh => ?_)
  show w₁.fn (ENNReal.ofReal (len 2 .left h).toReal) * Ag w Ls h * Hf w' Rs (len 2 .right h).toReal = _
  beta_reduce
  rw [hh.1.gc.total .left, len_single, lf_single hh.1.area, hh.2, ENNReal.toReal_ofReal hT.le, ENNReal.ofReal_toReal (hh.1.fin _).ne]

/-- **The identity of the readings.** -/
theorem readings (h7 : CriticalFK.S41.Q7_R) (hZ : CriticalFK.S41.Q8_Z) (h8 : CriticalFK.S41.Q8_bound) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ (w₁ w w' : Win) (Qs : List (ℕ × List Cj)) (Rs : List (ℕ × Tst)),
      ∫⁻ p, w₁.fn (bb .left (0, one) (S41.Cut.sides 2 p).1) * (lf w (Qs.map smt) (S41.Cut.sides 2 p).1 * rt w' Rs (S41.Cut.sides 2 p).2) ∂D3.prod (lineTouching .right) =
        c * weldInt (diskBy 2 2 .right) (chainBy 2 1 .left) fun r r' =>
          w₁.fn (bb .left (0, one) (plainBeads 2 r)) * (lf w (Qs.map smt) (plainBeads 2 r) * rt w' Rs (plainBeads 2 r')) := by
  obtain ⟨m7, c₇, c0, ct, h7⟩ := h7
  obtain ⟨C₀, hC₀, hZ⟩ := hZ
  have hZ : Q8at C₀ := hZ
  have hK : ENNReal.ofReal C₀ * Kc ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 hC₀).ne' Kc_pos
  have hK' : ENNReal.ofReal C₀ * Kc ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top Kc_ne
  refine ⟨Io⁻¹ * (c₇ * (ENNReal.ofReal C₀ * Kc)), mul_ne_zero (ENNReal.inv_ne_zero.2 Io_ne) (mul_ne_zero c0.ne' hK),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 Io_pos.ne') (ENNReal.mul_ne_top ct.ne hK'), fun w₁ w w' Qs Rs => ?_⟩
  let l : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hl : ∀ n, 0 < l n := fun n => by positivity
  have h0 : Tendsto l atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have a := lhs_limit w₁ w w' (Qs.map smt) Rs m7 hl h0
  have b := ENNReal.Tendsto.const_mul (a := c₇) (rhs_limit (w₁ := w₁) (w := w) (w' := w') (Rs := Rs) hC₀ hZ h8 Qs hl h0) (Or.inr ct.ne)
  have e : ∀ n, ∫⁻ q, FF w₁ w w' (Qs.map smt) Rs (l n) ((sideLens 2 q.1.1).2, S41.Cut.sides 2 (viewCut q)) ∂viewInput = c₇ *
      ∫⁻ p in quadrant, chainDensity 2 1 p * UU w₁ (Ag w (Qs.map smt)) (l n) (kk p.1) fun m => Hf w' Rs (m + l n * p.2) := fun n => by
    rw [h7 _ (measurable_FF w₁ w w' (Qs.map smt) Rs (l n)), rhs_eq (hl n)]
  rw [funext e] at a
  have u := tendsto_nhds_unique a b
  rw [lhs_value, WW_weld] at u
  calc _ = Io⁻¹ * (Io * _) := by rw [← mul_assoc, ENNReal.inv_mul_cancel Io_pos.ne' Io_ne, one_mul]
    _ = _ := by rw [u]; ring

end CriticalFK.P435
