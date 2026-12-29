import CriticalFK.P615Contract

/-! P615: the inequality of one round, and its consequence: the two sides are equal at every perimeter. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

variable {R : Reader} {M ε : ℝ} {F : Rim → ℝ≥0∞} {G₁ G₂ : Core → ℝ≥0∞}

def famΦ (F : Rim → ℝ≥0∞) (q : ℝ × Rim) : ℝ≥0∞ := φ₀ q.1 * famF F q
theorem measurable_famΦ (h : Measurable F) : Measurable (famΦ F) := (measurable_φ₀.comp measurable_fst).mul (measurable_famF h)

/-- The integrand of one round. -/
def K (R : Reader) (C : CutReader 0) (F : Rim → ℝ≥0∞) (G₁ G₂ : Core → ℝ≥0∞) (p : MDuo) : ℝ≥0∞ :=
  rootMean C (famΦ F) (famN G₁ G₂) (tot p.1.1) (view R p) (C.base (view R p))

def W : ℝ≥0∞ := ∫⁻ l in Ioi (0 : ℝ), φ₀ l * ENNReal.ofReal l

theorem W_ne : W ≠ 0 ∧ W ≠ ⊤ := by
  have e : W = ∫⁻ l in Ioo (1 : ℝ) 2, ENNReal.ofReal l := by
    rw [← lintegral_indicator measurableSet_Ioo, W, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun l => ?_
    by_cases h : l ∈ Ioo (1 : ℝ) 2
    · rw [indicator_of_mem h, indicator_of_mem (show l ∈ Ioi (0 : ℝ) from one_pos.trans h.1), φ₀, indicator_of_mem h, one_mul]
    · rw [indicator_of_notMem h]
      by_cases h' : l ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h', φ₀, indicator_of_notMem h, zero_mul]
      · rw [indicator_of_notMem h']
  have v : volume (Ioo (1 : ℝ) 2) = 1 := by rw [Real.volume_Ioo]; norm_num
  constructor
  · have : (1 : ℝ≥0∞) ≤ W := by
      rw [e]
      calc (1 : ℝ≥0∞) = ∫⁻ _ in Ioo (1 : ℝ) 2, 1 := by rw [setLIntegral_one, v]
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun l hl => by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hl.1.le
    exact (one_pos.trans_le this).ne'
  · have : W ≤ 2 := by
      rw [e]
      calc _ ≤ ∫⁻ _ in Ioo (1 : ℝ) 2, (2 : ℝ≥0∞) := setLIntegral_mono' measurableSet_Ioo fun l hl => by
            refine (ENNReal.ofReal_le_ofReal hl.2.le).trans ?_; simp
        _ = 2 := by rw [setLIntegral_const, v, mul_one]
    exact (this.trans_lt (by simp)).ne

theorem mean_side (C : CutReader 0) (h2 : Measurable G₂) {l : ℝ} (hl : 0 < l) (y : Core) :
    rootMean C (famΦ F) (famN G₁ G₂) l y (C.base y) = φ₀ l * ∫⁻ t in Ico (0 : ℝ) 1,
      side (fun O => famF F (l, O)) (fun I => famG G₁ (l, I)) (fun I => famG G₂ (l, I)) (C.at' y (C.base y) t) := by
  rw [← lintegral_const_mul' _ _ (φ₀_ne l)]
  refine lintegral_congr fun t => ?_
  show φ₀ l * famF F _ * famN G₁ G₂ _ = φ₀ l * (famF F _ * (famG G₁ _ * _))
  rw [famN_eq h2 hl, mul_assoc]

/-- The integral over all marked surfaces. -/
theorem total (H : RoundLaw R) (C : CutReader 0) (T : Test M ε F G₁ G₂) :
    ∫⁻ p, K R C F G₁ G₂ p ∂markedLaw = W * A C 1 F G₁ G₂ := by
  have mK : Measurable fun q : ℝ × Core => rootMean C (famΦ F) (famN G₁ G₂) q.1 q.2 (C.base q.2) := by
    have m : Measurable fun q : (ℝ × Core) × ℝ => C.at' q.1.2 (C.base q.1.2) q.2 := C.measurable_base_at.comp (measurable_fst.snd.prodMk measurable_snd)
    exact (((measurable_famΦ T.mF).comp (measurable_fst.fst.prodMk m.fst)).mul
      ((measurable_famN T.m1 T.m2).comp (measurable_fst.fst.prodMk m.snd))).lintegral_prod_right'
  have h := H.outer _ mK
  refine h.trans ?_
  have mW : Measurable fun l : ℝ => φ₀ l * ENNReal.ofReal l := measurable_φ₀.mul ENNReal.measurable_ofReal
  rw [W, ← lintegral_mul_const _ mW]
  refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  have hl' : (0 : ℝ) < l := hl
  have e : ∫⁻ y, rootMean C (famΦ F) (famN G₁ G₂) l y (C.base y) ∂coreLaw l = φ₀ l * (ENNReal.ofReal (l ^ 2) * A C 1 F G₁ G₂) := by
    rw [← fam_A C T hl', A, CutReader.cutInt, ← lintegral_const_mul' _ _ (φ₀_ne l)]
    exact lintegral_congr fun y => mean_side C T.m2 hl' y
  show ENNReal.ofReal l⁻¹ * ∫⁻ y, rootMean C (famΦ F) (famN G₁ G₂) l y (C.base y) ∂coreLaw l = _
  rw [e, show φ₀ l * (ENNReal.ofReal (l ^ 2) * A C 1 F G₁ G₂) = ENNReal.ofReal (l ^ 2) * (φ₀ l * A C 1 F G₁ G₂) by ring, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hl'.le), show l⁻¹ * l ^ 2 = l by field_simp]
  ring

theorem even_round (H : RoundLaw R) (hE : EvenStep R) (hT : Turning) (C : CutReader 0) (T : Test M ε F G₁ G₂) {s : Side} {σ : List ℕ}
    (hσ : σ ≠ []) (he : Even σ.length) :
    ∫⁻ p in At s σ, K R C F G₁ G₂ p ∂markedLaw = ∫⁻ p in At s σ, K R C F G₂ G₁ p ∂markedLaw := by
  obtain ⟨h, -, hh⟩ := even_form H hE hT C (s := s) hσ he
  unfold K
  rw [hh _ _ (measurable_famΦ T.mF) (measurable_famN T.m1 T.m2), hh _ _ (measurable_famΦ T.mF) (measurable_famN T.m2 T.m1)]
  refine lintegral_congr_ae ?_
  filter_upwards [H.len] with x hx
  rcases hc : S44.cell s x σ with _ | v
  · rfl
  show _ * ∫⁻ y, famN G₁ G₂ (tot x.1, y) ∂coreLaw (tot v.duo.1) = _ * ∫⁻ y, famN G₂ G₁ (tot x.1, y) ∂coreLaw (tot v.duo.1)
  rw [pair_int T.m1 T.m2 hx.2.1 (hx.2.2 s σ v hc).2, pair_int T.m2 T.m1 hx.2.1 (hx.2.2 s σ v hc).2, mul_comm (nmean G₁ _)]

/-- The loss of an odd cell. -/
def loss (s : Side) (σ : List ℕ) (x : S44.Duo) : ℝ≥0∞ := (S44.cell s x σ).elim 0 fun v => φ₀ (tot x.1) * ENNReal.ofReal (tot v.duo.1 ^ 2)

theorem loss_meas (H : RoundLaw R) {s : Side} {σ : List ℕ} (hσ : σ ≠ []) : AEMeasurable (loss s σ) S44.duoLaw := by
  obtain ⟨h1, h2⟩ := H.mdat s σ hσ
  have m : Measurable fun d : Dat => φ₀ d.1 * ENNReal.ofReal ((d.2.2.1 + d.2.2.2) ^ 2) :=
    (measurable_φ₀.comp measurable_fst).mul ((measurable_snd.snd.fst.add measurable_snd.snd.snd).pow_const 2).ennreal_ofReal
  have e : loss s σ = {x | (S44.cell s x σ).isSome}.indicator fun x => φ₀ (dat s σ x).1 * ENNReal.ofReal (((dat s σ x).2.2.1 + (dat s σ x).2.2.2) ^ 2) := by
    funext x
    rcases hc : S44.cell s x σ with _ | v
    · simp [loss, hc]
    · rw [indicator_of_mem (show x ∈ {x | (S44.cell s x σ).isSome} by simp [hc])]
      simp [loss, dat, hc, tot]
  rw [e]
  exact (m.comp_aemeasurable h1).indicator₀ h2

theorem odd_round (H : RoundLaw R) (hE : OddStep R) (C : CutReader 0) (T : Test M ε F G₁ G₂) {δ : ℝ≥0∞}
    (hδ : ∀ (m : ℝ), 0 < m → ∀ ε' F' G₁' G₂', Test M ε' F' G₁' G₂' → A C m F' G₁' G₂' ≤ A C m F' G₂' G₁' + ENNReal.ofReal (m ^ 2) * δ)
    {s : Side} {σ : List ℕ} (he : ¬ Even σ.length) :
    ∫⁻ p in At s σ, K R C F G₁ G₂ p ∂markedLaw ≤ ∫⁻ p in At s σ, K R C F G₂ G₁ p ∂markedLaw + ∫⁻ x, loss s σ x * δ ∂S44.duoLaw := by
  have hσ : σ ≠ [] := by rintro rfl; exact he (by simp)
  obtain ⟨h, mh, hh⟩ := odd_form H hE C (s := s) he
  unfold K
  rw [hh _ _ (measurable_famΦ T.mF) (measurable_famN T.m1 T.m2), hh _ _ (measurable_famΦ T.mF) (measurable_famN T.m2 T.m1),
    ← lintegral_add_right' _ ((loss_meas H hσ).mul_const δ)]
  refine lintegral_mono_ae ?_
  filter_upwards [H.len] with x hx
  rcases hc : S44.cell s x σ with _ | v
  · exact zero_le
  have hv := (hx.2.2 s σ v hc).2
  have hl := hx.2.1
  set l := tot x.1
  set d := dat s σ x
  let F' : Rim → ℝ≥0∞ := fun O => if rimArea O ≤ rimArea (h (d, O)) then famF F (l, h (d, O)) else 0
  have T0 := fam_test T hl
  have mhd : Measurable fun O => h (d, O) := mh.comp (measurable_const.prodMk measurable_id)
  have T' : Test M (ε / l⁻¹ ^ 2) F' (fun I => famG G₁ (l, I)) (fun I => famG G₂ (l, I)) := by
    refine ⟨T0.pos, Measurable.ite (measurableSet_le measurable_rimArea (measurable_rimArea.comp mhd)) (T0.mF.comp mhd) measurable_const,
      T0.m1, T0.m2, fun O => ?_, fun O hO => ?_, T0.le1, T0.le2⟩
    · show (if _ then _ else _) ≤ _
      split_ifs
      · exact T0.le _
      · exact zero_le
    · show (if _ then _ else _) = _
      split_ifs with h1
      · exact T0.far _ (hO.trans_le h1)
      · rfl
  have key : ∀ {G G' : Core → ℝ≥0∞}, Measurable G' → C.cutInt (tot v.duo.1) (fun q =>
      (if rimArea q.1 ≤ rimArea (h (d, q.1)) then famΦ F (l, h (d, q.1)) else 0) * famN G G' (l, q.2)) =
      φ₀ l * A C (tot v.duo.1) F' (fun I => famG G (l, I)) (fun I => famG G' (l, I)) := by
    intro G G' mG'
    unfold A CutReader.cutInt
    rw [← lintegral_const_mul' _ _ (φ₀_ne l)]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_const_mul' _ _ (φ₀_ne l)]
    refine lintegral_congr fun t => ?_
    set q := C.at' y (C.base y) t
    show (if _ then φ₀ l * famF F _ else 0) * famN G G' (l, q.2) = φ₀ l * ((if _ then _ else _) * (famG G (l, q.2) * _))
    rw [famN_eq mG' hl]
    split_ifs
    · ring
    · simp
  simp only [Option.elim_some]
  have hlo : loss s σ x = φ₀ l * ENNReal.ofReal (tot v.duo.1 ^ 2) := by simp [loss, hc, l]
  rw [key T.m2, key T.m1, hlo, mul_assoc, ← mul_add]
  exact mul_le_mul_right (hδ _ hv _ _ _ _ T') _

/-- **One round.** -/
theorem round (H : RoundLaw R) (he : EvenStep R) (ho : OddStep R) (hT : Turning) (hr : E2_reach) {q : ℝ} (hq : 0 < q ∧ q ≤ 1)
    (hs : ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f → ∫⁻ x, f (wholeLen x) * zeroSquares x ∂S44.duoLaw ≤
      ENNReal.ofReal (1 - q) * ∫⁻ x, f (wholeLen x) * wholeLen x ^ 2 ∂S44.duoLaw)
    (C : CutReader 0) (T : Test M ε F G₁ G₂) {δ : ℝ≥0∞} (hδf : δ ≠ ⊤)
    (hδ : ∀ (m : ℝ), 0 < m → ∀ ε' F' G₁' G₂', Test M ε' F' G₁' G₂' → A C m F' G₁' G₂' ≤ A C m F' G₂' G₁' + ENNReal.ofReal (m ^ 2) * δ) :
    A C 1 F G₁ G₂ ≤ A C 1 F G₂ G₁ + ENNReal.ofReal (1 - q) * δ := by
  have hloss : ∑' j : Side × List ℕ, (if Even j.2.length then 0 else ∫⁻ x, loss j.1 j.2 x * δ ∂S44.duoLaw) ≤ W * (ENNReal.ofReal (1 - q) * δ) := by
    have e1 : ∀ j : Side × List ℕ, (if Even j.2.length then 0 else ∫⁻ x, loss j.1 j.2 x * δ ∂S44.duoLaw) =
        ∫⁻ x, (if Even j.2.length then 0 else loss j.1 j.2 x * δ) ∂S44.duoLaw := fun j => by split_ifs <;> simp
    simp only [e1]
    rw [← lintegral_tsum fun j => ?_]
    · have hf := hs (fun w => φ₀ w.toReal) (measurable_φ₀.comp ENNReal.measurable_toReal)
      have hw : ∫⁻ x, φ₀ (wholeLen x).toReal * wholeLen x ^ 2 ∂S44.duoLaw = W := by
        rw [W, ← H.whole φ₀ measurable_φ₀]
        refine lintegral_congr_ae ?_
        filter_upwards [H.len] with x hx
        rw [hx.1, ENNReal.toReal_ofReal hx.2.1.le]
      rw [hw] at hf
      calc _ = ∫⁻ x, φ₀ (wholeLen x).toReal * zeroSquares x * δ ∂S44.duoLaw := by
            refine lintegral_congr_ae ?_
            filter_upwards [H.len] with x hx
            rw [zeroSquares, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
            refine tsum_congr fun j => ?_
            split_ifs with hj
            · simp
            rw [hx.1, ENNReal.toReal_ofReal hx.2.1.le, loss]
            rcases hc : S44.cell j.1 x j.2 with _ | v
            · simp
            · show φ₀ _ * _ * δ = φ₀ _ * wholeLen v.duo ^ 2 * δ
              rw [(hx.2.2 _ _ v hc).1, ENNReal.ofReal_pow (hx.2.2 _ _ v hc).2.le]
        _ = (∫⁻ x, φ₀ (wholeLen x).toReal * zeroSquares x ∂S44.duoLaw) * δ := lintegral_mul_const' _ _ hδf
        _ ≤ ENNReal.ofReal (1 - q) * W * δ := mul_le_mul_left hf _
        _ = _ := by ring
    · split_ifs with hj
      · exact aemeasurable_const
      · exact (loss_meas H (by rintro h; rw [h] at hj; exact hj (by simp))).mul_const δ
  have hsum : ∫⁻ p, K R C F G₁ G₂ p ∂markedLaw ≤ ∫⁻ p, K R C F G₂ G₁ p ∂markedLaw + W * (ENNReal.ofReal (1 - q) * δ) := by
    rw [split_cells H hr, split_cells H hr]
    refine le_trans ?_ (add_le_add_right hloss _)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases h0 : j.2 = []
    · have : At j.1 j.2 = ∅ := eq_empty_of_forall_notMem fun p hp => cell_mem hp h0
      rw [this]; simp
    · split_ifs with hj
      · rw [add_zero]; exact (even_round H he hT C T h0 hj).le
      · exact odd_round H ho C T hδ hj
  rw [total H C T, total H C T.symm, ← mul_add] at hsum
  exact (ENNReal.mul_le_mul_iff_right W_ne.1 W_ne.2).1 hsum

/-- **Free against bounded tests.** -/
theorem contraction (H : RoundLaw R) (he : EvenStep R) (ho : OddStep R) (hT : Turning) (hr : E2_reach) (hs : E2_success) (hA : AreaSplit)
    (C : CutReader 0) (hM : 1 ≤ M) (T : Test M ε F G₁ G₂) {l : ℝ} (hl : 0 < l) : A C l F G₁ G₂ ≤ A C l F G₂ G₁ := by
  obtain ⟨q, h0, h1, -, hs⟩ := hs
  let S : Set ℝ≥0∞ := {a | ∃ ε F G₁ G₂, Test M ε F G₁ G₂ ∧ a = A C 1 F G₁ G₂ - A C 1 F G₂ G₁}
  let δ := sSup S
  have hδf : δ ≠ ⊤ := by
    refine (lt_of_le_of_lt (sSup_le ?_) (ENNReal.mul_lt_top (a := ENNReal.ofReal (1 ^ 2)) ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := Real.log (2 * M))) (ENNReal.ofReal_lt_top (r := Real.log M))))).ne
    rintro _ ⟨ε, F, G₁, G₂, T, rfl⟩
    exact tsub_le_self.trans (A_le hA C hM T one_pos)
  have hδ : ∀ (m : ℝ), 0 < m → ∀ ε' F' G₁' G₂', Test M ε' F' G₁' G₂' → A C m F' G₁' G₂' ≤ A C m F' G₂' G₁' + ENNReal.ofReal (m ^ 2) * δ := by
    intro m hm ε' F' G₁' G₂' T'
    have e1 := A_scale C T'.mF T'.m1 T'.m2 one_pos hm
    have e2 := A_scale C T'.mF T'.m2 T'.m1 one_pos hm
    rw [mul_one] at e1 e2
    rw [e1, e2, ← mul_add]
    refine mul_le_mul_right (tsub_le_iff_left.1 (le_sSup ?_)) _
    exact ⟨_, _, _, _, T'.scale hm, rfl⟩
  have h2 : δ ≤ ENNReal.ofReal (1 - q) * δ := by
    refine sSup_le ?_
    rintro _ ⟨ε, F, G₁, G₂, T, rfl⟩
    exact tsub_le_iff_left.2 (round H he ho hT hr ⟨h0, h1⟩ hs C T hδf hδ)
  have h3 : δ = 0 := by
    by_contra hn
    have h4 : ENNReal.ofReal (1 - q) * δ < 1 * δ := (ENNReal.mul_lt_mul_iff_left hn hδf).2 (by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by linarith))
    rw [one_mul] at h4
    exact absurd h2 (not_le.2 h4)
  have := hδ l hl _ _ _ _ T
  rwa [h3, mul_zero, add_zero] at this

end CriticalFK.P615
