import CriticalFK.P2065Ring
import CriticalFK.P1594Central
import CriticalFK.P1490
import CriticalFK.P1161Bound

/-! P2065: a start of the ordinary pair has a triangle of either colour among its first `K` triangles, and a perimeter at least two, up to a small event. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2065
open I01 S03 P1596

/-- The word of the central ring gives the central runs. -/
theorem word_form {x : PalmSample} (hb : x.2.2.2 = false) :
    ∃ (w : RingWord (palmBlue x) (palmRed x)) (D : Disk (palmBlue x)) (E : Disk (palmRed x)) (e : _), RingInOriginal (markedLoop x) w D E e ∧
      P1302.centralRuns x = wordRuns w := by
  obtain ⟨q, hq'⟩ : ∃ q : RingWord (palmBlue x) (palmRed x) × (Disk (palmBlue x) × Disk (palmRed x)),
      selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q :=
    P85.selected_exists P660.ring_law (m := markedLoop x) hb rfl rfl
  have hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e :=
    P505.ringInOriginal_of_cut (P85.selected_spec hq')
  refine ⟨q.1, q.2.1, q.2.2, hex.choose, hex.choose_spec, P1594.runs_form ?_⟩
  unfold centralPanel
  dsimp only
  rw [hq']
  dsimp only
  exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) => (⟨r.length, r.baseIndex⟩ : Σ n, Fin n → ℕ))
    (dite_eq_left hex)

/-- The letters of the word are the letters met from the start. -/
theorem word_letters {x : PalmSample} (hb : x.2.2.2 = false) :
    ∃ w : RingWord (palmBlue x) (palmRed x), P1302.centralRuns x = wordRuns w ∧ 0 < palmBlue x + palmRed x ∧
      ∀ i, w.val i = P1311.letter (ST1.representative x.2.1.1.1) ((P1311.turn (ST1.representative x.2.1.1.1))^[i.val] x.2.2) := by
  obtain ⟨w, D, E, e, H, hr⟩ := word_form hb
  obtain ⟨φ, hφ, -, -, h0, h1⟩ := strand_links H
  refine ⟨w, hr, h0, fun i => ?_⟩
  rw [← hφ.read i]
  have h2 := strand_iter hφ h0 i
  rw [h1] at h2
  exact congrArg _ h2

theorem cnt_const {k l : ℕ} (w : RingWord k l) {K : ℕ} (b : Bool) (h : ∀ i : Fin (k+l), i.val < K → w.1 i = b) (n : ℕ) (hn : n ≤ K) (hn' : n ≤ k + l) :
    P1596.cnt w n = bif b then n else 0 := by
  induction n with
  | zero => rw [cnt_zero]; cases b <;> rfl
  | succ n ih =>
    have := cnt_succ w ⟨n, by omega⟩
    dsimp only at this
    rw [this, ih (by omega) (by omega), h ⟨n, by omega⟩ (by dsimp only; omega)]
    cases b <;> simp

theorem no_blue {k l : ℕ} (hk : 0 < k) (w : RingWord k l) {K : ℕ} (h : ∀ i : Fin (k+l), i.val < K → w.1 i = false) :
    K ≤ (wordRuns w).headD 0 := by
  have hK : K ≤ k + l := by
    by_contra hc
    have h1 := cnt_const w false h (k+l) (by omega) le_rfl
    rw [cnt_all] at h1; simp at h1; omega
  refine le_trans ?_ (head_le w hk)
  unfold wordHead
  calc K = (Finset.univ : Finset (Fin K)).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn (fun i => (⟨i.val, by omega⟩ : Fin (k+l))) (fun i _ => ?_) (fun i _ j _ hij => ?_)
  · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    exact cnt_const w false h (i.val+1) i.isLt (by omega)
  · exact Fin.ext ((Fin.mk.inj hij))

theorem no_red {k l : ℕ} (hl : 0 < l) (w : RingWord k l) {K : ℕ} (h : ∀ i : Fin (k+l), i.val < K + 1 → w.1 i = true) :
    K ≤ (wordRuns w).length ∧ (wordRuns w).take K = List.replicate K 0 := by
  have hK : K + 1 ≤ k + l := by
    by_contra hc
    have h1 := cnt_const w true h (k+l) (by omega) le_rfl
    rw [cnt_all] at h1; simp at h1; omega
  have hc := cnt_const w true h
  have hk : K + 1 ≤ k := by
    have := hc (K+1) le_rfl hK
    have h2 := cnt_mono w hK
    rw [cnt_all, this] at h2; exact h2
  have hf : ∀ j < K, fib w j = 1 := by
    intro j hj
    unfold fib
    rw [Finset.card_eq_one]
    refine ⟨⟨j, by omega⟩, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hb : blues w i = P1596.cnt w (i.val+1) := rfl
    constructor
    · intro hi
      rcases Nat.lt_or_ge i.val (K+1) with h3 | h3
      · rw [hb, hc _ h3 (by omega)] at hi
        exact Fin.ext (by simpa using hi)
      · have h4 := cnt_mono w (show K + 1 ≤ i.val + 1 by omega)
        rw [hc _ le_rfl hK] at h4
        have h4 : K + 1 ≤ P1596.cnt w (i.val+1) := h4
        omega
    · rintro rfl
      rw [hb, hc _ (by dsimp only; omega) (by dsimp only; omega)]; simp
  rw [runs_length]
  refine ⟨by omega, ?_⟩
  rw [runs_eq]
  refine List.ext_getElem (by simp; omega) fun i a b => ?_
  have hi : i < K := by simpa using b
  simp [hf i hi]

theorem zero_law (K k : ℕ) : (P161.lenSum k fun r => if K ≤ r.length ∧ r.take K = List.replicate K 0 then (1/2 : ℝ≥0∞)^(k + r.sum) else 0) ≤ (1/2)^K := by
  by_cases hk : K ≤ k
  · obtain ⟨c, rfl⟩ : ∃ c, k = 0 + (K + c) := ⟨k - K, by omega⟩
    have h := P1594.slice_law 0 K c fun v => if v = List.replicate K 0 then 1 else 0
    refine le_trans (P161.lenSum_mono fun r hr => ?_) (h.trans_le ?_)
    · rw [List.drop_zero]
      split_ifs with h1 h2 h2
      · rw [mul_one]
      · exact absurd h1.2 h2
      · exact zero_le
      · exact zero_le
    · unfold P161.lenSum
      rw [tsum_eq_single (List.replicate K 0) fun r hr => by simp [hr]]
      simp
  · refine le_trans (P161.lenSum_mono (G := fun _ => 0) fun r hr => ?_) (by simp [P161.lenSum])
    rw [ite_eq_right fun h => hk (hr ▸ h.1)]

theorem pair_ae (Q : ℝ) : ∀ᵐ x ∂pairLaw Q, palmWeight Q x ≠ 0 := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (P659.palmWeight_measurable Q)).mpr
  exact Eventually.of_forall fun x hx => hx

/-- The set of the samples without a near triangle of the colour. -/
theorem near_pair (red : Bool) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, ∀ᶠ Q : ℝ in atTop,
    pairLaw Q {x | (0 < bif red then palmRed x else palmBlue x) ∧ ¬ Near red K x.2.2 x.2.1.1.1} ≤ ENNReal.ofReal δ := by
  cases red
  · obtain ⟨X, P₀, hX, -, h⟩ := P1594.central_first hδ
    refine ⟨⌈X⌉₊, (eventually_ge_atTop P₀).mono fun Q hQ => le_trans (measure_mono_ae ?_) (h Q hQ X le_rfl)⟩
    filter_upwards [pair_ae Q] with x hx hxA
    obtain ⟨w, hw, -, hl⟩ := word_letters (P659.weight_support hx).1
    have := no_blue (K := ⌈X⌉₊) hxA.1 w fun i hi => by
      by_contra hc
      exact hxA.2 ⟨i, hi, by rw [← hl]; simpa using hc⟩
    change X < (((P1302.centralRuns x).headD 0 : ℕ) : ℝ) + 1
    rw [hw]
    have h1 := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) ≤ ((wordRuns w).headD 0 : ℕ) := by exact_mod_cast this
    linarith
  · obtain ⟨C, P₀, hC, h1, h⟩ := P1594.runs_tail
    set M := 16 * C / δ with hM
    have hM0 : 0 < M := by positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * C * M) by positivity) (show (1/2 : ℝ) < 1 by norm_num)
    refine ⟨K+1, (eventually_ge_atTop P₀).mono fun Q hQ => le_trans (measure_mono_ae ?_)
      ((h Q hQ M hM0 ((1/2)^K) (by positivity) {r | K ≤ r.length ∧ r.take K = List.replicate K 0} fun k _ => ?_).trans (ENNReal.ofReal_le_ofReal ?_))⟩
    · filter_upwards [pair_ae Q] with x hx hxA
      obtain ⟨w, hw, -, hl⟩ := word_letters (P659.weight_support hx).1
      rw [hw]
      refine no_red (K := K) hxA.1 w fun i hi => ?_
      by_contra hc
      exact hxA.2 ⟨i, hi, by rw [← hl]; simpa using hc⟩
    · refine (le_of_eq (P161.lenSum_congr fun r _ => ?_)).trans ((zero_law K k).trans (le_of_eq ?_))
      · simp only [mem_ofPred_eq]; split_ifs <;> rfl
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    · have h5 : C * (8 / M) = δ / 2 := by rw [hM]; field_simp; norm_num
      have h4 : C * (M * (1/2)^K) ≤ δ / 2 := by
        calc C * (M * (1/2)^K) ≤ C * (M * (δ / (2 * C * M))) := by gcongr
          _ = _ := by field_simp
      rw [mul_add, h5]; linarith

/-- The ordinary law is at most a constant times the mixed law. -/
theorem ordinary_le_pair : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ A, MeasurableSet A → ordinaryLaw Q A ≤ ENNReal.ofReal C * pairLaw Q A := by
  obtain ⟨c, hc, h⟩ := P1490.weight_floor
  refine ⟨4 / c, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with Q h1 hQ A hA
  have h2 := P1161.mass_upper hQ
  set Zo := ∫⁻ x, ordinaryWeight Q x ∂palmSource
  set Zp := ∫⁻ x, palmWeight Q x ∂palmSource
  have h3 : Zo ≤ Zp := lintegral_mono fun x => P514.ordinaryWeight_le Q x
  have h0 : Zp ≠ 0 := ((ENNReal.ofReal_pos.2 hc).trans_le (h1.trans h3)).ne'
  have ht : Zp ≠ ∞ := (h2.trans_lt (by simp)).ne
  have e1 : ordinaryLaw Q A = Zo⁻¹ * ∫⁻ x in A, ordinaryWeight Q x ∂palmSource := by
    rw [ordinaryLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA]
  have e2 : pairLaw Q A = Zp⁻¹ * ∫⁻ x in A, palmWeight Q x ∂palmSource := by
    rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA]
  rw [e1, e2, ENNReal.ofReal_div_of_pos hc, div_eq_mul_inv]
  calc _ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ x in A, palmWeight Q x ∂palmSource :=
        mul_le_mul' (ENNReal.inv_le_inv.2 h1) (lintegral_mono fun x => P514.ordinaryWeight_le Q x)
    _ = (Zp * (ENNReal.ofReal c)⁻¹) * (Zp⁻¹ * ∫⁻ x in A, palmWeight Q x ∂palmSource) := by
        rw [show ∀ a b c d : ℝ≥0∞, (a * b) * (c * d) = (a * c) * (b * d) from fun _ _ _ _ => by ring, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ _ := by gcongr; simpa using h2

theorem blue_le (N : ℕ) : MeasurableSet {x : PalmSample | palmBlue x ≤ N} := P1490.blue_measurable {k | k ≤ N}

theorem small_blue (N : ℕ) : Tendsto (fun Q : ℝ => ordinaryLaw Q {x | palmBlue x ≤ N}) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := P1490.weight_floor
  have hlim : Tendsto (fun Q : ℝ => (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (2 * (N+1) / Q)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Q : ℝ => ENNReal.ofReal (2 * (N+1) / Q)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2 * ((N:ℝ)+1))
      simpa [div_eq_mul_inv] using ENNReal.tendsto_ofReal this
    simpa using ENNReal.Tendsto.const_mul h1 (.inr (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le) ?_
  filter_upwards [h, eventually_gt_atTop 0] with Q h1 hQ
  have hf : Measurable fun x : PalmSample => if palmBlue x ≤ N then (1:ℝ≥0∞) else 0 :=
    Measurable.ite (blue_le N) measurable_const measurable_const
  have e : ordinaryLaw Q {x | palmBlue x ≤ N} =
      ∫⁻ x, (if palmBlue x ≤ N then 1 else 0) ∂ordinaryLaw Q := by
    rw [← lintegral_indicator_one (blue_le N)]; exact lintegral_congr fun x => by simp [indicator_apply]
  rw [e, P1490.ordinary_integral Q hf]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 h1) ((le_of_eq (lintegral_congr fun x => by simp)).trans ((P1490.weight_le (Q := Q) {k | k ≤ N}).trans ?_))
  refine (le_of_eq (tsum_eq_sum (s := Finset.range (N+1)) fun k hk => ite_eq_right (by simpa using hk))).trans ?_
  have hd : ∀ k, ENNReal.ofReal (perimeterDensity Q k) ≤ ENNReal.ofReal (1 / Q) := fun k => by
    refine ENNReal.ofReal_le_ofReal ((P659.density_bound hQ k).trans ?_)
    refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) hQ.le
    rw [neg_div]; have : 0 ≤ (k:ℝ) / Q := by positivity
    linarith
  calc _ ≤ ∑ _k ∈ Finset.range (N+1), ENNReal.ofReal (1 / Q) * 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact mul_le_mul_left (hd k) _
        · exact bot_le
    _ = ENNReal.ofReal (2 * (N+1) / Q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

/-- The colour of a start has a near triangle and a perimeter at least two. -/
def Good (red : Bool) (K : ℕ) (x : PalmSample) : Prop :=
  Near red K x.2.2 x.2.1.1.1 ∧ 2 ≤ bif red then palmRed x else palmBlue x

theorem red_large {k l : ℕ} (hk : 5 ≤ k) (h : centralWindow k l) : 2 ≤ l := by
  by_contra hc
  have h1 : (l:ℝ) ≤ 1 := by exact_mod_cast (by omega : l ≤ 1)
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k:ℝ) - l ≤ (k:ℝ)^(3/4 : ℝ) := (neg_le_abs _).trans' (by linarith) |>.trans h
  have h3 : (k:ℝ) - 1 ≤ (k:ℝ)^(3/4 : ℝ) := by linarith
  have h4 : ((k:ℝ) - 1)^4 ≤ (k:ℝ)^3 := by
    calc ((k:ℝ) - 1)^4 ≤ ((k:ℝ)^(3/4 : ℝ))^4 := pow_le_pow_left₀ (by linarith) h3 4
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ, (k:ℝ) = 5 + a := ⟨k - 5, by ring⟩
  have ha0 : 0 ≤ a := by linarith
  rw [ha] at h4
  nlinarith [pow_nonneg ha0 2, pow_nonneg ha0 3, pow_nonneg ha0 4]

theorem free_set (p : PalmSample → Prop) (hp : ∀ k M m m' u u' t, p (P2011.palm k M m u t) → p (P2011.palm k M m' u' t)) : MeasurableSet {x | p x} := by
  have h := P1490.free_measurable fun k M t => if p (P2011.palm k M (ST1.cornerMarks _) (fun _ => 0) t) then 1 else 0
  have e : {x : PalmSample | p x} =
      P1490.free (fun k M t => if p (P2011.palm k M (ST1.cornerMarks _) (fun _ => 0) t) then 1 else 0) ⁻¹' {1} := by
    ext ⟨k, ⟨⟨M, m⟩, u⟩, t⟩
    change p _ ↔ (if p (P2011.palm k M (ST1.cornerMarks _) (fun _ => 0) t) then (1:ℝ≥0∞) else 0) = 1
    split_ifs with h
    · exact ⟨fun _ => rfl, fun _ => hp _ _ _ _ _ _ _ h⟩
    · exact ⟨fun h' => absurd (hp _ _ _ _ _ _ _ h') h, fun h' => by simp at h'⟩
  rw [e]; exact h (measurableSet_singleton _)

theorem good_measurable (red : Bool) (K : ℕ) : MeasurableSet {x | Good red K x} := free_set _ fun _ _ _ _ _ _ _ h => h

/-- **Bad starts are rare** in the ordinary law. -/
theorem good_starts (red : Bool) {ε : ℝ≥0} (hε : 0 < ε) : ∃ K, ∀ᶠ Q : ℝ in atTop, ordinaryLaw Q {x | ¬ Good red K x} ≤ ε := by
  obtain ⟨C, hC, h1⟩ := ordinary_le_pair
  have hd : (0:ℝ) < ε / (2 * C) := by positivity
  obtain ⟨K, h2⟩ := near_pair red hd
  have h3 := (small_blue 4).eventually_le_const (show (0:ℝ≥0∞) < ENNReal.ofReal (ε / 2) by simpa using hε)
  refine ⟨K, ?_⟩
  filter_upwards [h1, h2, h3] with Q h1 h2 h3
  have hA : MeasurableSet {x : PalmSample | (0 < bif red then palmRed x else palmBlue x) ∧ ¬ Near red K x.2.2 x.2.1.1.1} :=
    free_set _ fun _ _ _ _ _ _ _ h => h
  have h0 : ∀ᵐ x ∂ordinaryLaw Q, palmWeight Q x ≠ 0 := ae_iff.2 (by simpa using P1490.ordinary_support Q)
  calc ordinaryLaw Q {x | ¬ Good red K x} ≤ ordinaryLaw Q ({x | (0 < bif red then palmRed x else palmBlue x) ∧ ¬ Near red K x.2.2 x.2.1.1.1} ∪ {x | palmBlue x ≤ 4}) := by
        refine measure_mono_ae ?_
        filter_upwards [h0] with x hx hg
        by_cases h5 : palmBlue x ≤ 4
        · exact .inr h5
        · have h6 : 2 ≤ bif red then palmRed x else palmBlue x := by
            cases red
            · exact (by omega : 2 ≤ palmBlue x)
            · exact red_large (by omega) (P659.weight_support hx).2.2
          exact .inl ⟨by omega, fun hN => hg ⟨hN, h6⟩⟩
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε / (2 * C)) + ENNReal.ofReal (ε / 2) :=
        (measure_union_le _ _).trans (add_le_add ((h1 _ hA).trans (mul_le_mul_right h2 _)) h3)
    _ = ε := by
        rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
        congr 1; field_simp; norm_num

end CriticalFK.P2065
