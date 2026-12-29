import CriticalFK.P1596Law

/-! P1920: exactly (first run + 1) ring words have given runs; the exact mass of given runs and of one event in each
of the two fillings, under the mixed code with two free tapes (`P1596.code_mass` as an equality). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1920
open I01 S03 S48 P659 P1596

section
variable {k l : ℕ}

/-- Two words with the same letters outside of two neighbouring places. -/
theorem swap_exists (w : RingWord k l) (n : ℕ) (hn : n + 1 < k + l) :
    ∃ v : RingWord k l, (∀ j ≤ k + l, j ≠ n + 1 → cnt v j = cnt w j) ∧ v.1 ⟨n, by omega⟩ = w.1 ⟨n+1, hn⟩ := by
  let σ : Equiv.Perm (Fin (k+l)) := Equiv.swap ⟨n, by omega⟩ ⟨n+1, hn⟩
  have hv : (Finset.univ.filter fun i => (w.1 ∘ σ) i = true).card = k := by
    refine Eq.trans ?_ w.2
    refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ h => σ.injective h) fun i hi => ?_
    · simpa using hi
    · exact ⟨σ.symm i, by simpa using hi, by simp⟩
  refine ⟨⟨w.1 ∘ σ, hv⟩, ?_, by change w.1 (σ _) = _; rw [Equiv.swap_apply_left]⟩
  set v : RingWord k l := ⟨w.1 ∘ σ, hv⟩ with hvd
  have same : ∀ i : Fin (k+l), i.val ≠ n → i.val ≠ n + 1 → v.1 i = w.1 i := by
    intro i h1 h2
    change w.1 (σ i) = _
    rw [Equiv.swap_apply_of_ne_of_ne] <;> intro h <;> subst h <;> simp at h1 h2
  have low : ∀ j ≤ n, cnt v j = cnt w j := by
    intro j
    induction j with
    | zero => intro _; rw [cnt_zero, cnt_zero]
    | succ j ih =>
      intro hj
      rw [cnt_succ v ⟨j, by omega⟩, cnt_succ w ⟨j, by omega⟩, same _ (by simp; omega) (by simp; omega)]
      dsimp only; rw [ih (by omega)]
  have two : cnt v (n+2) = cnt w (n+2) := by
    rw [cnt_succ v ⟨n+1, hn⟩, cnt_succ w ⟨n+1, hn⟩]
    dsimp only
    rw [cnt_succ v ⟨n, by omega⟩, cnt_succ w ⟨n, by omega⟩]
    dsimp only
    rw [low n le_rfl]
    have e1 : v.1 ⟨n, by omega⟩ = w.1 ⟨n+1, hn⟩ := by change w.1 (σ _) = _; rw [Equiv.swap_apply_left]
    have e2 : v.1 ⟨n+1, hn⟩ = w.1 ⟨n, by omega⟩ := by change w.1 (σ _) = _; rw [Equiv.swap_apply_right]
    rw [e1, e2]; omega
  have high : ∀ d, n + 2 + d ≤ k + l → cnt v (n+2+d) = cnt w (n+2+d) := by
    intro d
    induction d with
    | zero => intro _; exact two
    | succ d ih =>
      intro hd
      have h1 := cnt_succ v ⟨n+2+d, by omega⟩
      have h2 := cnt_succ w ⟨n+2+d, by omega⟩
      rw [same _ (by simp; omega) (by simp; omega)] at h1
      dsimp only at h1 h2
      rw [← add_assoc, h1, h2, ih (by omega)]
  intro j hj hne
  rcases lt_or_ge j (n+1) with h | h
  · exact low j (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show n + 2 ≤ j by omega)
    exact high d hj

theorem runs_of_blues {v w : RingWord k l} (h : ∀ i, blues v i - 1 = blues w i - 1) : wordRuns v = wordRuns w := by
  unfold wordRuns; simp only [h]

/-- Place of the first blue letter. -/
theorem head_spec (w : RingWord k l) (i : Fin (k+l)) : blues w i = 0 ↔ i.val < wordHead w := by
  have hd : ∀ i j : Fin (k+l), i ≤ j → blues w j = 0 → blues w i = 0 := fun i j h h0 => by
    have := blues_mono w h; omega
  constructor
  · intro h
    have : Finset.Iic i ⊆ Finset.univ.filter fun i => blues w i = 0 := fun a ha =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hd a i (Finset.mem_Iic.1 ha) h⟩
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    unfold wordHead; omega
  · intro h
    by_contra hn
    have : (Finset.univ.filter fun i => blues w i = 0) ⊆ Finset.Iio i := fun a ha => by
      rw [Finset.mem_Iio]
      by_contra hc
      exact hn (hd i a (not_lt.1 hc) (Finset.mem_filter.1 ha).2)
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    unfold wordHead at h; omega

theorem head_eq (w : RingWord k l) {h : ℕ} (hh : h < k + l) (h0 : cnt w h = 0) (h1 : 0 < cnt w (h+1)) : wordHead w = h := by
  have a := (not_congr (head_spec w ⟨h, hh⟩)).1 (by change ¬ cnt w (h+1) = 0; omega)
  dsimp only at a
  rcases Nat.eq_zero_or_pos h with rfl | hp
  · omega
  · have := (head_spec w ⟨h-1, by omega⟩).1 (by change cnt w (h-1+1) = 0; rw [Nat.sub_add_cancel hp]; exact h0)
    dsimp only at this; omega

theorem head_cnt (hk : 0 < k) (w : RingWord k l) : wordHead w < k + l ∧ cnt w (wordHead w) = 0 ∧ cnt w (wordHead w + 1) = 1 := by
  obtain ⟨i, hi⟩ := blues_onto w hk
  have h1 : wordHead w < k + l := by
    have := (not_congr (head_spec w i)).1 (by omega)
    omega
  have h2 : cnt w (wordHead w) = 0 := by
    rcases Nat.eq_zero_or_pos (wordHead w) with h | h
    · rw [h]; exact cnt_zero w
    · have := (head_spec w ⟨wordHead w - 1, by omega⟩).2 (by dsimp only; omega)
      change cnt w (wordHead w - 1 + 1) = 0 at this
      rwa [Nat.sub_add_cancel h] at this
  have h3 := (not_congr (head_spec w ⟨wordHead w, h1⟩)).2 (by simp)
  have h4 := cnt_succ w ⟨wordHead w, h1⟩
  change ¬ cnt w (wordHead w + 1) = 0 at h3
  dsimp only at h4
  refine ⟨h1, h2, ?_⟩
  split_ifs at h4 <;> omega

/-- Swap of the letters n, n+1 when at most the first blue one is touched. -/
theorem swap_runs (v : RingWord k l) (n : ℕ) (hn : n + 1 < k + l) (h2 : cnt v (n+2) = 1) (hne : v.1 ⟨n, by omega⟩ ≠ v.1 ⟨n+1, hn⟩) :
    ∃ u : RingWord k l, wordRuns u = wordRuns v ∧ cnt u n = cnt v n ∧ cnt u (n+2) = 1 ∧ cnt u (n+1) = 1 - cnt v (n+1) := by
  obtain ⟨u, hu, hs⟩ := swap_exists v n hn
  have u0 := hu n (by omega) (by omega)
  have u2 := hu (n+2) (by omega) (by omega)
  have um := cnt_mono u (show n+1 ≤ n+2 by omega)
  have vm := cnt_mono v (show n+1 ≤ n+2 by omega)
  have a1 := cnt_succ v ⟨n, by omega⟩
  have a2 := cnt_succ v ⟨n+1, hn⟩
  have b1 := cnt_succ u ⟨n, by omega⟩
  dsimp only at a1 a2 b1
  rw [hs] at b1
  refine ⟨u, runs_of_blues fun i => ?_, u0, by omega, ?_⟩
  · change cnt u (i.val+1) - 1 = cnt v (i.val+1) - 1
    by_cases hi : i.val = n
    · rw [hi]; omega
    · rw [hu _ i.isLt (by omega)]
  · cases h1 : v.1 ⟨n, by omega⟩ <;> cases h3 : v.1 ⟨n+1, hn⟩ <;> rw [h1, h3] at hne <;> simp [h1, h3] at a1 a2 b1 hne <;> omega

/-- Every number of red letters before the first blue one, up to the first run, occurs. -/
theorem head_onto (hk : 0 < k) (w : RingWord k l) {h : ℕ} (hh : h ≤ (wordRuns w).headD 0) : ∃ v : RingWord k l,
    wordRuns v = wordRuns w ∧ wordHead v = h := by
  have up : ∀ d, wordHead w + d ≤ (wordRuns w).headD 0 → ∃ v : RingWord k l, wordRuns v = wordRuns w ∧ wordHead v = wordHead w + d := by
    intro d
    induction d with
    | zero => intro _; exact ⟨w, rfl, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨v, h1, h2⟩ := ih (by omega)
      obtain ⟨a1, a2, a3⟩ := head_cnt hk v
      rw [← h1, runs_head v hk, fib_zero] at hd
      rw [h2] at a1 a2 a3 hd
      set n := wordHead w + d with hnd
      -- the letter after the first blue one is red
      have hcard : 2 ≤ (Finset.univ.filter fun i => blues v i = 1).card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hcard
      have big : ∃ j : Fin (k+l), n + 1 ≤ j.val ∧ blues v j = 1 := by
        have hi1 := (Finset.mem_filter.1 hi).2
        have hj1 := (Finset.mem_filter.1 hj).2
        have hi2 := (not_congr (head_spec v i)).1 (by omega)
        have hj2 := (not_congr (head_spec v j)).1 (by omega)
        rw [h2] at hi2 hj2
        have := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne this with h | h
        · exact ⟨j, by omega, hj1⟩
        · exact ⟨i, by omega, hi1⟩
      obtain ⟨j, hj, hj1⟩ := big
      have hn : n + 1 < k + l := by have := j.isLt; omega
      have c2 : cnt v (n+2) = 1 := by
        have m1 := cnt_mono v (show n + 2 ≤ j.val + 1 by omega)
        have m2 := cnt_mono v (show n + 1 ≤ n + 2 by omega)
        change cnt v (j.val+1) = 1 at hj1
        omega
      have b1 := cnt_succ v ⟨n, by omega⟩
      have b2 := cnt_succ v ⟨n+1, hn⟩
      dsimp only at b1 b2
      change cnt v (n+2) = _ at b2
      have hne : v.1 ⟨n, by omega⟩ ≠ v.1 ⟨n+1, hn⟩ := by
        intro he
        rw [he] at b1
        split_ifs at b1 b2
        · omega
        · omega
      obtain ⟨u, e1, e2, e3, e4⟩ := swap_runs v n hn c2 hne
      have g1 : cnt u (n+1) = 0 := by omega
      have g2 : 0 < cnt u (n+1+1) := by change 0 < cnt u (n+2); omega
      exact ⟨u, e1.trans h1, (head_eq u hn g1 g2).trans (by omega)⟩
  have down : ∀ d ≤ wordHead w, ∃ v : RingWord k l, wordRuns v = wordRuns w ∧ wordHead v = wordHead w - d := by
    intro d
    induction d with
    | zero => intro _; exact ⟨w, rfl, rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨v, h1, h2⟩ := ih (by omega)
      obtain ⟨a1, a2, a3⟩ := head_cnt hk v
      obtain ⟨n, hn⟩ : ∃ n, wordHead w - d = n + 1 := ⟨wordHead w - d - 1, by omega⟩
      rw [h2, hn] at a1 a2 a3
      have b1 := cnt_succ v ⟨n, by omega⟩
      have b2 := cnt_succ v ⟨n+1, a1⟩
      dsimp only at b1 b2
      have c0 : cnt v n = 0 := by have := cnt_mono v (show n ≤ n + 1 by omega); omega
      have hne : v.1 ⟨n, by omega⟩ ≠ v.1 ⟨n+1, a1⟩ := by
        intro he
        rw [he] at b1
        split_ifs at b1 b2
        · omega
        · omega
      obtain ⟨u, e1, e2, e3, e4⟩ := swap_runs v n a1 a3 hne
      have g1 : cnt u n = 0 := by omega
      have g2 : 0 < cnt u (n+1) := by omega
      exact ⟨u, e1.trans h1, (head_eq u (by omega) g1 g2).trans (by omega)⟩
  rcases le_total (wordHead w) h with hc | hc
  · obtain ⟨v, h1, h2⟩ := up (h - wordHead w) (by omega)
    exact ⟨v, h1, by omega⟩
  · obtain ⟨v, h1, h2⟩ := down (wordHead w - h) (by omega)
    exact ⟨v, h1, by omega⟩

theorem words_card_eq (hk : 0 < k) (w₀ : RingWord k l) :
    (Finset.univ.filter fun w : RingWord k l => wordRuns w = wordRuns w₀).card = (wordRuns w₀).headD 0 + 1 := by
  refine le_antisymm (words_card hk _) ?_
  rw [← Finset.card_range ((wordRuns w₀).headD 0 + 1)]
  refine (Finset.card_le_card (t := (Finset.univ.filter fun w : RingWord k l => wordRuns w = wordRuns w₀).image wordHead) ?_).trans
    Finset.card_image_le
  intro h hh
  obtain ⟨v, h1, h2⟩ := head_onto hk w₀ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hh))
  exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h2⟩

/-- The kernel times the probability of the runs (`P1596.words_mass` as an equality). -/
theorem words_mass_eq (hk : 0 < k) (w₀ : RingWord k l) :
    ENNReal.ofReal (ringKernel k l) * ringWordLaw k l {w | wordRuns w = wordRuns w₀} =
      (((wordRuns w₀).headD 0 : ℕ) + 1 : ℝ≥0∞) * ((wordRuns w₀).map S13.geometricRunMass).prod := by
  have hl : (wordRuns w₀).length = k := runs_length w₀
  have hs : (wordRuns w₀).sum = l := runs_sum w₀ hk
  have hp : ∀ r : List ℕ, (r.map S13.geometricRunMass).prod = (1/2 : ℝ≥0∞) ^ (r.length+r.sum) := by
    intro r
    induction r with
    | nil => simp
    | cons a r ih =>
      rw [List.map_cons, List.prod_cons, ih, S13.geometricRunMass, geometricMass, ← pow_add]
      congr 1; simp only [List.length_cons, List.sum_cons]; omega
  have hm : ringWordLaw k l {w | wordRuns w = wordRuns w₀} =
      (((wordRuns w₀).headD 0 : ℕ) + 1 : ℝ≥0∞) * (Fintype.card (RingWord k l) : ℝ≥0∞)⁻¹ := by
    have e : {w : RingWord k l | wordRuns w = wordRuns w₀} =
        ↑(Finset.univ.filter fun w : RingWord k l => wordRuns w = wordRuns w₀) := by ext w; simp
    rw [e, ← sum_measure_singleton]
    simp only [P84.word_atom, Finset.sum_const, nsmul_eq_mul, words_card_eq hk w₀]
    push_cast; rfl
  have hk' : ENNReal.ofReal (ringKernel k l) = (Fintype.card (RingWord k l) : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ (k+l) := by
    rw [ringKernel, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, P161.card_ringWord,
      ENNReal.ofReal_pow (by norm_num)]
    congr 2
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hc : (Fintype.card (RingWord k l) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (P84.word_card_pos k l).ne'
  rw [hp, hk', hl, hs, hm]
  calc _ = ((Fintype.card (RingWord k l) : ℝ≥0∞) * (Fintype.card (RingWord k l) : ℝ≥0∞)⁻¹) *
        ((((wordRuns w₀).headD 0 : ℕ) + 1 : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ (k+l)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), one_mul]
end

/-- **Exact mass** of given runs with one event in each filling. -/
theorem code_mass_eq {P : ℝ} (hP : 0 < P) {k l : ℕ} (hk : 0 < k) (w₀ : RingWord k l) {F : Bool → Set FanInput}
    (hF : ∀ s, MeasurableSet (F s)) :
    ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) (codeSet k l (wordRuns w₀) F) =
      if centralWindow k l then (codeIntensity P univ)⁻¹ * (P1302.ringMass P (wordRuns w₀) *
          (fanLaw k (F false) * fanLaw l (F true))) else 0 := by
  set r := wordRuns w₀ with hr0
  have hr : U3_ring := P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP
  have : IsProbabilityMeasure (ringWordLaw k l) := (hr.2.2.2 k l).1
  set H : P191.CutCode → ℝ≥0∞ := fun c => if c.1 = (k,l) ∧ wordRuns c.2.1 = r then
    tapeMass (F false) (codeDisk c false) * tapeMass (F true) (codeDisk c true) else 0 with hH
  have h1 : ∀ c, (Measure.pi fun _ : Bool => seedsLaw) (Prod.mk c ⁻¹' codeSet k l r F) = H c := by
    intro c
    by_cases hc : c.1 = (k,l) ∧ wordRuns c.2.1 = r
    · have : Prod.mk c ⁻¹' codeSet k l r F = univ.pi fun s => Prod.mk (codeDisk c s) ⁻¹' F s := by
        ext U; simp only [mem_preimage, codeSet, mem_ofPred_eq, hc, true_and, mem_pi, mem_univ, true_implies]
      rw [this, Measure.pi_pi, Fintype.prod_bool, hH]
      dsimp only
      rw [ite_eq_left hc, mul_comm]; rfl
    · have : Prod.mk c ⁻¹' codeSet k l r F = ∅ := eq_empty_of_forall_notMem fun U hU => hc hU.1
      rw [this, measure_empty, hH]
      dsimp only
      rw [ite_eq_right hc]
  rw [Measure.prod_apply (codeSet_measurable hF)]
  simp only [h1]
  have e : mixedCode P = (codeIntensity P univ)⁻¹ • codeIntensity P := rfl
  rw [e, lintegral_smul_measure, smul_eq_mul, codeIntensity, lintegral_sum_measure, tsum_eq_single (k,l)]
  · by_cases hw : centralWindow k l
    · rw [ite_eq_left (show 0 < (k,l).1 ∧ centralWindow (k,l).1 (k,l).2 from ⟨hk, hw⟩), ite_eq_left hw,
        lintegral_smul_measure, lintegral_map .of_discrete .of_discrete, smul_eq_mul]
      have h2 : ∫⁻ q, H ⟨(k,l),q⟩ ∂ringFillings k l =
          ringWordLaw k l {w | wordRuns w = r} * (fanLaw k (F false) * fanLaw l (F true)) := by
        rw [← fan_integral (hF false), ← fan_integral (hF true), ← lintegral_indicator_one (MeasurableSet.of_discrete),
          ← lintegral_prod_mul (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable,
          ← lintegral_prod_mul (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable]
        refine lintegral_congr fun q => ?_
        by_cases hq : wordRuns q.1 = r
        · simp [hH, hq, Set.indicator, codeDisk]
        · simp [hH, hq, Set.indicator]
      congr 1
      rw [h2, ENNReal.ofReal_mul (density_nonneg P k), P1302.ringMass, show r.length = k from runs_length w₀,
        mul_assoc, ← mul_assoc (ENNReal.ofReal (ringKernel k l)), words_mass_eq hk w₀]
      ring
    · rw [ite_eq_right (fun h => hw h.2), ite_eq_right hw, lintegral_zero_measure, mul_zero]
  · intro p hp
    split_ifs with hw
    · rw [lintegral_smul_measure, lintegral_map .of_discrete .of_discrete]
      have : ∀ q, H ⟨p,q⟩ = 0 := fun q => ite_eq_right fun h => hp h.1
      simp [this]
    · exact lintegral_zero_measure _

end CriticalFK.P1920
