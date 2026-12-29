import CriticalFK.P1876Osc
import CriticalFK.P1876Step
import CriticalFK.P348Trial

/-! P1876, part (7a): amplification by many compartments and heights for two independent zero boundary fields in a big disk. The
compartments are added one by one: a(k+1) ≤ (1-p') a(k) + p' δ gives a(M) ≤ (1-p')^M + δ, so the bound δ for a large harmonic part
is needed for one compartment at a time only, and p' does not depend on M. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1876
open MoT.S03S2 LQGMetric S10 S15 P348

/-- Compartments with room around them: the disks of radius 16 s do not meet the other compartments of radius 8 s. -/
theorem exists_places (M : ℕ) (hM : 0 < M) : ∃ (z : Fin M → ℂ) (s : ℝ), 0 < s ∧ s ≤ 1/400 ∧
    (∀ j w, ‖w - z j‖ ≤ 8 * s → 5/4 < ‖w‖ ∧ ‖w‖ < 7/4) ∧ ∀ i j, i ≠ j → 24 * s < ‖z i - z j‖ := by
  have hM0 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hs : 1 / (400 * (M:ℝ)) ≤ 1/400 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have hn : ∀ j : Fin M, ‖((3/2 + (j:ℕ) / (8 * M) : ℝ) : ℂ)‖ = 3/2 + (j:ℕ) / (8 * M) := fun j => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hj : ∀ j : Fin M, ((j:ℕ):ℝ) / (8 * M) ≤ 1/8 := fun j => by
    have : ((j:ℕ):ℝ) ≤ M := by exact_mod_cast j.2.le
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨fun j => ((3/2 + (j:ℕ) / (8 * M) : ℝ) : ℂ), 1 / (400 * M), by positivity, hs, fun j w hw => ?_, fun i j hij => ?_⟩
  · have a1 := norm_sub_norm_le w ((3/2 + (j:ℕ) / (8 * M) : ℝ) : ℂ)
    have a2 := norm_sub_norm_le ((3/2 + (j:ℕ) / (8 * M) : ℝ) : ℂ) w
    rw [norm_sub_rev] at a2
    rw [hn] at a1 a2
    have a3 := hj j
    have a4 : (0:ℝ) ≤ (j:ℕ) / (8 * M) := by positivity
    constructor <;> linarith
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have e : (3/2 + ((i:ℕ):ℝ) / (8 * M)) - (3/2 + ((j:ℕ):ℝ) / (8 * M)) = (((i:ℕ):ℝ) - (j:ℕ)) / (8 * M) := by ring
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < 8 * M by positivity)]
    have h1 : (1:ℝ) ≤ |((i:ℕ):ℝ) - (j:ℕ)| := by
      have h2 : ((i:ℕ):ℤ) - (j:ℕ) ≠ 0 := by
        intro h; exact hij (Fin.ext (by omega))
      have h3 := Int.one_le_abs h2
      exact_mod_cast h3
    calc 24 * (1 / (400 * (M:ℝ))) < 1 / (8 * M) := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      _ ≤ _ := by gcongr

/-- Two fields which agree on the compartment give the same reading. -/
theorem rd_congr {D : Window} {v : ℂ} {s t : ℝ} (hs : 0 < s) (hW : S01.diskWindow v (s * 8) ≤ D) {p p' : Fld D × Fld D}
    (h1 : restrictField (S01.diskWindow v (s * 8)) p.1 = restrictField (S01.diskWindow v (s * 8)) p'.1)
    (h2 : restrictField (S01.diskWindow v (s * 8)) p.2 = restrictField (S01.diskWindow v (s * 8)) p'.2) :
    rd (Dk 8) v s t p = rd (Dk 8) v s t p' := by
  have hc := conf_aff (z := v) hs 8
  unfold rd
  rw [← comp_rest hc hW p.1, ← comp_rest hc hW p.2, h1, h2, comp_rest hc hW, comp_rest hc hW]

/-- The grid of heights. -/
theorem exists_grid (T t : ℝ) : ∃ H : Finset ℚ, ∀ x : ℝ, |x| ≤ T → ∃ b ∈ H, |x + (t + b)| ≤ 1 := by
  set n : ℕ := ⌈T + |t| + 1⌉₊
  refine ⟨(Finset.Icc (-(n:ℤ)) n).image fun k : ℤ => (k:ℚ), fun x hx => ?_⟩
  have h1 := abs_sub_round (-(x + t))
  have h2 : T + |t| + 1 ≤ n := Nat.le_ceil _
  have h3 := abs_add_le x t
  have h4 : |x + t| ≤ T + |t| := by linarith
  set k := round (-(x + t))
  rw [abs_le] at h1 h4
  refine ⟨(k:ℚ), Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · have : (-(n:ℝ)) ≤ k := by linarith [h1.1, h1.2, h4.1, h4.2]
    exact_mod_cast this
  · have : (k:ℝ) ≤ n := by linarith [h1.1, h1.2, h4.1, h4.2]
    exact_mod_cast this
  · rw [Rat.cast_intCast, abs_le]
    constructor <;> linarith [h1.1, h1.2]

theorem dk8_closed : closure (points (Dk 8)) ⊆ Metric.closedBall 0 8 := Metric.closure_ball_subset_closedBall

/-- **(7a).** -/
theorem amplify {p₂ ε : ℝ} (hp₂ : 0 < p₂) (hε : 0 < ε) : ∃ (M : ℕ) (z : Fin M → ℂ) (s : ℝ), 0 < M ∧ 0 < s ∧ s ≤ 1/400 ∧
    (∀ j w, ‖w - z j‖ ≤ 8 * s → 5/4 < ‖w‖ ∧ ‖w‖ < 7/4) ∧ (∀ i j, i ≠ j → 24 * s < ‖z i - z j‖) ∧
    ∀ t : ℝ, ∃ H : Finset ℚ, ∀ χ : LocalPair (Dk 8) → ℝ≥0∞, Measurable χ → (∀ x, χ x ≤ 1) →
      ENNReal.ofReal p₂ ≤ ∫⁻ q, χ (readPair (Dk 8) q) ∂(S01.diskLaw 0 16).prod (S01.diskLaw 0 16) →
      ∫⁻ p, ∏ j, fail (Dk 8) χ (10 + z j) s t H p ∂(S01.diskLaw 0 40).prod (S01.diskLaw 0 40) ≤ ENNReal.ofReal ε := by
  have h16 : (0:ℝ) < 16 := by norm_num
  have h40 : (0:ℝ) < 40 := by norm_num
  have hP := P53.disk_probability 0 h40
  have hP' := P53.disk_probability 0 h16
  have hV : IsCompact (closure (points (Dk 8))) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure dk8_closed
  have hVr : closure (points (Dk 8)) ⊆ points (Dk 16) := dk8_closed.trans (Metric.closedBall_subset_ball (by norm_num))
  have hN : Dk 8 ≤ Dk 16 := Metric.ball_subset_ball (by norm_num)
  obtain ⟨κ, hκ0, hκr, H0⟩ := pair_low h16 hV hVr
  set δ : ℝ := ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, hC0, HC⟩ := osc_tail hκ0 hκr hδ0
  obtain ⟨B, hB, HB⟩ := H0 (C + 1)
  -- the probability of success of one compartment
  set p' : ℝ := min (1/2) (p₂ ^ 2 / (B.toReal + 1)) with hp'
  have hB0 : 0 < B.toReal + 1 := by have := ENNReal.toReal_nonneg (a := B); linarith
  have hp0 : 0 < p' := lt_min (by norm_num) (by positivity)
  have hp1 : p' ≤ 1/2 := min_le_left _ _
  have low : ∀ {X : ℝ≥0∞}, X ≤ 1 → ENNReal.ofReal p₂ ^ 2 ≤ B * X → ENNReal.ofReal p' ≤ X := fun {X} hX h => by
    have hXt : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hX
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB hXt) h
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hp₂.le, ENNReal.toReal_mul] at h1
    refine ENNReal.ofReal_le_of_le_toReal ((min_le_right _ _).trans ?_)
    rw [div_le_iff₀ hB0]
    nlinarith [ENNReal.toReal_nonneg (a := X)]
  obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) (show 1 - p' < 1 by linarith)
  set M := M₁ + 1 with hM
  obtain ⟨z, s, hs, hs1, hz, hsep⟩ := exists_places M (Nat.succ_pos _)
  refine ⟨M, z, s, Nat.succ_pos _, hs, hs1, hz, hsep, fun t => ?_⟩
  -- the places
  have hsub : ∀ j, S01.diskWindow (10 + z j) (s * 16) ≤ Dk 40 := fun j w hw => by
    have h1 : ‖w - (10 + z j)‖ < s * 16 := by rw [← dist_eq_norm]; exact hw
    have h2 := (hz j (z j) (by simp; positivity)).2
    have h3 : ‖w‖ ≤ ‖w - (10 + z j)‖ + (‖(10:ℂ)‖ + ‖z j‖) := by
      calc ‖w‖ = ‖(w - (10 + z j)) + (10 + z j)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    rw [show ‖(10:ℂ)‖ = 10 by norm_num] at h3
    exact mem_Dk.2 (by linarith)
  have hsub8 : ∀ j, S01.diskWindow (10 + z j) (s * 8) ≤ Dk 40 := fun j =>
    le_trans (Metric.ball_subset_ball (by linarith)) (hsub j)
  have hconf : ∀ j, MoT.Conf (aff (10 + z j) s) (Dk 8) (Dk 40) := fun j => conf_to hs (hsub8 j)
  obtain ⟨M', hM', Hpatch⟩ := exists_patch (R := 40) (r := 16) (κ := κ) (s := s) h40 hκ0 hκr hs
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ENNReal.ofReal (Real.exp (-T)) * M' 1 ≤ ENNReal.ofReal δ := by
    have h1 : Tendsto (fun C : ℝ => ENNReal.ofReal (Real.exp (-C)) * M' 1) atTop (𝓝 (ENNReal.ofReal 0 * M' 1)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_neg_atTop_nhds_zero)) (Or.inr (hM' 1))
    rw [ENNReal.ofReal_zero, zero_mul] at h1
    exact ((h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ0))).exists).imp fun _ h => h.le
  obtain ⟨H, hH⟩ := exists_grid T t
  refine ⟨H, fun χ mχ hχ hmean => ?_⟩
  set Q := (S01.diskLaw 0 40).prod (S01.diskLaw 0 40) with hQ
  have mR : Measurable (restrictField (U := Dk 16) (Dk 8)) := Lib.N2_3R.measurable_restrictField hN
  have mf : ∀ j, Measurable (fail (Dk 8) χ (10 + z j) s t H (D := Dk 40)) := fun j => measurable_fail mχ (hconf j)
  -- one compartment after the other
  have key : ∀ J : Finset (Fin M), ∫⁻ p, ∏ j ∈ J, fail (Dk 8) χ (10 + z j) s t H p ∂Q ≤ ENNReal.ofReal ((1 - p') ^ J.card + 3 * δ) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, lintegral_const, measure_univ, mul_one, Finset.card_empty, pow_zero]
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    | insert k J hk ih =>
      obtain ⟨w, i, Y, P⟩ := Hpatch (10 + z k) (hsub k)
      have hψw : ∀ᵐ p ∂Q, (∏ j ∈ J, fail (Dk 8) χ (10 + z j) s t H (w p.1, w p.2)) = ∏ j ∈ J, fail (Dk 8) χ (10 + z j) s t H p := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.out, Measure.quasiMeasurePreserving_snd.ae P.out] with p o1 o2
        refine Finset.prod_congr rfl fun j hj => ?_
        have hd : Disjoint (points (S01.diskWindow (10 + z j) (s * 8))) (Metric.closedBall (10 + z k) (s * 16)) := by
          refine disjoint_left.2 fun x hx hx' => ?_
          have a1 : dist x (10 + z j) < s * 8 := hx
          have a2 : dist x (10 + z k) ≤ s * 16 := hx'
          have a3 := hsep j k (fun h => hk (h ▸ hj))
          have a4 := dist_triangle_left (10 + z j) (10 + z k) x
          rw [dist_add_left, dist_eq_norm] at a4
          linarith
        unfold fail
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [rd_congr (p := (w p.1, w p.2)) (p' := p) hs (hsub8 j) (o1 _ (hsub8 j) hd) (o2 _ (hsub8 j) hd)]
      have h1 := step h40 h16 hκ0 hN hs (hsub k) P mχ hχ hp0.le (by linarith : p' ≤ 1) (C := C) (T := T) (t := t)
        (fun g g' hg hg' a1 a2 => low ((lintegral_mono fun q => hχ _).trans (by simp))
          ((pow_le_pow_left₀ zero_le hmean 2).trans (HB g g' hg hg' a1 a2 χ mχ hχ)))
        hH (HC 40 s (10 + z k) h40 hs (hsub k) M' w i Y P)
        ((markov_tail (P.mY.comp P.mw) (P.mom 1 zero_le_one) T).trans hT)
        (Finset.measurable_prod J fun j _ => mf j) (fun p => Finset.prod_le_one fun _ _ => fail_le p) hψw
      have e : ∀ p : Fld (Dk 40) × Fld (Dk 40), ∏ j ∈ insert k J, fail (Dk 8) χ (10 + z j) s t H p =
          (∏ j ∈ J, fail (Dk 8) χ (10 + z j) s t H p) * fail (Dk 8) χ (10 + z k) s t H p := fun p => by
        rw [Finset.prod_insert hk, mul_comm]
      simp only [e]
      refine h1.trans ((add_le_add (mul_le_mul' le_rfl ih) le_rfl).trans ?_)
      have hq : 0 ≤ 1 - p' := by linarith
      rw [← ENNReal.ofReal_add hδ0.le hδ0.le, ← ENNReal.ofReal_add (by linarith) hδ0.le, ← ENNReal.ofReal_mul hq,
        ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_add (by positivity) (by positivity), Finset.card_insert_of_notMem hk]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
  refine (key Finset.univ).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Finset.card_univ, Fintype.card_fin, hM, pow_succ]
  have h1 : (1 - p') ^ M₁ * (1 - p') ≤ (1 - p') ^ M₁ := mul_le_of_le_one_right (by apply pow_nonneg; linarith) (by linarith)
  rw [hδ]; linarith

/-- The pair at a place has no more null sets than the pair in the reference place. -/
theorem place_ac {v : ℂ} {s : ℝ} (hs : 0 < s) (hsub : S01.diskWindow v (s * 16) ≤ Dk 40) :
    ((S01.diskLaw 0 40).prod (S01.diskLaw 0 40)).map (rd (Dk 8) v s 0) ≪
      ((S01.diskLaw 0 16).prod (S01.diskLaw 0 16)).map (readPair (Dk 8)) := by
  have h16 : (0:ℝ) < 16 := by norm_num
  have h40 : (0:ℝ) < 40 := by norm_num
  have hP := P53.disk_probability 0 h40
  have hP' := P53.disk_probability 0 h16
  have hV : IsCompact (closure (points (Dk 8))) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure dk8_closed
  have hVr : closure (points (Dk 8)) ⊆ points (Dk 16) := dk8_closed.trans (Metric.closedBall_subset_ball (by norm_num))
  have hN : Dk 8 ≤ Dk 16 := Metric.ball_subset_ball (by norm_num)
  have hcD : MoT.Conf (aff v s) (Dk 16) (Dk 40) := conf_to hs hsub
  have hcN : MoT.Conf (aff v s) (Dk 8) (Dk 40) := conf_mono hcD hN
  have mR : Measurable (restrictField (U := Dk 16) (Dk 8)) := Lib.N2_3R.measurable_restrictField hN
  have mr : Measurable (reduceField (U := Dk 8) commonPeriod) := Lib.N21_2Fin.measurable_reduce _
  have mc := MoT.S03F1.measurable_comp hcN
  have mP : Measurable (readPair (Dk 8) (D := Dk 16)) := (mR.comp measurable_fst).prodMk (mr.comp (mR.comp measurable_snd))
  have mrd := measurable_rd (t := 0) hcN
  obtain ⟨κ, hκ0, hκr, H0⟩ := pair_shift h16 hV hVr
  obtain ⟨M', -, Hpatch⟩ := exists_patch (R := 40) (r := 16) (κ := κ) (s := s) h40 hκ0 hκr hs
  obtain ⟨w, i, Y, P⟩ := Hpatch v hsub
  refine Measure.AbsolutelyContinuous.mk fun A mA hA => ?_
  rw [Measure.map_apply mP mA] at hA
  rw [Measure.map_apply mrd mA]
  let F : (Fld (Dk 40) × Fld (Dk 40)) × (Fld (Dk 16) × Fld (Dk 16)) → LocalPair (Dk 8) := fun q =>
    (MoT.S03F1.comp (Dk 8) (aff v s) q.1.1 + restrictField (Dk 8) q.2.1,
      reduceField commonPeriod (MoT.S03F1.comp (Dk 8) (aff v s) q.1.2 + restrictField (Dk 8) q.2.2))
  have mF : Measurable F :=
    (meas_add (mc.comp (measurable_fst.comp measurable_fst)) (mR.comp (measurable_fst.comp measurable_snd))).prodMk
      (mr.comp (meas_add (mc.comp (measurable_snd.comp measurable_fst)) (mR.comp (measurable_snd.comp measurable_snd))))
  have hF : ∀ p : Fld (Dk 40) × Fld (Dk 40), rd (Dk 8) v s 0 p = F ((w p.1, w p.2), (i p.1, i p.2)) := fun p => by
    have e : ∀ h : Fld (Dk 40), MoT.S03F1.comp (Dk 8) (aff v s) h = MoT.S03F1.comp (Dk 8) (aff v s) (w h) + restrictField (Dk 8) (i h) := fun h => by
      rw [← rest_comp hcD hN h, P.split h, rest_add hN, rest_comp hcD hN]
    simp only [rd, F, Lib.N21_2Fin.shift_zero]
    rw [e p.1, e p.2]
  have hPw : IsProbabilityMeasure ((S01.diskLaw 0 40).map w) := (Measure.isProbabilityMeasure_map_iff P.mw.aemeasurable).2 inferInstance
  have hlaw := split_prod P.mw P.mi P.mw P.mi P.law P.law
  have mw2 : Measurable fun p : Fld (Dk 40) × Fld (Dk 40) => (w p.1, w p.2) :=
    (P.mw.comp measurable_fst).prodMk (P.mw.comp measurable_snd)
  have mi2 : Measurable fun p : Fld (Dk 40) × Fld (Dk 40) => (i p.1, i p.2) :=
    (P.mi.comp measurable_fst).prodMk (P.mi.comp measurable_snd)
  have e1 : rd (Dk 8) v s 0 ⁻¹' A = (fun p : Fld (Dk 40) × Fld (Dk 40) => ((w p.1, w p.2), (i p.1, i p.2))) ⁻¹' (F ⁻¹' A) := by
    ext p; simp only [mem_preimage, hF]
  rw [e1, ← Measure.map_apply (mw2.prodMk mi2) (mF mA), hlaw, Measure.measure_prod_null (mF mA), Measure.map_prod_map _ _ P.mw P.mw]
  refine (ae_map_iff mw2.aemeasurable ((measurable_measure_prodMk_left (mF mA)) (measurableSet_singleton 0))).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.harm, Measure.quasiMeasurePreserving_snd.ae P.harm]
    with p ⟨g, hg, hgr, hgY⟩ ⟨g', hg', hgr', hgY'⟩
  obtain ⟨B, hB, H1⟩ := H0 (Y (w p.1) + 2 * Y (w p.2))
  have y1 := P.Y0 (w p.1); have y2 := P.Y0 (w p.2)
  have h1 := H1 g g' hg hg' (fun z hz => (hgY z hz).trans (by linarith)) (fun z hz => by
    have a1 := hgY' z hz
    have a2 := hgY' 0 (by rw [norm_zero]; exact hκ0.le)
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]) A mA
  have a1 : ∀ {T₀ : Fld (Dk 40)} {u : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd u (points (Dk 16)) →
      MoT.S03F1.comp (Dk 16) (aff v s) T₀ = regular (Dk 16) u → MoT.S03F1.comp (Dk 8) (aff v s) T₀ = regular (Dk 8) u := fun hu h => by
    rw [← rest_comp hcD hN, h, rest_reg hN (loc_cont (harm_cont hu))]
  have e2 : Prod.mk (w p.1, w p.2) ⁻¹' (F ⁻¹' A) = {q : Fld (Dk 16) × Fld (Dk 16) | (restrictField (Dk 8) q.1 + regular (Dk 8) g,
      reduceField commonPeriod (restrictField (Dk 8) q.2 + regular (Dk 8) g')) ∈ A} := by
    ext q
    simp only [mem_preimage, mem_ofPred_eq, F]
    rw [a1 hg hgr, a1 hg' hgr', add_comm (regular (Dk 8) g), add_comm (regular (Dk 8) g')]
  change ((S01.diskLaw 0 16).prod (S01.diskLaw 0 16)) (Prod.mk (w p.1, w p.2) ⁻¹' (F ⁻¹' A)) = 0
  rw [e2]
  have h2 : ((S01.diskLaw 0 16).prod (S01.diskLaw 0 16)) {q | readPair (Dk 8) q ∈ A} = 0 := hA
  rw [h2, mul_zero, nonpos_iff_eq_zero, sq_eq_zero_iff] at h1
  exact h1

end CriticalFK.P1876
#print axioms CriticalFK.P1876.amplify
#print axioms CriticalFK.P1876.place_ac
