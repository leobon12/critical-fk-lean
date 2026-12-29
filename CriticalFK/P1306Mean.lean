import CriticalFK.P1306Det
import CriticalFK.P1150Stable
import CriticalFK.P801Stable

/-! P1306: along windows of the stable family which grow to a side of a counted wall, the kept part
of the normalized lift converges to the constant of this side. Only characters are used: the mean
square distance of two characters is at most the difference of the two Green variances. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1306
open S10 P801 P1080 P202 P1171 P1304 P1013 P1075 P206 P1180

/-- One projection for every window of the stable family. -/
def proj (n : ℕ) : AuxiliaryProjection (stab n) :=
  (exists_auxiliaryProjection _ (LQGMetric.zbAdmissible_of_isBounded (stab_stable n).2)).some

/-- Window `n` lies well inside the side and leaves the variance `2 ^ (-j)`. -/
def Fine (s : Side) (φ : PlaneTest) (j : ℕ) (n : ℕ) (W : S10.Wall) : Prop :=
  closure (points (stab n)) ⊆ points (sw s W) ∧
    greenCov (points (sw s W)) φ φ - greenCov (points (stab n)) φ φ ≤ (1 / 2 : ℝ) ^ j

theorem measurableSet_fine (s : Side) (φ : PlaneTest) (j n : ℕ) : MeasurableSet {W | Fine s φ j n W} :=
  (measurableSet_sub_sw s (stab_stable n).2.isCompact_closure).inter
    (((measurable_green_sw s φ).sub_const _) measurableSet_Iic)

theorem exists_fine {W : S10.Wall} (hW : W.Valid) {s : Side} {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points (sw s W)) (j : ℕ) : ∃ n, Fine s φ j n W := by
  rw [sw_eq hW] at hφ
  set U := sideWindow W s with hU
  let C : CompactExhaustion U := default
  have hC : ∀ n, IsCompact (Subtype.val '' C n : Set ℂ) := fun n => (C.isCompact n).image continuous_subtype_val
  choose m h1 h2 using fun n => exists_stab (hC n) U.isOpen (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  have ht := Root80_5.greenCov_exhaust (P209.sideWindow_adm hW s) (P209.testIn _ φ hφ)
    (V := points U) subset_rfl (fun n => points (stab (m n))) (fun n => (stab (m n)).isOpen)
    (fun n => subset_closure.trans (h2 n)) (fun K hK hKU => by
      have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) :=
        Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by
          intro x hx; exact ⟨⟨x, hKU hx⟩, rfl⟩)
      obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact hK'
      filter_upwards [eventually_ge_atTop n] with k hk
      intro x hx
      exact h1 k ⟨⟨x, hKU hx⟩, C.subset hk (hn hx), rfl⟩) U.isOpen
  have hpos : (0 : ℝ) < (1 / 2) ^ j := by positivity
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_nhds (sub_lt_self _ hpos))).exists
  refine ⟨m n, ?_, ?_⟩
  · rw [sw_eq hW]; exact h2 n
  · rw [sw_eq hW]
    have hn' : greenCov (points U) φ φ - (1 / 2 : ℝ) ^ j < greenCov (points (stab (m n))) φ φ := hn
    linarith

/-- The first fine window. -/
def num (s : Side) (φ : PlaneTest) (j : ℕ) (W : S10.Wall) : ℕ :=
  if h : ∃ n, Fine s φ j n W then Nat.find h else 0

theorem num_fine {W : S10.Wall} {s : Side} {φ : PlaneTest} {j : ℕ} (h : ∃ n, Fine s φ j n W) :
    Fine s φ j (num s φ j W) W := by
  unfold num; rw [dite_eq_left h]; exact Nat.find_spec h

theorem measurable_num (s : Side) (φ : PlaneTest) (j : ℕ) : Measurable (num s φ j) := by
  have h0 : MeasurableSet {W | ∃ n, Fine s φ j n W} := by
    rw [Set.ofPred_exists]; exact MeasurableSet.iUnion fun n => measurableSet_fine s φ j n
  have hex : ∀ W, ∃ n, Fine s φ j n W ∨ ¬ ∃ n, Fine s φ j n W := fun W => by
    by_cases h : ∃ n, Fine s φ j n W
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr h⟩
  have h1 : Measurable fun W => Nat.find (hex W) :=
    measurable_find hex fun n => (measurableSet_fine s φ j n).union h0.compl
  suffices h : num s φ j = fun W => Nat.find (hex W) by rw [h]; exact h1
  funext W
  unfold num
  split_ifs with h
  · exact Nat.find_congr' fun {n} => by simp [h]
  · exact ((Nat.find_eq_zero (hex W)).2 (Or.inr h)).symm

theorem cis_mul_neg (a b : ℝ) : cis a * cis (-b) = cis (a - b) := by
  rw [← cis_add', sub_eq_add_neg]

theorem normSq_cis_sub (a b : ℝ) : ‖cis a - cis b‖ ^ 2 = 2 - 2 * (cis (a - b)).re := by
  have h : ∀ x : ℝ, cis x = ⟨Real.cos x, Real.sin x⟩ := fun x => by
    apply Complex.ext
    · show (Complex.exp (x * Complex.I)).re = _; rw [Complex.exp_ofReal_mul_I_re]
    · show (Complex.exp (x * Complex.I)).im = _; rw [Complex.exp_ofReal_mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h a, h b, h (a - b)]
  simp only [Complex.sub_re, Complex.sub_im, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

/-- The character of the kept part at one wall. -/
theorem kept_char {W : S10.Wall} {D : Window} (P : AuxiliaryProjection D) {Λ : Measure PlaneField}
    (hF : P209.Fits W Λ)
    (hr : (Λ.prod (noiseLaw P)).map (fun q => q.1 - P.map q.1 + q.2) = Λ) {s : Side} {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points (sideWindow W s)) :
    ∫ T, cis ((T - P.map T) φ) ∂Λ = charGaussian (W.datum s * mass φ)
      (greenCov (points (sideWindow W s)) φ φ - greenCov (points D) φ φ) := by
  have := hF.prob
  have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
  have hz : ∫ z, (0 : PlaneTest) z = 0 := by
    show ∫ _ : ℂ, (0 : ℝ) = 0
    simp
  have e1 : ∫ T, cis (T φ) ∂Λ =
      charGaussian (W.datum s * mass φ) (greenCov (points (sideWindow W s)) φ φ) := by
    have hg : ∀ U : Set ℂ, greenCov U ((0 : PlaneTest) : ℂ → ℝ) ((0 : PlaneTest) : ℂ → ℝ) = 0 :=
      fun U => Lib.N34_4.greenCov_zero U
    cases s with
    | left =>
      have h := hF.law φ 0 hφ (by rw [h0]; exact empty_subset _)
      simpa only [map_zero, add_zero, P209.duo, hz, mul_zero, hg, IGBlueprint.mass] using h
    | right =>
      have h := hF.law 0 φ (by rw [h0]; exact empty_subset _) hφ
      simpa only [map_zero, zero_add, P209.duo, hz, mul_zero, hg, IGBlueprint.mass] using h
  have e2 : ∫ T, cis (T φ) ∂Λ =
      (∫ T, cis ((T - P.map T) φ) ∂Λ) * charGaussian 0 (greenCov (points D) φ φ) := by
    conv_lhs => rw [← hr]
    rw [integral_map (measurable_move P).aemeasurable (measurable_cis φ).aestronglyMeasurable,
      ← noise_char P φ, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    exact cis_add' ((q.1 - P.map q.1) φ) (q.2 φ)
  have hne : charGaussian 0 (greenCov (points D) φ φ) ≠ 0 := Complex.exp_ne_zero _
  refine mul_right_cancel₀ hne (e2.symm.trans (e1.trans ?_))
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem measurable_kept {D : Window} (P : AuxiliaryProjection D) (φ : PlaneTest) :
    Measurable fun T : PlaneField => cis ((T - P.map T) φ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp ((LQGMetric.measurable_distOn_apply φ).sub
    ((LQGMetric.measurable_distOn_apply φ).comp P.measurable))

/-- The mean square distance of the two characters at one wall. -/
theorem kept_dist {W : S10.Wall} {D : Window} (P : AuxiliaryProjection D) {Λ : Measure PlaneField}
    (hF : P209.Fits W Λ)
    (hr : (Λ.prod (noiseLaw P)).map (fun q => q.1 - P.map q.1 + q.2) = Λ) {s : Side} {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points (sideWindow W s)) {δ : ℝ}
    (hδ : greenCov (points (sideWindow W s)) φ φ - greenCov (points D) φ φ ≤ δ) :
    ∫⁻ T, ENNReal.ofReal (‖cis ((T - P.map T) φ) - cis (W.datum s * mass φ)‖ ^ 2) ∂Λ ≤
      ENNReal.ofReal δ := by
  have := hF.prob
  set m := W.datum s * mass φ
  set v := greenCov (points (sideWindow W s)) φ φ - greenCov (points D) φ φ
  have hi : Integrable (fun T : PlaneField => cis ((T - P.map T) φ)) Λ :=
    Integrable.of_bound (measurable_kept P φ).aestronglyMeasurable 1
      (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
  have hsq : ∀ T : PlaneField, ‖cis ((T - P.map T) φ) - cis m‖ ^ 2 =
      2 - 2 * (cis ((T - P.map T) φ) * cis (-m)).re := fun T => by
    rw [normSq_cis_sub, cis_mul_neg]
  have hi2 : Integrable (fun T : PlaneField => (cis ((T - P.map T) φ) * cis (-m)).re) Λ :=
    (hi.mul_const _).re
  have e : ∫ T, ‖cis ((T - P.map T) φ) - cis m‖ ^ 2 ∂Λ = 2 - 2 * Real.exp (-(v / 2)) := by
    simp_rw [hsq]
    rw [integral_sub (integrable_const _) (hi2.const_mul 2), integral_const, integral_const_mul]
    have h1 : ∫ T, (cis ((T - P.map T) φ) * cis (-m)).re ∂Λ = Real.exp (-(v / 2)) := by
      have h2 := integral_re (𝕜 := ℂ) (hi.mul_const (cis (-m)))
      have h3 : ∫ T, cis ((T - P.map T) φ) * cis (-m) ∂Λ = ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by
        have hk : ∫ T, cis ((T - P.map T) φ) ∂Λ = charGaussian m v := kept_char P hF hr hφ
        rw [integral_mul_const, hk]
        unfold charGaussian cis
        rw [← Complex.exp_add, Complex.ofReal_exp]
        congr 1; push_cast; ring
      rw [h3] at h2
      exact h2.trans (Complex.ofReal_re _)
    rw [h1]; simp
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun T => by positivity), e]
  · refine ENNReal.ofReal_le_ofReal ?_
    have := Real.add_one_le_exp (-(v / 2))
    linarith
  · simp_rw [hsq]
    exact (integrable_const _).sub (hi2.const_mul 2)

variable {p : Bool} {Q : Measure WallSample}

/-- The same bound for the counted walls of a finite window. -/
theorem window_dist (hQ : PreliminaryCoupling p Q)
    {L : PalmSample → PlaneField} (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)
    (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    {C : Set S10.Wall} (hC : MeasurableSet C) (hfin : wallCampbell Q (Prod.snd ⁻¹' C) < ∞)
    {s : Side} {φ : PlaneTest} {j n : ℕ}
    (hn : ∀ W ∈ C, Fine s φ j n W ∧ tsupport φ ⊆ points (sw s W)) :
    ∫⁻ x in Prod.snd ⁻¹' C, ENNReal.ofReal
        (‖cis ((L x - (proj n).map (L x)) φ) - cis (x.2.datum s * mass φ)‖ ^ 2) ∂wallCampbell Q ≤
      ENNReal.ofReal ((1 / 2) ^ j) * wallCampbell Q (Prod.snd ⁻¹' C) := by
  have := joint_finite (L := L) hfin
  have hpL : Measurable fun x : PalmSample => (x.2, L x) := measurable_snd.prodMk hm
  have hmd : Measurable fun y : S10.Wall × PlaneField => ENNReal.ofReal
      (‖cis ((y.2 - (proj n).map y.2) φ) - cis (y.1.datum s * mass φ)‖ ^ 2) :=
    ((((measurable_kept (proj n) φ).comp measurable_snd).sub
      (Lib.N27_1Fin.cis_cont.measurable.comp (((P202.measurable_datum s).comp
        measurable_fst).mul_const _))).norm.pow_const 2).ennreal_ofReal
  have e1 : ∫⁻ x in Prod.snd ⁻¹' C, ENNReal.ofReal
        (‖cis ((L x - (proj n).map (L x)) φ) - cis (x.2.datum s * mass φ)‖ ^ 2) ∂wallCampbell Q =
      ∫⁻ y, ENNReal.ofReal
      (‖cis ((y.2 - (proj n).map y.2) φ) - cis (y.1.datum s * mass φ)‖ ^ 2) ∂joint Q L C := by
    unfold P1075.joint
    rw [lintegral_map hmd hpL]; rfl
  have e2 : (joint Q L C).fst univ = wallCampbell Q (Prod.snd ⁻¹' C) := by
    rw [joint_fst hm, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
      P1013.wallWindow, Measure.restrict_apply_univ]
  rw [e1, ← kernel_joint Q L C, Measure.lintegral_compProd hmd, ← e2, ← lintegral_const]
  have hW : ∀ᵐ W ∂(joint Q L C).fst, W ∈ C :=
    ae_wall hm (R := fun W => W ∈ C) (ae_restrict_mem (measurable_snd hC))
  refine lintegral_mono_ae ?_
  filter_upwards [hW, ae_fits hQ hm he hs hC hfin, ae_resample hQ hm he hs
    (LQGMetric.zbAdmissible_of_isBounded (stab_stable n).2) (proj n) hC hfin
    (fun W hW => sub_off (hn W hW).1.1)] with W h1 h2 h3
  obtain ⟨⟨-, h4⟩, h5⟩ := hn W h1
  rw [sw_eq h2.valid] at h4 h5
  exact kept_dist (proj n) h2 h3 h5 h4

/-- **The kept parts converge to the constant of the side.** -/
theorem ae_kept_tends (hQ : PreliminaryCoupling p Q)
    {L : PalmSample → PlaneField} (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2)
    (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → SmallCarpet ⊤ (pt ⁻¹' W.loop.trace))
    (s : Side) (φ : PlaneTest) :
    ∀ᵐ x ∂wallCampbell Q, tsupport φ ⊆ points (sw s x.2) →
      Tendsto (fun j => cis ((L x - (proj (num s φ j x.2)).map (L x)) φ)) atTop
        (𝓝 (cis (x.2.datum s * mass φ))) := by
  have hsig : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  let ν := (wallCampbell Q).map Prod.snd
  let F : ℕ → PalmSample → ℝ≥0∞ := fun j x => ENNReal.ofReal
    (‖cis ((L x - (proj (num s φ j x.2)).map (L x)) φ) - cis (x.2.datum s * mass φ)‖ ^ 2)
  have hF : ∀ j, Measurable (F j) := fun j => by
    have h1 : Measurable fun q : ℕ × PalmSample => cis ((L q.2 - (proj q.1).map (L q.2)) φ) :=
      measurable_from_prod_countable_right fun n => (measurable_kept (proj n) φ).comp hm
    exact (((h1.comp (((measurable_num s φ j).comp measurable_snd).prodMk measurable_id)).sub
      (Lib.N27_1Fin.cis_cont.measurable.comp (((P202.measurable_datum s).comp
        measurable_snd).mul_const _))).norm.pow_const 2).ennreal_ofReal
  have hB : MeasurableSet {W : S10.Wall | tsupport φ ⊆ points (sw s W)} :=
    measurableSet_sub_sw s φ.hasCompactSupport.isCompact
  have hv := ae_counted_valid hQ
  have key : ∀ a : ℕ, ∀ᵐ x ∂wallCampbell Q, x.2 ∈ spanningSets ν a → tsupport φ ⊆ points (sw s x.2) →
      Tendsto (fun j => F j x) atTop (𝓝 0) := by
    intro a
    let C : Set S10.Wall := {W | tsupport φ ⊆ points (sw s W)} ∩ spanningSets ν a
    have hC : MeasurableSet C := hB.inter (measurableSet_spanningSets ν a)
    have hfin : wallCampbell Q (Prod.snd ⁻¹' C) < ∞ := by
      rw [← Measure.map_apply measurable_snd hC]
      exact (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν a)
    have hone : ∀ j, ∫⁻ x in Prod.snd ⁻¹' C, F j x ∂wallCampbell Q ≤
        ENNReal.ofReal ((1 / 2) ^ j) * wallCampbell Q (Prod.snd ⁻¹' C) := by
      intro j
      let Cn : ℕ → Set S10.Wall := fun n => C ∩ {W | Fine s φ j n W} ∩ {W | num s φ j W = n}
      have hCn : ∀ n, MeasurableSet (Cn n) := fun n =>
        (hC.inter (measurableSet_fine s φ j n)).inter (measurable_num s φ j (measurableSet_singleton n))
      have hdis : Pairwise (Function.onFun Disjoint fun n => (Prod.snd ⁻¹' Cn n : Set PalmSample)) :=
        fun n m hnm => disjoint_left.2 fun x hx hx' => hnm (hx.2.symm.trans hx'.2)
      have hcov : (Prod.snd ⁻¹' C : Set PalmSample) =ᵐ[wallCampbell Q] ⋃ n, Prod.snd ⁻¹' Cn n := by
        filter_upwards [hv] with x hx
        refine propext ⟨fun h => mem_iUnion.2 ⟨num s φ j x.2, ⟨h, ?_⟩, rfl⟩, fun h => ?_⟩
        · exact num_fine (exists_fine hx h.1 j)
        · obtain ⟨n, hn⟩ := mem_iUnion.1 h
          exact hn.1.1
      rw [setLIntegral_congr hcov, lintegral_iUnion (fun n => measurable_snd (hCn n)) hdis,
        measure_congr hcov, measure_iUnion hdis (fun n => measurable_snd (hCn n)), ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => ?_
      refine le_trans (le_of_eq ?_) (window_dist hQ hm he hs (hCn n)
        ((measure_mono (preimage_mono (inter_subset_left.trans inter_subset_left))).trans_lt hfin)
        (s := s) (φ := φ) (j := j) (n := n) fun W hW => ⟨hW.1.2, hW.1.1.1⟩)
      refine setLIntegral_congr_fun (measurable_snd (hCn n)) fun x hx => ?_
      show ENNReal.ofReal _ = _
      rw [show num s φ j x.2 = n from hx.2]
    have hsum : ∫⁻ x in Prod.snd ⁻¹' C, ∑' j, F j x ∂wallCampbell Q ≠ ∞ := by
      rw [lintegral_tsum fun j => (hF j).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hone)
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_ne_top ?_ hfin.ne
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    have h1 := ae_lt_top (Measurable.tsum hF) hsum
    rw [ae_restrict_iff' (measurable_snd hC)] at h1
    filter_upwards [h1] with x hx ha hφ
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hx ⟨hφ, ha⟩).ne
  filter_upwards [ae_all_iff.2 key] with x hx hφ
  obtain ⟨a, ha⟩ := mem_iUnion.1 (show x.2 ∈ ⋃ a, spanningSets ν a by
    rw [iUnion_spanningSets]; trivial)
  have h1 := hx a ha hφ
  have h2 : Tendsto (fun j => ‖cis ((L x - (proj (num s φ j x.2)).map (L x)) φ) -
      cis (x.2.datum s * mass φ)‖ ^ 2) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine h3.congr fun j => ?_
    show (ENNReal.ofReal _).toReal = _
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h4
  exact h4.congr fun j => Real.sqrt_sq (norm_nonneg _)

end CriticalFK.P1306
