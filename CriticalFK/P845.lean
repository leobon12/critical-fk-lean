import CriticalFK.P845Moment
import CriticalFK.P845Limit
import CriticalFK.P604Plan

/-! P845: the perimeter of the lateral field (`P604.Gap2`): positive and finite, convergent in probability as `γ → 2`, with a uniform moment. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P845
open MoT MoT.Anc MoT.S03F1 MoT.S03A5 CriticalFK.S49 CriticalFK.P603

variable {γ : ℝ}

/-- The critical length, in the angle. -/
def cL (G : PField) : Measure ℝ := S04.boundaryCritical (slab 0) Jc (slabF 2 G)

theorem nL_two (γ : ℝ) (G : PField) : S04.boundaryBelow γ Jc (slabF 2 G) = nL γ G := by
  unfold S04.boundaryBelow nL; rw [len_two]

theorem perim_below (hγ : γ ≠ 2) (G : PField) : perim γ G = ENNReal.ofReal (S04.boundaryScale γ) * nL γ G univ := by
  have mE : Measurable fun x : ℝ => Complex.exp (Complex.I * x) := (continuous_E.comp Complex.continuous_ofReal).measurable
  unfold perim circleLen S04.boundaryInitial
  rw [ite_eq_right hγ, Measure.smul_apply, Measure.map_apply mE MeasurableSet.univ, preimage_univ]
  rfl

theorem perim_crit (G : PField) : perim 2 G = ENNReal.ofReal (S04.boundaryScale 2) * cL G univ := by
  have mE : Measurable fun x : ℝ => Complex.exp (Complex.I * x) := (continuous_E.comp Complex.continuous_ofReal).measurable
  unfold perim circleLen S04.boundaryInitial
  rw [ite_eq_left rfl, Measure.smul_apply, Measure.map_apply mE MeasurableSet.univ, preimage_univ]
  rfl

theorem nL_compl (γ : ℝ) (h : PField) : nL γ h Jcᶜ = 0 := by rw [nL_apply, (ML_props γ h).1, mul_zero]

theorem univ_eq {μ : Measure ℝ} (h : μ Jcᶜ = 0) : μ univ = μ Jc := by
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  rw [← union_compl_self Jc]
  exact (measure_union_le _ _).trans (by rw [h, add_zero])

theorem scale_pos_below (hγ : γ ≠ 2) : 0 < S04.boundaryScale γ := by
  unfold S04.boundaryScale S04.boundaryScaleBelow
  rw [ite_eq_right hγ]
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

/-! ## Below 2 -/

theorem lat_fin (hγ : γ ∈ Ioo 0 2) : ∀ᵐ G ∂halfLat, nL γ G univ < ⊤ := by
  have mJ : MeasurableSet Jc := measurableSet_Ioo
  have h1 := lint_glue γ (F := fun μ => μ Jc) (Measure.measurable_coe mJ)
  rw [mean_free hγ Subset.rfl mJ] at h1
  have h2 : ∫⁻ G, ML γ G Jc ∂halfLat ≠ ⊤ := by rw [h1]; unfold Jc; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top ((Measure.measurable_coe mJ).comp (measurable_ML γ)) h2] with G hG
  rw [univ_eq (nL_compl γ G)]
  exact ENNReal.mul_lt_top (P93.gap_ne hγ.2).lt_top hG

theorem Jc_ne : Jc.Nonempty := ⟨0, by unfold Jc; exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩⟩

theorem lat_pos (hγ : γ ∈ Ioo 0 2) : ∀ᵐ G ∂halfLat, 0 < nL γ G univ := by
  filter_upwards [ae_of_ae_map (measurable_slabF γ).aemeasurable ((diffuse_support hγ).2 _ _ _ flat_J (LE_lat γ))] with G hG
  have h1 : 0 < nL γ G Jc := by
    rw [nL_apply]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (hG.2 Jc Subset.rfl ?_ ?_).ne' <;>
      first | exact isOpen_Ioo | exact Jc_ne
  exact h1.trans_le (measure_mono (subset_univ Jc))

theorem lat_prob (γ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (c : ℝ≥0∞) : halfLat {G | c ≤ nL γ G S} = freeP {h | c ≤ nL γ h S} := by
  have h1 := lint_glue γ (F := fun μ => (Ici c).indicator 1 ((ENNReal.ofReal (S04.gap γ))⁻¹ * μ S))
    ((measurable_one.indicator measurableSet_Ici).comp ((Measure.measurable_coe hS).const_mul _))
  have m : MeasurableSet {h : PField | c ≤ nL γ h S} := measurableSet_le measurable_const (meas_nL γ hS)
  rw [← lintegral_indicator_one m, ← lintegral_indicator_one m]
  exact h1

theorem lat_ends (hγ : γ ∈ Ioo 0 2) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2)) (c : ℝ≥0∞) :
    halfLat {G | 2 * c ≤ nL γ G (ends δ)} ≤ 2 * halfLat {G | c ≤ nL γ G (Icc (-(2 * δ)) (2 * δ))} := by
  have hp := Real.pi_gt_three
  have one : ∀ θ : ℝ, freeP {h | c ≤ nL γ h {y | y ∈ Jc ∧ |y - θ| ≤ 2 * δ}} ≤ freeP {h | c ≤ nL γ h (Icc (-(2 * δ)) (2 * δ))} := fun θ => by
    have mS : MeasurableSet {y | y ∈ Jc ∧ |y - θ| ≤ 2 * δ} :=
      measurableSet_Ioo.inter (measurableSet_le (measurable_id.sub_const θ).abs measurable_const)
    have m1 : MeasurableSet {h : PField | c ≤ nL γ h {y | y ∈ Jc ∧ |y - θ| ≤ 2 * δ}} := measurableSet_le measurable_const (meas_nL γ mS)
    have m2 : MeasurableSet {h : PField | c ≤ nL γ h (Icc (-(2 * δ)) (2 * δ))} := measurableSet_le measurable_const (meas_nL γ measurableSet_Icc)
    rw [← lintegral_indicator_one m1, ← lintegral_indicator_one m2]
    refine near_lint hγ θ (by linarith [hδ.2]) (F := (Ici c).indicator 1) (fun a b hab => ?_) (measurable_one.indicator measurableSet_Ici)
    by_cases ha : a ∈ Ici c
    · rw [indicator_of_mem ha, indicator_of_mem (show b ∈ Ici c from le_trans ha hab)]; rfl
    · rw [indicator_of_notMem ha]; exact bot_le
  rw [lat_prob γ (meas_ends δ), lat_prob γ measurableSet_Icc, two_mul (freeP _)]
  refine (measure_mono fun h hh => ?_).trans ((measure_union_le _ _).trans (add_le_add (one π) (one (-π))))
  have hh : 2 * c ≤ nL γ h (ends δ) := hh
  have hsub : ends δ ⊆ {y | y ∈ Jc ∧ |y - π| ≤ 2 * δ} ∪ {y | y ∈ Jc ∧ |y - -π| ≤ 2 * δ} := fun y hy => by
    by_cases h1 : -π + δ + δ ≤ y
    · have h2 : π - δ - δ < y := not_le.1 fun h2 => hy.2 ⟨h1, h2⟩
      exact Or.inl ⟨hy.1, abs_le.2 ⟨by linarith, by linarith [hy.1.2, hδ.1]⟩⟩
    · exact Or.inr ⟨hy.1, abs_le.2 ⟨by linarith [hy.1.1, hδ.1], by linarith⟩⟩
  have h3 := hh.trans ((measure_mono hsub).trans (measure_union_le _ _))
  by_contra hn
  have h4 := not_or.1 hn
  have a1 : nL γ h {y | y ∈ Jc ∧ |y - π| ≤ 2 * δ} < c := not_le.1 h4.1
  have a2 : nL γ h {y | y ∈ Jc ∧ |y - -π| ≤ 2 * δ} < c := not_le.1 h4.2
  have := ENNReal.add_lt_add a1 a2
  rw [← two_mul] at this
  exact absurd (h3.trans_lt this) (lt_irrefl _)

theorem lat_moment (hC : S04.U4_2_local_chaos) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ γ₀ ∈ Ico (0 : ℝ) 2 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∫⁻ G, nL γ G univ ^ q ∂halfLat ≤ C := by
  obtain ⟨q, γ₀, hq, hq1, hγ₀, C, hCt, hb⟩ := free_moment hC
  refine ⟨q, γ₀, hq, hq1, hγ₀, C, hCt, fun γ hγ => ?_⟩
  simp only [fun G => univ_eq (nL_compl γ G)]
  refine le_trans (le_of_eq ?_) (hb γ hγ)
  exact lint_glue γ (F := fun μ => ((ENNReal.ofReal (S04.gap γ))⁻¹ * μ Jc) ^ q)
    (((Measure.measurable_coe measurableSet_Ioo).const_mul _).pow_const q)

/-! ## At 2 -/

theorem meas_cL (hC : S04.U4_2_local_chaos) : Measurable cL := (P93.critical_spec hC flat_J).1.comp (measurable_slabF 2)

theorem cL_off (hC : S04.U4_2_local_chaos) : ∀ᵐ G ∂halfLat, cL G Jcᶜ = 0 := by
  have hP : IsProbabilityMeasure (halfLat.map (slabF 2)) := (Measure.isProbabilityMeasure_map_iff (measurable_slabF 2).aemeasurable).2 inferInstance
  exact (ae_of_ae_map (measurable_slabF 2).aemeasurable ((P93.critical_spec hC flat_J).2 _ hP (LE_lat 2)).1).mono fun G h => h.1

theorem cL_good (hC : S04.U4_2_local_chaos) : ∀ᵐ G ∂halfLat, cL G {0} = 0 ∧ 0 < cL G Jc := by
  have hP : IsProbabilityMeasure (halfLat.map (slabF 2)) := (Measure.isProbabilityMeasure_map_iff (measurable_slabF 2).aemeasurable).2 inferInstance
  exact (ae_of_ae_map (measurable_slabF 2).aemeasurable ((hC.1 _ _ flat_J).2 _ hP (LE_lat 2))).mono fun G h =>
    ⟨h.1 0, h.2 Jc isOpen_Ioo Jc_ne Subset.rfl⟩

theorem cL_fin (hC : S04.U4_2_local_chaos) : ∀ᵐ G ∂halfLat, cL G Jc < ⊤ := by
  obtain ⟨q, γ₀, hq, -, hγ₀, C, hCt, hb⟩ := lat_moment hC
  let K : ℕ → Set ℝ := fun n => Icc (-π + dl n + dl n) (π - dl n - dl n)
  have hp := Real.pi_gt_three
  have h1 : ∀ n, ∫⁻ G, cL G (K n) ^ q ∂halfLat ≤ C := fun n => by
    have d0 := dl_pos n
    have d1 := dl_le n
    refine P93.critical_pos (U := slab 0) (I := Jc) (H := slabF 2) hC flat_J (measurable_slabF 2).aemeasurable (LE_lat 2) d0
      (by linarith) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) hγ₀.2 hq.le fun γ hγ => ?_
    refine (lintegral_mono fun G => ENNReal.rpow_le_rpow ?_ hq.le).trans (hb γ hγ)
    rw [nL_two]; exact measure_mono (subset_univ _)
  have hK : ⋃ n, K n = Jc := by
    refine Subset.antisymm (iUnion_subset fun n x hx => ⟨by linarith [hx.1, dl_pos n], by linarith [hx.2, dl_pos n]⟩) fun x hx => ?_
    have h4 : 0 < min (x + π) (π - x) / 2 := half_pos (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
    obtain ⟨n, hn⟩ := (dl_lim.eventually (gt_mem_nhds h4)).exists
    have h5 := min_le_left (x + π) (π - x)
    have h6 := min_le_right (x + π) (π - x)
    exact mem_iUnion.2 ⟨n, by linarith, by linarith⟩
  have mK : Monotone K := fun m n h x hx => ⟨by linarith [hx.1, dl_anti h], by linarith [hx.2, dl_anti h]⟩
  have ml : ∀ n, Measurable fun G => cL G (K n) ^ q := fun n => ((Measure.measurable_coe measurableSet_Icc).comp (meas_cL hC)).pow_const q
  have h2 : ∀ G, liminf (fun n => cL G (K n) ^ q) atTop = cL G Jc ^ q := fun G => by
    have h3 := tendsto_measure_iUnion_atTop (μ := cL G) mK
    rw [hK] at h3
    exact (((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp h3).liminf_eq
  have h3 : ∫⁻ G, cL G Jc ^ q ∂halfLat ≤ C := by
    simp only [← h2]
    exact (lintegral_liminf_le ml).trans (liminf_le_of_frequently_le' (Frequently.of_forall h1))
  have mJ : Measurable fun G => cL G Jc ^ q := ((Measure.measurable_coe measurableSet_Ioo).comp (meas_cL hC)).pow_const q
  filter_upwards [ae_lt_top mJ (h3.trans_lt hCt).ne] with G hG
  exact (ENNReal.rpow_lt_top_iff_of_pos hq).1 hG

/-! ## The limit -/

theorem lat_limit (hC : S04.U4_2_local_chaos) :
    TendstoInMeasure halfLat (fun γ G => (nL γ G univ).toReal) (𝓝[<] (2 : ℝ)) fun G => (cL G univ).toReal := by
  refine lim_total (ν := nL) (ν₂ := cL) (fun γ hγ => (lat_fin hγ).mono fun G h => ⟨h, nL_compl γ G⟩) (meas_cL hC).aemeasurable ?_
    (fun a b δ h0 h hab => ?_) fun γ hγ δ hδ c => lat_ends hγ hδ c
  · filter_upwards [cL_off hC, cL_good hC, cL_fin hC] with G h1 h2 h3
    exact ⟨by rw [univ_eq h1]; exact h3, h1, h2.1⟩
  · have := P93.tst_tendsto (U := slab 0) (I := Jc) (H := slabF 2) hC flat_J (measurable_slabF 2).aemeasurable (LE_lat 2) h0 h hab
    simp only [nL_two] at this
    exact this

theorem Gap2_of : P604.Gap2 := by
  intro hC hU
  have sub : ∀ {γ}, S04.Subcritical γ → γ ∈ Ioo (0 : ℝ) 2 := fun h => ⟨(Real.sqrt_nonneg _).trans_lt h.1, h.2⟩
  have b2 : S04.boundaryScale 2 = S04.boundaryScaleCritical := ite_eq_left rfl
  have bp : 0 < S04.boundaryScale 2 := b2 ▸ hU.1
  have near : ∀ᶠ γ in 𝓝[<] (2 : ℝ), γ < 2 := self_mem_nhdsWithin
  have bl : Tendsto S04.boundaryScale (𝓝[<] (2 : ℝ)) (𝓝 (S04.boundaryScale 2)) := by
    rw [b2]
    exact hU.2.1.congr' (near.mono fun γ h => (ite_eq_right (ne_of_lt h)).symm)
  have pos : ∀ {b : ℝ} {x : ℝ≥0∞}, 0 < b → 0 < x → x < ⊤ → 0 < ENNReal.ofReal b * x ∧ ENNReal.ofReal b * x < ⊤ := fun hb h1 h2 =>
    ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 hb).ne' h1.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩
  refine ⟨fun γ hγ => ?_, ?_, ?_⟩
  · rcases hγ with hγ | rfl
    · have h := sub hγ
      simp only [perim_below h.2.ne]
      exact ⟨((meas_nL γ MeasurableSet.univ).const_mul _).aemeasurable, by
        filter_upwards [lat_fin h, lat_pos h] with G h1 h2 using pos (scale_pos_below h.2.ne) h2 h1⟩
    · simp only [perim_crit]
      exact ⟨(((Measure.measurable_coe MeasurableSet.univ).comp (meas_cL hC)).const_mul _).aemeasurable, by
        filter_upwards [cL_off hC, cL_good hC, cL_fin hC] with G h1 h2 h3
        rw [univ_eq h1]; exact pos bp h2.2 h3⟩
  · have h1 := P53.tendstoInMeasure_binop (P := halfLat) (f := fun γ _ => S04.boundaryScale γ) (F := fun _ => S04.boundaryScale 2)
      (fun _ => aemeasurable_const) (fun γ => (meas_nL γ MeasurableSet.univ).ennreal_toReal.aemeasurable)
      (P53.tendstoInMeasure_of_ae (fun _ => aemeasurable_const) (ae_of_all _ fun _ => bl)) (lat_limit hC) continuous_mul
    refine h1.congr' (near.mono fun γ hγ => ae_of_all _ fun G => ?_) (ae_of_all _ fun G => ?_)
    · show _ = (perim γ G).toReal
      rw [perim_below (ne_of_lt hγ), ENNReal.toReal_mul, ENNReal.toReal_ofReal (scale_pos_below (ne_of_lt hγ)).le]
    · show _ = (perim 2 G).toReal
      rw [perim_crit, ENNReal.toReal_mul, ENNReal.toReal_ofReal bp.le]
  · obtain ⟨q, γ₀, hq, -, hγ₀, C, hCt, hb⟩ := lat_moment hC
    refine ⟨q, hq, ENNReal.ofReal (S04.boundaryScale 2 + 1) ^ q * C,
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top) hCt, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hγ₀.2, bl.eventually (ge_mem_nhds (lt_add_one _))] with γ hγ hs
    calc ∫⁻ G, perim γ G ^ q ∂halfLat ≤ ∫⁻ G, ENNReal.ofReal (S04.boundaryScale 2 + 1) ^ q * nL γ G univ ^ q ∂halfLat := by
          refine lintegral_mono fun G => ?_
          rw [perim_below hγ.2.ne, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          exact ENNReal.rpow_le_rpow (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs) _) hq.le
      _ = ENNReal.ofReal (S04.boundaryScale 2 + 1) ^ q * ∫⁻ G, nL γ G univ ^ q ∂halfLat :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul_right (hb γ hγ) _

end CriticalFK.P845

#check (CriticalFK.P845.Gap2_of : CriticalFK.P604.Gap2)
#print axioms CriticalFK.P845.Gap2_of
