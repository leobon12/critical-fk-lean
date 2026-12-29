import CriticalFK.P660Length

/-! P660: the perimeters of the mixed pair are coupled to the limit length. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open S48 S03

/-- Both perimeters are near `s P`, comparable and large. -/
def Close (ε : ℝ) (K : ℕ) (P : ℝ) (p : ℕ × ℕ) (s : ℝ) : Prop :=
  |(p.1 : ℝ) / P - s| < ε ∧ |(p.2 : ℝ) / P - s| < ε ∧ K ≤ p.1 ∧ K ≤ p.2 ∧ (1 / 2 : ℝ) * p.1 ≤ p.2 ∧ (p.2 : ℝ) ≤ 2 * p.1

theorem measurable_close (ε : ℝ) (K : ℕ) (P : ℝ) : MeasurableSet {z : (ℕ × ℕ) × ℝ | ¬ Close ε K P z.1 z.2} := by
  have h : {z : (ℕ × ℕ) × ℝ | ¬ Close ε K P z.1 z.2} = ⋃ p : ℕ × ℕ, ({p} : Set (ℕ × ℕ)) ×ˢ {s : ℝ | ¬ Close ε K P p s} := by
    ext ⟨p, s⟩; simp
  rw [h]
  refine .iUnion fun p => (measurableSet_singleton p).prod (MeasurableSet.compl ?_)
  have h1 : ∀ x : ℝ, MeasurableSet {s : ℝ | |x - s| < ε} := fun x => measurableSet_lt (by fun_prop) measurable_const
  exact (h1 _).inter ((h1 _).inter (MeasurableSet.const _))

section limits
variable {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {s : ℝ} (hs : 0 < s)
include hP hs

theorem perim_ratio : Tendsto (fun j => (perim (P j) s : ℝ) / P j) atTop (𝓝 s) :=
  (tendsto_nat_ceil_mul_div_atTop hs.le).comp hP

theorem perim_large : Tendsto (fun j => perim (P j) s) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (hP.const_mul_atTop hs)

theorem weight_tendsto : Tendsto (fun j => weightAt (P j) (perim (P j) s)) atTop (𝓝 (smooth s)) := by
  have h := perim_ratio hP hs
  have h1 := Real.continuous_exp.continuousAt.tendsto.comp (h.neg.sub (h.inv₀ hs.ne'))
  rw [← one_div] at h1
  refine h1.congr fun j => ?_
  simp only [Function.comp, weightAt, inv_div]

theorem close_eventually {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∀ᶠ j in atTop, ∀ l, centralWindow (perim (P j) s) l → Close ε K (P j) (perim (P j) s, l) s := by
  have h := perim_ratio hP hs
  have hd : Tendsto (fun j => ((perim (P j) s : ℝ) / P j) * (perim (P j) s : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    have := h.mul ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp (tendsto_natCast_atTop_atTop.comp (perim_large hP hs)))
    rw [mul_zero] at this
    exact this
  set u := min (ε / 2) (s / 8) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ ε / 2 := min_le_left _ _
  have hu2 : u ≤ s / 8 := min_le_right _ _
  filter_upwards [Metric.tendsto_nhds.1 h u hu0, hd.eventually (gt_mem_nhds hu0), hP.eventually_gt_atTop 0,
    (hP.const_mul_atTop (half_pos hs)).eventually_ge_atTop (K : ℝ), (perim_large hP hs).eventually_gt_atTop 0] with j h1 h2 h3 h4 h5 l hl
  set k := perim (P j) s with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h5
  have e1 : ((k : ℝ) / P j) * (k : ℝ) ^ (-(1 / 4) : ℝ) = (k : ℝ) ^ (3 / 4 : ℝ) / P j := by
    rw [show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, Real.rpow_add hk0, Real.rpow_one]; ring
  rw [e1] at h2
  have h6 : |(l : ℝ) / P j - k / P j| < u := by
    rw [← sub_div, abs_div, abs_of_pos h3]
    exact (div_le_div_of_nonneg_right hl h3.le).trans_lt h2
  rw [Real.dist_eq] at h1
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h6
  have back : ∀ {x y : ℝ}, x / P j ≤ y / P j → x ≤ y := fun h => (div_le_div_iff_of_pos_right h3).1 h
  have e2 : s / 2 = (s / 2 * P j) / P j := by field_simp
  refine ⟨h1.trans_le (hu1.trans (by linarith)), abs_lt.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩, ?_, ?_, ?_, ?_⟩
  · have : s / 2 * P j ≤ k := back (by rw [← e2]; linarith)
    exact_mod_cast h4.trans this
  · have : s / 2 * P j ≤ l := back (by rw [← e2]; linarith)
    exact_mod_cast h4.trans this
  · exact back (by rw [mul_div_assoc]; linarith)
  · exact back (by rw [mul_div_assoc]; linarith)
end limits

theorem smooth_le {s : ℝ} (hs : 0 < s) : smooth s ≤ Real.exp (-s) := by
  unfold smooth
  exact Real.exp_le_exp.2 (by have : 0 < 1 / s := by positivity
                              linarith)

theorem weight_le {P s : ℝ} (hP : 0 < P) : weightAt P (perim P s) ≤ Real.exp (-s) := by
  unfold weightAt
  refine Real.exp_le_exp.2 ?_
  have h1 : s ≤ (perim P s : ℝ) / P := by rw [le_div_iff₀ hP]; exact Nat.le_ceil _
  have h2 : 0 ≤ P / (perim P s : ℝ) := by positivity
  linarith

theorem exp_finite : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) ≠ ⊤ := by
  have h := exp_neg_integrableOn_Ioi 0 one_pos
  simp only [neg_mul, one_mul] at h
  exact (Integrable.lintegral_lt_top h).ne

/-- Distance of the densities. -/
def gap (P : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi 0, ENNReal.ofReal |weightAt P (perim P s) - smooth s|
def lostFar (P : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi 0, ENNReal.ofReal (smooth s) * far (perim P s)
def badSet (ε : ℝ) (K : ℕ) (P : ℝ) : Set ℝ := {s | ∃ l, centralWindow (perim P s) l ∧ ¬ Close ε K P (perim P s, l) s}
def lostBad (ε : ℝ) (K : ℕ) (P : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi 0, (badSet ε K P).indicator (fun s => ENNReal.ofReal (smooth s)) s

theorem measurable_weight (P : ℝ) : Measurable fun s => weightAt P (perim P s) :=
  (Measurable.of_discrete (f := weightAt P)).comp (measurable_perim P)

theorem measurable_gap (P : ℝ) : Measurable fun s => ENNReal.ofReal |weightAt P (perim P s) - smooth s| := by
  have := (measurable_weight P).sub measurable_smooth
  exact (measurable_norm.comp this).ennreal_ofReal

theorem measurable_badSet (ε : ℝ) (K : ℕ) (P : ℝ) : MeasurableSet (badSet ε K P) := by
  have : badSet ε K P = ⋃ l, {s | centralWindow (perim P s) l} ∩ (fun s => ((perim P s, l), s)) ⁻¹' {z | ¬ Close ε K P z.1 z.2} := by
    ext s; simp [badSet]
  rw [this]
  refine .iUnion fun l => MeasurableSet.inter ?_ ?_
  · exact measurable_perim P (t := {k | centralWindow k l}) trivial
  · exact (((measurable_perim P).prodMk measurable_const).prodMk measurable_id) (measurable_close ε K P)

section limits
variable {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
include hP

theorem gap_tendsto : Tendsto (fun j => gap (P j)) atTop (𝓝 0) := by
  have hz : ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) = 0 := lintegral_zero
  rw [← hz]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun s => ENNReal.ofReal (Real.exp (-s)))
    (Eventually.of_forall fun j => measurable_gap (P j)) ?_ exp_finite ?_
  · filter_upwards [hP.eventually_gt_atTop 0] with j hj
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ENNReal.ofReal_le_ofReal ?_)
    have h1 := weight_le (s := s) hj
    have h2 := smooth_le hs
    have h3 : 0 < weightAt (P j) (perim (P j) s) := Real.exp_pos _
    exact abs_le.2 ⟨by linarith, by linarith [smooth_pos s]⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have h1 := ((weight_tendsto hP hs).sub_const (smooth s)).abs
    rw [sub_self, abs_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1

theorem lostFar_tendsto : Tendsto (fun j => lostFar (P j)) atTop (𝓝 0) := by
  have hz : ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) = 0 := lintegral_zero
  rw [← hz]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun s => ENNReal.ofReal (Real.exp (-s)) * 2)
    (Eventually.of_forall fun j => measurable_smooth.ennreal_ofReal.mul ((Measurable.of_discrete (f := far)).comp (measurable_perim (P j)))) ?_ ?_ ?_
  · refine Eventually.of_forall fun j => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (smooth_le hs)) (far_le _)
  · rw [lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_ne_top exp_finite (by simp)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (smooth s)) (far_tendsto.comp (perim_large hP hs)) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    exact h1

theorem lostBad_tendsto {ε : ℝ} (hε : 0 < ε) (K : ℕ) : Tendsto (fun j => lostBad ε K (P j)) atTop (𝓝 0) := by
  have hz : ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) = 0 := lintegral_zero
  rw [← hz]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun s => ENNReal.ofReal (Real.exp (-s)))
    (Eventually.of_forall fun j => measurable_smooth.ennreal_ofReal.indicator (measurable_badSet ε K (P j))) ?_ exp_finite ?_
  · refine Eventually.of_forall fun j => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    exact (indicator_le_self _ _ s).trans (ENNReal.ofReal_le_ofReal (smooth_le hs))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [close_eventually hP hs hε K] with j hj
    rw [indicator_of_notMem]
    rintro ⟨l, h1, h2⟩
    exact h2 (hj l h1)
end limits

theorem fin_le (P : ℝ) (q : ℝ × ℕ) : finDens P q ≤ min (finDens P q) (limDens P q) +
    ENNReal.ofReal |weightAt P (perim P q.1) - smooth q.1| * rk (perim P q.1) q.2 := by
  rcases le_total (finDens P q) (limDens P q) with h | h
  · rw [min_eq_left h]; exact le_self_add
  · rw [min_eq_right h]
    unfold finDens limDens
    split_ifs
    · rw [← add_mul, ← ENNReal.ofReal_add (smooth_pos _).le (abs_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (weightAt P (perim P q.1) - smooth q.1)])) _
    · exact zero_le

theorem lim_le (P : ℝ) (q : ℝ × ℕ) : limDens P q ≤ min (finDens P q) (limDens P q) +
    (ENNReal.ofReal |weightAt P (perim P q.1) - smooth q.1| * rk (perim P q.1) q.2 +
      ENNReal.ofReal (smooth q.1) * (if ¬ centralWindow (perim P q.1) q.2 then rk (perim P q.1) q.2 else 0)) := by
  rcases le_total (limDens P q) (finDens P q) with h | h
  · rw [min_eq_right h]; exact le_self_add
  · rw [min_eq_left h]
    unfold finDens limDens
    by_cases hc : centralWindow (perim P q.1) q.2
    · rw [ite_eq_left hc, ite_eq_right (not_not.2 hc), mul_zero, add_zero, ← add_mul, ← ENNReal.ofReal_add (show 0 ≤ weightAt P (perim P q.1) from (Real.exp_pos _).le) (abs_nonneg _)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (weightAt P (perim P q.1) - smooth q.1)])) _
    · rw [ite_eq_right hc, ite_eq_left hc, zero_add]; exact le_add_self

theorem bad_le {ε : ℝ} {K : ℕ} {P : ℝ} {q : ℝ × ℕ} (h : ¬ Close ε K P (perim P q.1, q.2) q.1) :
    min (finDens P q) (limDens P q) ≤ (badSet ε K P).indicator (fun s => ENNReal.ofReal (smooth s)) q.1 * rk (perim P q.1) q.2 := by
  by_cases hc : centralWindow (perim P q.1) q.2
  · rw [indicator_of_mem (show q.1 ∈ badSet ε K P from ⟨_, hc, h⟩)]; exact min_le_right _ _
  · refine (min_le_left _ _).trans ?_
    unfold finDens; rw [ite_eq_right hc]; exact zero_le

/-- **The lengths are coupled.** -/
theorem length_coupled {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∀ᶠ j in atTop, P191.CoupledUpTo ε (S09.normalizedFinite (indexLaw (P j))) mixedLength (Close ε K (P j)) := by
  set M : ℝ≥0∞ := 2 * ∫⁻ s in Ioi 0, ENNReal.ofReal (smooth s) with hM
  have hsm := measurable_smooth.ennreal_ofReal
  have hM0 : M ≠ 0 := by
    refine mul_ne_zero two_ne_zero fun h => ?_
    rw [lintegral_eq_zero_iff hsm, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at h
    have h1 : (volume : Measure ℝ) (Ioi 0) = 0 := by
      have h2 : Ioi (0 : ℝ) ⊆ {s | ¬ (s ∈ Ioi (0 : ℝ) → ENNReal.ofReal (smooth s) = (0 : ℝ → ℝ≥0∞) s)} := fun s hs hc =>
        absurd (hc hs) (by simpa using smooth_pos s)
      exact measure_mono_null h2 (ae_iff.1 h)
    rw [Real.volume_Ioi] at h1; exact ENNReal.top_ne_zero h1
  have hMt : M ≠ ⊤ := by
    refine ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top exp_finite ?_)
    exact setLIntegral_mono' measurableSet_Ioi fun s hs => ENNReal.ofReal_le_ofReal (smooth_le hs)
  set e : ℕ → ℝ≥0∞ := fun j => 2 * gap (P j) + lostFar (P j) + 2 * lostBad ε K (P j) with he
  have het : Tendsto e atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := 2) (gap_tendsto hP) (Or.inr (by simp))
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (lostBad_tendsto hP hε K) (Or.inr (by simp))
    have h3 := (h1.add (lostFar_tendsto hP)).add h2
    simpa using h3
  have ht : 0 < min M (ENNReal.ofReal ε * M / 2) :=
    lt_min (pos_iff_ne_zero.2 hM0) (ENNReal.div_pos (mul_ne_zero (by simpa using hε) hM0) (by simp))
  filter_upwards [het.eventually (gt_mem_nhds ht), hP.eventually_gt_atTop 0] with j h1 hPj
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
  have mF : Measurable fun q : ℝ × ℕ => ((perim (P j) q.1, q.2), q.1) :=
    (((measurable_perim (P j)).comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst
  have ma := measurable_finDens (P j)
  have mb := measurable_limDens (P j)
  have mm : Measurable fun q => min (finDens (P j) q) (limDens (P j) q) := ma.min mb
  have mg : Measurable fun q : ℝ × ℕ => ENNReal.ofReal |weightAt (P j) (perim (P j) q.1) - smooth q.1| * rk (perim (P j) q.1) q.2 :=
    ((measurable_gap (P j)).comp measurable_fst).mul (measurable_index (P j) rk)
  set R := (Lam.withDensity fun q => min (finDens (P j) q) (limDens (P j) q)).map fun q => ((perim (P j) q.1, q.2), q.1) with hR
  have hRu : R univ = ∫⁻ q, min (finDens (P j) q) (limDens (P j) q) ∂Lam := by
    rw [hR, Measure.map_apply mF .univ, preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ]
  have hbu : ((Lam.withDensity (limDens (P j))).map Prod.fst) univ = M := by
    rw [limit_eq, Measure.smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul]
  have hau : indexLaw (P j) univ = ∫⁻ q, finDens (P j) q ∂Lam := by
    rw [← index_eq hPj, Measure.map_apply mF.fst .univ, preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ]
  have r1 : R.map Prod.fst ≤ indexLaw (P j) := by
    rw [← index_eq hPj, hR, Measure.map_map measurable_fst mF]
    exact Measure.map_mono (withDensity_mono (Eventually.of_forall fun q => min_le_left _ _)) mF.fst
  have r2 : R.map Prod.snd ≤ (Lam.withDensity (limDens (P j))).map Prod.fst := by
    rw [hR, Measure.map_map measurable_snd mF]
    exact Measure.map_mono (withDensity_mono (Eventually.of_forall fun q => min_le_right _ _)) measurable_fst
  have r4 : indexLaw (P j) univ ≤ R univ + e j := by
    rw [hau, hRu]
    refine (lintegral_mono (fin_le (P j))).trans ?_
    rw [lintegral_add_left mm, lam_kernel (P j) (measurable_gap (P j))]
    refine add_le_add le_rfl ?_
    rw [he]; dsimp only; rw [add_assoc]; exact le_self_add
  have r5 : ((Lam.withDensity (limDens (P j))).map Prod.fst) univ ≤ R univ + e j := by
    have : ((Lam.withDensity (limDens (P j))).map Prod.fst) univ = ∫⁻ q, limDens (P j) q ∂Lam := by
      rw [Measure.map_apply measurable_fst .univ, preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ]
    rw [this, hRu]
    refine (lintegral_mono (lim_le (P j))).trans ?_
    rw [lintegral_add_left mm, lintegral_add_left mg, lam_kernel (P j) (measurable_gap (P j)), lam_far (P j) hsm]
    exact add_le_add le_rfl le_self_add
  have r3 : R {z | ¬ Close ε K (P j) z.1 z.2} ≤ e j := by
    have hS := measurable_close ε K (P j)
    rw [hR, Measure.map_apply mF hS, withDensity_apply _ (mF hS)]
    refine (setLIntegral_mono' (mF hS) fun q hq => bad_le hq).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lam_kernel (P j) (hsm.indicator (measurable_badSet ε K (P j)))]
    exact le_add_self
  rw [← mixedLength_eq (P j)]
  refine P494.coupled_normalized r1 r2 ?_ (by rw [hbu]; exact hMt) (fun h0 => ?_) (by rw [hbu]; exact hM0) r3 r4 r5 ?_
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, (h1.trans_le le_top).ne⟩) r4
    refine ne_top_of_le_ne_top hMt ?_
    rw [← hbu, ← P494.map_mass (f := Prod.snd) measurable_snd]; exact r2 univ
  · have h3 : R univ = 0 := by
      rw [← P494.map_mass (f := Prod.fst) measurable_fst]
      exact le_antisymm ((r1 univ).trans h0.le) zero_le
    rw [h3, zero_add, hbu] at r5
    exact absurd h1 (not_lt.2 r5)
  · rw [hbu]
    have := mul_le_mul_right h2.le 2
    rwa [ENNReal.mul_div_cancel (by simp) (by simp)] at this

end CriticalFK.P660
#print axioms CriticalFK.P660.length_coupled
