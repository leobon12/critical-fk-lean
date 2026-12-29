import CriticalFK.P587Bins
import CriticalFK.P587Extraction

/-! (11.6), p.200: too large bins are rare under the original law times counting measure. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P587
open CriticalFK.I01 CriticalFK.S21

variable {d : ℕ} {f : AddressFrame d}

theorem probes_card (f : AddressFrame d) (hK : 0 < f.stride) :
    f.probes.card ≤ f.scales.J / f.stride + 1 := by
  have h : f.probes.card ≤ (Finset.range (f.scales.J / f.stride + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun i => i / f.stride) (fun i hi => ?_) ?_
    · have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.lt_succ_iff.1 h1))))
    · intro a ha b hb hab
      have h1 := (Finset.mem_filter.1 ha).2.2.2
      have h2 := (Finset.mem_filter.1 hb).2.2.2
      have h3 := Nat.div_add_mod a f.stride
      have h4 := Nat.div_add_mod b f.stride
      simp only at hab
      rw [h1, hab] at h3; rw [h2] at h4
      exact h3.symm.trans h4
  simpa using h

/-- The links of a proper table sit at the probes. -/
theorem links_le {w : TagTable d f.scales.J} (hp : f.Proper w) (hK : 0 < f.stride) :
    w.links ≤ d * (f.scales.J / f.stride + 1) := by
  have h1 : w.linkSet.card ≤ (f.probes ×ˢ (Finset.univ : Finset (Fin d))).card := by
    refine Finset.card_le_card_of_injOn (fun z => (z.1.val,z.2)) (fun z hz => ?_) ?_
    · obtain ⟨u,v,h⟩ := (Finset.mem_filter.1 hz).2
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_,Finset.mem_univ _⟩)
      by_contra hc
      rw [hp.1 _ _ hc] at h; simp at h
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Fin.ext hab.1) hab.2
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
  calc w.links ≤ f.probes.card * d := h1
    _ ≤ (f.scales.J / f.stride + 1) * d := Nat.mul_le_mul_right _ (probes_card f hK)
    _ = _ := Nat.mul_comm _ _

/-- The overflow event of one frame costs at most the sum of the raw masses of its codes. -/
theorem overflow_union (h2 : HelperProbability) (f : AddressFrame d) (p : ℕ) (C₁ : ℝ≥0∞)
    (hH : f.horizon = F14.segmentBudget p)
    (hdom : (finiteBalancedLaw p).map (fun z => fun i : Fin (F14.segmentBudget p) =>
      z.increment i) ≤ C₁ • S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p)) :
    ((helperLaw d p).prod Measure.count) f.overflowEvent ≤
      ∑ w ∈ Finset.univ.filter f.Proper, C₁ * ∑ c ∈ Finset.univ.filter (f.Keep w),
        S08.rawWordLaw S03.cStar S03.f S03.gTilde f.horizon
          {x | f.budget w c < f.codeBins w c (rawPath x)} := by
  haveI := (h2 d p).1
  have hsub : f.overflowEvent ⊆ ⋃ w ∈ Finset.univ.filter f.Proper,
      ⋃ c ∈ Finset.univ.filter (f.Keep w),
        {x : HelperSample | f.budget w c < f.codeBins w c (labelPath x.main)} ×ˢ
          {f.baseTime w c} := by
    rintro x ⟨w,hw,c,hc,hb,ho⟩
    simp only [mem_iUnion]
    exact ⟨w,Finset.mem_filter.2 ⟨Finset.mem_univ _,hw⟩,c,Finset.mem_filter.2
      ⟨Finset.mem_univ _,hc⟩,ho,hb.symm⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun w _ => ?_))
  rw [Finset.mul_sum]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [Measure.prod_prod, Measure.count_singleton, mul_one]
  have h3 : helperLaw d p {x | f.budget w c < f.codeBins w c (labelPath x.main)} =
      finiteBalancedLaw p {z | f.budget w c < f.codeBins w c (labelPath z)} := by
    rw [← (h2 d p).2, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    rfl
  rw [h3]
  have h4 := hdom {x : Fin (F14.segmentBudget p) → S08.RawMove | f.budget w c <
    f.codeBins w c (rawPath x)}
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, Measure.smul_apply,
    smul_eq_mul] at h4
  have h5 : {z | f.budget w c < f.codeBins w c (labelPath z)} =
      (fun z : FiniteBalancedSample => fun i : Fin (F14.segmentBudget p) => z.increment i) ⁻¹'
        {x | f.budget w c < f.codeBins w c (rawPath x)} := by
    ext z
    simp only [mem_setOf_eq, mem_preimage]
    rw [codeBins_label]
    unfold prefixWord
    rw [hH]
  rw [h5]
  refine h4.trans (le_of_eq ?_)
  rw [hH]

theorem table_count (d J : ℕ) {c : ℝ} (hJ : ((J:ℝ)+1) ≤ c) :
    (Fintype.card (TagTable d J) : ℝ) ≤
      Real.exp (c * (d * Real.log (Fintype.card (WitnessTag d)))) := by
  have h0 : 0 < Fintype.card (WitnessTag d) := Fintype.card_pos_iff.2 ⟨.failed⟩
  have h1 : (1:ℝ) ≤ Fintype.card (WitnessTag d) := by exact_mod_cast h0
  have h2 : 0 ≤ Real.log (Fintype.card (WitnessTag d)) := Real.log_nonneg h1
  have h3 : Fintype.card (TagTable d J) = (Fintype.card (WitnessTag d)^d)^(J+1) := by
    simp [TagTable, Fintype.card_fun]
  rw [h3]
  push_cast
  rw [← pow_mul, ← Real.exp_log (pow_pos (by linarith : (0:ℝ) < Fintype.card (WitnessTag d)) _),
    Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  push_cast
  have : 0 ≤ (d:ℝ) * Real.log (Fintype.card (WitnessTag d)) := by positivity
  nlinarith

theorem BinOverflow_actual_of (h1 : CriticalFK.I01.MainRawDomination)
    (h2 : CriticalFK.I01.HelperProbability) (h3 : CriticalFK.I01.AddressScaleBounds) :
    CriticalFK.I01.BinOverflow_actual := by
  intro ξ e B Cb aPlus bMinus _ he _ _ _ _ d hd
  refine ⟨64,le_rfl,fun R hR A₀ => ?_⟩
  intro tolerance base slope htol h s K η α hs hK _ _
  set c := failureScales ξ e B Cb aPlus bMinus d R with hc
  obtain ⟨p₀,C₁,hC₁,hdom⟩ := h1
  obtain ⟨a,b,ha,hb,hbd⟩ := h3 c s hs R (by omega)
  have hb1 : 1 < e.b := he.2.2.2.2.2.2.2.1.trans he.2.2.2.2.2.2.2.2.1
  set cT : ℝ := (e.b+1) * (d * Real.log (Fintype.card (WitnessTag d))) with hcT
  have hcT0 : 0 ≤ cT := by
    have h0 : 0 < Fintype.card (WitnessTag d) := Fintype.card_pos_iff.2 ⟨.failed⟩
    have : 0 ≤ Real.log (Fintype.card (WitnessTag d)) := Real.log_nonneg (by exact_mod_cast h0)
    have : 0 ≤ e.b+1 := by linarith
    positivity
  obtain ⟨δ,t₀,hδ,-,H⟩ := table_overflow (d := d) (R := R) hd (by omega) (max 1 (b/a)) tolerance
    (|A₀|+cT+1) (le_max_left _ _) htol (by have := abs_nonneg A₀; linarith)
  set δ' := min δ (1/2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hKr : Tendsto (fun n => (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK.2.1
  filter_upwards [regime_eventually h3 c hR s hs, hbd 1, hs.2.2.1.eventually_ge_atTop p₀,
    hN.eventually_ge_atTop 1, hN.eventually_ge_atTop (2*d/δ'),
    hN.eventually_ge_atTop (2*C₁.toReal), hKr.eventually_ge_atTop (2*(d*e.b)/δ'),
    ((tendsto_rpow_atTop ha).comp hs.2.1).eventually_ge_atTop t₀,
    hs.2.1.eventually_ge_atTop 1] with n hreg hn hp hN1 hN2 hN3 hK1 ht hP
  intro interval φ hφ U hU
  set f := addressFrame c (s n) interval (K n) h φ U tolerance base slope (η n) with hf
  have hr := hreg interval (K n) h φ U tolerance base slope (η n) hφ hU
  have hg := hr.log_ratio
  have hNf : f.scales.N = (s n).N := rfl
  have hJ : (f.scales.J : ℝ) ≤ e.b*(s n).N := by
    have h4 : (f.scales.J : ℝ) ≤ e.b*(s n).N/f.scales.g := Nat.floor_le (by positivity)
    exact h4.trans (div_le_self (by positivity) hg)
  have hK0 : 0 < K n := by omega
  have hK0' : (0:ℝ) < K n := by exact_mod_cast hK0
  have hN0 : (0:ℝ) < (s n).N := by linarith
  have hlinks : ∀ w, f.Proper w → (w.links : ℝ) ≤ δ'*(s n).N := by
    intro w hw
    have h4 := links_le hw hK0
    have h5 : ((f.scales.J / K n : ℕ) : ℝ) ≤ f.scales.J / K n := Nat.cast_div_le
    have h6 : (w.links : ℝ) ≤ d*((f.scales.J : ℝ)/K n+1) := by
      have h4' : (w.links:ℝ) ≤ (d:ℝ)*(((f.scales.J / K n : ℕ):ℝ)+1) := by exact_mod_cast h4
      refine h4'.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h7 : (d:ℝ)*((f.scales.J : ℝ)/K n) ≤ δ'/2*(s n).N := by
      rw [mul_div_assoc', div_le_iff₀ hK0']
      rw [div_le_iff₀ hδ'0] at hK1
      calc (d:ℝ)*f.scales.J ≤ d*(e.b*(s n).N) := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _)
        _ = (d*e.b)*(s n).N := by ring
        _ ≤ (δ'/2*K n)*(s n).N := mul_le_mul_of_nonneg_right (by linarith) hN0.le
        _ = _ := by ring
    rw [div_le_iff₀ hδ'0] at hN2
    linarith
  have hraw : ∀ w ∈ Finset.univ.filter f.Proper, C₁ * ∑ c ∈ Finset.univ.filter (f.Keep w),
        S08.rawWordLaw S03.cStar S03.f S03.gTilde f.horizon
          {x | f.budget w c < f.codeBins w c (rawPath x)} ≤
      C₁ * ENNReal.ofReal (2*Real.exp (-(|A₀|+cT+1)*(s n).N)) := by
    intro w hw
    have hl := hlinks w (Finset.mem_filter.1 hw).2
    have hd2 : (d:ℝ) ≤ (s n).N/2 := by
      rw [div_le_iff₀ hδ'0] at hN2
      have : δ' ≤ 1/2 := min_le_right _ _
      nlinarith
    refine mul_le_mul_right (H f w hr rfl rfl hN1 (hl.trans ?_) ?_ ?_ ?_) _
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le
    · have : δ'*(s n).N ≤ 1/2*(s n).N := mul_le_mul_of_nonneg_right (min_le_right _ _) hN0.le
      push_cast
      change (d:ℝ) + w.links ≤ (s n).N
      linarith
    · exact ht.trans (hn (f.scales.J+1) le_rfl).1
    · have h4 := (hn 0 (Nat.zero_le _)).2.2.1
      have h5 := (hn (f.scales.J+1) le_rfl).2.1
      have h6 : 0 ≤ Real.log (s n).pStar := Real.log_nonneg hP
      have h7 : ((addressScales c s).scale R n).r 0 = f.scales.T := r_zero _
      rw [h7] at h4
      refine h4.trans ?_
      have h8 : a * Real.log (s n).pStar ≤ Real.log (f.scales.r (f.scales.J+1)) := h5
      calc b*Real.log (s n).pStar = b/a*(a*Real.log (s n).pStar) := by field_simp
        _ ≤ b/a*Real.log (f.scales.r (f.scales.J+1)) := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
            ((mul_nonneg ha.le h6).trans h8)
  refine (overflow_union h2 f (s n).p C₁ rfl (hdom _ hp)).trans ((Finset.sum_le_sum hraw).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Finset.univ.filter f.Proper).card : ℕ) : ℝ) ≤ Real.exp (cT*(s n).N) := by
    have h4 : ((f.scales.J:ℝ)+1) ≤ (e.b+1)*(s n).N := by linarith
    refine le_trans (by exact_mod_cast Finset.card_le_univ _) ((table_count d f.scales.J h4).trans
      (le_of_eq ?_))
    rw [hcT]; congr 1; ring
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hC₁.ne,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexpN : 2*C₁.toReal ≤ Real.exp (s n).N := by
    linarith [Real.add_one_le_exp ((s n).N : ℝ)]
  have hA : Real.exp (-|A₀| * (s n).N) ≤ Real.exp (-A₀*(s n).N) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (le_abs_self _)) hN0.le)
  refine le_trans ?_ hA
  have h4 : 0 ≤ C₁.toReal := ENNReal.toReal_nonneg
  calc (((Finset.univ.filter f.Proper).card : ℕ) : ℝ) *
        (C₁.toReal*(2*Real.exp (-(|A₀|+cT+1)*(s n).N)))
      ≤ Real.exp (cT*(s n).N) * (C₁.toReal*(2*Real.exp (-(|A₀|+cT+1)*(s n).N))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Real.exp (cT*(s n).N) * Real.exp (-(|A₀|+cT+1)*(s n).N) * (2*C₁.toReal) := by ring
    _ ≤ Real.exp (cT*(s n).N) * Real.exp (-(|A₀|+cT+1)*(s n).N) * Real.exp (s n).N :=
        mul_le_mul_of_nonneg_left hexpN (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end CriticalFK.P587
