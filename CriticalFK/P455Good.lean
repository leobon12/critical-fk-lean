import CriticalFK.P455Raw

/-! # P455, part 5. The path properties of a bridge as a Borel set; they hold under the corner law -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

/-- Clause `path` of `S42.IsBridge` at `p = (a,T)`. -/
def IsPath (p : ℝ × ℝ) (x : SP) : Prop := x.val 0 = p.1 ∧ (∀ t : ℝ≥0, (t : ℝ) < p.2 → 0 < x.val t) ∧
  (∀ t : ℝ≥0, p.2 ≤ (t : ℝ) → x.val t = 0) ∧ Tendsto x.val (𝓝[<] p.2.toNNReal) (𝓝 0)

/-- The same, read at rational times. -/
def good : Set ((ℝ × ℝ) × SP) := {q | q.2.val 0 = q.1.1 ∧
  (∀ r : ℚ≥0, q.1.2 ≤ ((r : ℝ≥0) : ℝ) → q.2.val r = 0) ∧
  (∀ r : ℚ≥0, ((r : ℝ≥0) : ℝ) < q.1.2 → Srv r (0, q.2)) ∧
  ∀ n : ℕ, ∃ m : ℕ, ∀ r : ℚ≥0, q.1.2 - 1 / ((m : ℝ) + 1) < ((r : ℝ≥0) : ℝ) → ((r : ℝ≥0) : ℝ) < q.1.2 →
    q.2.val r ≤ 1 / ((n : ℝ) + 1)}

lemma measurableSet_good : MeasurableSet good := by
  have hv : ∀ s : ℝ≥0, Measurable fun q : (ℝ × ℝ) × SP => q.2.val s := fun s =>
    (measurable_ev s).comp measurable_snd
  have hT : Measurable fun q : (ℝ × ℝ) × SP => q.1.2 := measurable_fst.snd
  have : good = {q : (ℝ × ℝ) × SP | q.2.val 0 = q.1.1} ∩
      ((⋂ r : ℚ≥0, ({q : (ℝ × ℝ) × SP | q.1.2 ≤ ((r : ℝ≥0) : ℝ)}ᶜ ∪ {q | q.2.val r = 0})) ∩
      ((⋂ r : ℚ≥0, ({q : (ℝ × ℝ) × SP | ((r : ℝ≥0) : ℝ) < q.1.2}ᶜ ∪ {q | Srv r (0, q.2)})) ∩
      ⋂ n : ℕ, ⋃ m : ℕ, ⋂ r : ℚ≥0, ({q : (ℝ × ℝ) × SP | q.1.2 - 1 / ((m : ℝ) + 1) < ((r : ℝ≥0) : ℝ)}ᶜ ∪
        ({q | ((r : ℝ≥0) : ℝ) < q.1.2}ᶜ ∪ {q | q.2.val r ≤ 1 / ((n : ℝ) + 1)})))) := by
    ext q
    simp only [good, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_union, mem_compl_iff,
      imp_iff_not_or]
  rw [this]
  refine (measurableSet_eq_fun (hv 0) measurable_fst.fst).inter (.inter (.iInter fun r => ?_)
    (.inter (.iInter fun r => ?_) (.iInter fun n => .iUnion fun m => .iInter fun r => ?_)))
  · exact (measurableSet_le hT measurable_const).compl.union (measurableSet_eq_fun (hv _) measurable_const)
  · exact (measurableSet_lt measurable_const hT).compl.union
      ((measurable_const.prodMk measurable_snd) (measurableSet_Srv _))
  · exact (measurableSet_lt (hT.sub_const _) measurable_const).compl.union
      ((measurableSet_lt measurable_const hT).compl.union (measurableSet_le (hv _) measurable_const))

lemma isPath_of_good {p : ℝ × ℝ} (hp : p ∈ S41.quadrant) {x : SP} (h : (p, x) ∈ good) : IsPath p x := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  dsimp only at h0 h1 h2 h3
  have hneg : IsCadlag fun s => -x.val s := x.property.continuous_comp continuous_neg
  have hT : ((p.2.toNNReal : ℝ≥0) : ℝ) = p.2 := Real.coe_toNNReal _ (le_of_lt hp.2)
  have hpos : ∀ t : ℝ≥0, (t : ℝ) < p.2 → 0 < x.val t := by
    intro t ht
    obtain ⟨r, hr1, hr2⟩ := P165.exists_nnrat (show t < p.2.toNNReal by rwa [← NNReal.coe_lt_coe, hT])
    have := (h2 r (by rw [← hT]; exact_mod_cast hr2)).pos t hr1.le
    change 0 < 0 + x.val t at this
    rwa [zero_add] at this
  refine ⟨h0, hpos, fun t ht => ?_, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨q, hq, -, h'⟩ := P165.exists_rat x.property (lt_add_one t) h
      rw [h1 q (ht.trans (by exact_mod_cast hq.le))] at h'
      exact lt_irrefl _ h'
    · obtain ⟨q, hq, -, h'⟩ := P165.exists_rat hneg (lt_add_one t) (neg_lt_zero.2 h)
      rw [h1 q (ht.trans (by exact_mod_cast hq.le)), neg_zero] at h'
      exact lt_irrefl _ h'
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := h3 n
    have hlt : (p.2 - 1 / ((m : ℝ) + 1)).toNNReal < p.2.toNNReal :=
      (Real.toNNReal_lt_toNNReal_iff hp.2).2 (sub_lt_self _ (by positivity))
    filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
    have ht2 : (t : ℝ) < p.2 := by rw [← hT]; exact_mod_cast ht.2
    have ht1 : p.2 - 1 / ((m : ℝ) + 1) < t :=
      lt_of_not_ge fun hc => absurd ht.1 (not_lt.2 (NNReal.le_toNNReal_of_coe_le hc))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos t ht2)]
    refine lt_of_le_of_lt (not_lt.1 fun hc => ?_) hn
    obtain ⟨q, hq1, hq2, h'⟩ := P165.exists_rat hneg ht.2 (neg_lt_neg hc)
    have := hm q (ht1.trans (by exact_mod_cast hq1)) (by rw [← hT]; exact_mod_cast hq2)
    linarith

/-- The paths of the corner law are good, for almost every start. -/
theorem good_corner {μ : Measure SP} (hμ : S42.IsCauchySide μ) : ∀ᵐ z : ℝ × ℝ, z ∈ S41.quadrant →
    ∀ᵐ v ∂S07.cornerLaw z, ((z.1, len v), sl v.2) ∈ good ∧ ((z.2, len v), sr v.2) ∈ good ∧ 0 < len v := by
  filter_upwards [ae_all_iff.2 fun r : ℚ≥0 => prefix_law hμ (r : ℝ≥0)] with z h hz
  obtain ⟨hQ, hreg, -⟩ := P149.L5_1_of.2 z hz
  have hsm : ∀ r : ℚ≥0, MeasurableSet {x : SP | ¬ Srv r (0, x)} := fun r =>
    (measurable_prodMk_left (measurableSet_Srv _)).compl
  have hstop : ∀ (r : ℝ≥0) (x : SP), Srv r (0, stop r x) ↔ Srv r (0, x) := by
    intro r x
    unfold Srv
    refine exists_congr fun m => and_congr (by simp) (forall_congr' fun q => ?_)
    refine imp_congr_right fun hq => ?_
    simp [min_eq_left hq]
  have htr : ∀ (r : ℝ≥0) (a : ℝ) (x : SP), Srv r (0, tr a x) ↔ Srv r (a, x) := by
    intro r a x; simp [Srv]
  have hlen : ∀ r : ℚ≥0, MeasurableSet {v : S07.CornerPath | ((r : ℝ≥0) : ℝ) < len v} := fun r =>
    measurableSet_lt measurable_const measurable_len
  have h1 : ∀ᵐ v ∂S07.cornerLaw z, ∀ r : ℚ≥0, ((r : ℝ≥0) : ℝ) < len v →
      Srv r (0, sl v.2) ∧ Srv r (0, sr v.2) := by
    refine ae_all_iff.2 fun r => ?_
    have hm : Measurable ({x : SP | ¬ Srv r (0, x)}.indicator (1 : SP → ℝ≥0∞)) :=
      measurable_one.indicator (hsm r)
    have e := h r hz (fun q => {x : SP | ¬ Srv r (0, x)}.indicator (1 : SP → ℝ≥0∞) q.1 +
      {x : SP | ¬ Srv r (0, x)}.indicator (1 : SP → ℝ≥0∞) q.2)
      ((hm.comp measurable_fst).add (hm.comp measurable_snd))
    have e0 : ∀ q : SP × SP, dens r z q * ({x : SP | ¬ Srv r (0, x)}.indicator (1 : SP → ℝ≥0∞) (stop r (tr z.1 q.1)) +
        {x : SP | ¬ Srv r (0, x)}.indicator (1 : SP → ℝ≥0∞) (stop r (tr z.2 q.2))) = 0 := by
      intro q
      by_cases hs : Srv r (z.1, q.1) ∧ Srv r (z.2, q.2)
      · simp [indicator, hstop, htr, hs.1, hs.2]
      · simp [dens, hs]
    simp only [e0, lintegral_zero] at e
    have hM : Measurable fun v : S07.CornerPath => {x : SP | ¬ Srv r (0, x)}.indicator (1 : SP → ℝ≥0∞) (stop r (sl v.2)) +
        {x : SP | ¬ Srv r (0, x)}.indicator (1 : SP → ℝ≥0∞) (stop r (sr v.2)) :=
      (hm.comp ((measurable_stop _).comp (measurable_sl.comp measurable_snd))).add
        (hm.comp ((measurable_stop _).comp (measurable_sr.comp measurable_snd)))
    filter_upwards [(ae_restrict_iff' (hlen r)).1 ((lintegral_eq_zero_iff hM).1 e)] with v hv hr
    have := hv hr
    simpa [indicator, hstop] using this
  filter_upwards [hQ.2.2.1, hreg, h1] with v hv hr h1
  obtain ⟨hv0, hvpos, hvtop, hin, hout⟩ := hv
  have hzero : ∀ r : ℝ≥0, len v ≤ (r : ℝ) → v.2.val (rt r) = 0 := fun r hr =>
    hout _ (not_lt.1 fun hc => absurd ((lt_len_iff hvtop r).1 hc) (not_lt.2 hr))
  have hlim : ∀ n : ℕ, ∃ m : ℕ, ∀ r : ℚ≥0, len v - 1 / ((m : ℝ) + 1) < ((r : ℝ≥0) : ℝ) →
      ((r : ℝ≥0) : ℝ) < len v → (v.2.val (rt r)).1 + (v.2.val (rt r)).2 ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hτ : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hvpos.ne' hvtop.ne
    have he : ∀ᶠ t in 𝓝[<] v.1.toNNReal, (v.2.val t).1 + (v.2.val t).2 < 1 / ((n : ℝ) + 1) :=
      hr.2.2.1.eventually_lt_const (by positivity)
    obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hτ).1 he
    obtain ⟨l', rfl⟩ := rt_surj l
    have hl' : (rt l' : ℝ≥0∞) < v.1 := by
      rw [← ENNReal.coe_toNNReal hvtop.ne]; exact ENNReal.coe_lt_coe.2 hl
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 ((lt_len_iff hvtop l').1 hl'))
    refine ⟨m, fun r h1 h2 => (hsub ⟨?_, ?_⟩).le⟩
    · refine lt_of_not_ge fun hc => ?_
      have : ((r : ℝ≥0) : ℝ) ≤ l' := rt_le_iff.1 hc
      linarith
    · have := (lt_len_iff hvtop r).2 h2
      rw [← ENNReal.coe_toNNReal hvtop.ne] at this
      exact ENNReal.coe_lt_coe.1 this
  have hrt0 : rt 0 = 0 := mul_zero _
  have hpos : ∀ r : ℝ≥0, (r : ℝ) < len v → 0 < (v.2.val (rt r)).1 ∧ 0 < (v.2.val (rt r)).2 := fun r hr =>
    hin _ ((lt_len_iff hvtop r).2 hr)
  refine ⟨?_, ?_, by simpa using (lt_len_iff hvtop 0).1 (by rw [hrt0]; exact hvpos)⟩
  · refine ⟨?_, fun r hr => ?_, fun r hr => (h1 r hr).1, fun n => ?_⟩
    · change (v.2.val (rt 0)).1 = z.1; rw [hrt0, hv0]
    · change (v.2.val (rt r)).1 = 0; rw [hzero r hr]; rfl
    · obtain ⟨m, hm⟩ := hlim n
      refine ⟨m, fun r h1 h2 => ?_⟩
      have a := hm r h1 h2
      have b := hpos r h2
      change (v.2.val (rt r)).1 ≤ _
      linarith [b.2]
  · refine ⟨?_, fun r hr => ?_, fun r hr => (h1 r hr).2, fun n => ?_⟩
    · change (v.2.val (rt 0)).2 = z.2; rw [hrt0, hv0]
    · change (v.2.val (rt r)).2 = 0; rw [hzero r hr]; rfl
    · obtain ⟨m, hm⟩ := hlim n
      refine ⟨m, fun r h1 h2 => ?_⟩
      have a := hm r h1 h2
      have b := hpos r h2
      change (v.2.val (rt r)).2 ≤ _
      linarith [b.1]

/-- A path for the lengths of mass 0. -/
def ramp (p : ℝ × ℝ) : SP := ⟨fun t => max 0 (p.1 * (1 - t / p.2)), by
  have hc : Continuous fun t : ℝ≥0 => max 0 (p.1 * (1 - (t : ℝ) / p.2)) := by fun_prop
  exact ⟨fun a => hc.continuousWithinAt, fun a => ⟨_, (hc.tendsto a).mono_left nhdsWithin_le_nhds⟩⟩⟩

lemma measurable_ramp : Measurable ramp :=
  Measurable.subtype_mk (Measurable.of_eval fun _ => measurable_const.max
    (measurable_fst.mul (measurable_const.sub (measurable_const.div measurable_snd))))

lemma ramp_path {p : ℝ × ℝ} (hp : p ∈ S41.quadrant) : IsPath p (ramp p) := by
  have h1 : 0 < p.1 := hp.1
  have h2 : 0 < p.2 := hp.2
  have hzero : ∀ t : ℝ≥0, p.2 ≤ (t : ℝ) → (ramp p).val t = 0 := by
    intro t ht
    have : 1 - (t : ℝ) / p.2 ≤ 0 := by rw [sub_nonpos, one_le_div h2]; exact ht
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos h1.le this)
  refine ⟨?_, fun t ht => ?_, hzero, ?_⟩
  · change max 0 (p.1 * (1 - ((0 : ℝ≥0) : ℝ) / p.2)) = p.1
    simp [h1.le]
  · refine lt_max_of_lt_right (mul_pos h1 ?_)
    rw [sub_pos, div_lt_one h2]; exact ht
  · have hc : Continuous (ramp p).val := by
      change Continuous fun t : ℝ≥0 => max 0 (p.1 * (1 - (t : ℝ) / p.2)); fun_prop
    have := (hc.tendsto p.2.toNNReal).mono_left (nhdsWithin_le_nhds (s := Iio p.2.toNNReal))
    rwa [hzero _ (Real.coe_toNNReal _ h2.le).ge] at this

end CriticalFK.P455
