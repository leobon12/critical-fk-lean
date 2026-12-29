import CriticalFK.P1644
import CriticalFK.P1644Steps

/-! P1798: the running minimum of a side of a limit path passes over every interval of heights by jumps. Almost every level is
not a value of the side before the lifetime (`P1644.avoid_level`), and the first passage below such a level is a jump. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1798
open F04 P143 S07 P1644

/-- The side takes, before the lifetime, the value at distance `c` from its start. -/
def Lev (S : Sides) (c : ℝ) : Prop := ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.2 ∧ ∃ i, Val (S.1 i).val t ((S.1 i).val 0 + c)

/-- Both sides come near 0 before the lifetime. -/
def Ends (S : Sides) : Prop := ∀ (i : Fin 2) (q : ℚ), 0 < q → ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.2 ∧ (S.1 i).val t < q

def Low (S : Sides) : Prop := Ends S ∧ ∀ᵐ c : ℝ, (S, c) ∉ {q : Sides × ℝ | Lev q.1 q.2}

theorem lev_null (ν : Measure (Sides × ℝ)) [SFinite ν] : NullMeasurableSet {q : Sides × ℝ | Lev q.1 q.2} ν := by
  have hi : ∀ i, Measurable fun x : (Sides × ℝ) × ℝ≥0 => x.1.1.1 i := fun i => (measurable_pi_apply i).comp measurable_fst.fst.fst
  have e : {q : Sides × ℝ | Lev q.1 q.2} = {q : Sides × ℝ | ∃ t : ℝ≥0, (q, t) ∈ {x : (Sides × ℝ) × ℝ≥0 | (x.2 : ℝ≥0∞) < x.1.1.2} ∩
      ⋃ i : Fin 2, {x : (Sides × ℝ) × ℝ≥0 | Val (x.1.1.1 i).val x.2 ((x.1.1.1 i).val 0 + x.1.2)}} := by
    ext q; simp only [Lev, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  rw [e]
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj ν ?_
  exact (measurableSet_lt measurable_snd.coe_nnreal_ennreal measurable_fst.fst.snd).inter (.iUnion fun i =>
    meas_Val (hi i) measurable_snd ((meas_val (hi i) measurable_const).add measurable_fst.snd))

theorem low_null (ν : Measure Sides) [SFinite ν] : NullMeasurableSet {S | Low S} ν := by
  have h1 : NullMeasurableSet {S | Ends S} ν := by
    have e : {S | Ends S} = ⋂ i : Fin 2, ⋂ q : {q : ℚ // 0 < q}, {S : Sides | ∃ t : ℝ≥0, (S, t) ∈
        {x : Sides × ℝ≥0 | (x.2 : ℝ≥0∞) < x.1.2 ∧ (x.1.1 i).val x.2 < q.1}} := by
      ext S; simp only [Ends, mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [e]
    refine .iInter fun i => .iInter fun q => MoT.Pf.S18_N7m.nullMeasurableSet_proj ν ?_
    exact (measurableSet_lt measurable_snd.coe_nnreal_ennreal measurable_fst.snd).inter
      (measurableSet_lt (meas_val ((measurable_pi_apply i).comp measurable_fst.fst) measurable_snd) measurable_const)
  exact h1.inter (section_null (lev_null (ν.prod volume)))

/-- The raw path. -/
theorem raw_lev {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ w ∂P, ∀ t i, ¬ Val (two w i).val t ((two w i).val 0 + c) := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  have h0 : ∀ᵐ w ∂μ, ∀ t, ¬ Val w.val t (w.val 0 + c) := by
    filter_upwards [avoid_level hμ hc, hμ.levy.zero] with w h1 h2 t
    have h3 : w.val 0 = 0 := h2
    rw [h3, zero_add]; exact h1 t
  filter_upwards [hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae h0),
    hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae h0)] with w h1 h2 t i
  fin_cases i
  · exact h1 t
  · exact h2 t

theorem corner_lev {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ} {Q : Measure LifetimePath}
    (hQ : F04.IsCornerTransform P z Q) {c : ℝ} (hc : c ≠ 0) : ∀ᵐ v ∂Q, ¬ Lev (sidesOf v) c := by
  have h1 : ∀ᵐ v ∂Q, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : CadlagPath | ∃ t : ℝ≥0, t < TopologicalSpace.denseSeq ℝ≥0 i ∧ ∃ k, Val (two w k).val t ((two w k).val 0 + c)} := by
    refine ae_all_iff.2 fun i => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) ν
        (E := {p : CadlagPath × ℝ≥0 | p.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧ ∃ k, Val (two p.1 k).val p.2 ((two p.1 k).val 0 + c)})
      refine (measurableSet_lt measurable_snd measurable_const).inter ?_
      have hk : ∀ k, Measurable fun p : CadlagPath × ℝ≥0 => two p.1 k := fun k => (measurable_pi_apply k).comp (measurable_two.comp measurable_fst)
      have e : {p : CadlagPath × ℝ≥0 | ∃ k, Val (two p.1 k).val p.2 ((two p.1 k).val 0 + c)} =
          ⋃ k, {p : CadlagPath × ℝ≥0 | Val (two p.1 k).val p.2 ((two p.1 k).val 0 + c)} := by
        ext p; simp only [mem_ofPred_eq, mem_iUnion]
      change MeasurableSet {p : CadlagPath × ℝ≥0 | ∃ k, Val (two p.1 k).val p.2 ((two p.1 k).val 0 + c)}
      rw [e]
      exact .iUnion fun k => meas_Val (hk k) measurable_snd (((measurable_eval 0).comp (hk k)).add_const c)
    · filter_upwards [raw_lev hP hc] with w hw
      rintro ⟨t, _, k, h2⟩
      exact hw t k h2
    · rintro w w' d h ⟨t, h1, k, h2⟩
      refine ⟨t, h1, k, ?_⟩
      rw [sh_two h k 0 (zero_le.trans_lt h1), add_assoc]
      exact (sh_two h k).val (two w k).property h1 h2
  filter_upwards [h1] with v hv
  rintro ⟨t, h2, i, h3⟩
  obtain ⟨k, h6, h7⟩ := exists_dn h2
  exact hv k h7 ⟨t, h6, i, h3⟩

theorem corner_ends {v : CornerPath} (hr : CornerRegular v) : Ends (sidesOf v) := by
  intro i q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : 0 < v.1.toNNReal := ENNReal.toNNReal_pos hr.1.ne' hr.2.1.ne
  have := P143.leftNeBot hl
  obtain ⟨t, h1, h2⟩ := ((hr.2.2.1.eventually_lt_const hq').and self_mem_nhdsWithin).exists
  have ht : (t : ℝ≥0∞) < v.1 := by rw [← ENNReal.coe_toNNReal hr.2.1.ne]; exact_mod_cast h2
  have hp := hr.2.2.2.1 t ht
  refine ⟨t, ht, ?_⟩
  fin_cases i
  · change (v.2.val t).1 < q; linarith [hp.2]
  · change (v.2.val t).2 < q; linarith [hp.1]

theorem corner_low {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ v ∂cornerLaw z, Low (sidesOf v) := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, hreg, -⟩ := hL z hz
  have hprob : IsProbabilityMeasure (cornerLaw z) := hQ.1
  have hn : NullMeasurableSet {q : ℝ × CornerPath | Lev (sidesOf q.2) q.1} (volume.prod (cornerLaw z)) :=
    (lev_null ((volume.prod (cornerLaw z)).map fun q => (sidesOf q.2, q.1))).preimage
      ⟨(measurable_sidesOf.comp measurable_snd).prodMk measurable_fst, Measure.AbsolutelyContinuous.rfl⟩
  have h2 : ∀ᵐ c : ℝ, ∀ᵐ v ∂cornerLaw z, (c, v) ∉ {q : ℝ × CornerPath | Lev (sidesOf q.2) q.1} := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with c hc
    exact corner_lev hP hQ hc
  have h4 := ae_swap hn h2
  rw [← Measure.prod_swap] at h4
  have h5 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h4)
  filter_upwards [hreg, h5] with v a b using ⟨corner_ends a, b⟩

theorem split_low : ∀ᵐ v ∂uniformSplitLaw 1, Low (sidesOf v) := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf : IsFiniteMeasure (uniformSplitLaw 1) := by
    refine ⟨?_⟩
    rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
    calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
      _ < ⊤ := by simp
  have hn : NullMeasurableSet {v | Low (sidesOf v)} (uniformSplitLaw 1) :=
    (low_null ((uniformSplitLaw 1).map sidesOf)).preimage ⟨measurable_sidesOf, Measure.AbsolutelyContinuous.rfl⟩
  refine ae_mix hk.aemeasurable hn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  refine corner_low ⟨?_, ?_⟩
  · simpa using hu.1
  · simpa using hu.2

/-- The property of a node. -/
def NodeLow (e : ℝ × P1160.Part) : Prop := Low (side e.2.2.2, e.2.1)

theorem nodeLow_null (μ : Measure (ℝ × P1160.Part)) [SFinite μ] : NullMeasurableSet {e | NodeLow e} μ := by
  have m : Measurable fun e : ℝ × P1160.Part => ((side e.2.2.2, e.2.1) : Sides) := (measurable_side.comp measurable_snd.snd.snd).prodMk measurable_snd.fst
  exact (low_null (μ.map fun e : ℝ × P1160.Part => ((side e.2.2.2, e.2.1) : Sides))).preimage ⟨m, Measure.AbsolutelyContinuous.rfl⟩

theorem low_limPath {v : CornerPath} (hv : Low (sidesOf v)) (hfin : v.1 ≠ ⊤) {L : ℝ} (hL : 0 < L) :
    Low (side (P661.limPath v L), ENNReal.ofReal (L * v.1.toReal)) := by
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have e : ∀ i t, (side (P661.limPath v L) i).val t = L * (two v.2 i).val (Real.toNNReal L⁻¹ * t) := fun i t => by fin_cases i <;> rfl
  have D : ∀ i, Dil L (Real.toNNReal L⁻¹) (two v.2 i).val (side (P661.limPath v L) i).val := fun i => ⟨hL, hc, e i, (two v.2 i).property⟩
  have life : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ENNReal.ofReal (L * v.1.toReal) ↔ ((Real.toNNReal L⁻¹ * t : ℝ≥0) : ℝ≥0∞) < v.1 := fun t => by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ⟨fun i q hq => ?_, ?_⟩
  · have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    obtain ⟨q', h1, h2⟩ := exists_rat_btwn (div_pos hq' hL)
    obtain ⟨t, h3, h4⟩ := hv.1 i q' (by exact_mod_cast h1)
    have h5 : Real.toNNReal L⁻¹ * (t / Real.toNNReal L⁻¹) = t := mul_div_cancel₀ _ hc.ne'
    refine ⟨t / Real.toNNReal L⁻¹, (life _).2 (by rw [h5]; exact h3), ?_⟩
    change (side (P661.limPath v L) i).val _ < _
    rw [e, h5]
    have h6 : (two v.2 i).val t < q / L := lt_trans h4 h2
    rwa [lt_div_iff₀' hL] at h6
  · have h2 : volume ((fun c : ℝ => L⁻¹ * c) ⁻¹' {c | Lev (sidesOf v) c}) = 0 := by
      rw [Real.volume_preimage_mul_left (inv_pos.2 hL).ne']
      have : volume {c | Lev (sidesOf v) c} = 0 := measure_eq_zero_iff_ae_notMem.2 hv.2
      rw [this, mul_zero]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with c h3
    rintro ⟨t, h4, i, h5⟩
    refine h3 ⟨_, (life t).1 h4, i, ?_⟩
    have h6 := (D i).val h5
    rwa [e, mul_zero, add_div, mul_div_cancel_left₀ _ hL.ne', div_eq_inv_mul] at h6

open S48 in
/-- **Every node of a fan.** -/
theorem fan_low : FanAe NodeLow := by
  intro Ω Z _ _ T Φ h
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have hp := h.2.2.2.1
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a, Low (sidesOf (Φ.path z a)) := by
    have h1 := split_low
    rw [← (P488.path_law h.1).map_eq] at h1
    exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
      ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))
  have h2 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, ∀ a, Low (sidesOf (Φ.path (q.2 s) a)) := ae_all_iff.2 fun s =>
    Measure.quasiMeasurePreserving_snd.ae ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h1)
  filter_upwards [h2] with q hq hT hr s a n d
  have hreg := (hT.pair s).1.regular a
  exact low_limPath (hq s a) hreg.2.1.ne (mul_pos hr (P660.size_pos (hT.pair s).2.1 a []))

/-- **The running minimum jumps over a part of every interval.** -/
theorem cross {S : Sides} (H : Low S) (i : Fin 2) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ τ : ℝ≥0, (τ : ℝ≥0∞) < S.2 ∧ ∃ x y : ℝ, u ≤ x ∧ x < y ∧ y ≤ v ∧ (S.1 i).val τ ≤ x ∧ ∀ s < τ, y ≤ (S.1 i).val s := by
  set f := (S.1 i).val with hf
  have hcad : IsCadlag f := (S.1 i).property
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ : ∃ c ∈ Ioo (u - f 0) (v - f 0), ¬ Lev S c := by
    by_contra hn
    push Not at hn
    have h1 : volume (Ioo (u - f 0) (v - f 0)) = 0 :=
      measure_mono_null hn (measure_eq_zero_iff_ae_notMem.2 H.2)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    linarith
  set h := f 0 + c with hh
  have hno : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S.2 → f t ≠ h ∧ Function.leftLim f t ≠ h := fun t ht =>
    ⟨fun e => hc ⟨t, ht, i, .inl e⟩, fun e => hc ⟨t, ht, i, .inr e⟩⟩
  have hh0 : 0 < h := by linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hh0
  obtain ⟨t₀, ht₀, hq3⟩ := H.1 i q (by exact_mod_cast hq1)
  set A := {t : ℝ≥0 | f t < h} with hA
  have hne : A.Nonempty := ⟨t₀, lt_trans hq3 hq2⟩
  set τ := sInf A with hτ
  have hτ0 : τ ≤ t₀ := csInf_le (OrderBot.bddBelow A) (lt_trans hq3 hq2)
  have hτl : (τ : ℝ≥0∞) < S.2 := (ENNReal.coe_le_coe.2 hτ0).trans_lt ht₀
  have hbefore : ∀ s < τ, h ≤ f s := fun s hs => not_lt.1 fun h' => notMem_of_lt_csInf hs (OrderBot.bddBelow A) h'
  have hat : f τ < h := by
    refine lt_of_le_of_ne (not_lt.1 fun hgt => ?_) (hno τ hτl).1
    have h1 : ∀ᶠ s in 𝓝[≥] τ, h < f s := by
      have : ContinuousWithinAt f (Ici τ) τ := continuousWithinAt_Ioi_iff_Ici.1 (hcad.1 τ)
      exact this.eventually (lt_mem_nhds hgt)
    obtain ⟨b, hb, h2⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h1
    obtain ⟨a, ha, hab⟩ := exists_lt_of_csInf_lt hne (show sInf A < b from hb)
    have h3 : h < f a := h2 ⟨csInf_le (OrderBot.bddBelow A) ha, hab⟩
    exact lt_asymm h3 ha
  -- the infimum before the jump
  obtain ⟨y, hy, hy'⟩ : ∃ y : ℝ, h < y ∧ ∀ s ∈ Icc 0 τ, s < τ → y ≤ f s := by
    refine isCompact_Icc.induction_on (p := fun A => ∃ y : ℝ, h < y ∧ ∀ s ∈ A, s < τ → y ≤ f s) ⟨h + 1, by linarith, by simp⟩
      (fun s t hst ⟨y, h1, h2⟩ => ⟨y, h1, fun s hs => h2 s (hst hs)⟩)
      (fun s t ⟨y, h1, h2⟩ ⟨y', h3, h4⟩ => ⟨min y y', lt_min h1 h3, fun r hr hrt => hr.elim
        (fun hr => (min_le_left _ _).trans (h2 r hr hrt)) fun hr => (min_le_right _ _).trans (h4 r hr hrt)⟩) fun r hr => ?_
    have hrl : (r : ℝ≥0∞) < S.2 := (ENNReal.coe_le_coe.2 hr.2).trans_lt hτl
    obtain ⟨y1, h1, h2⟩ : ∃ y1 : ℝ, h < y1 ∧ ∀ᶠ s in 𝓝 r, s < r → y1 ≤ f s := by
      rcases eq_or_lt_of_le hr.1 with h0 | h0
      · exact ⟨h + 1, by linarith, .of_forall fun s hs => absurd (h0 ▸ hs) (not_lt.2 zero_le)⟩
      · have := P143.leftNeBot h0
        have hl := hcad.tendsto_nhdsLT_leftLim r
        have h3 : h < Function.leftLim f r := lt_of_le_of_ne (ge_of_tendsto hl (by
          filter_upwards [self_mem_nhdsWithin] with s hs using hbefore s (lt_of_lt_of_le hs hr.2))) (hno r hrl).2.symm
        obtain ⟨y1, h4, h5⟩ := exists_between h3
        exact ⟨y1, h4, eventually_nhdsWithin_iff.1 ((hl.eventually (lt_mem_nhds h5)).mono fun _ h => le_of_lt h)⟩
    rcases eq_or_lt_of_le hr.2 with rfl | h3
    · exact ⟨_, mem_nhdsWithin_of_mem_nhds h2, y1, h1, fun s hs => hs⟩
    · have h4 : h < f r := lt_of_le_of_ne (hbefore r h3) (hno r hrl).1.symm
      obtain ⟨y2, h5, h6⟩ := exists_between h4
      have hR : ContinuousWithinAt f (Ici r) r := continuousWithinAt_Ioi_iff_Ici.1 (hcad.1 r)
      have h7 : ∀ᶠ s in 𝓝 r, r ≤ s → y2 ≤ f s := eventually_nhdsWithin_iff.1 ((hR.eventually (lt_mem_nhds h6)).mono fun _ h => le_of_lt h)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (h2.and h7), min y1 y2, lt_min h1 h5, fun s hs _ => ?_⟩
      rcases lt_or_ge s r with h8 | h8
      · exact (min_le_left _ _).trans (hs.1 h8)
      · exact (min_le_right _ _).trans (hs.2 h8)
  exact ⟨τ, hτl, max u (f τ), min v y, le_max_left _ _, max_lt (lt_min huv (by linarith)) (lt_min (by linarith) (hat.trans hy)),
    min_le_left _ _, le_max_right _ _, fun s hs => (min_le_right _ _).trans (hy' s ⟨zero_le, hs.le⟩ hs)⟩

end CriticalFK.P1798
#print axioms CriticalFK.P1798.fan_low
#print axioms CriticalFK.P1798.cross
