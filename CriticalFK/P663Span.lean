import CriticalFK.P170Span

/-! The span is measurable on all loops, including constants and loops through
either pole. This extends the surrounding-zero span interface of P170. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P663
open S08 ST3 P170

def AvoidPoles (η : Loop) : Prop :=
  (OnePoint.some (0 : ℂ) : ST3.Sphere) ∉ η.trace ∧
    (OnePoint.infty : ST3.Sphere) ∉ η.trace

lemma measurableSet_avoidPoles : MeasurableSet {η : Loop | AvoidPoles η} :=
  ((measurable_id.prodMk (measurable_const (a := (OnePoint.some (0 : ℂ) : ST3.Sphere))))
    P170.measurableSet_trace).compl.inter
  (((measurable_id.prodMk (measurable_const (a := (OnePoint.infty : ST3.Sphere))))
    P170.measurableSet_trace).compl)

lemma logTrace_compact {η : Loop} (h : AvoidPoles η) :
    IsCompact ((fun z : ℂ => Real.log ‖z‖) '' {z | (OnePoint.some z : Sph) ∈ η.trace}) ∧
      ((fun z : ℂ => Real.log ‖z‖) '' {z | (OnePoint.some z : Sph) ∈ η.trace}).Nonempty := by
  have h1 : η.trace ⊆ range (OnePoint.some : ℂ → Sph) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx h.2
    | coe z => exact ⟨z, rfl⟩
  have hc : IsCompact {z : ℂ | (OnePoint.some z : Sph) ∈ η.trace} :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff h1).2 (trace_isCompact η)
  have hne : ∀ z ∈ {z : ℂ | (OnePoint.some z : Sph) ∈ η.trace}, z ≠ 0 := by
    rintro z hz rfl
    exact h.1 hz
  refine ⟨hc.image_of_continuousOn (continuous_norm.continuousOn.log fun z hz =>
    norm_ne_zero_iff.2 (hne z hz)), ?_⟩
  obtain ⟨x, hx⟩ := trace_nonempty η
  obtain ⟨z, rfl⟩ := h1 hx
  exact ⟨_, z, hx, rfl⟩

lemma trace_ne_zero {η : Loop} (h : AvoidPoles η) {z : ℂ}
    (hz : (OnePoint.some z : Sph) ∈ η.trace) : z ≠ 0 := by
  rintro rfl
  exact h.1 hz

lemma span_bounded {η : Loop} (h : AvoidPoles η) :
    BddAbove ((fun z : ℂ => |Real.log ‖z‖ - logRadius η|) ''
      {z | (OnePoint.some z : Sph) ∈ η.trace}) := by
  have hc := (logTrace_compact h).1.image
    (show Continuous (fun x : ℝ => |x - logRadius η|) from
      continuous_abs.comp (continuous_id.sub continuous_const))
  rw [image_image] at hc
  exact hc.bddAbove

lemma le_topLog {η : Loop} (h : AvoidPoles η) (c : ℝ) :
    c ≤ topLog η ↔ (η.trace ∩ (disc c)ᶜ).Nonempty := by
  obtain ⟨h1, h2⟩ := logTrace_compact h
  constructor
  · intro hc
    obtain ⟨z, hz, e⟩ := h1.sSup_mem h2
    refine ⟨_, hz, fun hd => ?_⟩
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (trace_ne_zero h hz))).2 (mem_disc.1 hd)
    have e : Real.log ‖z‖ = topLog η := e
    linarith
  · rintro ⟨x, hx, hd⟩
    induction x using OnePoint.rec with
    | infty => exact absurd hx h.2
    | coe z =>
      refine le_trans ?_ (le_csSup h1.bddAbove ⟨z, hx, rfl⟩)
      by_contra hn
      exact hd (mem_disc.2 ((Real.log_lt_iff_lt_exp
        (norm_pos_iff.2 (trace_ne_zero h hx))).1 (not_le.1 hn)))

lemma botLog_le {η : Loop} (h : AvoidPoles η) (c : ℝ) : botLog η ≤ c ↔
    (η.trace ∩ (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp c))).Nonempty := by
  obtain ⟨h1, h2⟩ := logTrace_compact h
  constructor
  · intro hc
    obtain ⟨z, hz, e⟩ := h1.sInf_mem h2
    refine ⟨_, hz, z, mem_closedBall_zero_iff.2 ?_, rfl⟩
    have e : Real.log ‖z‖ = botLog η := e
    exact (Real.log_le_iff_le_exp (norm_pos_iff.2 (trace_ne_zero h hz))).1 (e.trans_le hc)
  · rintro ⟨_, hx, z, hz, rfl⟩
    refine (csInf_le h1.bddBelow ⟨z, hx, rfl⟩).trans ?_
    exact (Real.log_le_iff_le_exp (norm_pos_iff.2 (trace_ne_zero h hx))).2
      (mem_closedBall_zero_iff.1 hz)

lemma span_formula {η : Loop} (h : AvoidPoles η) :
    loopSpan η = max (topLog η - logRadius η) (logRadius η - botLog η) := by
  obtain ⟨h1, h2⟩ := logTrace_compact h
  have hn : ((fun z : ℂ => |Real.log ‖z‖ - logRadius η|) ''
      {z | OnePoint.some z ∈ η.trace}).Nonempty := by
    obtain ⟨_, z, hz, rfl⟩ := h2
    exact ⟨_, z, hz, rfl⟩
  apply le_antisymm
  · refine csSup_le hn ?_
    rintro _ ⟨z, hz, rfl⟩
    have h3 := le_csSup h1.bddAbove ⟨z, hz, rfl⟩
    have h4 := csInf_le h1.bddBelow ⟨z, hz, rfl⟩
    change Real.log ‖z‖ ≤ topLog η at h3
    change botLog η ≤ Real.log ‖z‖ at h4
    exact abs_le'.2 ⟨le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)⟩
  · refine max_le ?_ ?_
    · obtain ⟨z, hz, e⟩ := h1.sSup_mem h2
      have e : Real.log ‖z‖ = topLog η := e
      rw [← e]
      exact (le_abs_self _).trans (le_csSup (span_bounded h) ⟨z, hz, rfl⟩)
    · obtain ⟨z, hz, e⟩ := h1.sInf_mem h2
      have e : Real.log ‖z‖ = botLog η := e
      rw [← e]
      have := (neg_le_abs _).trans (le_csSup (span_bounded h) ⟨z, hz, rfl⟩)
      change -(Real.log ‖z‖ - logRadius η) ≤ loopSpan η at this
      linarith

lemma measurable_topLog : Measurable fun η => if AvoidPoles η then topLog η else 0 := by
  refine measurable_of_Ici fun c => ?_
  have e : (fun η => if AvoidPoles η then topLog η else 0) ⁻¹' Ici c =
      ({η | AvoidPoles η} ∩ {η : Loop | (η.trace ∩ (disc c)ᶜ).Nonempty}) ∪
        ({η | AvoidPoles η}ᶜ ∩ {_η | c ≤ 0}) := by
    ext η
    simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    split_ifs with h
    · simp [h, le_topLog h]
    · simp [h]
  rw [e]
  exact (measurableSet_avoidPoles.inter (measurableSet_meets (isCompact_far c))).union
    (measurableSet_avoidPoles.compl.inter (MeasurableSet.const _))

lemma measurable_botLog : Measurable fun η => if AvoidPoles η then botLog η else 0 := by
  refine measurable_of_Iic fun c => ?_
  have e : (fun η => if AvoidPoles η then botLog η else 0) ⁻¹' Iic c =
      ({η | AvoidPoles η} ∩ {η : Loop | (η.trace ∩
        (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp c))).Nonempty}) ∪
          ({η | AvoidPoles η}ᶜ ∩ {_η | 0 ≤ c}) := by
    ext η
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    split_ifs with h
    · simp [h, botLog_le h]
    · simp [h]
  rw [e]
  exact (measurableSet_avoidPoles.inter (measurableSet_meets (isCompact_near c))).union
    (measurableSet_avoidPoles.compl.inter (MeasurableSet.const _))

/-- Through zero the logarithmic trace is unbounded, except for the constant
zero loop; both have span zero under the definitions in the skeleton. -/
lemma span_at_zero {η : Loop} (h0 : (OnePoint.some (0 : ℂ) : Sph) ∈ η.trace) :
    loopSpan η = 0 := by
  by_cases hall : η.trace = {OnePoint.some (0 : ℂ)}
  · have hF : ¬ FullCell η := fun h => h.1 (Or.inl h0)
    have hm : S08.interiorMap η = 0 := by rw [interiorMap_formula, ite_eq_right hF]
    have he : openExtension (0 : S08.InteriorMap) = 0 := by
      funext z; simp [openExtension]
    simp [loopSpan, hall, logRadius, S08.conformalRadius, hm, he]
  · refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ => ?_
    let c := -|logRadius η| - M - 1
    let K : Set Sph := OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp c)
    have hfar : ∀ x ∈ η.trace, x ≠ OnePoint.some (0 : ℂ) → x ∈ Kᶜ := by
      intro x hx hne
      induction x using OnePoint.rec with
      | infty => simp [K]
      | coe z =>
        have hz : z ≠ 0 := fun he => hne (by rw [he])
        rintro ⟨w, hw, he⟩
        have he : w = z := OnePoint.coe_injective he
        subst w
        have h1 : |Real.log ‖z‖ - logRadius η| ≤ M := hM ⟨z, hx, rfl⟩
        have h2 := (Real.log_le_iff_le_exp (norm_pos_iff.2 hz)).2
          (mem_closedBall_zero_iff.1 hw)
        dsimp [c] at h2
        linarith [(abs_le.1 h1).1, neg_abs_le (logRadius η)]
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ η.trace, x ≠ OnePoint.some (0 : ℂ) := by
      by_contra hn
      push Not at hn
      exact hall (Subset.antisymm hn (singleton_subset_iff.2 h0))
    have hc : IsConnected η.trace := isConnected_range (Quot.out η : ParametrizedLoop).continuous
    have hz : (OnePoint.some (0 : ℂ) : Sph) ∈ disc c :=
      mem_disc.2 (by rw [norm_zero]; exact Real.exp_pos _)
    obtain ⟨y, _, hy1, hy2⟩ := hc.isPreconnected _ _ (isOpen_disc c)
      ((isCompact_near c).isClosed.isOpen_compl)
      (fun y hy => by
        by_cases he : y = OnePoint.some (0 : ℂ)
        · exact Or.inl (he ▸ hz)
        · exact Or.inr (hfar y hy he)) ⟨_, h0, hz⟩ ⟨x, hx, hfar x hx hne⟩
    exact hy2 (image_mono Metric.ball_subset_closedBall hy1)

lemma measurable_loopSpan : Measurable loopSpan := by
  have he : loopSpan = fun η => if AvoidPoles η then
      max ((if AvoidPoles η then topLog η else 0) - logRadius η)
        (logRadius η - (if AvoidPoles η then botLog η else 0)) else 0 := by
    funext η
    by_cases h : AvoidPoles η
    · simp only [h, ite_true, span_formula h]
    · rw [ite_eq_right h]
      by_cases h0 : (OnePoint.some (0 : ℂ) : Sph) ∈ η.trace
      · exact span_at_zero h0
      · exact P170.span_infty (by by_contra hi; exact h ⟨h0, hi⟩)
  rw [he]
  exact Measurable.ite measurableSet_avoidPoles
    ((measurable_topLog.sub P170.measurable_logRadius).max
      (P170.measurable_logRadius.sub measurable_botLog)) measurable_const

#print axioms measurable_loopSpan
end CriticalFK.P663
