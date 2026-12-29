import CriticalFK.P170Maps

/-! P170: the span and the next drop are measurable, hence so is the chain kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P170
open S08 ST3

theorem measurableSet_meets {K : Set Sph} (hK : IsCompact K) :
    MeasurableSet {η : Loop | (η.trace ∩ K).Nonempty} := by
  have h := (isOpen_miss hK).measurableSet.compl
  convert h using 1
  ext η
  exact Set.not_disjoint_iff_nonempty_inter.symm

/-- The outside of a circle, with infinity. -/
theorem isCompact_far (c : ℝ) : IsCompact (disc c)ᶜ := (isOpen_disc c).isClosed_compl.isCompact

theorem isCompact_near (c : ℝ) :
    IsCompact (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp c) : Set Sph) :=
  (isCompact_closedBall _ _).image OnePoint.continuous_coe

/-- Loops around zero which miss infinity. -/
def Tame (η : Loop) : Prop := surroundsZero η ∧ (OnePoint.infty : Sph) ∉ η.trace

theorem measurableSet_tame : MeasurableSet {η : Loop | Tame η} :=
  measurableSet_surrounds.inter
    ((measurable_id.prodMk (measurable_const (a := (OnePoint.infty : Sph)))) measurableSet_trace).compl

def topLog (η : Loop) : ℝ := sSup ((fun z : ℂ => Real.log ‖z‖) '' {z | OnePoint.some z ∈ η.trace})
def botLog (η : Loop) : ℝ := sInf ((fun z : ℂ => Real.log ‖z‖) '' {z | OnePoint.some z ∈ η.trace})

theorem tame_compact {η : Loop} (h : Tame η) :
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
    exact h.1 (Or.inl hz)
  refine ⟨hc.image_of_continuousOn (continuous_norm.continuousOn.log fun z hz =>
    norm_ne_zero_iff.2 (hne z hz)), ?_⟩
  obtain ⟨x, hx⟩ := trace_nonempty η
  obtain ⟨z, rfl⟩ := h1 hx
  exact ⟨_, z, hx, rfl⟩

theorem tame_ne {η : Loop} (h : Tame η) {z : ℂ} (hz : (OnePoint.some z : Sph) ∈ η.trace) : z ≠ 0 := by
  rintro rfl
  exact h.1 (Or.inl hz)

theorem le_topLog {η : Loop} (h : Tame η) (c : ℝ) :
    c ≤ topLog η ↔ (η.trace ∩ (disc c)ᶜ).Nonempty := by
  obtain ⟨h1, h2⟩ := tame_compact h
  constructor
  · intro hc
    obtain ⟨z, hz, e⟩ := h1.sSup_mem h2
    refine ⟨_, hz, fun hd => ?_⟩
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (tame_ne h hz))).2 (mem_disc.1 hd)
    have e : Real.log ‖z‖ = topLog η := e
    linarith
  · rintro ⟨x, hx, hd⟩
    induction x using OnePoint.rec with
    | infty => exact absurd hx h.2
    | coe z =>
      refine le_trans ?_ (le_csSup h1.bddAbove ⟨z, hx, rfl⟩)
      by_contra hn
      exact hd (mem_disc.2 ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 (tame_ne h hx))).1 (not_le.1 hn)))

theorem botLog_le {η : Loop} (h : Tame η) (c : ℝ) : botLog η ≤ c ↔
    (η.trace ∩ (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp c))).Nonempty := by
  obtain ⟨h1, h2⟩ := tame_compact h
  constructor
  · intro hc
    obtain ⟨z, hz, e⟩ := h1.sInf_mem h2
    refine ⟨_, hz, z, mem_closedBall_zero_iff.2 ?_, rfl⟩
    have e : Real.log ‖z‖ = botLog η := e
    exact (Real.log_le_iff_le_exp (norm_pos_iff.2 (tame_ne h hz))).1 (e.trans_le hc)
  · rintro ⟨_, hx, z, hz, rfl⟩
    refine (csInf_le h1.bddBelow ⟨z, hx, rfl⟩).trans ?_
    exact (Real.log_le_iff_le_exp (norm_pos_iff.2 (tame_ne h hx))).2 (mem_closedBall_zero_iff.1 hz)

theorem tame_span {η : Loop} (h : Tame η) :
    loopSpan η = max (topLog η - logRadius η) (logRadius η - botLog η) := by
  obtain ⟨h1, h2⟩ := tame_compact h
  have hn : ((fun z : ℂ => |Real.log ‖z‖ - logRadius η|) '' {z | OnePoint.some z ∈ η.trace}).Nonempty := by
    obtain ⟨_, z, hz, rfl⟩ := h2
    exact ⟨_, z, hz, rfl⟩
  apply le_antisymm
  · refine csSup_le hn ?_
    rintro _ ⟨z, hz, rfl⟩
    have h3 := le_csSup h1.bddAbove ⟨z, hz, rfl⟩
    have h4 := csInf_le h1.bddBelow ⟨z, hz, rfl⟩
    change Real.log ‖z‖ ≤ topLog η at h3
    change botLog η ≤ Real.log ‖z‖ at h4
    refine abs_le'.2 ⟨le_max_of_le_left (by linarith), le_max_of_le_right (by linarith)⟩
  · refine max_le ?_ ?_
    · obtain ⟨z, hz, e⟩ := h1.sSup_mem h2
      have e : Real.log ‖z‖ = topLog η := e
      rw [← e]
      exact (le_abs_self _).trans (span_bound h.1 h.2 hz).2
    · obtain ⟨z, hz, e⟩ := h1.sInf_mem h2
      have e : Real.log ‖z‖ = botLog η := e
      rw [← e]
      have := (neg_le_abs _).trans (span_bound h.1 h.2 hz).2
      linarith

theorem measurable_topLog : Measurable fun η => if Tame η then topLog η else 0 := by
  refine measurable_of_Ici fun c => ?_
  have e : (fun η => if Tame η then topLog η else 0) ⁻¹' Ici c =
      ({η | Tame η} ∩ {η : Loop | (η.trace ∩ (disc c)ᶜ).Nonempty}) ∪ ({η | Tame η}ᶜ ∩ {_η | c ≤ 0}) := by
    ext η
    simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    split_ifs with h
    · simp [h, le_topLog h]
    · simp [h]
  rw [e]
  exact (measurableSet_tame.inter (measurableSet_meets (isCompact_far c))).union
    (measurableSet_tame.compl.inter (MeasurableSet.const _))

theorem measurable_botLog : Measurable fun η => if Tame η then botLog η else 0 := by
  refine measurable_of_Iic fun c => ?_
  have e : (fun η => if Tame η then botLog η else 0) ⁻¹' Iic c =
      ({η | Tame η} ∩ {η : Loop | (η.trace ∩
        (OnePoint.some '' Metric.closedBall (0 : ℂ) (Real.exp c))).Nonempty}) ∪
          ({η | Tame η}ᶜ ∩ {_η | 0 ≤ c}) := by
    ext η
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    split_ifs with h
    · simp [h, botLog_le h]
    · simp [h]
  rw [e]
  exact (measurableSet_tame.inter (measurableSet_meets (isCompact_near c))).union
    (measurableSet_tame.compl.inter (MeasurableSet.const _))

/-- A loop through infinity which surrounds zero has an unbounded trace, so its span is the
supremum of an unbounded set, which is zero by convention. -/
theorem span_infty {η : Loop} (hi : (OnePoint.infty : Sph) ∈ η.trace) : loopSpan η = 0 := by
  by_cases hall : η.trace = {OnePoint.infty}
  · have : {z : ℂ | (OnePoint.some z : Sph) ∈ η.trace} = ∅ := by
      ext z
      simp [hall]
    rw [loopSpan, this, image_empty, Real.sSup_empty]
  · refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ => ?_
    have hconn : IsConnected η.trace := isConnected_range (Quot.out η : ParametrizedLoop).continuous
    have hR : η.trace ⊆ disc (|logRadius η| + M + 1) ∪ {OnePoint.infty} := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe z =>
        left
        rw [mem_disc]
        by_cases hz : z = 0
        · rw [hz, norm_zero]; exact Real.exp_pos _
        · have h1 := hM ⟨z, hx, rfl⟩
          have h1 : |Real.log ‖z‖ - logRadius η| ≤ M := h1
          rw [← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)]
          linarith [(abs_le.1 h1).2, le_abs_self (logRadius η)]
    have hU : IsOpen ((OnePoint.some '' Metric.closedBall (0 : ℂ)
        (Real.exp (|logRadius η| + M + 1)) : Set Sph)ᶜ) :=
      (isCompact_near _).isClosed.isOpen_compl
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ η.trace, x ≠ OnePoint.infty := by
      by_contra hn
      push Not at hn
      exact hall (Subset.antisymm hn (singleton_subset_iff.2 hi))
    have hx' : x ∈ disc (|logRadius η| + M + 1) := (hR hx).resolve_right hne
    obtain ⟨y, hy, hy1, hy2⟩ := hconn.isPreconnected _ _ (isOpen_disc _) hU
      (fun x hx => (hR hx).imp id fun h => by
        rw [mem_singleton_iff] at h
        rw [h]
        rintro ⟨z, -, e⟩
        exact absurd e (by simp)) ⟨x, hx, hx'⟩ ⟨_, hi, by rintro ⟨z, -, e⟩; exact absurd e (by simp)⟩
    exact hy2 (image_mono Metric.ball_subset_closedBall hy1)

/-- The span on the loops around zero. -/
def spanZero (η : Loop) : ℝ := if surroundsZero η then loopSpan η else 0

theorem measurable_spanZero : Measurable spanZero := by
  have e : spanZero = fun η => if Tame η then
      max ((if Tame η then topLog η else 0) - logRadius η)
        (logRadius η - (if Tame η then botLog η else 0)) else 0 := by
    funext η
    unfold spanZero
    by_cases h : Tame η
    · simp only [h, h.1, ite_true, tame_span h]
    · rw [ite_eq_right h]
      split_ifs with h0
      · exact span_infty (by by_contra hn; exact h ⟨h0, hn⟩)
      · rfl
  rw [e]
  exact Measurable.ite measurableSet_tame ((measurable_topLog.sub measurable_logRadius).max
    (measurable_logRadius.sub measurable_botLog)) measurable_const

/-- **The next drop is jointly measurable.** -/
theorem measurable_nextDrop : Measurable (fun x : LoopCollection × Loop => nextDrop x.1 x.2) := by
  refine measurable_of_Iio fun c => ?_
  let κ : Kernel (LoopCollection × Loop) Loop := countingKernel.comap Prod.fst measurable_fst
  have hκ : IsSFiniteKernel κ := inferInstance
  have hmeas (c : ℝ) : MeasurableSet {x : LoopCollection × Loop | ∃ i : Occurrence x.1,
      surroundsZero (occurrenceLoop i) ∧ logRadius x.2 - logRadius (occurrenceLoop i) ∈ Ioo 0 c} := by
    let B : Set ((LoopCollection × Loop) × Loop) :=
      {y | surroundsZero y.2 ∧ logRadius y.1.2 - logRadius y.2 ∈ Ioo 0 c}
    have hB : MeasurableSet B := (measurable_snd measurableSet_surrounds).inter
      (((measurable_logRadius.comp measurable_fst.snd).sub (measurable_logRadius.comp measurable_snd))
        measurableSet_Ioo)
    have h1 := Kernel.measurable_kernel_prodMk_left (κ := κ) hB
    have e : {x : LoopCollection × Loop | ∃ i : Occurrence x.1, surroundsZero (occurrenceLoop i) ∧
        logRadius x.2 - logRadius (occurrenceLoop i) ∈ Ioo 0 c} =
          {x | κ x (Prod.mk x ⁻¹' B) = 0}ᶜ := by
      ext x
      have hs : MeasurableSet (Prod.mk x ⁻¹' B) := measurable_prodMk_left hB
      have e1 : κ x (Prod.mk x ⁻¹' B) = 0 ↔
          ∀ i : Occurrence x.1, occurrenceLoop i ∉ Prod.mk x ⁻¹' B := by
        change (Measure.sum fun i : Occurrence x.1 => Measure.dirac (occurrenceLoop i)) _ = 0 ↔ _
        rw [Measure.sum_apply _ hs, ENNReal.tsum_eq_zero]
        refine forall_congr' fun i => ?_
        rw [Measure.dirac_apply' _ hs, indicator_apply_eq_zero]
        simp
      rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, e1]
      push Not
      rfl
    rw [e]
    exact (h1 (measurableSet_singleton 0)).compl
  have hall : MeasurableSet {x : LoopCollection × Loop | ∃ i : Occurrence x.1,
      surroundsZero (occurrenceLoop i) ∧ 0 < logRadius x.2 - logRadius (occurrenceLoop i)} := by
    have e : {x : LoopCollection × Loop | ∃ i : Occurrence x.1,
        surroundsZero (occurrenceLoop i) ∧ 0 < logRadius x.2 - logRadius (occurrenceLoop i)} =
        ⋃ n : ℕ, {x | ∃ i : Occurrence x.1, surroundsZero (occurrenceLoop i) ∧
          logRadius x.2 - logRadius (occurrenceLoop i) ∈ Ioo (0 : ℝ) n} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨i, h1, h2⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (logRadius x.2 - logRadius (occurrenceLoop i))
        exact ⟨n, i, h1, h2, hn⟩
      · rintro ⟨n, i, h1, h2⟩
        exact ⟨i, h1, h2.1⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => hmeas n
  have e : (fun x : LoopCollection × Loop => nextDrop x.1 x.2) ⁻¹' Iio c =
      {x | ∃ i : Occurrence x.1, surroundsZero (occurrenceLoop i) ∧
        logRadius x.2 - logRadius (occurrenceLoop i) ∈ Ioo 0 c} ∪
      ({x | ∃ i : Occurrence x.1, surroundsZero (occurrenceLoop i) ∧
        0 < logRadius x.2 - logRadius (occurrenceLoop i)}ᶜ ∩ {_x | 0 < c}) := by
    ext x
    set S := {u : ℝ | 0 < u ∧ ∃ i : Occurrence x.1, surroundsZero (occurrenceLoop i) ∧
      u = logRadius x.2 - logRadius (occurrenceLoop i)} with hS
    have hbdd : BddBelow S := ⟨0, fun u hu => hu.1.le⟩
    have hx : nextDrop x.1 x.2 = sInf S := rfl
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, hx]
    by_cases hne : S.Nonempty
    · rw [csInf_lt_iff hbdd hne]
      obtain ⟨u, hu, i, hi, rfl⟩ := hne
      constructor
      · rintro ⟨_, ⟨h1, j, hj, rfl⟩, h2⟩
        exact Or.inl ⟨j, hj, h1, h2⟩
      · rintro (⟨j, hj, h1, h2⟩ | ⟨h1, -⟩)
        · exact ⟨_, ⟨h1, j, hj, rfl⟩, h2⟩
        · exact absurd ⟨i, hi, hu⟩ h1
    · have he := not_nonempty_iff_eq_empty.1 hne
      rw [he, Real.sInf_empty]
      have hno : ¬ ∃ i : Occurrence x.1, surroundsZero (occurrenceLoop i) ∧
          0 < logRadius x.2 - logRadius (occurrenceLoop i) := by
        rintro ⟨i, hi, hu⟩
        exact hne ⟨_, hu, i, hi, rfl⟩
      constructor
      · intro hc
        exact Or.inr ⟨hno, hc⟩
      · rintro (⟨i, hi, h1, h2⟩ | ⟨-, hc⟩)
        · exact absurd ⟨i, hi, h1⟩ hno
        · exact hc
  rw [e]
  exact (hmeas c).union (hall.compl.inter (MeasurableSet.const _))

/-- The kernel of the chain Campbell measure. -/
def chainKernel (Γ : LoopCollection) : Measure (ℝ × ChainShape) :=
  Measure.sum (fun i : Occurrence Γ =>
    let η := occurrenceLoop i
    if surroundsZero η then Measure.dirac
      (logRadius η, normalizedMap η, loopSpan η, nextDrop Γ η) else 0)

theorem chainCampbell_eq (ν : Measure LoopCollection) : chainCampbell ν = ν.bind chainKernel := rfl

/-- **The chain kernel is measurable**, so that `chainCampbell` is a genuine mixture. -/
theorem measurable_chainKernel : Measurable chainKernel := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  let κ : Kernel LoopCollection Loop := countingKernel
  let G : LoopCollection × Loop → ℝ × ChainShape := fun x =>
    (logRadius x.2, normalizedMap x.2, spanZero x.2, nextDrop x.1 x.2)
  have hG : Measurable G := (measurable_logRadius.comp measurable_snd).prodMk
    ((measurable_normalizedMap.comp measurable_snd).prodMk
      ((measurable_spanZero.comp measurable_snd).prodMk measurable_nextDrop))
  have hB : MeasurableSet ({x : LoopCollection × Loop | surroundsZero x.2} ∩ G ⁻¹' A) :=
    (measurable_snd measurableSet_surrounds).inter (hG hA)
  have h1 := Kernel.measurable_kernel_prodMk_left (κ := κ) hB
  convert h1 using 1
  funext Γ
  change chainKernel Γ A = (Measure.sum fun i : Occurrence Γ => Measure.dirac (occurrenceLoop i)) _
  rw [chainKernel, Measure.sum_apply _ hA, Measure.sum_apply _ (measurable_prodMk_left hB)]
  refine tsum_congr fun i => ?_
  rw [Measure.dirac_apply' _ (measurable_prodMk_left hB)]
  simp only
  split_ifs with h
  · have hs : spanZero (occurrenceLoop i) = loopSpan (occurrenceLoop i) := ite_eq_left h
    rw [Measure.dirac_apply' _ hA]
    simp only [indicator, mem_preimage, mem_inter_iff, mem_ofPred_eq, h, true_and, G, hs]
    rfl
  · simp [indicator, h]

end CriticalFK.P170
