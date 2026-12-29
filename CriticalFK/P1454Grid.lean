import CriticalFK.P568Plan

/-! P1454: the finite grid of the actual ordinary shell estimate (`P568.Gap5`). At each N the
countable cover is replaced by a finite prefix of the codes, with an error 1/(N+1) for the first
N+1 sets of a compact exhaustion of the plane without the marks 0 and 1. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1454
open I01 P568

/-- The first m codes, filtered by the label range, the radius bound and the marks. -/
def prefixCodes (p : Parameters) (N m : ℕ) : Finset S15.GridCode :=
  ((Finset.range m).preimage Encodable.encode Encodable.encode_injective.injOn).filter
    (admissible p N)

theorem mem_prefixCodes {p : Parameters} {N m : ℕ} {c : S15.GridCode} :
    c ∈ prefixCodes p N m ↔ Encodable.encode c < m ∧ admissible p N c := by
  simp [prefixCodes]

theorem prefixCodes_mono (p : Parameters) (N : ℕ) : Monotone (prefixCodes p N) := by
  intro a b h c hc
  rw [mem_prefixCodes] at hc ⊢
  exact ⟨hc.1.trans_le h, hc.2⟩

/-- The deterministic counting condition for a finite set of codes. -/
def counts (p : Parameters) (K : Set ℂ) (N : ℕ) (S : Finset S15.GridCode) : Prop :=
  ∀ z ∈ K, p.density * N ≤
    ((S.filter (fun c => z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ)

theorem counts_mono {p : Parameters} {K : Set ℂ} {N : ℕ} {S T : Finset S15.GridCode}
    (h : S ⊆ T) (hS : counts p K N S) : counts p K N T := fun z hz =>
  (hS z hz).trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h))

/-- The successful aligned codes of the prefix. -/
def selected (p : Parameters) (N m : ℕ) (v : Record) : Finset S15.GridCode :=
  (prefixCodes p N m).filter (fun c => v.1 ∈ aligned p c ∧ v.2 c = true)

def finiteBad (p : Parameters) (K : Set ℂ) (N m : ℕ) : Set Record :=
  {v | ¬ counts p K N (selected p N m v)}

theorem finiteBad_antitone (p : Parameters) (K : Set ℂ) (N : ℕ) :
    Antitone (finiteBad p K N) := fun _ _ h _ hv hc =>
  hv (counts_mono (Finset.filter_subset_filter _ (prefixCodes_mono p N h)) hc)

theorem finiteBad_mono {p : Parameters} {K L : Set ℂ} (h : K ⊆ L) (N m : ℕ) :
    finiteBad p K N m ⊆ finiteBad p L N m := fun _ hv hc => hv fun z hz => hc z (h hz)

theorem iInter_finiteBad (p : Parameters) (K : Set ℂ) (N : ℕ) :
    ⋂ m, finiteBad p K N m = bad p K N := by
  ext v
  rw [mem_iInter]
  constructor
  · rintro hv ⟨S, hS, hc⟩
    refine hv (S.sup Encodable.encode + 1) (counts_mono (fun c hcS => ?_) hc)
    obtain ⟨ha, hal, hs⟩ := hS c hcS
    exact Finset.mem_filter.2 ⟨mem_prefixCodes.2
      ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode) hcS), ha⟩, hal, hs⟩
  · intro hv m hc
    refine hv ⟨selected p N m v, fun c hcS => ?_, hc⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hcS
    exact ⟨(mem_prefixCodes.1 h1).2, h2⟩

/-- Only finitely many selections occur, so the finite cover event is Borel for every K. -/
theorem measurableSet_finiteBad {p : Parameters} (hp : ∀ c, MeasurableSet (aligned p c))
    (K : Set ℂ) (N m : ℕ) : MeasurableSet (finiteBad p K N m) := by
  have hsel : ∀ T : Finset S15.GridCode, MeasurableSet {v : Record | selected p N m v = T} := by
    intro T
    have hc : ∀ c, MeasurableSet {v : Record | v.1 ∈ aligned p c ∧ v.2 c = true} := fun c =>
      have h2 : Measurable (fun v : Record => v.2 c) := (measurable_pi_apply c).comp measurable_snd
      (measurable_fst (hp c)).inter (h2 (measurableSet_singleton true))
    have : {v : Record | selected p N m v = T} =
        ⋂ c, {v : Record | (c ∈ prefixCodes p N m ∧ (v.1 ∈ aligned p c ∧ v.2 c = true)) ↔ c ∈ T} := by
      ext v
      simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff, selected, Finset.mem_filter]
    rw [this]
    refine MeasurableSet.iInter fun c => ?_
    by_cases h1 : c ∈ prefixCodes p N m <;> by_cases h2 : c ∈ T <;>
      simp only [h1, h2, true_and, false_and, iff_true, iff_false]
    · exact hc c
    · exact (hc c).compl
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _
  have : finiteBad p K N m = ⋃ T : {T : Finset S15.GridCode // ¬ counts p K N T},
      {v : Record | selected p N m v = T.1} := by
    ext v
    simp [finiteBad]
  rw [this]
  exact MeasurableSet.iUnion fun T => hsel T.1

/-- Compact exhaustion of the plane without 0 and 1. -/
def exhaustion (j : ℕ) : Set ℂ :=
  Metric.closedBall 0 j \ (Metric.ball 0 (1 / ((j:ℝ) + 1)) ∪ Metric.ball 1 (1 / ((j:ℝ) + 1)))

theorem exhaustion_markFree (j : ℕ) : MarkFree (exhaustion j) := by
  have h : (0:ℝ) < 1 / ((j:ℝ) + 1) := by positivity
  exact ⟨(isCompact_closedBall _ _).diff (Metric.isOpen_ball.union Metric.isOpen_ball),
    fun h0 => h0.2 (Or.inl (Metric.mem_ball_self h)),
    fun h1 => h1.2 (Or.inr (Metric.mem_ball_self h))⟩

theorem subset_exhaustion {K : Set ℂ} (hK : MarkFree K) : ∃ j, K ⊆ exhaustion j := by
  obtain ⟨hc, h0, h1⟩ := hK
  have hsep : ∀ a : ℂ, a ∉ K → ∃ e : ℝ, 0 < e ∧ ∀ z ∈ K, e ≤ dist z a := by
    intro a ha
    obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.1 hc.isClosed.isOpen_compl a ha
    exact ⟨e, he, fun z hz => not_lt.1 fun hlt => hs (Metric.mem_ball.2 hlt) hz⟩
  obtain ⟨a, ha, haK⟩ := hsep 0 h0
  obtain ⟨b, hb, hbK⟩ := hsep 1 h1
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0:ℂ)
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨j, hj1, hj2, hj3⟩ := ((hlim.eventually (gt_mem_nhds ha)).and
    ((hlim.eventually (gt_mem_nhds hb)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)))).exists
  refine ⟨j, fun z hz => ⟨Metric.closedBall_subset_closedBall hj3 (hR hz), ?_⟩⟩
  rintro (h | h)
  · exact absurd (Metric.mem_ball.1 h) (not_lt.2 (hj1.le.trans (haK z hz)))
  · exact absurd (Metric.mem_ball.1 h) (not_lt.2 (hj2.le.trans (hbK z hz)))

/-- One prefix length for each N, good for all compacts of the exhaustion up to N. -/
theorem exists_length {p : Parameters} (hp : ∀ c, MeasurableSet (aligned p c))
    (ν : Measure Record) [IsFiniteMeasure ν] (N : ℕ) :
    ∃ m, ∀ j ≤ N, ν (finiteBad p (exhaustion j) N m) ≤
      ν (bad p (exhaustion j) N) + ENNReal.ofReal (1 / ((N:ℝ) + 1)) := by
  have h : ∀ j, ∀ᶠ m in atTop, ν (finiteBad p (exhaustion j) N m) ≤
      ν (bad p (exhaustion j) N) + ENNReal.ofReal (1 / ((N:ℝ) + 1)) := by
    intro j
    have ht := tendsto_measure_iInter_atTop (μ := ν)
      (fun m => (measurableSet_finiteBad hp (exhaustion j) N m).nullMeasurableSet)
      (finiteBad_antitone p (exhaustion j) N) ⟨0, measure_ne_top _ _⟩
    rw [iInter_finiteBad] at ht
    have hlt : ν (bad p (exhaustion j) N) <
        ν (bad p (exhaustion j) N) + ENNReal.ofReal (1 / ((N:ℝ) + 1)) :=
      ENNReal.lt_add_right (measure_ne_top _ _)
        (ENNReal.ofReal_pos.2 (by positivity)).ne'
    exact (ht.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
  exact (((Set.finite_Iic N).eventually_all (l := atTop)).2 fun j _ => h j).exists

theorem tendsto_finiteBad {p : Parameters} {ν : Measure Record} {m : ℕ → ℕ}
    (hm : ∀ N, ∀ j ≤ N, ν (finiteBad p (exhaustion j) N (m N)) ≤
      ν (bad p (exhaustion j) N) + ENNReal.ofReal (1 / ((N:ℝ) + 1)))
    (hν : ∀ K : Set ℂ, MarkFree K → Tendsto (fun N : ℕ => ν (bad p K N)) atTop (𝓝 0))
    {K : Set ℂ} (hK : MarkFree K) :
    Tendsto (fun N : ℕ => ν (finiteBad p K N (m N))) atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ := subset_exhaustion hK
  have he : Tendsto (fun N : ℕ => ENNReal.ofReal (1 / ((N:ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs := (hν _ (exhaustion_markFree j)).add he
  rw [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop j] with N hN
  exact (measure_mono (finiteBad_mono hj N (m N))).trans (hm N j hN)

theorem Gap5_of : CriticalFK.P568.Gap5 := by
  intro Ω _ x y p hp hl hr hprob hbad
  obtain ⟨hal, hov, hst, -⟩ := hl
  choose m hm using fun N => exists_length hal ((ordinaryProposalLaw x).map (actualRecord x y)) N
  refine ⟨⟨fun N => prefixCodes p N (m N), aligned p, p.density, p.rate, multiplicity p⟩,
    hp.2.2.1, hp.2.2.2, ?_, hal, ?_, ?_, ?_⟩
  · intro N c hc
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_prefixCodes.1 hc).2
    exact ⟨h1, h2, h3, h4⟩
  · exact Eventually.of_forall fun ω N => hov _ _ fun c hc => (Finset.mem_filter.1 hc).2
  · exact fun c r hs => Eventually.of_forall fun ω h => hst c r hs _ h
  · intro K hK
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_finiteBad hm hbad hK) (fun _ => zero_le) fun N => ?_
    refine le_trans (measure_mono ?_) (Measure.le_map_apply hr.aemeasurable _)
    intro ω hω hc
    refine hω fun z hz => (hc z hz).trans ?_
    refine Nat.cast_le.2 (Finset.card_le_card fun c hcs => ?_)
    obtain ⟨hsel, hhole⟩ := Finset.mem_filter.1 hcs
    obtain ⟨hpre, hali, hsuc⟩ := Finset.mem_filter.1 hsel
    exact Finset.mem_filter.2 ⟨hpre, ⟨(of_decide_eq_true hsuc).2, hali⟩, hhole⟩

end CriticalFK.P1454

#print axioms CriticalFK.P1454.Gap5_of
