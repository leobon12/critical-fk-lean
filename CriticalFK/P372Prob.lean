import CriticalFK.P372Measurable

/-! P372. Events which fail eventually, normalized costs, and the compactness step common to
all lower tests. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17

/-- If on `A` (any set) the events `F j` fail eventually, their probabilities are in the limit at
most the measure of the rest. -/
theorem limsup_measure_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : ℕ → Set Ω} (hF : ∀ j, MeasurableSet (F j)) {A : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∈ A → ∀ᶠ j in atTop, ω ∉ F j) :
    limsup (fun j => μ (F j)) atTop ≤ 1 - μ A := by
  let G : ℕ → Set Ω := fun n => ⋃ j ≥ n, F j
  have hG : ∀ n, MeasurableSet (G n) := fun n =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hF j
  have hanti : Antitone G := fun m n hmn ω hω => by
    obtain ⟨j, hj, hω⟩ := mem_iUnion₂.1 hω
    exact mem_iUnion₂.2 ⟨j, le_trans hmn hj, hω⟩
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hG n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h1 : limsup (fun j => μ (F j)) atTop ≤ μ (⋂ n, G n) := by
    rw [← hlim.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun n =>
      measure_mono fun ω hω => mem_iUnion₂.2 ⟨n, le_rfl, hω⟩)
  have hS : MeasurableSet (⋂ n, G n) := MeasurableSet.iInter hG
  have h2 : μ A ≤ μ (⋂ n, G n)ᶜ := by
    refine measure_mono_ae ?_
    filter_upwards [h] with ω hω hA hmem
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω hA)
    obtain ⟨j, hj, hωj⟩ := mem_iUnion₂.1 (mem_iInter.1 hmem n)
    exact hn j hj hωj
  have h3 : μ (⋂ n, G n) = 1 - μ (⋂ n, G n)ᶜ := by
    rw [← prob_compl_eq_one_sub hS.compl, compl_compl]
  rw [h3] at h1
  exact h1.trans (tsub_le_tsub_left h2 1)

/-- Increasing events which exhaust the space almost surely. No measurability is needed. -/
theorem exists_large {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} (hA : Monotone A) (h : ∀ᵐ ω ∂μ, ∃ n, ω ∈ A n) {η : ℝ} (hη : 0 < η) :
    ∃ n, 1 - μ (A n) ≤ ENNReal.ofReal η := by
  have h1 : 1 ≤ ⨆ n, μ (A n) := by
    rw [← hA.measure_iUnion, ← measure_univ (μ := μ)]
    refine measure_mono_ae ?_
    filter_upwards [h] with ω hω _
    exact mem_iUnion.2 hω
  have h2 : 1 - ENNReal.ofReal η < ⨆ n, μ (A n) :=
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.2 hη).ne').trans_le h1
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 h2
  exact ⟨n, tsub_le_iff_tsub_le.1 hn.le⟩

variable {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W}

theorem cost_eq (hpos : E.PositiveUnits) (ω : Ω) (j : ℕ) (w : W j) :
    E.cost ω j w = (E.edges ω j w : ℝ≥0∞) / ENNReal.ofReal (E.denominator j) := by
  rw [PassageData.cost, ENNReal.ofReal_div_of_pos (hpos j), ENNReal.ofReal_natCast]

/-- A normalized budget below `t` has a witness. -/
theorem exists_witness (hpos : E.PositiveUnits) {ω : Ω} {j : ℕ} {P : C(unitInterval, O) → Prop}
    {t : ℝ≥0∞} (h : (⨅ (w : W j) (_ : E.available ω j w) (_ : P (E.draw ω j w)),
      (E.edges ω j w : ℝ≥0∞)) / ENNReal.ofReal (E.denominator j) < t) :
    ∃ w : W j, E.available ω j w ∧ P (E.draw ω j w) ∧ E.cost ω j w < t := by
  have h0 : ENNReal.ofReal (E.denominator j) ≠ 0 := (ENNReal.ofReal_pos.2 (hpos j)).ne'
  rw [ENNReal.div_lt_iff (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨w, hw, hP, h⟩ := h
  refine ⟨w, hw, hP, ?_⟩
  rwa [cost_eq hpos, ENNReal.div_lt_iff (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)]

/-- Bounded-budget walks in a compact set, again and again, have a limit pair of ends which the
lower comparison charges. -/
theorem limit_pair {ω : Ω} {d : P02.Distance O} {c : ℝ≥0} (hL : LowerAt E d c ω)
    {K : Set O} (hK : IsCompact K) {P : Set (O × O)} (hP : IsCompact P) {t : ℝ≥0}
    (h : ∃ᶠ j in atTop, ∃ w : W j, E.available ω j w ∧ range (E.draw ω j w) ⊆ K ∧
      (E.draw ω j w 0, E.draw ω j w 1) ∈ P ∧ E.cost ω j w ≤ t) :
    ∃ p ∈ P, (c : ℝ≥0∞) * d p ≤ t := by
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop h
  choose w hw hr hP' hc using h
  obtain ⟨⟨x, y⟩, hxy, ψ, hψ, hlim⟩ := hP.tendsto_subseq hP'
  rw [Prod.tendsto_iff] at hlim
  have hin : ∀ n t, E.draw ω _ (w n) t ∈ K := fun n t => hr n ⟨t, rfl⟩
  have hprot : Protected E ω (φ ∘ ψ) (fun n => w (ψ n)) K x y :=
    ⟨hφ.comp hψ, hK, hK.isClosed.mem_of_tendsto hlim.1 (Eventually.of_forall fun n => hin _ _),
      hK.isClosed.mem_of_tendsto hlim.2 (Eventually.of_forall fun n => hin _ _),
      fun n => hw _, hlim.1, hlim.2, fun V _ hV => Eventually.of_forall fun n => (hr _).trans hV⟩
  refine ⟨_, hxy, (hL _ _ K x y hprot t (Eventually.of_forall fun n => hc _)).trans ?_⟩
  exact (liminf_le_liminf (Eventually.of_forall fun n => hc (ψ n))).trans_eq (liminf_const _)

/-- Positive advance over a compact set of pairs off the diagonal. -/
theorem exists_advance {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d) {P : Set (O × O)}
    (hP : IsCompact P) (hne : ∀ p ∈ P, p.1 ≠ p.2) :
    ∃ n : ℕ, ∀ p ∈ P, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ d p := by
  rcases P.eq_empty_or_nonempty with rfl | hPn
  · exact ⟨0, fun p hp => absurd hp (notMem_empty p)⟩
  obtain ⟨p, hp, hmin⟩ := hP.exists_isMinOn hPn d.continuous.continuousOn
  have h0 : d p ≠ 0 := fun h => hne p hp (hd.metric.2.1 _ _ h)
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0
  refine ⟨n, fun q hq => le_trans ?_ (hmin hq)⟩
  refine le_trans ?_ hn.le
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ENNReal.inv_le_inv.2 ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end CriticalFK.P372
