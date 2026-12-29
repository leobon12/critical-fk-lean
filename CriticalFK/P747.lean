import CriticalFK.P747Glue

/-! P747: `P495.Gap6`. The couplings over the discrete cores are glued, and the probability of the
Borel base event tends to one along the lifted sequence. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P747
open P495 S48 S09 S08 ST3

/-- The discrete part of a finite marked sample: a countable type. -/
abbrev Core := Σ n : ℕ+, Σ c : ST1.F n,
  ST1.Interface (ST1.representative c).1.val (ST1.representative c).2 × Bool

def core (x : FiniteMarked) : Core := ⟨x.1.1, x.1.2.1, x.2⟩

/-- Every core carries the corner marks. -/
def anchor (u : Core) : FiniteMarked := ⟨⟨u.1, u.2.1, ST1.cornerMarks _⟩, u.2.2⟩

theorem core_measurableSet (u : Core) : MeasurableSet {x | core x = u} := by
  have h : Measurable (fun x : FiniteMarked => decide (core x = u)) :=
    P191.measurable_of_code _ fun _ _ _ _ _ _ => rfl
  convert h (measurableSet_singleton true) using 1
  ext x
  simp

theorem remark_anchor (x : FiniteMarked) : remark (anchor (core x)) x.1.2.2 = x := rfl

theorem resampling_anchor (x : FiniteMarked) :
    finiteResampling (anchor (core x)) = finiteResampling x := rfl

theorem baseGood_anchor {L ε} (T : RoundSelector L ε) (x : FiniteMarked) (r : CutRecord) :
    (anchor (core x), r) ∈ baseGood T ↔ (x, r) ∈ baseGood T := by
  have h := T.marks_event (anchor (core x)) x.1.2.2 r
  rw [remark_anchor] at h
  have hn : planNumeric (20 * ε) (anchor (core x)) r ↔ planNumeric (20 * ε) x r := Iff.rfl
  exact and_congr (by change _ = true ↔ _ = true; rw [h]) hn

/-- One index: a joint law of the finite sample and the record becomes a coupling of the two
resampled marginals; only the base event and the marks can fail. -/
theorem couple_fixed (hF : Measurable finiteResampling)
    (hS : ∀ side, Measurable (fun r => sphereResampling r side))
    (hker : CoreKernelFacts) (hrec : RecoveryFacts) (hpush : PushBoundFacts)
    {L : ST2.State × Loop → ℝ} {ε : ℝ} (hε : 0 < ε) (h3 : 3 * ε ≤ 1) (T : RoundSelector L ε)
    (side : Bool) (π : Measure (FiniteMarked × CutRecord)) [IsProbabilityMeasure π]
    (hgood : ∀ᵐ q ∂π, RecordGood q.2 ∧ PlanLengths L q.2) (hside : ∀ᵐ q ∂π, q.1.2.2 = side) :
    ∃ Q : Measure (FiniteMarked × SphereMarked),
      Q.map Prod.fst = (π.map Prod.fst).bind finiteResampling ∧
      Q.map Prod.snd = (π.map Prod.snd).bind (fun r => sphereResampling r side) ∧
      Q {z | ¬ P191.SidesNear (20 * ε) z.1 z.2} ≤ π (baseGood T)ᶜ + ENNReal.ofReal (12 * ε) := by
  let C : Core → Set (FiniteMarked × CutRecord) := fun u => {q | core q.1 = u}
  have hC (u : Core) : MeasurableSet (C u) := measurable_fst (core_measurableSet u)
  have hgu (u : Core) : ∀ᵐ r ∂(π.restrict (C u)).map Prod.snd, RecordGood r ∧ PlanLengths L r := by
    have := P189.record_standard
    exact P192.ae_map_push measurable_snd (ae_restrict_of_ae hgood)
  choose Q h₁ h₂ h₃ using fun u => piece hker hrec hpush hε h3 T (anchor u)
    ((π.restrict (C u)).map Prod.snd) (hgu u)
  have hG := baseGood_measurable hrec T
  refine ⟨Measure.sum Q, glue π hC ?_ ?_ hF (hS side) ?_ ?_ hG.compl ?_⟩
  · intro u v huv
    exact Set.disjoint_left.2 fun q hu hv => huv (Eq.trans (Eq.symm hu) hv)
  · exact eq_univ_of_forall fun q => mem_iUnion.2 ⟨core q.1, rfl⟩
  · intro u A hA
    rw [h₁ u A hA, lintegral_map measurable_const measurable_snd]
    refine setLIntegral_congr_fun (hC u) fun q hq => ?_
    change core q.1 = u at hq
    subst hq
    rfl
  · intro u A hA
    have hm : Measurable (fun r => sphereResampling r (anchor u).2.2 A) :=
      (Measure.measurable_coe hA).comp (hS _)
    rw [h₂ u A hA, lintegral_map hm measurable_snd]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (hC u), ae_restrict_of_ae hside] with q hq hs
    change core q.1 = u at hq
    subst hq
    change sphereResampling q.2 q.1.2.2 A = _
    rw [hs]
  · intro u
    refine (h₃ u).trans (le_of_eq ?_)
    have hD : MeasurableSet {r | (anchor u, r) ∉ baseGood T} :=
      (measurable_prodMk_left hG).compl
    rw [Measure.map_apply measurable_snd hD, Measure.map_apply measurable_snd MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply (measurable_snd hD)]
    congr 2
    ext q
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff]
    constructor
    · rintro ⟨h, hq⟩
      change core q.1 = u at hq
      subst hq
      exact ⟨rfl, fun hh => h ((baseGood_anchor T q.1 q.2).2 hh)⟩
    · rintro ⟨hq, h⟩
      change core q.1 = u at hq
      subst hq
      exact ⟨fun hh => h ((baseGood_anchor T q.1 q.2).1 hh), rfl⟩

/-- Along the lifted sequence the base event holds eventually, almost surely. -/
theorem base_eventually (hrec : RecoveryFacts) (hC : CriticalFK.S48.CollarTransfer)
    (hO : CriticalFK.S48.BoundaryOrientation) {L : ST2.State × Loop → ℝ} {ε : ℝ} (hε : 0 < ε)
    (T : RoundSelector L ε) {n : ℕ → ℕ} (hn : StrictMono n) {x : ℕ → FiniteMarked}
    {c : ℕ → P191.CutCode} {r : CutRecord} (hr : RecordGood r) (hL : PlanLengths L r)
    (hcut : ∀ j, FiniteCut (x j) (c j)) (hsize : ∀ j, ((x j).1.1 : ℕ) = n j + 1)
    (hnear : ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j + 1) (c j) (recordPair r)) :
    ∀ᶠ j in atTop, (x j, r) ∈ baseGood T := by
  have ht : Tendsto (fun j => n j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ _) hn.tendsto_atTop
  filter_upwards [seamed_along hC hO hr ht hcut hsize hnear (ε := ε / 8) (by positivity),
    hrec.2.1 r hr _ ht x c hcut hsize hnear (20 * ε) (by positivity)] with j h₁ h₂
  exact ⟨T.covers (x j) r hr hL h₁, h₂⟩

theorem Gap6_of : CriticalFK.P495.Gap6 := by
  intro hfin hsph hsel hker hrec hpush hC hO a b ha hab side n hn J hJ R hR ε hε
  have := hR.prob
  obtain ⟨L, hLm, hL⟩ := record_borel_lengths hJ.palm hJ.pair (hJ.good.mono fun _ h => h.valid)
  let δ : ℝ := min (ε / 100) (1 / 6)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 100 := min_le_left _ _
  have hδ3 : 3 * δ ≤ 1 := by
    have : δ ≤ 1 / 6 := min_le_right _ _
    linarith
  obtain ⟨T⟩ := hsel L hLm δ hδ
  have hG := baseGood_measurable hrec T
  have hr₂ : Measurable (fun x : PlanCutSpace => x.2.2) := measurable_snd.snd
  have hrj (j : ℕ) : Measurable (fun x : PlanCutSpace => (x.1 j, x.2.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk hr₂
  have hLR : ∀ᵐ x ∂ R, PlanLengths L x.2.2 := by
    refine ae_of_ae_map (p := PlanLengths L) hr₂.aemeasurable ?_
    rw [hR.right]
    exact Measure.ae_smul_measure (ae_restrict_of_ae hL) _
  let S : ℕ → Set PlanCutSpace := fun j => (fun x => (x.1 j, x.2.2)) ⁻¹' (baseGood T)ᶜ
  have hS (j : ℕ) : MeasurableSet (S j) := hrj j hG.compl
  have hev : ∀ᵐ x ∂ R, ∀ᶠ j in atTop, x ∉ S j := by
    filter_upwards [hR.good, hLR] with x hx hl
    refine (base_eventually hrec hC hO hδ T hn hx.1 hl (fun j => (hx.2.1 j).1)
      (fun j => (hx.2.1 j).2.2) hx.2.2).mono fun j hj hs => hs hj
  have hlim : Tendsto (fun j => R (S j)) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := R) atTop
      (A := ∅) MeasurableSet.empty hS (hev.mono fun x hx => hx.mono fun j hj => by simp [hj])
    simpa using h
  have hhalf : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [hlim.eventually (gt_mem_nhds hhalf)] with j hj
  let π : Measure (FiniteMarked × CutRecord) := R.map (fun x => (x.1 j, x.2.2))
  have hπ : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (hrj j).aemeasurable).2 inferInstance
  have hπ₁ : π.map Prod.fst = normalizedFinite (finiteSideWindow a b side (n j)) := by
    rw [Measure.map_map measurable_fst (hrj j)]
    exact hR.left j
  have hπ₂ : π.map Prod.snd = normalizedFinite (recordWindow J a b) := by
    rw [Measure.map_map measurable_snd (hrj j)]
    exact hR.right
  have hg : ∀ᵐ q ∂π, RecordGood q.2 ∧ PlanLengths L q.2 := by
    refine ae_of_ae_map (p := fun r => RecordGood r ∧ PlanLengths L r)
      measurable_snd.aemeasurable ?_
    rw [hπ₂]
    exact Measure.ae_smul_measure (ae_restrict_of_ae (hJ.good.and hL)) _
  have hs : ∀ᵐ q ∂π, q.1.2.2 = side := by
    refine (ae_map_iff (hrj j).aemeasurable
      ((measurable_finiteSide.comp measurable_fst) (measurableSet_singleton side))).2 ?_
    exact hR.good.mono fun x hx => (hx.2.1 j).2.1
  obtain ⟨Q, hQ₁, hQ₂, hQ⟩ := couple_fixed hfin.1 hsph.1 hker hrec hpush hδ hδ3 T side π hg hs
  rw [hπ₁, hfin.2 a b side (n j)] at hQ₁
  rw [hπ₂, hsph.2 J hJ a b ha hab side] at hQ₂
  refine ⟨Q, ?_, hQ₁, hQ₂, ?_⟩
  · refine (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 ?_
    rw [hQ₁, ← hπ₁]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hπ
  · have hle : 20 * δ ≤ ε := by linarith
    have hsub : {z : FiniteMarked × SphereMarked | ¬ P191.SidesNear ε z.1 z.2} ⊆
        {z | ¬ P191.SidesNear (20 * δ) z.1 z.2} :=
      fun z hz h => hz (P191.SidesNear.mono hle h)
    refine (measure_mono hsub).trans (hQ.trans ?_)
    have h₁ : π (baseGood T)ᶜ ≤ ENNReal.ofReal (ε / 2) := by
      rw [Measure.map_apply (hrj j) hG.compl]
      exact hj.le
    refine (add_le_add h₁ (ENNReal.ofReal_le_ofReal
      (show 12 * δ ≤ ε / 2 by linarith))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

#print axioms Gap6_of
end CriticalFK.P747
