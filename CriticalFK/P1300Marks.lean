import CriticalFK.P1300Main
import CriticalFK.P505
import CriticalFK.P659ReadCode
import CriticalFK.P551Marks

/-! P1300: the actual half of the key likelihood, first integrated over the neutral marks. At fixed
marks only the map is random; the marks which belong to one key form a cell. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1300
open I01

theorem seeds_probability : IsProbabilityMeasure seedsLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold seedsLaw; infer_instance

/-- Number of cuts of clocks and of rings at neutral marks. -/
def clockCuts (c : FiniteChartCode) : ℕ :=
  ((mosaicRequests c.key.requests).filter fun q => match q with
    | .sweep _ _ (.mark _ _ _) => true | _ => false).length
def ringCuts (c : FiniteChartCode) : ℕ :=
  ((mosaicRequests c.key.requests).filter fun q => match q with
    | .chunk _ _ _ (.mark _ _ _) | .central _ (.mark _ _ _) => true | _ => false).length

/-- Inverse order of the mark cell of one key. -/
def markUnit (c : FiniteChartCode) (P : ℝ) : ℝ := F05.peelingTime P ^ clockCuts c * P ^ ringCuts c

/-- The maps which carry the chart c with key k at the marks m, with balanced rings. -/
def mapsAt (R : At.Rules) (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) (m : MosaicMarks) :
    Set PalmSample :=
  {x | (At.Realized R c x P m ∧ Balanced c P x m) ∧ At.rawChartKey R c x P m = k}

/-- The marks which belong to one key. -/
def markCell (R : At.Rules) (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) :
    Set MosaicMarks := {m | boundedChartMarks c bound m ∧ pairLaw P (mapsAt R c P k m) ≠ 0}

/-- Mass of one key at fixed marks. -/
def FixedMarks (R : At.Rules) : Prop :=
  At.OnComparisons R fun p _ c bound N => (∀ j, 1 < p.scale j) →
    ∃ (β : Macro → ℝ) (U : Set Macro), FullOpen N U ∧ ContinuousOn β U ∧ (∀ s ∈ U, 0 ≤ β s) ∧
      ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ k,
        KeyOk R p c j k → keyMacro c (p.scale j) k ∈ V → ∀ m ∈ markCell R c bound (p.scale j) k,
          |(pairLaw (p.scale j)).real (mapsAt R c (p.scale j) k m) -
            β (keyMacro c (p.scale j) k) * (markUnit c (p.scale j) * keyWeight c (p.scale j) k)| ≤
            η j * (markUnit c (p.scale j) * keyWeight c (p.scale j) k)

/-- Mass of the marks of one key. -/
def MarkCells (R : At.Rules) : Prop :=
  At.OnComparisons R fun p _ c bound N => (∀ j, 1 < p.scale j) →
    ∃ (γ : Macro → ℝ) (U : Set Macro), FullOpen N U ∧ ContinuousOn γ U ∧ (∀ s ∈ U, 0 ≤ γ s) ∧
      AtomLimit (KeyOk R p c) (fun j => keyMacro c (p.scale j))
        (fun j k => mosaicMarkLaw.real (markCell R c bound (p.scale j) k) * markUnit c (p.scale j))
        (fun _ _ => 1) γ U

/-- Fubini: the mass of a key is the integral over its mark cell. -/
theorem key_mass {R : At.Rules} (hM : MeasurableAt R) {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (hp : IsPrimaryExtraction p) (c : FiniteChartCode) (bound j : ℕ)
    (k : RawChartKey c) :
    MeasurableSet (markCell R c bound (p.scale j) k) ∧
    Measurable (fun m => pairLaw (p.scale j) (mapsAt R c (p.scale j) k m)) ∧
    goodLaw R p c bound j {k} = ∫⁻ m in markCell R c bound (p.scale j) k,
      pairLaw (p.scale j) (mapsAt R c (p.scale j) k m) ∂mosaicMarkLaw := by
  obtain ⟨hr, hk⟩ := hM c (p.scale j)
  obtain ⟨hP0, hfin, hmap⟩ := hp.2.1 j
  have hpr : IsProbabilityMeasure (pairLaw (p.scale j)) := P659.pairLaw_probability P505.ring_law hP0
  have hpl : IsProbabilityMeasure p.law := by
    refine ⟨?_⟩
    rw [← preimage_univ (f := p.finite j), ← Measure.map_apply hfin .univ, hmap, measure_univ]
  have hsd := seeds_probability
  have hsf : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hb : MeasurableSet {m : MosaicMarks | boundedChartMarks c bound m} :=
    measurableSet_setOfPred.2 (P1115.bounded_measurable c bound)
  let E : Set (PalmSample × MosaicMarks) :=
    ({z | At.Realized R c z.1 (p.scale j) z.2} ∩ {z | Balanced c (p.scale j) z.1 z.2}) ∩
      (fun z => At.rawChartKey R c z.1 (p.scale j) z.2) ⁻¹' {k}
  have hE : MeasurableSet E := (hr.inter (balanced_measurable c _)).inter
    (hk (measurableSet_singleton k))
  have hsec : Measurable fun m => pairLaw (p.scale j) (mapsAt R c (p.scale j) k m) :=
    measurable_measure_prodMk_right hE
  have hcell : MeasurableSet (markCell R c bound (p.scale j) k) :=
    hb.inter (hsec (measurableSet_singleton 0)).compl
  refine ⟨hcell, hsec, ?_⟩
  let φ : Ω × MosaicMarks → PalmSample × MosaicMarks := Prod.map (p.finite j) id
  have hφ : Measurable φ := hfin.prodMap measurable_id
  have hφmap : (p.law.prod mosaicMarkLaw).map φ = (pairLaw (p.scale j)).prod mosaicMarkLaw := by
    rw [← hmap, ← Measure.map_prod_map _ _ hfin measurable_id, Measure.map_id]
  have hkey : Measurable (At.finiteKey R p c j) := hk.comp hφ
  have hev : MeasurableSet (At.finiteChartEvent R p c bound j) :=
    (hb.preimage measurable_snd).inter (hr.preimage hφ)
  let B : Set (PalmSample × MosaicMarks) := {z | boundedChartMarks c bound z.2} ∩ E
  have hB : MeasurableSet B := (hb.preimage measurable_snd).inter hE
  have hbz : MeasurableSet {z : Ω × MosaicMarks | Balanced c (p.scale j) (p.finite j z.1) z.2} :=
    (balanced_measurable c _).preimage hφ
  have h1 : goodLaw R p c bound j {k} = ((pairLaw (p.scale j)).prod mosaicMarkLaw) B := by
    rw [goodLaw, Measure.map_apply hkey (measurableSet_singleton k), Measure.restrict_apply' hbz,
      At.finiteChartMeasure, Measure.restrict_apply' hev, ← hφmap, Measure.map_apply hφ hB]
    congr 1
    ext z
    exact ⟨fun h => ⟨h.2.1, ⟨h.2.2, h.1.2⟩, h.1.1⟩, fun h => ⟨⟨h.2.2, h.2.1.2⟩, h.1, h.2.1.1⟩⟩
  rw [h1, Measure.prod_apply_symm hB, ← lintegral_indicator hcell]
  refine lintegral_congr fun m => ?_
  by_cases hm : m ∈ markCell R c bound (p.scale j) k
  · rw [indicator_of_mem hm]
    congr 1
    ext x
    exact ⟨fun h => h.2, fun h => ⟨hm.1, h⟩⟩
  · rw [indicator_of_notMem hm]
    by_cases h : boundedChartMarks c bound m
    · have h0 : pairLaw (p.scale j) (mapsAt R c (p.scale j) k m) = 0 := by
        by_contra hn; exact hm ⟨h, hn⟩
      exact measure_mono_null (fun x hx => hx.2) h0
    · rw [show (fun x => (x, m)) ⁻¹' B = ∅ from eq_empty_of_forall_notMem fun x hx => h hx.1,
        measure_empty]

/-- Rank lists of bounded charts are finitely many. -/
theorem bounded_finite (c : FiniteChartCode) (bound : ℕ) :
    mosaicMarkLaw {m | boundedChartMarks c bound m} < ∞ := by
  have hS := P551.rankBox_finite (mosaicRequests c.key.requests).length bound
  have hsub : {m : MosaicMarks | boundedChartMarks c bound m} ⊆ 
      univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound :=
    fun m hm => ⟨mem_univ _, hm.1.1, hm.2⟩
  refine (measure_mono hsub).trans_lt ?_
  have := seeds_probability
  rw [mosaicMarkLaw, Measure.prod_prod, measure_univ, one_mul]
  exact Measure.count_apply_lt_top.2 hS

theorem actual_of {R : At.Rules} (hM : MeasurableAt R) (h₁ : FixedMarks R) (h₂ : MarkCells R) :
    ActualAtoms R := by
  intro Ω _ p F L hex c hc bound N hN hP
  obtain ⟨β, U₁, ⟨o₁, n₁⟩, c₁, p₁, l₁⟩ := h₁ Ω p F L hex c hc bound N hN hP
  obtain ⟨γ, U₂, ⟨o₂, n₂⟩, c₂, p₂, l₂⟩ := h₂ Ω p F L hex c hc bound N hN hP
  have oU := o₁.inter o₂
  have c₁' := c₁.mono (inter_subset_left (t := U₂))
  have c₂' := c₂.mono (inter_subset_right (s := U₁))
  refine ⟨fun s => β s * γ s, U₁ ∩ U₂, ⟨oU, ?_⟩, c₁'.mul c₂',
    fun s hs => mul_nonneg (p₁ s hs.1) (p₂ s hs.2), fun s hs => ?_⟩
  · rw [compl_inter]; exact measure_union_null n₁ n₂
  obtain ⟨V₁, v₁, s₁, η₁, t₁, e₁⟩ := l₁ s hs.1
  obtain ⟨V₂, v₂, s₂, η₂, t₂, e₂⟩ := l₂ s hs.2
  obtain ⟨W₁, w₁, r₁, -, b₁⟩ := bound_near oU c₁' hs
  obtain ⟨W₂, w₂, r₂, -, b₂⟩ := bound_near oU c₂' hs
  refine ⟨V₁ ∩ V₂ ∩ (W₁ ∩ W₂), (v₁.inter v₂).inter (w₁.inter w₂), ⟨⟨s₁, s₂⟩, r₁, r₂⟩,
    fun j => |η₁ j| * (|γ s| + 1 + |η₂ j|) + (|β s| + 1) * |η₂ j|, ?_, ?_⟩
  · have a₁ : Tendsto (fun j => |η₁ j|) atTop (𝓝 0) := by simpa using t₁.abs
    have a₂ : Tendsto (fun j => |η₂ j|) atTop (𝓝 0) := by simpa using t₂.abs
    simpa using (a₁.mul (tendsto_const_nhds.add a₂)).add (tendsto_const_nhds.mul a₂)
  filter_upwards [e₁, e₂] with j g₁ g₂ k hk hV
  obtain ⟨hcell, hsec, hmass⟩ := key_mass hM p hex.1.1 c bound j k
  have g₂' := g₂ k hk hV.1.2
  have f₁ := b₁ _ hV.2.1
  have f₂ := b₂ _ hV.2.2
  have g₁' := g₁ k hk hV.1.1
  set P := p.scale j
  set s' := keyMacro c P k
  set C := markCell R c bound P k
  have hP0 : 0 < P := by linarith [hP j]
  have hT := peelingTime_pos (hP j)
  have hu : 0 ≤ markUnit c P := by unfold markUnit; positivity
  have hw : 0 ≤ keyWeight c P k := by unfold keyWeight keyScale; positivity
  have hfin : mosaicMarkLaw C < ∞ := (measure_mono fun m hm => hm.1).trans_lt (bounded_finite c bound)
  have hprob : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law hP0
  let f : MosaicMarks → ℝ := fun m => (pairLaw P).real (mapsAt R c P k m)
  have hf : (goodLaw R p c bound j).real {k} = ∫ m in C, f m ∂mosaicMarkLaw := by
    rw [measureReal_def, hmass]
    exact (integral_toReal hsec.aemeasurable (.of_forall fun m => measure_lt_top _ _)).symm
  have hfi : IntegrableOn f C mosaicMarkLaw := by
    have : IsFiniteMeasure (mosaicMarkLaw.restrict C) := ⟨by simpa using hfin⟩
    exact Integrable.mono' (integrable_const 1) hsec.ennreal_toReal.aestronglyMeasurable
      (.of_forall fun m => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  set D := markUnit c P * keyWeight c P k
  have hD : 0 ≤ D := mul_nonneg hu hw
  have hci : IntegrableOn (fun _ => β s' * D) C mosaicMarkLaw := integrableOn_const hfin.ne
  have h3 : |(goodLaw R p c bound j).real {k} - mosaicMarkLaw.real C * (β s' * D)| ≤
      |η₁ j| * D * mosaicMarkLaw.real C := by
    have e : (goodLaw R p c bound j).real {k} - mosaicMarkLaw.real C * (β s' * D) =
        ∫ m in C, (f m - β s' * D) ∂mosaicMarkLaw := by
      rw [integral_sub hfi hci, ← hf, setIntegral_const, smul_eq_mul]
    rw [e, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const hfin fun m hm => ?_
    exact (g₁' m hm).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hD)
  set M := mosaicMarkLaw.real C * markUnit c P
  have g₂'' : |M - γ s'| ≤ |η₂ j| := by
    have : |M - γ s'| ≤ η₂ j := by simpa using g₂'
    exact this.trans (le_abs_self _)
  have hM' : M ≤ |γ s| + 1 + |η₂ j| := by
    have := (abs_le.1 g₂'').2
    have := (abs_le.1 f₂).2
    linarith
  have h4 : |η₁ j| * D * mosaicMarkLaw.real C = |η₁ j| * M * keyWeight c P k := by
    simp only [D, M]; ring
  have h5 : mosaicMarkLaw.real C * (β s' * D) = β s' * M * keyWeight c P k := by
    simp only [D, M]; ring
  rw [h4, h5] at h3
  calc |(goodLaw R p c bound j).real {k} - β s' * γ s' * keyWeight c P k|
      = |((goodLaw R p c bound j).real {k} - β s' * M * keyWeight c P k) +
          β s' * (M - γ s') * keyWeight c P k| := by ring_nf
    _ ≤ |η₁ j| * M * keyWeight c P k + |β s'| * |M - γ s'| * keyWeight c P k := by
        refine (abs_add_le _ _).trans (add_le_add h3 (le_of_eq ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg hw]
    _ ≤ |η₁ j| * (|γ s| + 1 + |η₂ j|) * keyWeight c P k +
          (|β s| + 1) * |η₂ j| * keyWeight c P k := by gcongr
    _ = _ := by ring

end CriticalFK.P1300
