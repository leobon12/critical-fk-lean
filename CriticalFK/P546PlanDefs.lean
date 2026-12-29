import CriticalFK.P546Clauses
import CriticalFK.I01StatementsActualConversion
import CriticalFK.I01StatementsActual9
import CriticalFK.I01StatementsOrdinaryShortcuts

/-! P546: common words of the plan for the covers of `I01.OrdinaryShortcutInput` and `I01.ShortcutTransfer_actual`.
One trial annulus (1/2 < |z| < 5) contains the buffers of the prototype geometry and of the wider one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P546
open I01

/-- The geometry of the covers: the band 9/10 < |z| < 21/10 around the prototype band 1 < |z| < 2. -/
def wideGeometry : S15.ShellGeometry := ⟨9/10, 21/10, 1/4, 4, 1/100, 2, 20, 0⟩

/-- The annulus in which a trial reads the fields, in shell coordinates. -/
def trialWindow : Window :=
  ⟨{z : ℂ | 1/2 < ‖z‖ ∧ ‖z‖ < 5},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- The compact annulus around the prototype centre in which tests are read. -/
def trialBand : Set ℂ := {z | 3/5 ≤ dist z 10 ∧ dist z 10 ≤ 9/2}

/-- The annulus of the shell c in the plane. -/
def trialAnnulus (c : S15.GridCode) : Set ℂ :=
  {z | (actualShell c).radius / 2 < dist z (actualShell c).center ∧
    dist z (actualShell c).center < 5 * (actualShell c).radius}

/-- The whole disk of the trial lies in the open set O (for the chart: it avoids the marks 0 and 1). -/
def Clear (O : Set ℂ) (c : S15.GridCode) : Prop :=
  Metric.closedBall (actualShell c).center (5 * (actualShell c).radius) ⊆ O

/-- The two fields in the coordinates and in the height of the shell c. -/
def trialPair (c : S15.GridCode) (F : PlaneField × S10.AuxiliaryField) : S15.LocalPair trialWindow :=
  S15.zoomPair trialWindow (actualShell c).center (actualShell c).radius
    ((actualShell c).label * Real.log 2) F.1 F.2

/-- What a trial reads: the two fields in the annulus and all profiles supported in the compact annulus. -/
abbrev Reading := S15.LocalPair trialWindow × PassageProfiles

/-- The reading of the prototype band in the maps at offset i. -/
def prototypeReading {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ)
    (ω : OrdinaryFieldSample Ω) : Reading :=
  (S15.zoomPair trialWindow 10 1 0 (x.field ω.1) ω.2.1,
    (fun q => (ordinaryProfiles x ξ i ω.1).1 (supportCoordinate trialBand q),
     fun q => (ordinaryProfiles x ξ i ω.1).2 (supportCoordinate trialBand q)))

/-- The reading of the shell c in the maps at offset 0: tests are moved by w ↦ centre + r (w - 10), and costs are
divided by the weight of the label (as X in `I01.OrdinaryKernelConversion`, m = 0). -/
def shellReading {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (c : S15.GridCode)
    (ω : OrdinaryFieldSample Ω) : Reading :=
  let s := actualShell c
  let z : ℂ := s.center - s.radius * 10
  let u := ENNReal.ofReal (S18.weight ξ s.label)
  (trialPair c (ordinaryFields x ω),
    (fun q => movedTest z s.radius (ordinaryProfiles x ξ 0 ω.1).1 (supportCoordinate trialBand q) / u,
     fun q => movedTest z s.radius (ordinaryProfiles x ξ 0 ω.1).2 (supportCoordinate trialBand q) / u))

/-- Finitely many good trials with labels in G and radii at most ρ, whose holes cover K. -/
def TrialCover (O K : Set ℂ) (G : Finset ℤ) (ρ : ℝ) (good : S15.GridCode → Prop) : Prop :=
  ∃ S : Finset S15.GridCode,
    (∀ c ∈ S, (actualShell c).label ∈ G ∧ (actualShell c).radius ≤ ρ ∧ Clear O c ∧ good c) ∧
    ∀ z ∈ K, ∃ c ∈ S, dist z (actualShell c).center < (actualShell c).radius / 2

theorem TrialCover.mono {O K : Set ℂ} {G : Finset ℤ} {ρ : ℝ} {p p' : S15.GridCode → Prop}
    (h : TrialCover O K G ρ p) (hp : ∀ c, Clear O c → p c → p' c) : TrialCover O K G ρ p' := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨S, fun c hc => ⟨(h1 c hc).1, (h1 c hc).2.1, (h1 c hc).2.2.1, hp c (h1 c hc).2.2.1 (h1 c hc).2.2.2⟩, h2⟩

theorem radius_pos (c : S15.GridCode) : 0 < (actualShell c).radius := by
  change 0 < ((2 : ℕ) : ℝ) ^ (-(c.1 : ℤ)); positivity

/-- The trials of a cover, as shells of any geometry with hole at least 1/2 and enlargement at most 5. -/
theorem TrialCover.shells {K : Set prototypeChart.1} {G : Finset ℤ} {ρ : ℝ} {p : S15.GridCode → Prop}
    (g : S15.ShellGeometry) (h1 : 1/2 ≤ g.inner - g.clearance) (h2 : g.enlargement ≤ 5)
    (h : TrialCover prototypeChart.1 (Subtype.val '' K) G ρ p) :
    ∃ S : Finset S15.Shell, (∀ s ∈ S, s.label ∈ G) ∧ S17.Covers g K S ρ ∧
      ∀ s ∈ S, ∃ c, s = actualShell c ∧ p c := by
  obtain ⟨S, hS, hK⟩ := h
  refine ⟨S.image actualShell, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    exact (hS c hc).1
  · intro z hz
    obtain ⟨c, hc, hd⟩ := hK _ ⟨z, hz, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ hc, ?_⟩
    have hr := radius_pos c
    change dist z.1 (actualShell c).center < (g.inner - g.clearance) * (actualShell c).radius
    nlinarith
  · intro s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    have hr := radius_pos c
    exact ⟨hr, (hS c hc).2.1, (Metric.closedBall_subset_closedBall (by nlinarith)).trans (hS c hc).2.2.1⟩
  · intro s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨c, rfl, (hS c hc).2.2.2⟩

theorem fields_measurable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) : Measurable (ordinaryFields x) :=
  ((P519.field_measurable x hx.2.2.2.1 hx.2.2.2.2.1).comp measurable_fst).prodMk measurable_snd.fst

/-- Outer measures do not decrease under the extension by the companion field, also for sets which are not known to
be measurable. -/
theorem law_le_extension (hf : OrdinaryFieldExtension_repaired) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (s : Set Ω) :
    x.law s ≤ ordinaryFieldLaw x (Prod.fst ⁻¹' s) := by
  have ht := P513.measurable_ordinaryFieldTarget x hx.2.2.2.1
  have hmap := (hf Ω x hx).2.1
  have hp : IsProbabilityMeasure x.law := hx.2.1
  rcases P513.companion_cases with h | h
  · have hl := P513.fieldLaw_eq x hx.2.2.2.1
    set κ := (P705.paintedKernel .marks).comap x.limit hx.2.2.2.1 with hκ
    have hκm : IsMarkovKernel κ := inferInstance
    set M := toMeasurable (ordinaryFieldLaw x) (Prod.fst ⁻¹' s) with hM
    have hMm : MeasurableSet M := measurableSet_toMeasurable _ _
    rw [← measure_toMeasurable (Prod.fst ⁻¹' s), ← hM, hl, Measure.compProd_apply hMm]
    have hsub : s ⊆ {ω | 1 ≤ κ ω (Prod.mk ω ⁻¹' M)} := by
      intro ω hω
      have : Prod.mk ω ⁻¹' M = univ := eq_univ_of_forall fun w => subset_toMeasurable _ _ hω
      change 1 ≤ κ ω (Prod.mk ω ⁻¹' M)
      rw [this, measure_univ]
    refine (measure_mono hsub).trans ?_
    have hk : Measurable fun ω => κ ω (Prod.mk ω ⁻¹' M) := Kernel.measurable_kernel_prodMk_left hMm
    simpa using mul_meas_ge_le_lintegral (μ := x.law) hk 1
  · exfalso
    have h0 : ordinaryFieldLaw x = 0 := by
      unfold ordinaryFieldLaw plainOrdinaryFieldLaw
      simp [h]
    rw [h0, Measure.map_zero] at hmap
    exact hp.ne_zero _ hmap.symm

theorem trialPair_measurable (c : S15.GridCode) : Measurable (trialPair c) :=
  P519.zoomPair_measurable trialWindow _ (radius_pos c) _

/-- The covers of P8.1 with failure bound q₀ and rate κ, for all probability spaces, dominated events and compacts. -/
def Engine (q₀ κ : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → PlaneField × S10.AuxiliaryField), Measurable F → ∀ O : Set ℂ, IsOpen O →
  (∀ (c : ℂ) (ρ : ℝ), Metric.closedBall c ρ ⊆ O → ∃ R : ℝ, Metric.closedBall c ρ ⊆ Metric.ball 0 R ∧
    μ.map (fun ω => S16.localFields ⟨Metric.ball c ρ, Metric.isOpen_ball⟩ (F ω)) ≪
      S15.prototypePairLaw ⟨Metric.ball c ρ, Metric.isOpen_ball⟩ R) →
  ∀ (Φ : ℤ → S15.LocalPair trialWindow → ℝ≥0∞) (T : Set (S15.LocalPair trialWindow))
    (bad : S15.GridCode → Set Ω),
  (∀ i, Measurable (Φ i)) → (∀ i f, Φ i f ≤ 1) → MeasurableSet T →
  S15.prototypePairLaw trialWindow 6 Tᶜ ≤ ENNReal.ofReal q₀ →
  (∀ c, Clear O c → MeasurableSet (bad c)) →
  (∀ C : Finset S15.GridCode, (∀ c ∈ C, Clear O c) →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (trialAnnulus c) (trialAnnulus c')) →
    ∀ B : Set (PlaneField × S10.AuxiliaryField), MeasurableSet B →
      μ (F ⁻¹' B ∩ ⋂ c ∈ C, bad c) ≤
        ∫⁻ ω in F ⁻¹' B, ∏ c ∈ C, Φ (actualShell c).label (trialPair c (F ω)) ∂μ) →
  ∀ (I : Set ℕ) (G : ℕ → Finset ℤ), (∀ J, ∃ N ∈ I, J ≤ N) →
  (∀ N ∈ I, S15.GoodLabels (1/10) N (G N) ∧
    ∀ i ∈ G N, ∫⁻ f, Φ i f ∂S15.prototypePairLaw trialWindow 6 ≤ ENNReal.ofReal q₀) →
  ∀ K : Set ℂ, IsCompact K → K ⊆ O →
    Tendsto (fun N : ℕ => μ {ω | ¬ TrialCover O K (G N) (Real.exp (-κ * N))
      (fun c => trialPair c (F ω) ∈ T ∧ ω ∉ bad c)}) (atTop ⊓ Filter.principal I) (𝓝 0)

/-- A family Φ of local functions bounds the conditional probability of A in all shells off the marks; its prototype mean
is at most ε at the labels where A has prototype probability at most q. -/
def Domination (ξ ε q : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω) (A : Set Reading), MeasurableSet A →
    (∀ c, Clear prototypeChart.1 c → MeasurableSet {ω | shellReading x.val ξ c ω ∈ A}) ∧
    ∃ Φ : ℤ → S15.LocalPair trialWindow → ℝ≥0∞, (∀ i, Measurable (Φ i)) ∧ (∀ i f, Φ i f ≤ 1) ∧
      (∀ i, ordinaryFieldLaw x.val {ω | prototypeReading x.val ξ i ω ∈ A} ≤ ENNReal.ofReal q →
        ∫⁻ f, Φ i f ∂S15.prototypePairLaw trialWindow 6 ≤ ENNReal.ofReal ε) ∧
      ∀ c, Clear prototypeChart.1 c → ∀ B : Set (PlaneField × S10.AuxiliaryField), MeasurableSet B →
        ordinaryFieldLaw x.val (ordinaryFields x.val ⁻¹' B ∩ {ω | shellReading x.val ξ c ω ∈ A}) ≤
          ∫⁻ ω in ordinaryFields x.val ⁻¹' B,
            Φ (actualShell c).label (trialPair c (ordinaryFields x.val ω)) ∂ordinaryFieldLaw x.val

end CriticalFK.P546
