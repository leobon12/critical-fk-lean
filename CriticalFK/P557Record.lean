import CriticalFK.I01DefsSharedInput
import CriticalFK.P557Defs
import CriticalFK.P515
import CriticalFK.P345Quantile

/-! P557: record scales (p. 145) from ONE coupling for each size. First the couplings are fixed, then the size with
the least quantile among all backward offsets is taken, then the subsequence. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P557
open CriticalFK.I01

/-- The comparison chart alone. The quantiles need no more. The limit sphere is left out on purpose: an extraction can
hide fine digits of its limit in the finite maps, and then no recoupling with limits of all lengths keeps the law of
(map, chart, limit); compare `P538.no_fixed_environment_diagonal`. -/
def ChartStage : Type := SphereContinuous

instance chartStageMeasurable : MeasurableSpace ChartStage := borel SphereContinuous

def chartStage {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : ChartStage :=
  (⟨primaryCoordinate x.primary ω j,(primaryCoordinate x.primary ω j).continuous⟩ : SphereContinuous)

theorem chartStage_measurable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x)
    (j : ℕ) : Measurable (chartStage x j) := (hx.2.1 j).1

/-- A stage is a stage of the given extraction, or the fixed coupling at a given size. -/
def stageScale {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : ℕ ⊕ ℝ → ℝ :=
  Sum.elim x.primary.scale id

def stageLaw {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (L : ℝ → Measure ChartStage) :
    ℕ ⊕ ℝ → Measure ChartStage :=
  Sum.elim (fun j => x.primary.law.map (chartStage x j)) L

/-- The crossing length of the measured annulus as a function of the stage. -/
def stageEL (s : ChartStage) : ℝ≥0∞ :=
  S15.extremalLength S15.roundArea (P515.ringOf s).through

def stageQuantile (μ : Measure ChartStage) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ENNReal.ofReal ε ≤
    μ {s | (P515.ringOf s).Jordan ∧ stageEL s ≤ ENNReal.ofReal t}}

/-- Countably many extractions over one input. -/
def OverOneInput {Ω : Type} [MeasurableSpace Ω] (y : ℕ → RawSurfaceData Ω) : Prop :=
  ∀ e, IsRawChartExtraction (y e) ∧ (y e).primary.law = (y 0).primary.law ∧
    ∀ᵐ ω ∂(y 0).primary.law, surfaceInput (y e) ω = surfaceInput (y 0) ω

/-- One coupling for each size, which can be put together over one input, whose law is that of x. -/
def StageFamily {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (L : ℝ → Measure ChartStage) : Prop :=
  (∀ P : ℝ, 1 ≤ P → ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω'),
    IsRawChartExtraction y ∧ L P = y.primary.law.map (chartStage y 0)) ∧
  (∀ η M : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ P ∈ Icc 1 M,
    L P {s | stageEL s ≤ ENNReal.ofReal c} ≤ ENNReal.ofReal η) ∧
  ∀ σ : ℕ → ℕ → ℕ ⊕ ℝ, (∀ e j, 0 < stageScale x (σ e j)) →
    (∀ e, Tendsto (fun j => stageScale x (σ e j)) atTop atTop) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : ℕ → RawSurfaceData Ω') (r : ℕ → ℕ), StrictMono r ∧
      OverOneInput y ∧ (∀ e, I01.inputLaw (y e) = I01.inputLaw x) ∧ ∀ e j,
        (y e).primary.scale j = stageScale x (σ e (r j)) ∧
        (y e).primary.law.map (chartStage (y e) j) = stageLaw x L (σ e (r j))

/-- Every extraction whose input law is the shared one can be completed by one coupling for each size (K33). -/
def CouplingFamily : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
    I01.IsSharedInput (I01.inputLaw x) → ∃ L, StageFamily x L

/-- Recoupling of countably many extractions over one input so that all costs converge. Kept: the sizes and the law
of the chart at each stage, and the law of the input. Not kept: the joint law of a stage with the limit. If the sample
space is standard Borel, so is the new one (K29). -/
def FamilyRecoupling : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (y : ℕ → RawSurfaceData Ω) (T : ℕ → CostUnits), OverOneInput y →
    (∀ e, (T e).Positive) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (z : ℕ → RawSurfaceData Ω') (r : ℕ → ℕ),
      (StandardBorelSpace Ω → StandardBorelSpace Ω') ∧ StrictMono r ∧
      IsSurfaceFamily z (fun e => (T e).restrict r) ∧ (∀ e, I01.inputLaw (z e) = I01.inputLaw (y e)) ∧ ∀ e j,
        (z e).primary.scale j = (y e).primary.scale (r j) ∧
        (z e).primary.law.map (chartStage (z e) j) = (y e).primary.law.map (chartStage (y e) (r j))

/-- The quantile of an extraction is a function of the law of the stage. -/
theorem quantile_eq {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) (ε : ℝ)
    (j : ℕ) : (rawPrototype x).quantile ε j = stageQuantile (x.primary.law.map (chartStage x j)) ε := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have _ : BorelSpace SphereContinuous := ⟨rfl⟩
  let J : Set SphereContinuous := {f | (P515.ringOf f).Jordan}
  let m : SphereContinuous → ℝ≥0∞ := fun f => S15.extremalLength S15.roundArea (P515.ringOf f).through
  have hJ : MeasurableSet J := by
    let _ : MeasurableSpace C(S15.ClosedRing, ST1.Sphere) := borel _
    have _ : BorelSpace C(S15.ClosedRing, ST1.Sphere) := ⟨rfl⟩
    have h1 : Measurable fun f : SphereContinuous => f.comp prototypeAnnulus :=
      (ContinuousMap.continuous_precomp prototypeAnnulus).measurable
    exact h1 P515.measurableSet_injective_sphere
  have hm : Measurable fun f : J => m f.1 :=
    (P515.sphere_ring_flow (fun f : J => P515.ringOf f.1)
      (P515.measurable_ringOf.comp measurable_subtype_coe) fun f => f.2).1
  have hmJ : ∀ t : ℝ≥0∞, MeasurableSet {f | f ∈ J ∧ m f ≤ t} := by
    intro t
    have : {f | f ∈ J ∧ m f ≤ t} = Subtype.val '' ((fun f : J => m f.1) ⁻¹' Iic t) := by
      ext f; simp [and_comm]
    rw [this]; exact hJ.subtype_image (hm measurableSet_Iic)
  have hp : @Measurable ChartStage SphereContinuous _ _ (fun s => s) := measurable_id
  have hlaw : ∀ t : ℝ≥0∞, x.primary.law {ω | (rawPrototype x).measurement j ω ≤ t} =
      x.primary.law.map (chartStage x j) {s | (P515.ringOf s).Jordan ∧ stageEL s ≤ t} := by
    intro t
    refine Eq.trans ?_ (Measure.map_apply (chartStage_measurable hx j) (hp (hmJ t))).symm
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, P515.rawPrototype_measurement]
    exact ⟨fun h => ⟨P515.rawAnnulus_jordan x j ω, h⟩, fun h => h.2⟩
  simp only [S15.Prototype.quantile, S15.lowerQuantile, P515.rawPrototype_law hx, hlaw, stageQuantile]

theorem quantile_pos {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1) (j : ℕ) : 0 < (rawPrototype x).quantile ε j := by
  obtain ⟨hP, hm, -⟩ := P515.D8_3_prototype_realized_of Ω x hx
  exact (P345.D8_3_quantile_of Ω _ (rawPrototype x).measurement (fun j => (hm j).1)
    (fun j => (hm j).2)).1 j ε h0 h1

/-- A lower bound of the quantile from a small probability. -/
theorem le_stageQuantile {μ : Measure ChartStage} {ε c : ℝ} (h0 : 0 < ε) (hq : 0 < stageQuantile μ ε)
    (h : μ {s | stageEL s ≤ ENNReal.ofReal c} ≤ ENNReal.ofReal (ε / 2)) : c ≤ stageQuantile μ ε := by
  have hne : {t : ℝ | 0 < t ∧ ENNReal.ofReal ε ≤
      μ {s | (P515.ringOf s).Jordan ∧ stageEL s ≤ ENNReal.ofReal t}}.Nonempty := by
    by_contra hn
    rw [stageQuantile, not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty] at hq
    exact lt_irrefl _ hq
  refine le_csInf hne fun t ht => ?_
  by_contra hlt
  have h2 := (ht.2.trans (measure_mono fun s hs => hs.2.trans
    (ENNReal.ofReal_le_ofReal (not_le.1 hlt).le))).trans h
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

section record
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {L : ℝ → Measure ChartStage}

/-- The stage at the offset `i` before the stage `j`. -/
def offsetStage (x : RawSurfaceData Ω) (j i : ℕ) : ℕ ⊕ ℝ :=
  if i = 0 then .inl j else .inr (x.primary.scale j / 2 ^ i)

theorem offsetStage_scale (j i : ℕ) : stageScale x (offsetStage x j i) = x.primary.scale j / 2 ^ i := by
  unfold offsetStage; split_ifs with h
  · subst h; simp [stageScale]
  · rfl

theorem exists_least (q : ℕ → ℝ) {s : ℝ} (hs : 1 ≤ s) : ∃ i, 1 ≤ s / 2 ^ i ∧ ∀ l, 1 ≤ s / 2 ^ l → q i ≤ q l := by
  have hfin : {i : ℕ | 1 ≤ s / 2 ^ i}.Finite := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt s (one_lt_two (α := ℝ))
    refine (finite_lt_nat N).subset fun i hi => ?_
    by_contra hle
    have h1 : (2 : ℝ) ^ N ≤ 2 ^ i := pow_le_pow_right₀ one_le_two (not_lt.1 hle)
    have h2 := (one_le_div (by positivity : (0 : ℝ) < 2 ^ i)).1 hi
    linarith
  obtain ⟨i, hi, hm⟩ := hfin.exists_minimalFor q _ ⟨0, by simpa using hs⟩
  exact ⟨i, hi, fun l hl => (le_total (q i) (q l)).elim id fun h => hm hl h⟩

theorem stageQuantile_pos (hx : IsRawChartExtraction x) (hL : StageFamily x L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (s : ℕ ⊕ ℝ) (hs : 1 ≤ stageScale x s) : 0 < stageQuantile (stageLaw x L s) ε := by
  cases s with
  | inl j => have := quantile_pos hx h0 h1 j; rwa [quantile_eq hx] at this
  | inr P =>
    obtain ⟨Ω', _, y, hy, e⟩ := hL.1 P hs
    have := quantile_pos hy h0 h1 0
    rw [quantile_eq hy, ← e] at this; exact this

/-- For one level: stages with the least quantile among all their backward offsets, of sizes tending to infinity. -/
theorem exists_records (hx : IsRawChartExtraction x) (hL : StageFamily x L) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1/4)
    (hn : ¬ S15.PositiveLowerScale ((rawPrototype x).quantile ε)) :
    ∃ τ : ℕ → ℕ → ℕ ⊕ ℝ,
      (∀ k i, stageScale x (τ k i) = stageScale x (τ k 0) / 2 ^ i) ∧ (∀ k, 1 ≤ stageScale x (τ k 0)) ∧
      Tendsto (fun k => stageScale x (τ k 0)) atTop atTop ∧
      Tendsto (fun k => stageQuantile (stageLaw x L (τ k 0)) ε) atTop (𝓝 0) ∧
      ∀ k i, 1 ≤ stageScale x (τ k i) →
        stageQuantile (stageLaw x L (τ k 0)) ε ≤ stageQuantile (stageLaw x L (τ k i)) ε := by
  have hscale : Tendsto x.primary.scale atTop atTop := hx.1.1.1.1
  have hj : ∀ k : ℕ, ∃ j, (k : ℝ) + 1 ≤ x.primary.scale j ∧ (rawPrototype x).quantile ε j < 1 / ((k : ℝ) + 1) := by
    intro k
    by_contra hc
    push Not at hc
    refine hn ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    filter_upwards [hscale.eventually_ge_atTop ((k : ℝ) + 1)] with j hj
    exact hc j hj
  choose j hj1 hj2 using hj
  let q : ℕ → ℕ → ℝ := fun k i => stageQuantile (stageLaw x L (offsetStage x (j k) i)) ε
  have hs1 : ∀ k, 1 ≤ x.primary.scale (j k) := fun k => by
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith [hj1 k]
  choose i hi1 hi2 using fun k => exists_least (q k) (hs1 k)
  let τ : ℕ → ℕ → ℕ ⊕ ℝ := fun k l => offsetStage x (j k) (i k + l)
  have hτ : ∀ k l, stageScale x (τ k l) = x.primary.scale (j k) / 2 ^ (i k + l) := fun k l => offsetStage_scale _ _
  have hq0 : ∀ k, stageQuantile (stageLaw x L (τ k 0)) ε = q k (i k) := fun k => rfl
  have hlow : ∀ k, q k (i k) < 1 / ((k : ℝ) + 1) := fun k => by
    refine (hi2 k 0 (by simpa using hs1 k)).trans_lt ?_
    have h2 := hj2 k
    rw [quantile_eq hx] at h2
    exact h2
  have hpos : ∀ k, 0 < q k (i k) := fun k => stageQuantile_pos hx hL h0 (by linarith) _ (by
    rw [offsetStage_scale]; exact hi1 k)
  refine ⟨τ, fun k l => ?_, fun k => ?_, ?_, ?_, fun k l hl => ?_⟩
  · rw [hτ, hτ, add_zero, pow_add, div_div]
  · rw [hτ, add_zero]; exact hi1 k
  · rw [tendsto_atTop]
    intro M
    obtain ⟨c, hc, hcM⟩ := hL.2.1 (ε / 2) M (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt (max M c⁻¹)
    filter_upwards [eventually_ge_atTop K] with k hk
    by_contra hlt
    rw [not_le] at hlt
    have hk' : max M c⁻¹ < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
    have hsc := hτ k 0
    rw [add_zero] at hsc
    by_cases h00 : i k = 0
    · rw [hsc, h00] at hlt
      have := hj1 k
      have h3 := (le_max_left M c⁻¹).trans_lt hk'
      simp only [pow_zero, div_one] at hlt
      linarith
    · have he : τ k 0 = .inr (x.primary.scale (j k) / 2 ^ i k) := by
        change offsetStage x (j k) (i k + 0) = _
        rw [add_zero, offsetStage, ite_eq_right h00]
      have h4 : c ≤ q k (i k) := by
        rw [← hq0, he]
        refine le_stageQuantile h0 ?_ (hcM _ ⟨hi1 k, by rw [← hsc]; exact hlt.le⟩)
        have := hpos k
        rw [← hq0, he] at this; exact this
      have h5 := h4.trans_lt (hlow k)
      have h6 := (le_max_right M c⁻¹).trans_lt hk'
      have h7 : 1 / ((k : ℝ) + 1) < c := by
        rw [div_lt_comm₀ (by positivity) hc, one_div]; linarith
      linarith
  · exact squeeze_zero (fun k => (hpos k).le) (fun k => (hlow k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [hτ] at hl
    exact hi2 k (i k + l) hl

end record

/-- Lengths in the area `b • A` are the lengths in the area A divided by b. -/
theorem extremalLength_unit {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (A : Measure X) {b : ℝ}
    (hb : 0 < b) (Γ : Set (S15.Curve X)) :
    S15.extremalLength (ENNReal.ofReal b • A) Γ = S15.extremalLength A Γ / ENNReal.ofReal b := by
  have h0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  have ht : ENNReal.ofReal b ≠ ∞ := ENNReal.ofReal_ne_top
  have he : ∀ ρ : X → ℝ≥0∞, S15.energy (ENNReal.ofReal b • A) ρ = ENNReal.ofReal b * S15.energy A ρ := fun ρ => by
    simp only [S15.energy, lintegral_smul_measure, smul_eq_mul]
  have ha : ∀ ρ, S15.AdmissibleDensity (ENNReal.ofReal b • A) ρ ↔ S15.AdmissibleDensity A ρ := fun ρ => by
    simp only [S15.AdmissibleDensity, he, ENNReal.mul_pos_iff, ENNReal.mul_lt_top_iff]
    constructor
    · rintro ⟨h1, ⟨-, h2⟩, h3⟩
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3 | h3
      · exact h3.2
      · exact absurd h3 h0
      · exact absurd h3 h2.ne'
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, ⟨pos_iff_ne_zero.2 h0, h2⟩, Or.inl ⟨ht.lt_top, h3⟩⟩
  simp only [S15.extremalLength, ENNReal.iSup_div, ha, he]
  refine iSup_congr fun ρ => iSup_congr fun _ => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
  ring

/-- Convergence of all profiles in the chart `sphere` contains the convergence of the variational observations. -/
theorem rawLimits_of {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {b : ℕ → ℝ} (hb : ∀ j, 0 < b j)
    (h : HasSurfaceLimits x (lengthUnits b)) : HasRawELLimits x b := by
  have hv : ∀ ω j q k, (surfaceValues .sphere x (lengthUnits b) j ω 0 q k).2 =
      (rawVariationalArray x ω).value j q k / ENNReal.ofReal (b j) := by
    intro ω j q k
    refine (extremalLength_unit S15.roundArea (hb j) _).trans ?_
    congr 1
  obtain ⟨h1, -, h2, -⟩ := h .sphere
  replace h2 := h2 (by decide)
  refine ⟨fun j q k => ?_, ?_⟩
  · have h3 : Measurable fun ω => (surfaceValues .sphere x (lengthUnits b) j ω 0 q k).2 :=
      ((measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply 0).comp (h1 j)))).snd
    have h4 : (fun ω => (rawVariationalArray x ω).value j q k) = fun ω =>
        (surfaceValues .sphere x (lengthUnits b) j ω 0 q k).2 * ENNReal.ofReal (b j) := by
      funext ω
      rw [hv, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (hb j)).ne' ENNReal.ofReal_ne_top]
    rw [h4]; exact h3.mul_const _
  · filter_upwards [h2] with ω ⟨v, hω⟩ q k
    have h5 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hω 0) q) k).snd_nhds
    simp only [hv] at h5
    rw [h5.liminf_eq]; exact h5

/-- Both constructions together: a family over one input, with all limits, along the chosen stages. -/
theorem family_limits {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {L : ℝ → Measure ChartStage}
    (hL : StageFamily x L) (hR : FamilyRecoupling) (σ : ℕ → ℕ → ℕ ⊕ ℝ) (u : ℕ → ℕ → ℝ)
    (h : ∀ e j, 0 < stageScale x (σ e j) ∧ 0 < u e j) (hσ : ∀ e, Tendsto (fun j => stageScale x (σ e j)) atTop atTop) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : ℕ → RawSurfaceData Ω') (r : ℕ → ℕ), StrictMono r ∧
      IsSurfaceFamily y (fun e => lengthUnits (u e ∘ r)) ∧ (∀ e, I01.inputLaw (y e) = I01.inputLaw x) ∧
      ∀ e, HasRawELLimits (y e) (u e ∘ r) ∧ ∀ j, (y e).primary.scale j = stageScale x (σ e (r j)) ∧
        (y e).primary.law.map (chartStage (y e) j) = stageLaw x L (σ e (r j)) := by
  obtain ⟨Ω', _, y, r, hr, hy, hyi, hy'⟩ := hL.2.2 σ (fun e j => (h e j).1) hσ
  obtain ⟨Ω'', _, z, s, -, hs, hz, hzi, hz'⟩ := hR Ω' y (fun e => lengthUnits (u e ∘ r)) hy
    fun e a j => ⟨one_pos, (h e (r j)).2⟩
  have hz1 : IsSurfaceFamily z (fun e => lengthUnits (u e ∘ (r ∘ s))) := hz
  refine ⟨Ω'', _, z, r ∘ s, hr.comp hs, hz1, fun e => (hzi e).trans (hyi e), fun e => ⟨rawLimits_of (fun j => (h e _).2) (hz1 e).2.2.1, fun j => ?_⟩⟩
  exact ⟨(hz' e j).1.trans (hy' e (s j)).1, (hz' e j).2.trans (hy' e (s j)).2⟩

/-- **Records for all levels at once, over one input.** -/
theorem recordArray_of (h : CouplingFamily) (hR : FamilyRecoupling) : RecordArrayExists := by
  intro Ω _ x hx hsh ε hε
  obtain ⟨L, hL⟩ := h Ω x hx hsh
  choose τ h1 h2 h3 h4 h5 using fun n => exists_records hx hL (hε n).1 (hε n).2.1 (hε n).2.2
  let v : ℕ → ℕ → ℝ := fun n k => stageQuantile (stageLaw x L (τ n k 0)) (ε n)
  have hv : ∀ n k, 0 < v n k := fun n k =>
    stageQuantile_pos hx hL (hε n).1 (by linarith [(hε n).2.1]) _ (h2 n k)
  have hsc : ∀ n i, Tendsto (fun k => stageScale x (τ n k i)) atTop atTop := fun n i => by
    simp only [h1 n _ i]
    exact (h3 n).atTop_div_const (by positivity)
  obtain ⟨Ω', _, y, r, hr, hy, hyi, hy'⟩ := family_limits hL hR (fun e k => τ e.unpair.1 k e.unpair.2) (fun e => v e.unpair.1)
    (fun e k => ⟨by
      rw [h1]; have := h2 e.unpair.1 k; positivity, hv _ _⟩) (fun e => hsc _ _)
  let z : ℕ → ℕ → RawSurfaceData Ω' := fun n i => y (Nat.pair n i)
  have hz : ∀ n i, IsRawChartExtraction (z n i) := fun n i => (hy (Nat.pair n i)).1
  have hq : ∀ n i j, (rawPrototype (z n i)).quantile (ε n) j =
      stageQuantile (stageLaw x L (τ n (r j) i)) (ε n) := fun n i j => by
    have := ((hy' (Nat.pair n i)).2 j).2
    simp only [Nat.unpair_pair] at this
    rw [quantile_eq (hz n i)]; exact congrArg (fun μ => stageQuantile μ (ε n)) this
  have hu : ∀ n, (rawPrototype (z n 0)).quantile (ε n) = v n ∘ r := fun n => funext fun j => hq n 0 j
  have hs : ∀ n i j, (z n i).primary.scale j = stageScale x (τ n (r j) i) := fun n i j => by
    have := ((hy' (Nat.pair n i)).2 j).1
    simpa only [Nat.unpair_pair] using this
  refine ⟨Ω', _, z, ⟨fun n => (hε n).1, ?_, fun n i => ⟨fun j => ?_, ?_, ?_, ?_⟩⟩, fun n => ?_⟩
  · have e1 : (fun e : ℕ => z e.unpair.1 e.unpair.2) = y := funext fun e => by
      change y (Nat.pair e.unpair.1 e.unpair.2) = y e
      rw [Nat.pair_unpair]
    simp only [hu]
    rw [e1]; exact hy
  · rw [hs, hs, h1]
  · have := (hy' (Nat.pair n i)).1
    simp only [Nat.unpair_pair] at this
    simp only [hu]; exact this
  · filter_upwards [hr.tendsto_atTop.eventually ((hsc n i).eventually_ge_atTop 1)] with j hj
    simp only [hu]
    rw [hq]
    exact h5 n (r j) i hj
  · rw [show I01.inputLaw (z n i) = I01.inputLaw x from hyi _]; exact hsh
  · rw [hu]; exact (h4 n).comp hr.tendsto_atTop

/-- **Record scales, p. 145.** -/
theorem recordExtraction_of_array (h : RecordArrayExists) : I01.RawRecordExtraction_repaired := h

end CriticalFK.P557

#print axioms CriticalFK.P557.recordArray_of
#print axioms CriticalFK.P557.recordExtraction_of_array
