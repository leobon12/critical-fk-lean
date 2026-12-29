import CriticalFK.P30Conf
import CriticalFK.P30Clock
import CriticalFK.S15StatementsEL
import CriticalFK.S16StatementsRing

/-! P30: the series law for Jordan rings, the variational bound, and conformal change of background
and of coordinate, exactly as typed in S15 and S16. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P30
open CriticalFK.S15

theorem isCompact_closedRing : CompactSpace ClosedRing := by
  have : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} = Metric.closedBall 0 2 ∩ {z | 1 ≤ ‖z‖} := by
    ext z; simp [and_comm]
  have h : IsCompact {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  exact isCompact_iff_compactSpace.1 h

theorem measurableSet_ring {a : JordanRing ℂ} (ha : a.Jordan) : MeasurableSet a.domain := by
  have := isCompact_closedRing
  have hc : Continuous fun z : ClosedRing => ‖z.val‖ := continuous_norm.comp continuous_subtype_val
  have h : a.domain = range a.map \ (a.map '' {z | ‖z.val‖ = 1} ∪ a.map '' {z | ‖z.val‖ = 2}) := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_range_self z, ?_⟩
      rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
      · rw [ha e] at hy; exact hz.1.ne' hy
      · rw [ha e] at hy; exact hz.2.ne hy
    · rintro ⟨⟨z, rfl⟩, h⟩
      refine ⟨z, ⟨lt_of_le_of_ne z.2.1 fun e => h (Or.inl ⟨z, e.symm, rfl⟩),
        lt_of_le_of_ne z.2.2 fun e => h (Or.inr ⟨z, e, rfl⟩)⟩, rfl⟩
  rw [h]
  refine (isCompact_range a.map.continuous).measurableSet.diff (MeasurableSet.union ?_ ?_)
  · exact (((isClosed_eq hc continuous_const).isCompact).image a.map.continuous).measurableSet
  · exact (((isClosed_eq hc continuous_const).isCompact).image a.map.continuous).measurableSet

theorem series : S15.U8_1_series := by
  intro m a Γ ha hd hΓ
  exact series_general' volume m (fun i => (a i).domain) (fun i => (a i).through) Γ
    (fun i => measurableSet_ring (ha i)) hd (fun i γ hγ => hγ.2.2) hΓ

-- the metric of the sphere is that of S15 and S16
local instance smallSphereMetric : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

theorem variational : S16.DensityVariationalBound := by
  intro a E ha hE hE'
  refine ⟨a ^ 2 / E, ENNReal.div_pos (pow_ne_zero 2 ha.ne') hE'.ne, fun Γ h => ?_⟩
  obtain ⟨ρ, hρ, h1, h2⟩ := h
  exact le_extremalLength (A := S15.roundArea) ⟨ρ, hρ⟩ hρ.1 hE.ne' hE'.ne h1 h2

theorem weighted_eq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) {w : X → ℝ≥0∞} (hw : Measurable w) (h : ∀ x, 0 < w x ∧ w x < ∞)
    (Γ : Set (Curve X)) : weightedEL A w Γ = extremalLength A Γ := by
  have he : ∀ ρ : X → ℝ≥0∞, Measurable ρ →
      energy (A.withDensity (fun x => (w x) ^ 2)) ρ = energy A (fun x => ρ x * w x) := by
    intro ρ hρ
    simp only [S15.energy]
    rw [lintegral_withDensity_eq_lintegral_mul A (hw.pow_const 2) (hρ.pow_const 2)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]; rw [mul_pow, mul_comm]
  apply le_antisymm
  · refine iSup₂_le fun ρ hρ => ?_
    have h1 := he ρ hρ.1
    rw [h1]
    refine le_iSup₂ (α := ℝ≥0∞) (f := fun ρ (_ : AdmissibleDensity A ρ) =>
      (⨅ γ ∈ Γ, lineIntegral ρ γ) ^ 2 / energy A ρ) (fun x => ρ x * w x) ⟨hρ.1.mul hw, ?_, ?_⟩
    · rw [← h1]; exact hρ.2.1
    · rw [← h1]; exact hρ.2.2
  · refine iSup₂_le fun ρ hρ => ?_
    have e : (fun x => ρ x / w x * w x) = ρ := funext fun x =>
      ENNReal.div_mul_cancel (h x).1.ne' (h x).2.ne
    have hm : Measurable fun x => ρ x / w x := hρ.1.div hw
    have h1 := he _ hm
    rw [e] at h1
    have h2 := le_iSup₂ (α := ℝ≥0∞) (f := fun ρ
      (_ : AdmissibleDensity (A.withDensity (fun x => (w x) ^ 2)) ρ) =>
      (⨅ γ ∈ Γ, lineIntegral (fun x => ρ x * w x) γ) ^ 2 /
        energy (A.withDensity (fun x => (w x) ^ 2)) ρ) (fun x => ρ x / w x)
        ⟨hm, by rw [h1]; exact hρ.2.1, by rw [h1]; exact hρ.2.2⟩
    simp only [e, h1] at h2
    exact h2

/-- The same chart for the area measures of the two sets. -/
def ConfChart.restrict {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {A : Measure X} {B : Measure Y}
    {S : Set X} {T : Set Y} (c : ConfChart A B S T) :
    ConfChart (A.restrict S) (B.restrict T) S T :=
  { c with
    area := fun F hF => by
      rw [Measure.restrict_restrict c.hT, inter_self, Measure.restrict_restrict c.hS, inter_self]
      exact c.area F hF }

theorem conformal : S15.U8_1_conformal := by
  refine ⟨fun X _ _ _ A w hw h Γ => weighted_eq A hw h Γ, ?_⟩
  intro U V f hU hV hUV hf _
  subst hUV
  have hi : InjOn f U := f.injective.injOn
  set c := holoChart hU hf hi with hc
  have hg : ∀ z ∈ U, c.g z = f z := fun z hz => holoChart_g hU hf hi hz
  have hcorr : ∀ γ : Curve ℂ, (∀ t, γ t ∈ U) →
      c.Corr γ ((⟨f, f.continuous⟩ : C(ℂ, ℂ)).comp γ) := fun γ hγ t _ _ =>
    ⟨hγ t, (hg _ (hγ t)).symm⟩
  constructor
  · intro γ hγ
    have hU' : arcMeasure γ Uᶜ = 0 := arcMeasure_compl_of_open_part γ fun t _ _ => hγ t
    ext E hE
    have h1 := c.lineIntegral_eq (hcorr γ hγ) (F := E.indicator fun _ => 1)
      (measurable_const.indicator hE)
    have h2 : lineIntegral (E.indicator fun _ => (1 : ℝ≥0∞))
        ((⟨f, f.continuous⟩ : C(ℂ, ℂ)).comp γ) =
        arcMeasure ((⟨f, f.continuous⟩ : C(ℂ, ℂ)).comp γ) E := by
      rw [lineIntegral, lintegral_indicator hE]; simp
    have hdm : Measurable fun z => ENNReal.ofReal ‖deriv f z‖ :=
      (measurable_deriv f).norm.ennreal_ofReal
    rw [← h2, h1, Measure.map_apply f.continuous.measurable hE,
      withDensity_apply _ (f.continuous.measurable hE), ← lintegral_indicator
        (f.continuous.measurable hE)]
    refine lineIntegral_congr_on hU' fun x hx => ?_
    rw [indicator_of_mem hx, hg x hx]
    have hl : c.lam x = ENNReal.ofReal ‖deriv f x‖ := by
      show ((‖deriv f x‖₊ : ℝ≥0) : ℝ≥0∞) = _
      rw [ofReal_norm_eq_enorm]; rfl
    by_cases hE' : f x ∈ E
    · rw [indicator_of_mem hE', indicator_of_mem (show x ∈ f ⁻¹' E from hE'), one_mul, hl]
    · rw [indicator_of_notMem hE', indicator_of_notMem (show x ∉ f ⁻¹' E from hE'), zero_mul]
  · intro Γ hΓ
    rcases U.eq_empty_or_nonempty with he | hne
    · subst he
      have no : ∀ S : Set ℂ, S = ∅ → ¬ ∃ ρ, AdmissibleDensity (volume.restrict S) ρ := by
        rintro S rfl ⟨ρ, h⟩
        have := h.2.1
        simp [S15.energy] at this
      rw [extremalLength_eq_zero_of_no_density _ (no _ rfl),
        extremalLength_eq_zero_of_no_density _ (no _ (image_empty _))]
    · refine c.restrict.extremalLength_eq (exists_density hU hne)
        (exists_density hV (hne.image f)) (fun γ hγ => ⟨_, mem_image_of_mem _ hγ, ?_⟩) ?_
      · exact hcorr γ (hΓ γ hγ)
      · rintro _ ⟨γ, hγ, rfl⟩
        exact ⟨γ, hγ, hcorr γ (hΓ γ hγ)⟩

end CriticalFK.P30
