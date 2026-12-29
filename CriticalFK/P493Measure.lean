import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-! Measurability tools for the two area inequalities in `NearOff`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P493

variable {Z X : Type*} [TopologicalSpace Z] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A closed relation with compact second factor has upper semicontinuous mass,
even when the finite measure varies continuously with the first coordinate. -/
theorem upperSemicontinuous_closed_mass (μ : Z → FiniteMeasure X)
    (hμ : Continuous μ) {E : Set (Z × X)} (hE : IsClosed E) :
    UpperSemicontinuous fun z => μ z {x | (z, x) ∈ E} := by
  intro z b hb
  let K : Set X := {x | (z, x) ∈ E}
  have hK : IsClosed K := hE.preimage (continuous_const.prodMk continuous_id)
  have hb' : (μ z : Measure X) K < (b : ℝ≥0∞) := by
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast hb
  obtain ⟨U, hKU, hU, hUb⟩ := K.exists_isOpen_lt_of_lt (μ := (μ z : Measure X)) _ hb'
  obtain ⟨V, hV, hKV, hVU⟩ :=
    hK.isCompact.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  have hsmall : UpperSemicontinuous fun z' => (μ z' : Measure X) (closure V) := by
    apply upperSemicontinuous_iff_limsup_le.mpr
    intro z'
    exact FiniteMeasure.limsup_measure_closed_le_of_tendsto
      (hμ.tendsto z') isClosed_closure
  have hm : ∀ᶠ z' in 𝓝 z, (μ z' : Measure X) (closure V) < (b : ℝ≥0∞) :=
    hsmall z _ ((measure_mono hVU).trans_lt hUb)
  have hbad : IsClosed (Prod.fst '' (E ∩ (univ ×ˢ Vᶜ))) :=
    isClosedMap_fst_of_compactSpace _ (hE.inter (isClosed_univ.prod hV.isClosed_compl))
  have hz : z ∈ (Prod.fst '' (E ∩ (univ ×ˢ Vᶜ)))ᶜ := by
    rintro ⟨⟨z', x⟩, ⟨he, -, hx⟩, rfl⟩
    exact hx (hKV he)
  filter_upwards [hm, hbad.isOpen_compl.mem_nhds hz] with z' hm' hz'
  have hsub : {x | (z', x) ∈ E} ⊆ closure V := by
    intro x hx
    apply subset_closure
    by_contra hn
    exact hz' ⟨(z', x), ⟨hx, mem_univ _, hn⟩, rfl⟩
  have hlt := (measure_mono (μ := (μ z' : Measure X)) hsub).trans_lt hm'
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hlt
  exact_mod_cast hlt

theorem upperSemicontinuous_closed_mass_real (μ : Z → FiniteMeasure X)
    (hμ : Continuous μ) {E : Set (Z × X)} (hE : IsClosed E) :
    UpperSemicontinuous fun z => (μ z {x | (z, x) ∈ E} : ℝ) :=
  NNReal.continuous_coe.comp_upperSemicontinuous
    (upperSemicontinuous_closed_mass μ hμ hE) (fun _ _ h => h)

/-- The corresponding lower semicontinuity for an open relation. -/
theorem lowerSemicontinuous_open_mass_real (μ : Z → FiniteMeasure X)
    (hμ : Continuous μ) {E : Set (Z × X)} (hE : IsOpen E) :
    LowerSemicontinuous fun z => (μ z {x | (z, x) ∈ E} : ℝ) := by
  have hc := upperSemicontinuous_closed_mass_real μ hμ hE.isClosed_compl
  have hn := continuous_neg.comp_upperSemicontinuous_antitone hc
    (fun _ _ h => neg_le_neg h)
  have hm : Continuous fun z => ((μ z).mass : ℝ) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hμ)
  have hid : (fun z => (μ z {x | (z, x) ∈ E} : ℝ)) =
      fun z => ((μ z).mass : ℝ) + -(μ z {x | (z, x) ∈ Eᶜ} : ℝ) := by
    funext z
    have he : MeasurableSet {x | (z, x) ∈ E} :=
      (hE.preimage (continuous_const.prodMk continuous_id)).measurableSet
    have hadd := measure_add_measure_compl (μ := (μ z : Measure X)) he
    have hadd' := congrArg ENNReal.toReal hadd
    simp only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hadd'
    simp only [compl_setOf] at hadd'
    change ((μ z : Measure X) {x | (z, x) ∈ E}).toReal =
      ((μ z : Measure X) univ).toReal +
        -((μ z : Measure X) {x | (z, x) ∉ E}).toReal
    linarith
  rw [hid]
  exact hm.lowerSemicontinuous.add hn

/-- A universal inequality over a compact parameter is Borel when its left
side is upper semicontinuous and its right side is lower semicontinuous. -/
theorem measurableSet_forall_compact_le {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {f g : Z × K → ℝ} (hf : UpperSemicontinuous f) (hg : LowerSemicontinuous g) :
    MeasurableSet {z | ∀ k, f (z, k) ≤ g (z, k)} := by
  have hn : UpperSemicontinuous fun p => -g p :=
    continuous_neg.comp_lowerSemicontinuous_antitone hg (fun _ _ h => neg_le_neg h)
  have hd : UpperSemicontinuous fun p => f p - g p := by
    simpa only [sub_eq_add_neg] using hf.add hn
  have hc (q : ℚ) : IsClosed (Prod.fst '' {p | (q : ℝ) ≤ f p - g p}) :=
    isClosedMap_fst_of_compactSpace _ (hd.isClosed_preimage q)
  have hm : MeasurableSet (⋃ q : {q : ℚ // 0 < q},
      Prod.fst '' {p | (q.1 : ℝ) ≤ f p - g p}) :=
    MeasurableSet.iUnion fun q => (hc q.1).measurableSet
  convert hm.compl using 1
  ext z
  simp only [mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · intro h ⟨q, ⟨z', k⟩, hq, hz⟩
    dsimp at hz
    subst z'
    have hpos : (0 : ℝ) < q.1 := by exact_mod_cast q.2
    have := h k
    linarith
  · intro h k
    by_contra hn
    have hpos : 0 < f (z, k) - g (z, k) := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hpos
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
    exact h ⟨⟨q, hq0⟩, (z, k), hq'.le, rfl⟩

#print axioms upperSemicontinuous_closed_mass
#print axioms lowerSemicontinuous_open_mass_real
#print axioms measurableSet_forall_compact_le

end CriticalFK.P493
