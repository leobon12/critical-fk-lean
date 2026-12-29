import CriticalFK.P165Path
import CriticalFK.F04BoundaryPolarity
import CriticalFK.F04ProcessFacts
import CriticalFK.S07StatementsLifetime

/-! The corner kernel `z ↦ cornerLaw z` is measurable on the whole plane (zero outside the
open quadrant), from the prefix laws in `S07.L5_1`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P165
open F04

lemma cornerLaw_outside {z : ℝ × ℝ} (hz : z ∉ positiveQuadrant) : S07.cornerLaw z = 0 := by
  unfold S07.cornerLaw
  refine dite_eq_right ?_
  rintro ⟨Q, hQ⟩
  have := hQ.1
  obtain ⟨v, h0, h1, -, h2, -⟩ := hQ.2.2.1.exists
  exact hz (h0 ▸ h2 0 (by simpa using h1))

lemma cornerLaw_mass (h : S07.L5_1) (z : ℝ × ℝ) : S07.cornerLaw z univ ≤ 1 := by
  by_cases hz : z ∈ positiveQuadrant
  · have := (h.2 z hz).1.1
    exact measure_univ.le
  · simp [cornerLaw_outside hz]

/-- A jointly measurable version of the surviving density, which reads rational times only. -/
def Survives (t : ℝ≥0) (p : (ℝ × ℝ) × CadlagPath) : Prop :=
  translatedPath p.1 p.2 t ∈ positiveQuadrant ∧ ∃ m : ℕ, ∀ q : ℚ≥0, (q : ℝ≥0) ≤ t →
    1 / ((m : ℝ) + 1) ≤ p.1.1 + (p.2.val (q : ℝ≥0)).1 ∧
    1 / ((m : ℝ) + 1) ≤ p.1.2 + (p.2.val (q : ℝ≥0)).2

def density (t : ℝ≥0) (p : (ℝ × ℝ) × CadlagPath) : ℝ≥0∞ :=
  if Survives t p then
    ENNReal.ofReal ((p.1.1 + p.1.2) ^ 2 * cornerH (translatedPath p.1 p.2 t)) else 0

lemma measurable_at (t : ℝ≥0) : Measurable fun p : (ℝ × ℝ) × CadlagPath => p.2.val t :=
  (measurable_pi_apply t).comp (measurable_subtype_coe.comp measurable_snd)

lemma measurable_translated (t : ℝ≥0) :
    Measurable fun p : (ℝ × ℝ) × CadlagPath => translatedPath p.1 p.2 t :=
  measurable_fst.add (measurable_at t)

lemma measurable_density (t : ℝ≥0) : Measurable (density t) := by
  have hs : MeasurableSet {p | Survives t p} := by
    have : {p | Survives t p} = {p | translatedPath p.1 p.2 t ∈ positiveQuadrant} ∩
        ⋃ m : ℕ, ⋂ q : ℚ≥0, ⋂ _ : (q : ℝ≥0) ≤ t,
          ({p | 1 / ((m : ℝ) + 1) ≤ p.1.1 + (p.2.val (q : ℝ≥0)).1} ∩
            {p | 1 / ((m : ℝ) + 1) ≤ p.1.2 + (p.2.val (q : ℝ≥0)).2}) := by
      ext p; simp [Survives]
    rw [this]
    refine ((measurable_translated t) measurableSet_positiveQuadrant).inter
      (.iUnion fun m => .iInter fun q => .iInter fun _ => ?_)
    exact (measurableSet_le measurable_const (measurable_fst.fst.add (measurable_at _).fst)).inter
      (measurableSet_le measurable_const (measurable_fst.snd.add (measurable_at _).snd))
  refine Measurable.ite hs (ENNReal.measurable_ofReal.comp ?_) measurable_const
  exact ((measurable_fst.fst.add measurable_fst.snd).pow_const 2).mul
    (measurable_cornerH.comp (measurable_translated t))

lemma survives_iff {z : ℝ × ℝ} (t : ℝ≥0) {w : CadlagPath}
    (hw : ∀ M : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ M, ε ≤ |z.1 + (w.val t).1| ∧
      ε ≤ |z.2 + (w.val t).2|) :
    (t : ℝ≥0∞) < quadrantExit (translatedPath z w) ↔ Survives t (z, w) := by
  have hc1 : IsCadlag fun s => z.1 + (w.val s).1 :=
    w.property.continuous_comp (continuous_const.add continuous_fst)
  have hc2 : IsCadlag fun s => z.2 + (w.val s).2 :=
    w.property.continuous_comp (continuous_const.add continuous_snd)
  constructor
  · intro ht
    have hin : ∀ s ≤ t, translatedPath z w s ∈ positiveQuadrant := fun s hs =>
      mem_quadrant_before_exit ((ENNReal.coe_le_coe.2 hs).trans_lt ht)
    obtain ⟨ε, hε, h⟩ := hw t
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨hin t le_rfl, m, fun q hq => ?_⟩
    have h1 := h q hq
    have h2 : 0 < z.1 + (w.val (q : ℝ≥0)).1 ∧ 0 < z.2 + (w.val (q : ℝ≥0)).2 := hin q hq
    rw [abs_of_pos h2.1, abs_of_pos h2.2] at h1
    exact ⟨hm.le.trans h1.1, hm.le.trans h1.2⟩
  · rintro ⟨h0, m, hm⟩
    have hd : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    -- positivity just after `t`
    have e1 : ∀ᶠ s in 𝓝[>] t, 0 < z.1 + (w.val s).1 :=
      (hc1.isRightContinuous t).eventually_const_lt h0.1
    have e2 : ∀ᶠ s in 𝓝[>] t, 0 < z.2 + (w.val s).2 :=
      (hc2.isRightContinuous t).eventually_const_lt h0.2
    obtain ⟨r, hr, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 (e1.and e2)
    refine (ENNReal.coe_lt_coe.2 hr).trans_le (le_iInf fun s => ?_)
    refine ENNReal.coe_le_coe.2 (not_lt.1 fun hs => s.2 ?_)
    rcases lt_trichotomy s.val t with h | h | h
    · constructor
      · by_contra hc
        obtain ⟨q, -, h4, h5⟩ := exists_rat hc1 h ((not_lt.1 hc).trans_lt hd)
        exact absurd (hm q h4.le).1 (not_le.2 h5)
      · by_contra hc
        obtain ⟨q, -, h4, h5⟩ := exists_rat hc2 h ((not_lt.1 hc).trans_lt hd)
        exact absurd (hm q h4.le).2 (not_le.2 h5)
    · rw [h]; exact h0
    · exact hsub ⟨h, hs⟩

lemma density_ae {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) (t : ℝ≥0) :
    ∀ᵐ w ∂P, survivingDensity z t w = density t (z, w) := by
  filter_upwards [Boundary.raw_axes_avoided hP hz] with w hw
  unfold survivingDensity density
  simp only [survives_iff t hw.2]

/-- Prefix events. -/
def prefixes : Set (Set S07.CornerPath) := {A | ∃ (t : ℝ≥0) (B : Set CoordinatePath),
  MeasurableSet B ∧ A = {v | (t : ℝ≥0∞) < v.1 ∧ stoppedPrefix t v.2.val ∈ B}}

lemma prefixes_pi : IsPiSystem prefixes := by
  rintro _ ⟨t, B, hB, rfl⟩ _ ⟨s, C, hC, rfl⟩ -
  refine ⟨max t s, stoppedPrefix t ⁻¹' B ∩ stoppedPrefix s ⁻¹' C,
    (measurable_stoppedPrefix t hB).inter (measurable_stoppedPrefix s hC), ?_⟩
  have e1 : ∀ y : CoordinatePath, stoppedPrefix t (stoppedPrefix (max t s) y) =
      stoppedPrefix t y := fun y => funext fun r => by
    simp only [stoppedPrefix]; congr 1
    exact min_eq_left ((min_le_right _ _).trans (le_max_left _ _))
  have e2 : ∀ y : CoordinatePath, stoppedPrefix s (stoppedPrefix (max t s) y) =
      stoppedPrefix s y := fun y => funext fun r => by
    simp only [stoppedPrefix]; congr 1
    exact min_eq_left ((min_le_right _ _).trans (le_max_right _ _))
  ext v
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, e1, e2, ENNReal.coe_max, max_lt_iff]
  tauto

lemma measurable_prefix_mass (h : S07.L5_1) {A : Set S07.CornerPath} (hA : A ∈ prefixes) :
    Measurable fun z => S07.cornerLaw z A := by
  obtain ⟨t, B, hB, rfl⟩ := hA
  have := h.1.1
  have hG : MeasurableSet {p : (ℝ × ℝ) × CadlagPath |
      stoppedPrefix t (translatedPath p.1 p.2) ∈ B} :=
    (Measurable.of_eval fun s => measurable_translated (min s t)) hB
  have he : (fun z => S07.cornerLaw z {v | (t : ℝ≥0∞) < v.1 ∧ stoppedPrefix t v.2.val ∈ B}) =
      positiveQuadrant.indicator fun z => ∫⁻ w, {p : (ℝ × ℝ) × CadlagPath |
        stoppedPrefix t (translatedPath p.1 p.2) ∈ B}.indicator (density t) (z, w)
          ∂S07.rawCauchyLaw := by
    funext z
    by_cases hz : z ∈ positiveQuadrant
    · rw [indicator_of_mem hz]
      have hQ := (h.2 z hz).1
      have h1 := congrArg (fun μ => μ B) (hQ.2.2.2 t)
      have hm : Measurable fun w : CadlagPath => stoppedPrefix t (translatedPath z w) :=
        (measurable_stoppedPrefix t).comp (measurable_translatedPath z)
      have hm' : Measurable fun v : S07.CornerPath => stoppedPrefix t v.2.val :=
        (measurable_stoppedPrefix t).comp (measurable_subtype_coe.comp measurable_snd)
      rw [Measure.map_apply hm' hB, Measure.map_apply hm hB,
        Measure.restrict_apply (hm' hB), withDensity_apply _ (hm hB),
        ← lintegral_indicator (hm hB)] at h1
      convert h1 using 1
      · congr 1; ext v; simp [and_comm]
      · refine lintegral_congr_ae ?_
        filter_upwards [density_ae h.1 hz t] with w hw
        simp only [indicator_apply, mem_ofPred_eq, mem_preimage, hw]
    · rw [indicator_of_notMem hz, cornerLaw_outside hz]; rfl
  rw [he]
  exact (((measurable_density t).indicator hG).lintegral_prod_right').indicator
    measurableSet_positiveQuadrant

/-- The path set to zero from its lifetime on. -/
def killed (v : S07.CornerPath) : S07.CornerPath :=
  (v.1, ⟨fun t => if (t : ℝ≥0∞) < v.1 then v.2.val t else (fun _ => (0 : ℝ × ℝ)) (t - v.1.toNNReal),
    concat_cadlag' v.2.property IsCadlag.const v.1⟩)

lemma killed_comp {Ω : Type*} [MeasurableSpace Ω] (f : Ω → S07.CornerPath)
    (hf : ∀ A ∈ prefixes, MeasurableSet (f ⁻¹' A)) : Measurable fun ω => killed (f ω) := by
  have hlife : ∀ t : ℝ≥0, MeasurableSet {ω | (t : ℝ≥0∞) < (f ω).1} := fun t => by
    simpa using hf _ ⟨t, univ, .univ, rfl⟩
  have h1 : Measurable fun ω => (f ω).1 := by
    refine measurable_of_Ioi fun s => ?_
    rcases eq_or_ne s ⊤ with rfl | hs
    · have : (fun ω => (f ω).1) ⁻¹' Ioi ⊤ = ∅ := by ext; simp
      rw [this]; exact .empty
    · lift s to ℝ≥0 using hs
      exact hlife s
  refine h1.prodMk (Measurable.subtype_mk (Measurable.of_eval fun t => ?_))
  intro C hC
  change MeasurableSet ((fun ω =>
    if (t : ℝ≥0∞) < (f ω).1 then (f ω).2.val t else (0 : ℝ × ℝ)) ⁻¹' C)
  have he : (fun ω => if (t : ℝ≥0∞) < (f ω).1 then (f ω).2.val t else (0 : ℝ × ℝ)) ⁻¹' C =
      f ⁻¹' {v | (t : ℝ≥0∞) < v.1 ∧ stoppedPrefix t v.2.val ∈ {y : CoordinatePath | y t ∈ C}} ∪
        ({ω | (t : ℝ≥0∞) < (f ω).1}ᶜ ∩ {_ω | (0 : ℝ × ℝ) ∈ C}) := by
    ext ω
    by_cases hv : (t : ℝ≥0∞) < (f ω).1 <;> simp [hv, stoppedPrefix]
  rw [he]
  exact (hf _ ⟨t, _, (measurable_pi_apply t) hC, rfl⟩).union ((hlife t).compl.inter (.const _))

lemma killed_measurable :
    @Measurable _ _ (MeasurableSpace.generateFrom prefixes) _ killed :=
  @killed_comp _ (MeasurableSpace.generateFrom prefixes) id fun _ hA =>
    MeasurableSpace.measurableSet_generateFrom hA

/-- `S07.CornerKernel_measurable`, in the stronger form for all starting splits. -/
theorem measurable_cornerLaw (h : S07.L5_1) : Measurable S07.cornerLaw := by
  have key : ∀ T, MeasurableSet[MeasurableSpace.generateFrom prefixes] T →
      Measurable fun z => S07.cornerLaw z T := by
    have hle : MeasurableSpace.generateFrom prefixes ≤ (inferInstance : MeasurableSpace S07.CornerPath) := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨t, B, hB, rfl⟩
      exact (measurableSet_lt measurable_const measurable_fst).inter
        (((measurable_stoppedPrefix t).comp (measurable_subtype_coe.comp measurable_snd)) hB)
    have huniv : Measurable fun z => S07.cornerLaw z univ := by
      have : (fun z => S07.cornerLaw z univ) = positiveQuadrant.indicator fun _ => 1 := by
        funext z
        by_cases hz : z ∈ positiveQuadrant
        · have := (h.2 z hz).1.1
          rw [indicator_of_mem hz, measure_univ]
        · rw [indicator_of_notMem hz, cornerLaw_outside hz]; rfl
      rw [this]
      exact measurable_const.indicator measurableSet_positiveQuadrant
    intro T hT
    refine MeasurableSpace.induction_on_inter (C := fun T _ => Measurable fun z => S07.cornerLaw z T)
      rfl prefixes_pi (by simp) (fun A hA => measurable_prefix_mass h hA) ?_ ?_ T hT
    · intro A hA ih
      have : (fun z => S07.cornerLaw z Aᶜ) =
          fun z => S07.cornerLaw z univ - S07.cornerLaw z A := by
        funext z
        exact measure_compl (hle _ hA)
          (((measure_mono (subset_univ _)).trans (cornerLaw_mass h z)).trans_lt ENNReal.one_lt_top).ne
      rw [this]
      exact huniv.sub ih
    · intro f hd hf ih
      simp only [measure_iUnion hd fun i => hle _ (hf i)]
      exact Measurable.tsum ih
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : (fun z => S07.cornerLaw z S) = fun z => S07.cornerLaw z (killed ⁻¹' S) := by
    funext z
    by_cases hz : z ∈ positiveQuadrant
    · refine measure_congr ?_
      filter_upwards [(h.2 z hz).1.2.2.1] with v hv
      have : killed v = v := by
        refine Prod.ext rfl (Subtype.ext (funext fun t => ?_))
        change (if (t : ℝ≥0∞) < v.1 then v.2.val t else (0 : ℝ × ℝ)) = _
        split_ifs with ht
        · rfl
        · exact (hv.2.2.2.2 t (not_lt.1 ht)).symm
      exact propext (by change v ∈ S ↔ killed v ∈ S; rw [this])
    · rw [cornerLaw_outside hz]; rfl
  rw [this]
  exact key _ (killed_measurable hS)

end CriticalFK.P165
