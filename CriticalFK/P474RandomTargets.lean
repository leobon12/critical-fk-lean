import CriticalFK.P474Families
import CriticalFK.P474EndpointLaw

/-! Pulling the two-target statements back to random marks, including repeated
targets. No measurability of the geometric conclusion is assumed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

def ThreeMarks (e : ℂ × ℂ × ℂ) : Prop :=
  S44.GoodMarks e.1 e.2.1 ∧ S44.GoodMarks e.1 e.2.2 ∧ e.2.1 ≠ e.2.2

theorem measurableSet_threeMarks : MeasurableSet {e | ThreeMarks e} := by
  have hg : MeasurableSet {e : ℂ × ℂ | S44.GoodMarks e.1 e.2} :=
    (P91.measurableSet_circle.preimage measurable_fst).inter
      ((P91.measurableSet_circle.preimage measurable_snd).inter
        (measurableSet_eq_fun measurable_fst measurable_snd).compl)
  exact (hg.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    ((hg.preimage (measurable_fst.prodMk measurable_snd.snd)).inter
      (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl)

theorem threeMarks_anchor : ThreeMarks (1, -1, Complex.I) := by
  have hi : (1 : ℂ) ≠ Complex.I := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hni : (-1 : ℂ) ≠ Complex.I := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  simp only [ThreeMarks, S44.GoodMarks, S04.boundaryCircle, mem_setOf_eq,
    norm_one, norm_neg, Complex.norm_I]
  exact ⟨⟨True.intro, True.intro, by norm_num⟩, ⟨True.intro, True.intro, hi⟩, hni⟩

def safeTriple (e : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  if ThreeMarks e then e else (1, -1, Complex.I)

theorem measurable_safeTriple : Measurable safeTriple :=
  measurable_id.ite measurableSet_threeMarks measurable_const

theorem safeTriple_good (e : ℂ × ℂ × ℂ) : ThreeMarks (safeTriple e) := by
  unfold safeTriple
  split_ifs with he
  · exact he
  · exact threeMarks_anchor

/-- The guard avoids conditioning on a possibly null set of distinct targets.
The conclusion may read whole traces, so its measurability is not used. -/
theorem ae_twoTargets_pullback {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ)
    {marks : Ω → ℂ × ℂ × ℂ} (hm : Measurable marks)
    {P : (ℂ × ℂ × ℂ) → Fld dWin → Prop}
    (hP : ∀ ν, S44.TwoTargets ν → ∀ᵐ w ∂ν.prod (S44.levelLaw c), P w.1 w.2) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c), ThreeMarks (marks w.1) → P (marks w.1) w.2 := by
  let f := safeTriple ∘ marks
  have hf : Measurable f := measurable_safeTriple.comp hm
  let ν := μ.map f
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hgood : S44.TwoTargets ν := by
    refine ⟨hν, ?_⟩
    exact (ae_map_iff hf.aemeasurable measurableSet_threeMarks).2
      (ae_of_all μ fun ω => safeTriple_good (marks ω))
  have h := hP ν hgood
  have he : (μ.prod (S44.levelLaw c)).map (Prod.map f id) =
      ν.prod (S44.levelLaw c) := by
    have := field_prob c
    rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  rw [← he] at h
  filter_upwards [ae_of_ae_map (hf.prodMap measurable_id).aemeasurable h] with w hw
  intro hg
  simpa only [Prod.map, id_eq, f, Function.comp_apply, safeTriple, if_pos hg] using hw

theorem sameUntil_self (x y : ℂ) (g : S05.Geometry) (s : ℝ≥0) :
    S44.SameUntil x y y g g s s :=
  ⟨id, continuous_id.continuousOn, strictMono_id.strictMonoOn _, rfl, rfl,
    fun _ _ => ⟨rfl, Iff.rfl⟩⟩

def TargetAgreement (c : ℝ) (e : ℂ × ℂ × ℂ) (J : Fld dWin) : Prop :=
  ∀ s, S05.targetCollar
      (S05.targetComponent (geometricMarks e.1 e.2.1) (S44.geo c e.1 e.2.1 J) s) e.2.2 →
    ∃ t, S44.SameUntil e.1 e.2.1 e.2.2
      (S44.geo c e.1 e.2.1 J) (S44.geo c e.1 e.2.2 J) s t

theorem target_on_random_marks (ht : S44.Q13_target)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) {marks : Ω → ℂ × ℂ × ℂ} (hm : Measurable marks)
    (hg : ∀ᵐ ω ∂μ, S44.GoodMarks (marks ω).1 (marks ω).2.1 ∧
      S44.GoodMarks (marks ω).1 (marks ω).2.2) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c), TargetAgreement c (marks w.1) w.2 := by
  have := field_prob c
  have hp := ae_twoTargets_pullback μ c hm (P := TargetAgreement c)
    (fun ν hν => ht c ν hν)
  filter_upwards [hp, Measure.quasiMeasurePreserving_fst.ae hg] with w hw hgood
  by_cases he : (marks w.1).2.1 = (marks w.1).2.2
  · intro s _
    rw [← he]
    exact ⟨s, sameUntil_self _ _ _ _⟩
  · exact hw ⟨hgood.1, hgood.2, he⟩

/-- One event suffices for all ordered pairs in a random countable list. -/
theorem target_on_random_list (ht : S44.Q13_target)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℝ) {X : Ω → ℂ} {Y : Ω → ℕ → ℂ}
    (hx : Measurable X) (hy : Measurable Y)
    (hg : ∀ᵐ ω ∂μ, ∀ n, S44.GoodMarks (X ω) (Y ω n)) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c), ∀ i j,
      TargetAgreement c (X w.1, Y w.1 i, Y w.1 j) w.2 := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  exact target_on_random_marks ht μ c (marks := fun ω => (X ω, Y ω i, Y ω j))
    (hx.prodMk (((measurable_pi_apply i).comp hy).prodMk
      ((measurable_pi_apply j).comp hy))) (hg.mono fun _ hw => ⟨hw i, hw j⟩)

end CriticalFK.P474
