import CriticalFK.P1167Limit
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-! P1279: equal integrals on all events of a record. The relation passes through sums of
measures, images, null sets, limits in total variation and increasing unions of records. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1279
open IGBlueprint IGBlueprint.Lib.N25_2

variable {X Y : Type}

/-- Two functions have equal integrals on all events of the record `ℰ`. -/
def Same (ℰ : MeasurableSpace X) [MeasurableSpace X] (M : Measure X) (f g : X → ℂ) : Prop :=
  ∀ E : Set X, MeasurableSet[ℰ] E → (∫ x in E, f x ∂M) = ∫ x in E, g x ∂M

theorem Same.mono {ℰ ℱ : MeasurableSpace X} [mX : MeasurableSpace X] {M : Measure X} {f g : X → ℂ}
    (h : Same ℰ M f g) (hl : ℱ ≤ ℰ) : Same ℱ M f g := fun E hE => h E (hl E hE)

section
variable {ℰ : MeasurableSpace X} [mX : MeasurableSpace X] {M : Measure X} {f g : X → ℂ}

theorem Same.congr (h : Same ℰ M f g) {f' g' : X → ℂ} (hf : f' =ᵐ[M] f) (hg : g' =ᵐ[M] g) :
    Same ℰ M f' g' := fun E hE => by
  rw [integral_congr_ae (ae_restrict_of_ae hf), integral_congr_ae (ae_restrict_of_ae hg)]
  exact h E hE

/-- Null sets do not matter. -/
theorem Same.ev (h : Same ℰ M f g) : Same (eventuallyMeasurableSpace ℰ (ae M)) M f g := by
  rintro E ⟨F, hF, he⟩
  rw [setIntegral_congr_set he, setIntegral_congr_set he]
  exact h F hF

theorem Same.add {M' : Measure X} (h : Same ℰ M f g) (h' : Same ℰ M' f g)
    (hf : Integrable f M) (hf' : Integrable f M') (hg : Integrable g M) (hg' : Integrable g M') :
    Same ℰ (M + M') f g := fun E hE => by
  rw [Measure.restrict_add, integral_add_measure hf.integrableOn hf'.integrableOn,
    integral_add_measure hg.integrableOn hg'.integrableOn, h E hE, h' E hE]

theorem Same.smul (h : Same ℰ M f g) (c : ℝ≥0∞) : Same ℰ (c • M) f g := fun E hE => by
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure, h E hE]

theorem Same.sum {ι : Type} [Countable ι] {M : ι → Measure X} (hE : ℰ ≤ mX)
    (h : ∀ i, Same ℰ (M i) f g) (hf : Integrable f (Measure.sum M))
    (hg : Integrable g (Measure.sum M)) : Same ℰ (Measure.sum M) f g := fun E hm => by
  have e : (Measure.sum M).restrict E = Measure.sum fun i => (M i).restrict E :=
    Measure.restrict_sum _ (hE E hm)
  have h1 := hf.integrableOn (s := E)
  have h2 := hg.integrableOn (s := E)
  unfold IntegrableOn at h1 h2
  rw [e] at h1 h2 ⊢
  rw [integral_sum_measure h1, integral_sum_measure h2]
  exact tsum_congr fun i => h i E hm

/-- The relation on an image, from the relation on the source. -/
theorem Same.map {ℛ : MeasurableSpace Y} [mY : MeasurableSpace Y] (hR : ℛ ≤ mY) {v : X → Y}
    (hv : Measurable v) {a b : Y → ℂ} (ha : Measurable a) (hb : Measurable b)
    (h : Same ℰ M (fun x => a (v x)) (fun x => b (v x)))
    (hl : ℛ.comap v ≤ eventuallyMeasurableSpace ℰ (ae M)) : Same ℛ (M.map v) a b :=
  fun E hE => by
    rw [setIntegral_map (hR E hE) ha.aestronglyMeasurable hv.aemeasurable,
      setIntegral_map (hR E hE) hb.aestronglyMeasurable hv.aemeasurable]
    exact h.ev _ (hl _ ⟨E, hE, rfl⟩)

/-- The relation on the source, for the events of the image. -/
theorem Same.of_map {ℛ : MeasurableSpace Y} [mY : MeasurableSpace Y] (hR : ℛ ≤ mY) {v : X → Y}
    (hv : Measurable v) {a b : Y → ℂ} (ha : Measurable a) (hb : Measurable b)
    (h : Same ℛ (M.map v) a b) : Same (ℛ.comap v) M (fun x => a (v x)) (fun x => b (v x)) := by
  rintro _ ⟨E, hE, rfl⟩
  have h1 := h E hE
  rwa [setIntegral_map (hR E hE) ha.aestronglyMeasurable hv.aemeasurable,
    setIntegral_map (hR E hE) hb.aestronglyMeasurable hv.aemeasurable] at h1

/-- An event of the big space may be cut off. -/
theorem Same.restrict (h : Same ℰ M f g) (hE : ℰ ≤ mX) {B : Set X} (hB : MeasurableSet[ℰ] B) :
    Same ℰ (M.restrict B) f g := fun E hm => by
  rw [Measure.restrict_restrict (hE E hm)]
  exact h _ (hm.inter hB)

theorem Same.limit {P : ℕ → Measure X} [∀ n, IsFiniteMeasure (P n)] [IsFiniteMeasure M]
    (hE : ℰ ≤ mX) (hlim : Tendsto (fun n => tv (P n) M) atTop (𝓝 0)) (hf : Measurable f)
    (hg : Measurable g) (hf1 : ∀ x, ‖f x‖ ≤ 1) (hg1 : ∀ x, ‖g x‖ ≤ 1)
    (h : ∀ᶠ n in atTop, Same ℰ (P n) f g) : Same ℰ M f g := fun E hm => by
  have hm' := hE E hm
  have key {a : X → ℂ} (ha : Measurable a) (ha1 : ∀ x, ‖a x‖ ≤ 1) :
      Tendsto (fun n => ∫ x in E, a x ∂P n) atTop (𝓝 (∫ x in E, a x ∂M)) := by
    simp only [← integral_indicator hm']
    refine P1167.tendsto_integral_complex P M hlim (ha.indicator hm') (K := 1) fun x => ?_
    exact (norm_indicator_le_norm_self a x).trans (ha1 x)
  refine tendsto_nhds_unique (key hf hf1) ((key hg hg1).congr' ?_)
  filter_upwards [h] with n hn using (hn E hm).symm

/-- Increasing unions of records. -/
theorem Same.iSup [IsFiniteMeasure M] {𝓔 : ℕ → MeasurableSpace X} (hE : ∀ n, 𝓔 n ≤ mX)
    (hmo : Monotone 𝓔) (hf : Integrable f M) (hg : Integrable g M) {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n → Same (𝓔 n) M f g) : Same (⨆ n, 𝓔 n) M f g := by
  have h' (n : ℕ) : Same (𝓔 n) M f g := (h _ (le_max_right n n₀)).mono (hmo (le_max_left _ _))
  have hle : (⨆ n, 𝓔 n) ≤ mX := iSup_le hE
  intro E hm
  refine MeasurableSpace.induction_on_inter (m := ⨆ n, 𝓔 n)
    (C := fun E _ => (∫ x in E, f x ∂M) = ∫ x in E, g x ∂M)
    (MeasurableSpace.generateFrom_iUnion_measurableSet 𝓔).symm
    (isPiSystem_iUnion_of_monotone _ (fun n => @MeasurableSpace.isPiSystem_measurableSet X (𝓔 n))
      fun i j hij s hs => hmo hij s hs) ?_ ?_ ?_ ?_ E hm
  · simp
  · intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    exact h' n t hn
  · intro t ht he
    have h1 := h' 0 univ (@MeasurableSet.univ X (𝓔 0))
    rw [setIntegral_univ, setIntegral_univ] at h1
    rw [setIntegral_compl (hle t ht) hf, setIntegral_compl (hle t ht) hg, he, h1]
  · intro s hd hs he
    rw [integral_iUnion (fun i => hle _ (hs i)) hd hf.integrableOn,
      integral_iUnion (fun i => hle _ (hs i)) hd hg.integrableOn]
    exact tsum_congr he

end

/-- Bounded by one everywhere. -/
def clip (c : ℂ) : ℂ := if ‖c‖ ≤ 1 then c else 0

theorem measurable_clip : Measurable clip :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

theorem norm_clip (c : ℂ) : ‖clip c‖ ≤ 1 := by
  unfold clip; split_ifs with h
  · exact h
  · simp

theorem clip_eq {c : ℂ} (h : ‖c‖ ≤ 1) : clip c = c := ite_eq_left h

/-- A function which is almost surely a recorded function is recorded up to null sets. -/
theorem comap_le_ev {T : Type} [MeasurableSpace T] {ℰ : MeasurableSpace X} [MeasurableSpace X]
    {M : Measure X} {f f' : X → T} (hf : Measurable[ℰ] f') (h : f =ᵐ[M] f') :
    MeasurableSpace.comap f inferInstance ≤ eventuallyMeasurableSpace ℰ (ae M) :=
  measurable_iff_comap_le.1 (hf.eventuallyMeasurable_of_eventuallyEq h)

end CriticalFK.P1279
