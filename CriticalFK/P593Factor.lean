import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! P593: a reading b which is determined by a on one Borel set is a Borel function of a there. No measure and no
measurable image: two disjoint analytic sets are separated by a Borel set. -/
open Set MeasureTheory
namespace CriticalFK.P593

theorem factor_real {X A : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace A] [StandardBorelSpace A]
    {R : Set X} (hR : MeasurableSet R) {a : X → A} {b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    (h : ∀ x ∈ R, ∀ y ∈ R, a x = a y → b x = b y) : ∃ g : A → ℝ, Measurable g ∧ ∀ x ∈ R, g (a x) = b x := by
  classical
  let := upgradeStandardBorel A
  have hs : ∀ q : ℚ, ∃ u : Set A, a '' (R ∩ {x | b x ≤ q}) ⊆ u ∧ Disjoint (a '' (R ∩ {x | (q : ℝ) < b x})) u ∧ MeasurableSet u := by
    intro q
    refine AnalyticSet.measurablySeparable ((hR.inter (measurableSet_le hb measurable_const)).analyticSet_image ha)
      ((hR.inter (measurableSet_lt measurable_const hb)).analyticSet_image ha) ?_
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩ ⟨y, ⟨h3, h4⟩, h5⟩
    have := h y h3 x h1 h5
    simp only [mem_ofPred_eq] at h2 h4
    linarith
  choose u h1 h2 h3 using hs
  refine ⟨fun y => (⨅ q : ℚ, if y ∈ u q then ((q : ℝ) : EReal) else ⊤).toReal, ?_, fun x hx => ?_⟩
  · exact (Measurable.iInf fun q => Measurable.ite (h3 q) measurable_const measurable_const).ereal_toReal
  · have hu : ∀ q : ℚ, a x ∈ u q ↔ b x ≤ q := fun q => by
      constructor
      · intro hq
        by_contra hlt
        exact Set.disjoint_left.1 (h2 q) ⟨x, ⟨hx, not_le.1 hlt⟩, rfl⟩ hq
      · exact fun hq => h1 q ⟨x, ⟨hx, hq⟩, rfl⟩
    have e : (⨅ q : ℚ, if a x ∈ u q then ((q : ℝ) : EReal) else ⊤) = (b x : EReal) := by
      refine le_antisymm ?_ (le_iInf fun q => ?_)
      · refine le_of_forall_gt fun c hc => ?_
        obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 hc
        refine (iInf_le _ q).trans_lt ?_
        rw [ite_eq_left ((hu q).2 (EReal.coe_lt_coe_iff.1 hq1).le)]
        exact hq2
      · split_ifs with hq
        · exact EReal.coe_le_coe_iff.2 ((hu q).1 hq)
        · exact le_top
    simp only [e, EReal.toReal_coe]

/-- **Factor.** -/
theorem factor_of_set {X A Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {R : Set X} (hR : MeasurableSet R) {a : X → A} {b : X → Z} (ha : Measurable a) (hb : Measurable b)
    (h : ∀ x ∈ R, ∀ y ∈ R, a x = a y → b x = b y) : ∃ g : A → Z, Measurable g ∧ ∀ x ∈ R, g (a x) = b x := by
  have he := measurableEmbedding_embeddingReal Z
  obtain ⟨g, hg, h'⟩ := factor_real hR ha (he.measurable.comp hb) fun x hx y hy e => congrArg (embeddingReal Z) (h x hx y hy e)
  refine ⟨Function.extend (embeddingReal Z) id (fun _ => Classical.arbitrary Z) ∘ g,
    (he.measurable_extend measurable_id measurable_const).comp hg, fun x hx => ?_⟩
  change Function.extend _ _ _ (g (a x)) = _
  rw [h' x hx]
  exact he.injective.extend_apply _ _ _

end CriticalFK.P593
