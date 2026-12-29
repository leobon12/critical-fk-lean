import CriticalFK.P577Support

/-! The actual buffered record has a completion, including its finite fillings. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal
namespace CriticalFK.P577
open I01

theorem record_buffered (N : IncidenceNames) (e : PassageCase) (r P : ℝ)
    (w : PassageView) (z : S20.BufferData)
    (h : S20.Buffered e.regime r P z e.hasHelper (decide (e.kind ≠ .none)) false) :
    S20.Buffered e.regime r P z (N.apply (passageRecord e r P w)).helper.isSome
      (decide ((N.apply (passageRecord e r P w)).tags.transfer ≠ .none)) false := by
  have hh : (N.apply (passageRecord e r P w)).helper.isSome = true → e.hasHelper = true := by
    cases he : e.hasHelper <;> simp [IncidenceNames.apply, passageRecord, he]
  change S20.Buffered e.regime r P z _ (decide (e.kind ≠ .none)) false
  exact ⟨h.1,h.2.1,h.2.2.1,fun ht => h.2.2.2.1 (hh ht),h.2.2.2.2⟩

theorem L10_14_reading_actual_of (hd : CriticalFK.I01.DiskEncoding)
    (hg : CriticalFK.I01.SegmentGeometryRealization)
    (hh : CriticalFK.I01.HelperProbability) : CriticalFK.I01.L10_14_reading_actual := by
  intro c buffers s interval _ _ hf N e a level n
  refine ⟨measurable_of_countable _, .of_discrete, ?_⟩
  apply ae_restrict_of_ae
  change ∀ᵐ R ∂(liftedRecords c buffers s interval e a n (level n)).map N.apply,
    ((passageModel N c buffers s interval e a level).completions n R).Nonempty
  apply (ae_map_iff (measurable_of_countable N.apply).aemeasurable .of_discrete).2
  unfold liftedRecords
  apply (ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete).2
  filter_upwards [ae_restrict_of_ae (lifted_support hd hg hh hf n),
    ae_restrict_mem (show MeasurableSet {x | S20.Buffered e.regime
      (levelTime c (s n) (level n)) (levelPerimeter c (s n) (level n))
      (buffersOf e (levelTime c (s n) (level n)) (levelPerimeter c (s n) (level n))
        (testGrid c (s n)) (actualView e (levelTime c (s n) (level n)) a x))
      e.hasHelper (decide (e.kind ≠ .none)) false} from .of_discrete)] with x hx hb
  refine ⟨⟨x,hx.1⟩, trivial, rfl, ?_⟩
  change S20.Buffered e.regime _ _ (if x.1.main.1 = (s n).p then _ else _) _ _ false
  rw [if_pos hx.2]
  exact record_buffered N e _ _ _ _ hb

#print axioms L10_14_reading_actual_of

end CriticalFK.P577
