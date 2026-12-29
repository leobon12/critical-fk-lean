import CriticalFK.P519Fields
import CriticalFK.P502Reader
import CriticalFK.P363Measurable
import CriticalFK.P02LocalMetric

/-! P519: comparison versions of the ordinary experiment (pp. 156-160). The certificate
infima are Borel; no completion is used. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P519
open I01

/-- The σ-algebra of the Palm samples tests every size separately. -/
theorem palm_measurable {β : Type*} [MeasurableSpace β]
    {f : (Σ k : ℕ, FiniteSample k) → β} (hf : ∀ k, Measurable fun s => f ⟨k, s⟩) :
    Measurable fun y : PalmSample => f ⟨y.1, y.2.1⟩ := by
  intro s hs
  change MeasurableSet[⨅ k, MeasurableSpace.map (Sigma.mk k) inferInstance] _
  refine MeasurableSpace.measurableSet_iInf.mpr fun k => ?_
  exact ((hf k).comp measurable_fst) hs

theorem palm_measurableSet {p : (Σ k : ℕ, FiniteSample k) → Prop}
    (hp : ∀ k, MeasurableSet {s | p ⟨k, s⟩}) :
    MeasurableSet {y : PalmSample | p ⟨y.1, y.2.1⟩} := by
  change MeasurableSet[⨅ k, MeasurableSpace.map (Sigma.mk k) inferInstance] _
  exact MeasurableSpace.measurableSet_iInf.mpr fun k => (hp k).preimage measurable_fst

theorem reader_measurable {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (hx : ∀ i j, Measurable (x.finite i j)) (ξ : ℝ) (i : ℤ) :
    S17.MeasurableReader (x.passage ξ i) := by
  have hd (j : ℕ) (w : WalkCode) (t : unitInterval) :
      Measurable fun ω => walkDraw (x.finite i j ω).2.1 w prototypeChart t :=
    (palm_measurable (f := fun y => walkDraw y.2 w prototypeChart t)
      fun _ => P502.walkDraw_measurable w prototypeChart t).comp (hx i j)
  refine ⟨fun _ => inferInstance, fun j w => ?_, fun _ _ => measurable_const, hd,
    fun j w a => hd j w _⟩
  exact (palm_measurableSet (p := fun y => walkAvailable y.2 w prototypeChart)
    fun _ => P502.walkAvailable_measurableSet w prototypeChart).preimage (hx i j)

theorem metric_measurable {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (hx : Measurable x.limit) (hh : Measurable x.height) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    (hD : ST2.IsCriticalDG ξ D) : Measurable (x.metric ξ D) :=
  ((P02.L2_10_of.2 ξ D hD).1.measurable _).comp
    ((Lib.N2_3R.measurable_restrictField le_top).comp (field_measurable x hx hh))

theorem patch_open (n : ℕ) : IsOpen (ordinaryPatch n) := by
  have h : ordinaryPatch n = ⋃ q ∈ (Encodable.decode (α := List RationalBall) n).getD [],
      {z : OrdinaryPoint | dist z.val ((q.1 : ℂ) + Complex.I * (q.2.1 : ℂ)) < (q.2.2 : ℝ)} := by
    ext z
    simp [ordinaryPatch]
  rw [h]
  exact isOpen_biUnion fun q _ =>
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const

theorem certificate_measurable {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    {E : S17.PassageData Ω O W} (hE : S17.MeasurableReader E) {U : Set O} (hU : IsOpen U)
    (p q : O) : Measurable fun ω => S17.F_U E ω U p q :=
  measurable_of_Iio fun r => (measurable_id.prodMk (measurable_const (a := (p, q))))
    (P363.measurableSet_F_U_lt hE hU r)

/-- Comparison versions. No hypotheses. -/
theorem Comparison_versions_of : I01.Comparison_versions := by
  intro ξ D hD Ω _ x hx _
  have hf := fun i j => (hx.2.2.2.2.2.2.2.1 i j).1
  have hr := fun i => reader_measurable x hf ξ.val i
  refine ⟨fun _ => metric_measurable x hx.2.2.2.1 hx.2.2.2.2.1 hD, fun r j w =>
    ⟨(hr r).2.1 j w, (hr r).2.2.1 j w, ?_⟩, ?_⟩
  · exact ContinuousMap.measurable_iff_eval.2 ((hr r).2.2.2.1 j w)
  · rintro r μ rfl
    exact ⟨hx.2.1, fun n a b => (certificate_measurable (hr r) (patch_open n) _ _).aemeasurable⟩

#print axioms Comparison_versions_of
end CriticalFK.P519
