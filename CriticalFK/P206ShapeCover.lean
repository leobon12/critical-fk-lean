import CriticalFK.P206ArcCollars
import CriticalFK.P206Product
import CriticalFK.P206Finite

/-! Almost-everywhere geometric inputs and sigma-finite shape covers. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
open scoped ENNReal
namespace CriticalFK.P206
open S10

/-- Transfer any single-wall sample assertion to the first factor of the
actual conditional product. The assertion need not be Borel. -/
theorem doubleLaw_wall_ae (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    {P : AuxiliaryField × S10.Wall → Prop}
    (h : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), P (x.1.1, x.2)) :
    ∀ᵐ x ∂doubleLaw p q B, P (x.1, x.outer) := by
  let := palm_standardBorel
  let := auxiliary_standardBorel
  let := wall_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hB p).1.2.2.2.2.2.1
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  apply ae_conditional_product_left
  rw [(hB p).2.2.2.1.2]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite
    (measurable_fst.fst.prodMk measurable_snd) h

theorem arcCampbell_proper (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B) :
    ∀ᵐ x ∂arcCampbell p B, ProperArc B x.1.2 x.2.arc := by
  have hinit := hL p B hball
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hB p).1.2.2.2.2.2.1
  let := palm_standardBorel
  let := arcSample_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  unfold arcCampbell
  apply Measure.ae_sum_iff.mpr
  intro n
  apply Lib.N22_1.ae_map_pred_source_sigmaFinite
    (measurable_id.prodMk ((measurable_arcAt hinit.1 n).comp measurable_snd))
  filter_upwards [ae_restrict_of_ae hinit.2.2.2.2.2.2.1,
    ae_restrict_mem (measurable_arcSelected hinit.1 n)] with x hx hselected
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hselected
  have hproper : ProperArc B x.2 a := (hx.1 a).mpr ⟨n, ha⟩
  change ProperArc B x.2 (arcAt B x.2 n).arc
  simpa only [arcAt, ha, Option.getD_some] using hproper

theorem doubleLaw_arc_avoids_pole (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) :
    ∀ᵐ x ∂doubleLaw p q B, pole ∉ x.observed.arc.trace := by
  let := auxiliary_standardBorel
  let := wall_standardBorel
  let := arc_standardBorel
  let := arcSample_standardBorel
  let : Nonempty ArcSample :=
    ⟨(((reduceField commonPeriod 0, fun _ => none), defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  let : SigmaFinite (arcCampbell q B) := (hL q B hball).2.2.2.2.2.1
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  have hb : Bornology.IsBounded (points B) := by
    obtain ⟨z, r, _, he⟩ := hball
    rw [he]; exact Metric.isBounded_ball
  apply ae_conditional_product_right (κ := loopIntensity p)
    (η := markedArcIntensity q B) (P := fun x => pole ∉ x.2.2.arc.trace)
  rw [(hL q B hball).2.2.2.1.2]
  apply Lib.N22_1.ae_map_pred_source_sigmaFinite
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact (arcCampbell_proper hB hL q B hball).mono fun x hx =>
    P204.properArc_pole_notMem hb hx

/-- Measurable finite shape windows need cover only almost every good
sample. The good-sample restriction itself need not be measurable. -/
theorem sigmaFinite_map_restrict_of_countable_cover
    {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    (μ : Measure X) (G : Set X) (f : X → Y) (hf : Measurable f)
    (s : I → Set Y) (hs : ∀ i, MeasurableSet (s i))
    (hfin : ∀ i, μ (f ⁻¹' s i) < ∞)
    (hcover : ∀ᵐ x ∂μ, x ∈ G → ∃ i, f x ∈ s i) :
    SigmaFinite ((μ.restrict G).map f) := by
  let ν := (μ.restrict G).map f
  let N := (⋃ i, s i)ᶜ
  have hN : ν N = 0 := by
    rw [Measure.map_apply hf (MeasurableSet.iUnion hs).compl,
      Measure.restrict_apply (hf (MeasurableSet.iUnion hs).compl)]
    apply measure_mono_null _ (ae_iff.mp hcover)
    rintro x ⟨hx, hg⟩ h
    obtain ⟨i, hi⟩ := h hg
    exact hx (mem_iUnion.mpr ⟨i, hi⟩)
  apply Measure.sigmaFinite_of_countable ((countable_range s).insert N)
  · intro T hT
    rcases mem_insert_iff.mp hT with rfl | ⟨i, rfl⟩
    · rw [hN]; exact ENNReal.zero_lt_top
    · rw [Measure.map_apply hf (hs i)]
      exact (Measure.restrict_le_self _).trans_lt (hfin i)
  · ext y
    simp only [mem_sUnion, mem_insert_iff, mem_range, mem_univ, iff_true]
    by_cases hy : ∃ i, y ∈ s i
    · obtain ⟨i, hi⟩ := hy
      exact ⟨s i, Or.inr ⟨i, rfl⟩, hi⟩
    · exact ⟨N, Or.inl rfl, by simpa only [N, mem_compl_iff, mem_iUnion] using hy⟩

end CriticalFK.P206
