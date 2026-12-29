import CriticalFK.P1827Label
import CriticalFK.P704Plan
import CriticalFK.P200Removal
import CriticalFK.P202Disk

/-! P1827: `P704.Gap2`. The two coloured fields tell the label, in both charts; and the embedded input tells the colours, since
the painted field is drawn from it by one kernel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1827
open I01 S10 P705

/-- What is used of the marked limit sphere. -/
structure Fine (s : S09.SphereMarked) : Prop where
  good : GoodMarked s
  simple : s.1.1.2.IsSimpleDisjoint
  bit : s.2.2 = false
  atoms : ∀ p, (s.1.1.1.2 : Measure ST3.Sphere) {p} = 0
  areas : AreasDistinct s.1

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
include hx

theorem fine_ae (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : ∀ᵐ ω ∂x.primary.law, Fine (x.sphere ω) := by
  refine sphere_ae hx (p := Fine) ?_
  filter_upwards [good_marked hC h9, P191.disjoint_loops_ae hC, no_atoms, P192.marked_of_sample (DistinctAreas_of hC h9)]
    with s a b c d e
  exact ⟨a, b, e, c, d⟩

theorem comparison_ae : ∀ᵐ ω ∂x.primary.law, S09.MarkedComparison (fun j => P539.markOf (x.primary.finite j ω)) (x.sphere ω) := by
  have h : ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω := by
    cases κ with
    | free => exact hx.1.2.2.2.2.2
    | unit n => exact hx.2.2.2.2.2.2.2.1
  exact h.mono fun ω h => h.2.2.2.2.2.2.1

omit hx in
/-- **The number of the label**, for one painted sample. -/
theorem mainLimit_eq {ω : Ω} {g : ReadChart} {w : WallSample} (hF : Fine (x.sphere ω))
    (hM : S09.MarkedComparison (fun j => P539.markOf (x.primary.finite j ω)) (x.sphere ω)) (hP : Painted g (x.sphere ω) w) :
    P704.mainLimit x ω = (blueReader ((gaugeTarget g (x.sphere ω).1).1.2 : Measure ST3.Sphere) (walls false w.1)).toReal := by
  obtain ⟨W, σ, col, h1, h2, h3⟩ := exists_colour hP hF.good hF.simple hF.bit
  obtain ⟨i, hi⟩ := exists_mostEven hF.good hF.simple hF.atoms hF.areas
  obtain ⟨i0, hi0⟩ := hF.good.2.1
  rw [blue_value hP hF.good h1 hi]
  exact (mainBlue_limit hM hF.good hF.simple hF.bit hF.atoms h2 hi0 (h3 i0 hi0) hi).limsup_eq

end Surface

/-- The reader of the label. -/
def labelReader (r : PlaneField → ST2.State × ℝ) (v : PlaneField × AuxiliaryField) : P704.Label :=
  (((((r v.1).1, unmarked (walls false v.2)), (r v.1).2)),
    (blueReader ((r v.1).1.2 : Measure ST3.Sphere) (walls false v.2)).toReal)

theorem labelReader_measurable {r : PlaneField → ST2.State × ℝ} (hr : Measurable r) (hw : Measurable (walls false)) :
    Measurable (labelReader r) := by
  have h1 : Measurable fun v : PlaneField × AuxiliaryField => (r v.1).1 := hr.fst.comp measurable_fst
  have h2 : Measurable fun v : PlaneField × AuxiliaryField => walls false v.2 := hw.comp measurable_snd
  refine ((h1.prodMk (P203.measurable_unmarked.comp h2)).prodMk (hr.snd.comp measurable_fst)).prodMk ?_
  exact (blueReader_measurable (probability_coe.comp (continuous_snd.measurable.comp h1))
    (fun v => (inferInstance : IsProbabilityMeasure ((r v.1).1.2 : Measure ST3.Sphere))) h2).ennreal_toReal

/-- **The two fields tell the label**: for almost every surface and almost every painted field. -/
theorem label_ae (H : P1761.WallInputs) (h9 : S08.P5_9) {r : PlaneField → ST2.State × ℝ}
    (hr : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ c : ℝ, r (shift (ST2.localField 2 s.1) c) = (s, c)) (g : ReadChart)
    {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, ∀ᵐ w ∂paintedKernel g (x.sphere ω),
      labelReader r (inputFields g (surfaceInput x ω, w)) = P704.label g x ω := by
  have h1 : ∀ᵐ ω ∂x.primary.law, ∀ c : ℝ, r (shift (ST2.localField 2 (gaugeTarget g (x.sphere ω).1).1.1) c) =
      ((gaugeTarget g (x.sphere ω).1).1, c) :=
    sphere_ae hx (p := fun s => ∀ c : ℝ, r (shift (ST2.localField 2 (gaugeTarget g s.1).1.1) c) = ((gaugeTarget g s.1).1, c))
      ((gauge_ae H.cle g (p := fun t => ∀ c : ℝ, r (shift (ST2.localField 2 t.1.1) c) = (t.1, c))
        (Measure.quasiMeasurePreserving_fst.ae hr)).mono fun _ h _ => h)
  filter_upwards [h1, fine_ae hx H.cle h9, comparison_ae hx, painted_ae H h9 g hx] with ω a b c d
  filter_upwards [d] with w hw
  have e : r (inputFields g (surfaceInput x ω, w)).1 = ((gaugeTarget g (x.sphere ω).1).1, x.height ω) := a (x.height ω)
  unfold labelReader
  rw [e]
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) ?_
  · exact loops_value hw
  · exact (mainLimit_eq b c hw).symm

/-- **`P704.Gap2`**, from named earlier statements. -/
theorem Gap2_of (hs : S43.U6_1a_signs) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : P704.Gap2 := by
  intro hf h8 h6 κ Ω _ x hx
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, hs, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, h6⟩
  obtain ⟨r, hr, hr'⟩ := exists_real_reader
  have hF := labelReader_measurable hr (h8.2 false).1
  have hK : IsMarkovKernel fieldCompanionKernel := P704.kernel_markov hf hx (g := .sphere) (by decide)
  have hprob : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hsm : Measurable x.sphere := (P589.surface_core κ x hx).2.2.1
  refine ⟨?_, fun g hg => ⟨labelReader r, hF, ?_⟩⟩
  · -- the mean of the number over the painted field
    let K : Kernel SurfaceInput WallSample := (paintedKernel .sphere).comap (fun v : SurfaceInput => v.2.1.1) (by fun_prop)
    have hm : Measurable fun p : SurfaceInput × WallSample => (labelReader r (inputFields .sphere p)).2 :=
      (hF.comp (P589.inputFields_measurable P589.gaugeTarget_measurable _)).snd
    refine ⟨fun v => ∫ w, (labelReader r (inputFields .sphere (v, w))).2 ∂K v,
      (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable, ?_⟩
    filter_upwards [label_ae H h9 hr' .sphere hx] with ω h
    have h1 : (fun w => (labelReader r (inputFields .sphere (surfaceInput x ω, w))).2) =ᵐ[K (surfaceInput x ω)]
        fun _ => P704.mainLimit x ω := h.mono fun w hw => congrArg Prod.snd hw
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  · -- from the kernel to the law
    let : PolishSpace ST2.HMinusOne := P11.hMinusOne_polish
    let : PolishSpace ST3.LoopCollection := ST3.collection_polish
    have hL := P704.label_measurable hx g
    have hR : Measurable fun s : Ω × WallSample => labelReader r (inputFields g (fieldInput x s)) := by
      refine hF.comp (Measurable.prodMk ?_ measurable_snd.fst)
      have hh : Measurable fun ω => shift (ST2.localField 2 (gaugeTarget g (x.sphere ω).1).1.1) (x.height ω) :=
        Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp (continuous_fst.measurable.comp
          ((P589.gaugeTarget_measurable g).comp hsm.fst).fst)).prodMk (P704.height_measurable hx))
      exact hh.comp measurable_fst
    have hset : MeasurableSet {s : Ω × WallSample | labelReader r (inputFields g (fieldInput x s)) = P704.label g x s.1} :=
      measurableSet_eq_fun hR (hL.comp measurable_fst)
    change ∀ᵐ s ∂surfaceLaw g x, _
    rw [surfaceLaw_painted g x hsm]
    refine (Measure.ae_compProd_iff hset).2 ?_
    exact label_ae H h9 hr' g hx

end CriticalFK.P1827
#print axioms CriticalFK.P1827.Gap2_of
