import CriticalFK.P2027Std
import CriticalFK.P2086

/-! P2027, part 5: **almost every exploration is `Fine`** (`fine_ae`); presence of the callers and the number of the blue root are measurable up to null sets (`met_null`, `root_ae`). -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding Ends Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2027
open I01 P701 P1622 K13 P1990 P1998 P2085
open P1897 (bk af)

section One
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Kernel Input Data}

theorem input_measurable (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)

theorem fine_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hm : S10.L6_8) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (ht : P1868.IsTidy q (inputLaw x)) :
    ∀ᵐ e ∂keepLaw x q, Fine e := by
  have := K13.surface_finite hx
  have := hq.markov
  have := joint_prob (q := q) hC h6 hx
  have hΛ := K13.surface_onSphere hx
  have h1 : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), Realizes r.1 r.2 ∧ P2087.Tame r.2.1.1 ∧ P1868.TidyBase r.2.1.1 ∧ P209.Nice r.2.1.1.1 := by
    filter_upwards [P1853.field_ae hC h6 (P1896.good_ae hC h6 hm) hΛ hq,P1853.field_ae hC h6 (P231.ae_fair P201.U6_1a_new h6.1 h6.2.1) hΛ hq,hq.shown,
      P1860.disks_ae hq,ht,P1853.field_nice hC h6 hΛ hq] with r a b c d f g
    obtain ⟨R,r1,r2,-⟩ := c.central
    exact ⟨c,⟨a,b,⟨R,r1,r2⟩,c.charts,d⟩,f,g⟩
  refine P192.ae_map_push keep_measurable ?_
  filter_upwards [P1992.lower (input_measurable hC h6) hx hq
    (p := fun r => Realizes r.1 r.2 ∧ P2087.Tame r.2.1.1 ∧ P1868.TidyBase r.2.1.1 ∧ P209.Nice r.2.1.1.1) h1] with r ⟨b,c,d,f⟩
  obtain ⟨V,hV,-⟩ := b.tour
  obtain ⟨R,c1,c2,c3⟩ := b.central
  refine ⟨b.real,c,d,f,hV.roots true,R,c1,c2,c3.trans ?_⟩
  unfold gaugeLoop
  rw [P38.loop_map_trace, P705.gaugeMap_marks]; rfl

theorem met_null (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) (n : ℕ) :
    NullMeasurableSet {e : Keep | Met (withBase e.2) n} (keepLaw x q) := by
  have := hq.markov
  have := joint_prob (q := q) hC h6 hx
  obtain ⟨M,D,mM,mD,spec⟩ := P2086.readers hC h6
  have h1 : ∀ᵐ r ∂K13.jointInput x q, ∀ n, Met (withBase r.2.1.1) n ↔ r.2.1.1 ∈ M n :=
    (ae_of_ae_map stand_measurable.aemeasurable (spec hx hq)).mono fun r h n => (h n).1
  have h2 : ∀ᵐ e ∂keepLaw x q, ∀ n, Met (withBase e.2) n ↔ e.2 ∈ M n := P192.ae_map_push keep_measurable h1
  exact (measurable_snd (mM n)).nullMeasurableSet.congr (h2.mono fun e h => propext (h n).symm)

theorem root_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hx : IsSurface κ x) (hq : IsExploration q (inputLaw x)) :
    AEMeasurable (fun e : Keep => rootOf e.2) (keepLaw x q) := by
  have := K13.surface_finite hx
  have := hq.markov
  have hr : AEMeasurable rootOf ((inputLaw x ⊗ₘ q).map fun r => r.2.1.1) := by
    have h3 := hq.root
    rwa [← Measure.snd_compProd, Measure.snd, Measure.map_map measurable_fst.fst measurable_snd] at h3
  refine AEMeasurable.comp_measurable (g := rootOf) (hr.mono_ac ?_) measurable_snd
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have mb : Measurable fun r : Input × Data => r.2.1.1 := by fun_prop
  rw [Measure.map_apply mb hN] at h0
  have h1 := P1992.lower (input_measurable hC h6) hx hq (p := fun r => r.2.1.1 ∉ N) (measure_eq_zero_iff_ae_notMem.1 h0)
  rw [Measure.map_apply measurable_snd hN, keepLaw, Measure.map_apply keep_measurable (measurable_snd hN)]
  exact measure_eq_zero_iff_ae_notMem.2 h1

end One

end CriticalFK.P2027
