import CriticalFK.P599Kernel
import CriticalFK.P599Repair
import CriticalFK.P589Charts

/-! The random choice of a chart (7.23): what holds on all charts holds on the chosen one, and a
statement on input, pool and library can be read in the order input, pool, library. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P599
open I01

/-- The local data of the fields. -/
def localData (g : ReadChart) (U : Window) (v : FieldInput) : S15.LocalPair U :=
  S16.localFields U (inputFields g v)

theorem localData_measurable (g : ReadChart) (U : Window) : Measurable (localData g U) :=
  (P589.localFields_measurable U).comp (P589.inputFields_measurable P589.gaugeTarget_measurable g)

theorem marks_sfinite : SFinite mosaicMarkLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold mosaicMarkLaw seedsLaw; infer_instance

variable {Ω : Type} [MeasurableSpace Ω]

/-- Almost sure statements on every chart hold on the chosen chart. -/
theorem neutral_ae {g : ReadChart} {x : RawSurfaceData Ω} [SFinite x.primary.law] {U : Window}
    {κ : Kernel FieldInput Seeds} {D : ChartChoice U} (hN : ChoiceNeutral g x κ D)
    (p : LocalChartType → Ω × MosaicMarks → Prop)
    (h : ∀ q, ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, p q z) :
    ∀ᵐ w ∂choiceLaw g x κ D, p w.2.1 (w.1.1.1,w.2.2) := by
  have := marks_sfinite
  have hprod : ∀ᵐ t ∂x.primary.law.prod ((Measure.count : Measure LocalChartType).prod mosaicMarkLaw),
      p t.2.1 (t.1,t.2.2) := by
    choose N hN hm h0 using fun q => exists_measurable_superset_of_null (ae_iff.1 (h q))
    refine measure_mono_null (t := ⋃ q, {t : Ω × LocalChartType × MosaicMarks |
      t.2.1 = q ∧ (t.1,t.2.2) ∈ N q}) (fun t ht => mem_iUnion.2 ⟨t.2.1,rfl,hN _ ht⟩) ?_
    refine measure_iUnion_null fun q => ?_
    have hs : MeasurableSet {t : Ω × LocalChartType × MosaicMarks | t.2.1 = q ∧ (t.1,t.2.2) ∈ N q} :=
      (measurableSet_eq_fun measurable_snd.fst measurable_const).inter
        ((measurable_fst.prodMk measurable_snd.snd) (hm q))
    rw [Measure.prod_apply hs]
    have hz := h0 q
    rw [Measure.prod_apply (hm q)] at hz
    rw [← hz]
    refine lintegral_congr fun ω => ?_
    have : Prod.mk ω ⁻¹' {t : Ω × LocalChartType × MosaicMarks | t.2.1 = q ∧ (t.1,t.2.2) ∈ N q} =
        {q} ×ˢ (Prod.mk ω ⁻¹' N q) := by ext; simp
    rw [this, Measure.prod_prod, Measure.count_singleton, one_mul]
  exact ae_of_ae_map (f := fun w : ChoiceSample Ω D.Lib => (w.1.1.1,w.2)) (by fun_prop)
    (hN.ae_le hprod)

/-- Input, then pool, then library. -/
theorem choice_iterated {g : ReadChart} {x : RawSurfaceData Ω} [SFinite (surfaceLaw g x)] {U : Window}
    (κ : Kernel FieldInput Seeds) [IsMarkovKernel κ] (D : ChartChoice U) [IsMarkovKernel D.library]
    [IsMarkovKernel D.choose] (hφ : AEMeasurable (fieldInput x) (surfaceLaw g x))
    (B : FieldInput → Seeds → D.Lib → Prop)
    (hB : MeasurableSet {t : FieldInput × Seeds × D.Lib | B t.1 t.2.1 t.2.2})
    (h : ∀ᵐ w ∂choiceLaw g x κ D, B (fieldInput x w.1.1) w.1.2.1 w.1.2.2) :
    ∀ᵐ v ∂fieldInputLaw g x, ∀ᵐ p ∂κ v, ∀ᵐ l ∂D.library (localData g U v,p), B v p l := by
  let libK : Kernel (FieldInput × Seeds) D.Lib := D.library.comap (fun q => (localData g U q.1,q.2))
    (((localData_measurable g U).comp measurable_fst).prodMk measurable_snd)
  let M : Kernel (FieldInput × Seeds) (D.Lib × (LocalChartType × MosaicMarks)) := libK ⊗ₖ D.choose
  let all : Kernel FieldInput (Seeds × (D.Lib × (LocalChartType × MosaicMarks))) := κ ⊗ₖ M
  let F : (Ω × S10.WallSample) × (Seeds × (D.Lib × (LocalChartType × MosaicMarks))) →
      ChoiceSample Ω D.Lib := fun t => ((t.1,t.2.1,t.2.2.1),t.2.2.2)
  have hF : Measurable F := by fun_prop
  have h1 : ∀ s, ((κ (fieldInput x s)).bind fun p => (D.library (poolData g x U s p)).bind fun l =>
      (D.choose ((fieldInput x s,p),l)).map fun e => (((s,p,l),e) : ChoiceSample Ω D.Lib)) =
      (all (fieldInput x s)).map fun r => F (s,r) := fun s => by
    have h2 : ∀ p, ((D.library (poolData g x U s p)).bind fun l =>
        (D.choose ((fieldInput x s,p),l)).map fun e => (((s,p,l),e) : ChoiceSample Ω D.Lib)) =
        (M.sectR (fieldInput x s) p).map fun r => F (s,p,r) := fun p => by
      have h3 := bind_map_pair (libK (fieldInput x s,p)) (D.choose.sectR (fieldInput x s,p))
        (f := fun r => F (s,p,r)) (by fun_prop)
      rw [Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR, ← h3]; rfl
    simp only [h2]
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    exact bind_map_pair (κ (fieldInput x s)) (M.sectR (fieldInput x s)) (f := fun r => F (s,r))
      (by fun_prop)
  have h4 : choiceLaw g x κ D = (surfaceLaw g x ⊗ₘ all.comap (hφ.mk _) hφ.measurable_mk).map F := by
    unfold choiceLaw
    simp only [h1]
    rw [← bind_map_pair _ _ hF]
    refine Measure.bind_congr_right ?_
    filter_upwards [hφ.ae_eq_mk] with s hs
    rw [Kernel.comap_apply, ← hs]
  rw [h4] at h
  have h5 := Measure.ae_ae_of_ae_compProd (ae_of_ae_map hF.aemeasurable h)
  have hm : MeasurableSet {v | ∀ᵐ r ∂all v, B v r.1 r.2.1} := by
    have h6 : MeasurableSet {t : FieldInput × (Seeds × (D.Lib × (LocalChartType × MosaicMarks))) |
        B t.1 t.2.1 t.2.2.1} := (by fun_prop : Measurable fun t : FieldInput ×
          (Seeds × (D.Lib × (LocalChartType × MosaicMarks))) => (t.1,t.2.1,t.2.2.1)) hB
    exact Kernel.measurable_kernel_prodMk_left (κ := all) h6.compl (measurableSet_singleton 0)
  have h7 : ∀ᵐ v ∂fieldInputLaw g x, ∀ᵐ r ∂all v, B v r.1 r.2.1 := by
    refine (ae_map_iff hφ hm).2 ?_
    filter_upwards [h5,hφ.ae_eq_mk] with s hs he
    rw [Kernel.comap_apply, ← he] at hs
    exact hs
  filter_upwards [h7] with v hv
  rw [Kernel.compProd_apply_eq_compProd_sectR] at hv
  filter_upwards [Measure.ae_ae_of_ae_compProd hv] with p hp
  rw [Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR] at hp
  filter_upwards [Measure.ae_ae_of_ae_compProd hp] with l hl
  exact hl.exists.choose_spec

end CriticalFK.P599
#print axioms CriticalFK.P599.choice_iterated
