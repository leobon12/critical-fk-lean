import CriticalFK.P1758Count

/-! P1758: law of fields and central loop over (state, loops, height, added field), and the chance of an event on one loop. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1758
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602
open S10 (WallSample ValidSystem unmarked)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- Law of state, loops and height. -/
abbrev placeLaw (x : RawSurfaceData Ω) : Measure Place := x.primary.law.map (targetHeight x)

/-- Law of the place with the added field. -/
abbrev sampleLaw (x : RawSurfaceData Ω) : Measure (Place × WallSample) := placeLaw x ⊗ₘ addedKernel

/-- The same with the central loop. -/
abbrev fullLaw (x : RawSurfaceData Ω) : Measure ((Place × Loop) × WallSample) :=
  (x.primary.law.map (centred x)) ⊗ₘ (addedKernel.comap Prod.fst measurable_fst)

def dropLoop (t : (Place × Loop) × WallSample) : Place × WallSample := (t.1.1,t.2)
def viewOf (t : (Place × Loop) × WallSample) : RootView := (fieldsOf (dropLoop t),t.1.2)

theorem fieldsOf_measurable : Measurable fieldsOf :=
  (Lib.N25_2.measurable_shiftMap.comp (((P11.measurable_localField 2).comp
    (continuous_fst.measurable.comp measurable_fst.fst.fst)).prodMk measurable_fst.snd)).prodMk measurable_snd.fst

theorem dropLoop_measurable : Measurable dropLoop := measurable_fst.fst.prodMk measurable_snd

theorem viewOf_measurable : Measurable viewOf := (fieldsOf_measurable.comp dropLoop_measurable).prodMk measurable_fst.snd

theorem law_prob (hx : IsSurface .free x) : IsProbabilityMeasure x.primary.law := (P589.surface_core .free x hx).1

theorem placeLaw_prob (hx : IsSurface .free x) : IsProbabilityMeasure (placeLaw x) := by
  have := law_prob hx
  exact (Measure.isProbabilityMeasure_map_iff (centred_measurable hx).fst.aemeasurable).2 inferInstance

theorem view_full (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : FairColour) (hP : P1816.MixedPair (inputLaw x)) (hx : IsSurface .free x) :
    viewLaw x = (fullLaw x).map viewOf := by
  have hK := P513.FieldCompanionExtension_of hC h6
  have hm : Measurable fun s : Ω × WallSample => (centred x s.1,s.2) :=
    ((centred_measurable hx).comp measurable_fst).prodMk measurable_snd
  rw [fullLaw, ← centred_law hC h6 hB hP hx, Measure.map_map viewOf_measurable hm]
  exact AEMeasurable.map_map_of_aemeasurable rootView_measurable.aemeasurable (P705.fieldInput_aemeasurable hK hx)

theorem full_drop (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hx : IsSurface .free x) :
    (fullLaw x).map dropLoop = sampleLaw x := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
  have := law_prob hx
  have hq := centred_measurable hx
  have := (Measure.isProbabilityMeasure_map_iff (μ := x.primary.law) hq.aemeasurable).2 inferInstance
  have h1 := P599.map_compProd_pull (x.primary.law.map (centred x)) (addedKernel.comap Prod.fst measurable_fst) addedKernel
    (φ := Prod.fst) measurable_fst.aemeasurable (ae_of_all _ fun _ => rfl)
  refine h1.trans ?_
  rw [Measure.map_map measurable_fst hq]; rfl

theorem view_fields (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : FairColour) (hP : P1816.MixedPair (inputLaw x)) (hx : IsSurface .free x) :
    (viewLaw x).map Prod.fst = (sampleLaw x).map fieldsOf := by
  rw [view_full hC h6 hB hP hx, Measure.map_map measurable_fst viewOf_measurable, ← full_drop hC h6 hx,
    Measure.map_map fieldsOf_measurable dropLoop_measurable]; rfl

/-- Chance g(e^h ℓ)/Z, for one surface. -/
def ChanceOf (x : RawSurfaceData Ω) (g : Shape) (ℓ : ST2.State × Loop → ℝ) (Z : Place → ℝ≥0∞) : Prop :=
  ∀ B : Set (Place × Loop), MeasurableSet B →
    x.primary.law {ω | centred x ω ∈ B} = ∫⁻ X, Z X * ∫⁻ l, B.indicator (fun q => loopWeight g ℓ q.1 q.2) (X,l)
      ∂S08.loopCounting X.1.2 ∂placeLaw x

theorem loopWeight_measurable (g : Shape) {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ) :
    Measurable fun q : Place × Loop => loopWeight g ℓ q.1 q.2 := by
  have h1 : Measurable fun q : Place × Loop => ℓ (q.1.1.1,q.2) := hℓ.comp (measurable_fst.fst.fst.prodMk measurable_snd)
  have h2 : Measurable fun q : Place × Loop => Real.exp q.1.2 := Real.measurable_exp.comp measurable_fst.snd
  exact ((weight_measurable g).comp (h2.mul h1)).ennreal_ofReal

/-- The loops of a place, as a kernel. -/
def loopsOf : Kernel Place Loop := P170.countingKernel.comap (fun X => X.1.2) (by fun_prop)

instance : IsSFiniteKernel loopsOf := by unfold loopsOf; infer_instance

theorem centred_density {g : Shape} {ℓ : ST2.State × Loop → ℝ} {Z : Place → ℝ≥0∞} (hℓ : Measurable ℓ) (hZ : Measurable Z)
    (h : ChanceOf x g ℓ Z) (hx : IsSurface .free x) : x.primary.law.map (centred x) =
      (placeLaw x ⊗ₘ loopsOf).withDensity fun q => Z q.1 * loopWeight g ℓ q.1 q.2 := by
  have := placeLaw_prob hx
  have hw := loopWeight_measurable g hℓ
  have hd : Measurable fun q : Place × Loop => Z q.1 * loopWeight g ℓ q.1 q.2 := (hZ.comp measurable_fst).mul hw
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (centred_measurable hx) hB, withDensity_apply _ hB, ← lintegral_indicator hB,
    Measure.lintegral_compProd (hd.indicator hB)]
  refine (h B hB).trans (lintegral_congr fun X => ?_)
  refine (lintegral_const_mul (Z X) (f := fun l => B.indicator (fun q => loopWeight g ℓ q.1 q.2) (X,l))
    ((hw.indicator hB).comp measurable_prodMk_left)).symm.trans ?_
  refine lintegral_congr fun l => ?_
  by_cases hq : (X,l) ∈ B <;> simp [indicator, hq]

/-- An event of place, central loop and added field: sum over the loops of the place. -/
theorem full_apply (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) {g : Shape} {ℓ : ST2.State × Loop → ℝ} {Z : Place → ℝ≥0∞}
    (hℓ : Measurable ℓ) (hZ : Measurable Z) (h : ChanceOf x g ℓ Z) (hx : IsSurface .free x)
    {E : Set ((Place × Loop) × WallSample)} (hE : MeasurableSet E) :
    fullLaw x E = ∫⁻ r, Z r.1 * ∫⁻ l, E.indicator (fun t => loopWeight g ℓ t.1.1 t.1.2) ((r.1,l),r.2)
      ∂S08.loopCounting r.1.1.2 ∂sampleLaw x := by
  have : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
  have := placeLaw_prob hx
  have := law_prob hx
  have := (Measure.isProbabilityMeasure_map_iff (μ := x.primary.law) (centred_measurable hx).aemeasurable).2 inferInstance
  have hw := loopWeight_measurable g hℓ
  have hd : Measurable fun q : Place × Loop => Z q.1 * loopWeight g ℓ q.1 q.2 := (hZ.comp measurable_fst).mul hw
  have hG : Measurable fun q : Place × Loop => (addedKernel.comap Prod.fst measurable_fst : Kernel (Place × Loop) WallSample) q (Prod.mk q ⁻¹' E) :=
    Kernel.measurable_kernel_prodMk_left hE
  have hi : Measurable fun t : (Place × Loop) × WallSample => E.indicator (fun t => loopWeight g ℓ t.1.1 t.1.2) t :=
    (hw.comp measurable_fst).indicator hE
  have ht : Measurable fun p : (Place × WallSample) × Loop => (((p.1.1,p.2),p.1.2) : (Place × Loop) × WallSample) := by fun_prop
  rw [fullLaw, Measure.compProd_apply hE, centred_density hℓ hZ h hx, lintegral_withDensity_eq_lintegral_mul _ hd hG,
    Measure.lintegral_compProd (hd.mul hG), Measure.lintegral_compProd]
  · refine lintegral_congr fun X => ?_
    have e1 : ∀ l, ((fun q : Place × Loop => Z q.1 * loopWeight g ℓ q.1 q.2) *
        fun q => (addedKernel.comap Prod.fst measurable_fst : Kernel (Place × Loop) WallSample) q (Prod.mk q ⁻¹' E)) (X,l) =
        ∫⁻ w, Z X * E.indicator (fun t => loopWeight g ℓ t.1.1 t.1.2) ((X,l),w) ∂addedKernel X := fun l => by
      have m1 : MeasurableSet (Prod.mk (X,l) ⁻¹' E) := measurable_prodMk_left hE
      refine Eq.trans ?_ (lintegral_const_mul (Z X) (f := fun w => E.indicator (fun t => loopWeight g ℓ t.1.1 t.1.2) ((X,l),w))
        (hi.comp measurable_prodMk_left)).symm
      change Z X * loopWeight g ℓ X l * addedKernel X (Prod.mk (X,l) ⁻¹' E) = _
      rw [mul_assoc, ← lintegral_indicator_const m1]
      congr 1
    rw [lintegral_congr e1]
    have hs : SFinite (loopsOf X) := inferInstance
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun w => ?_
      exact lintegral_const_mul _ (hi.comp (by fun_prop))
    · exact ((hi.comp (by fun_prop : Measurable fun p : Loop × WallSample => ((X,p.1),p.2))).const_mul _).aemeasurable
  · refine (hZ.comp measurable_fst).mul ?_
    exact Measurable.lintegral_kernel_prod_right' (κ := loopsOf.comap (Prod.fst : Place × WallSample → Place) measurable_fst)
      (hi.comp ht)

end CriticalFK.P1758
