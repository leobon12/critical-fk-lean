import CriticalFK.P1640Pick
import CriticalFK.P1640Change
import CriticalFK.P1599Glue
import CriticalFK.P599Pull
import Mathlib.Probability.ProductMeasure

/-! P1640: the stage j of an extraction y is kept, or replaced by the stage j of y at a fresh sample. The new data on
Ω × (ℕ → Ω × [0,1]), and its laws. The density D j reads the finite map only through its unmarked part. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P1640
open I01 P1599

/-- The room of the fresh samples. -/
abbrev Room (Ω : Type) := ℕ → Ω × I

section draw
variable {Ω : Type} [m : MeasurableSpace Ω]

def roomLaw (μ : Measure Ω) (D : ℕ → Ω → ℝ≥0∞) : Measure (Room Ω) :=
  Measure.infinitePi fun j => (fresh μ (D j)).prod (volume : Measure I)

/-- The sample at which stage j is read. -/
def spot (D : ℕ → Ω → ℝ≥0∞) (j : ℕ) (t : Ω × Room Ω) : Ω := pick (D j) (t.1, t.2 j)

/-- The new data. -/
def drawn (y : RawSurfaceData Ω) (P : ℕ → ℝ) (D : ℕ → Ω → ℝ≥0∞) : RawSurfaceData (Ω × Room Ω) where
  primary :=
    { law := y.primary.law.prod (roomLaw y.primary.law D)
      scale := P
      finite := fun j t => y.primary.finite j (spot D j t)
      limit := fun t => reread (y.primary.limit t.1)
      placement := fun t j => y.primary.placement (spot D j t) j }
  sphere := fun t => y.sphere t.1
  height := fun t => y.height t.1

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {D : ℕ → Ω → ℝ≥0∞} (hD : ∀ j, Measurable (D j)) (h1 : ∀ j, ∫⁻ w, D j w ∂μ = 1)

include h1 in
theorem room_prob : IsProbabilityMeasure (roomLaw μ D) := by
  have := fun j => fresh_prob (h1 j)
  unfold roomLaw; infer_instance

include h1 in
/-- One place of the room. -/
theorem room_place (j : ℕ) : MeasurePreserving (fun t : Ω × Room Ω => (t.1, t.2 j)) (μ.prod (roomLaw μ D))
    (μ.prod ((fresh μ (D j)).prod (volume : Measure I))) := by
  have := fun j => fresh_prob (h1 j)
  have := room_prob h1
  exact (MeasurePreserving.id μ).prod (measurePreserving_eval_infinitePi (fun j => (fresh μ (D j)).prod (volume : Measure I)) j)

include hD in
theorem spot_measurable (j : ℕ) : Measurable (spot D j) :=
  (pick_measurable (hD j)).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

include hD h1 in
theorem spot_law (j : ℕ) : (μ.prod (roomLaw μ D)).map (spot D j) = μ.withDensity (D j) := by
  rw [← pick_law (hD j) (h1 j), ← (room_place h1 j).map_eq, Measure.map_map (pick_measurable (hD j)) (room_place h1 j).measurable]
  rfl

include hD h1 in
/-- What holds almost surely for the old stages holds for the new ones. -/
theorem spot_ae {p : ℕ → Ω → Prop} (hp : ∀ᵐ ω ∂μ, ∀ j, p j ω) : ∀ᵐ t ∂μ.prod (roomLaw μ D), ∀ j, p j (spot D j t) := by
  refine ae_all_iff.2 fun j => ae_of_ae_map (spot_measurable hD j).aemeasurable ?_
  rw [spot_law hD h1 j]
  exact (withDensity_absolutelyContinuous _ _).ae_le (hp.mono fun _ h => h j)

include hD h1 in
/-- Almost surely only finitely many stages are redrawn. -/
theorem spot_eventually (hs : ∑' j, (1 - ∫⁻ w, min 1 (D j w) ∂μ) ≠ ⊤) :
    ∀ᵐ t ∂μ.prod (roomLaw μ D), ∀ᶠ j in atTop, spot D j t = t.1 := by
  have e : ∀ j, (μ.prod (roomLaw μ D)) {t | ¬ ENNReal.ofReal (t.2 j).2 < D j t.1} = 1 - ∫⁻ w, min 1 (D j w) ∂μ := fun j => by
    rw [← redraw (hD j) (h1 j), ← (room_place h1 j).measure_preimage]
    · rfl
    · exact (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_snd.snd))
        ((hD j).comp measurable_fst)).compl.nullMeasurableSet
  have := ae_eventually_notMem (μ := μ.prod (roomLaw μ D)) (s := fun j => {t | ¬ ENNReal.ofReal (t.2 j).2 < D j t.1}) (by simpa only [e] using hs)
  filter_upwards [this] with t ht
  filter_upwards [ht] with j hj
  have hj' : ENNReal.ofReal (t.2 j).2 < D j t.1 := not_not.1 hj
  simp only [spot, pick, hj', ite_true]

end draw

/-! ### The law of one stage -/

/-- A stage is kept, or its map and charts come from the second stage. -/
def mix (d : PalmSample → ℝ≥0∞) (t : FullStage × FullStage × I) : FullStage :=
  open Classical in if ENNReal.ofReal t.2.2 < d t.1.1.1 then t.1 else ((t.2.1.1.1, (t.2.1.1.2.1, t.1.1.2.2)), t.1.2)

variable {Ω : Type} [m : MeasurableSpace Ω]

theorem mix_measurable {d : PalmSample → ℝ≥0∞} (hd : Measurable d) : Measurable (mix d) := by
  classical
  unfold mix
  refine Measurable.ite ?_ measurable_fst ?_
  · exact measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_snd.snd))
      (hd.comp measurable_fst.fst.fst)
  · exact ((measurable_snd.fst.fst.fst).prodMk ((measurable_snd.fst.fst.snd.fst).prodMk measurable_fst.fst.snd.snd)).prodMk measurable_fst.snd

/-- The new stage law, from the old stage law alone. -/
def mixLaw (d : PalmSample → ℝ≥0∞) (ν : Measure FullStage) : Measure FullStage :=
  (ν.prod ((fresh ν fun q => d q.1.1).prod (volume : Measure I))).map (mix d)

theorem fresh_map {A : Type*} [MeasurableSpace A] {μ : Measure Ω} {f : Ω → A} (hf : AEMeasurable f μ) {d : A → ℝ≥0∞} (hd : Measurable d) :
    (fresh μ fun w => d (f w)).map f = fresh (μ.map f) d := by
  have hd1 : Measurable fun a => d a - 1 := hd.sub measurable_const
  have e : ∫⁻ a, (d a - 1) ∂μ.map f = ∫⁻ w, (d (f w) - 1) ∂μ := lintegral_map' hd1.aemeasurable hf
  unfold fresh
  rw [e]
  split_ifs with h
  · rfl
  · have h2 : AEMeasurable f (μ.withDensity fun w => d (f w) - 1) := hf.mono_ac (withDensity_absolutelyContinuous _ _)
    refine (Measure.map_smul _ h2).trans ?_
    congr 1
    ext s hs
    have h3 : NullMeasurableSet (f ⁻¹' s) μ := hf.nullMeasurableSet_preimage hs
    rw [Measure.map_apply_of_aemeasurable h2 hs, withDensity_apply _ hs, withDensity_apply₀ _ h3,
      ← lintegral_indicator hs, ← lintegral_indicator₀ h3, lintegral_map' (hd1.indicator hs).aemeasurable hf]
    rfl

/-- Pairs of images. -/
theorem prod_map_ae {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {μ : Measure Ω} {ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : Measure C} [IsProbabilityMeasure ρ] {f : Ω → A} {g : Ω → B} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    (μ.prod (ν.prod ρ)).map (fun t => (f t.1, g t.2.1, t.2.2)) = (μ.map f).prod ((ν.map g).prod ρ) := by
  have i1 : IsProbabilityMeasure (μ.map hf.mk) := (Measure.isProbabilityMeasure_map_iff hf.measurable_mk.aemeasurable).2 inferInstance
  have i2 : IsProbabilityMeasure (ν.map hg.mk) := (Measure.isProbabilityMeasure_map_iff hg.measurable_mk.aemeasurable).2 inferInstance
  have p1 : MeasurePreserving hf.mk μ (μ.map hf.mk) := ⟨hf.measurable_mk, rfl⟩
  have p2 : MeasurePreserving hg.mk ν (ν.map hg.mk) := ⟨hg.measurable_mk, rfl⟩
  have h := (p1.prod (p2.prod (MeasurePreserving.id ρ))).map_eq
  rw [Measure.map_congr hf.ae_eq_mk, Measure.map_congr hg.ae_eq_mk, ← h]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.ae_eq_mk,
    (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae hg.ae_eq_mk] with t h1 h2
  exact Prod.ext h1 (Prod.ext h2 rfl)

variable {Λ : Measure SurfaceInput} {y : RawSurfaceData Ω} (hy : IsRawChartExtraction y) {d : ℕ → PalmSample → ℝ≥0∞}
  (hd : ∀ j, Measurable (d j)) (h1 : ∀ j, ∫⁻ z, d j z ∂pairLaw (y.primary.scale j) = 1) {P : ℕ → ℝ}

/-- The densities as functions of the sample. -/
def onSample (y : RawSurfaceData Ω) (d : ℕ → PalmSample → ℝ≥0∞) (j : ℕ) (ω : Ω) : ℝ≥0∞ := d j (y.primary.finite j ω)

include hy in
theorem finite_law (j : ℕ) : 0 < y.primary.scale j ∧ Measurable (y.primary.finite j) ∧ y.primary.law.map (y.primary.finite j) = pairLaw (y.primary.scale j) :=
  hy.1.1.1.2.1 j

include hy hd in
theorem onSample_measurable (j : ℕ) : Measurable (onSample y d j) := (hd j).comp (finite_law hy j).2.1

include hy hd h1 in
theorem onSample_mean (j : ℕ) : ∫⁻ ω, onSample y d j ω ∂y.primary.law = 1 := by
  rw [← h1 j, ← (finite_law hy j).2.2, lintegral_map (hd j) (finite_law hy j).2.1]; rfl

theorem stage_drawn (j : ℕ) (t : Ω × Room Ω) : stageRead (drawn y P (onSample y d)) j t =
    mix (d j) (stageRead y j t.1, stageRead y j (t.2 j).1, (t.2 j).2) := by
  have e : stageRead (drawn y P (onSample y d)) j t =
      ((y.primary.finite j (spot (onSample y d) j t), ((rawStage y j (spot (onSample y d) j t)).2.1, (y.sphere t.1, y.height t.1))), surfaceInput y t.1) := rfl
  rw [e]
  by_cases h : ENNReal.ofReal (t.2 j).2 < onSample y d j t.1
  · have h2 : spot (onSample y d) j t = t.1 := by simp only [spot, pick, h, ite_true]
    have h3 : ENNReal.ofReal (t.2 j).2 < d j (stageRead y j t.1).1.1 := h
    rw [h2]; simp only [mix, h3, ite_true]; rfl
  · have h2 : spot (onSample y d) j t = (t.2 j).1 := by simp only [spot, pick, h, ite_false]
    have h3 : ¬ ENNReal.ofReal (t.2 j).2 < d j (stageRead y j t.1).1.1 := h
    rw [h2]; simp only [mix, h3, ite_false]; rfl

include hy hd h1 in
/-- **The law of a new stage is a function of the law of the old stage.** -/
theorem stage_law (j : ℕ) : (drawn y P (onSample y d)).primary.law.map (stageRead (drawn y P (onSample y d)) j) =
    mixLaw (d j) (y.primary.law.map (stageRead y j)) := by
  have ip := prob hy
  have hm := onSample_measurable hy hd
  have h1' := onSample_mean hy hd h1
  have hf : AEMeasurable (stageRead y j) y.primary.law := (P538.rawStage_measurable y hy j).aemeasurable.prodMk (input_aemeasurable hy)
  have i2 := fresh_prob (h1' j)
  have hdf : Measurable fun q : FullStage => d j q.1.1 := (hd j).comp measurable_fst.fst
  have e1 := fresh_map hf hdf
  have e2 := prod_map_ae (ρ := (volume : Measure I)) hf (hf.mono_ac (fresh_ac (D := onSample y d j)))
  have hpair : AEMeasurable (fun t : Ω × Ω × I => (stageRead y j t.1, stageRead y j t.2.1, t.2.2))
      (y.primary.law.prod ((fresh y.primary.law (onSample y d j)).prod volume)) :=
    (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (((hf.mono_ac fresh_ac).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)).prodMk
        measurable_snd.snd.aemeasurable)
  rw [mixLaw, ← e1]
  change _ = ((y.primary.law.map (stageRead y j)).prod (((fresh y.primary.law (onSample y d j)).map (stageRead y j)).prod volume)).map (mix (d j))
  rw [← e2, AEMeasurable.map_map_of_aemeasurable (mix_measurable (hd j)).aemeasurable hpair, ← (room_place h1' j).map_eq,
    AEMeasurable.map_map_of_aemeasurable ?_ (room_place h1' j).measurable.aemeasurable]
  · exact congrArg (fun F => Measure.map F _) (funext fun t => stage_drawn j t)
  · rw [(room_place h1' j).map_eq]
    exact (mix_measurable (hd j)).comp_aemeasurable hpair

include hy hd h1 in
theorem drawn_finite {j : ℕ} (hP : 0 < P j) (h : pairLaw (P j) = (pairLaw (y.primary.scale j)).withDensity (d j)) :
    0 < (drawn y P (onSample y d)).primary.scale j ∧ Measurable ((drawn y P (onSample y d)).primary.finite j) ∧
      (drawn y P (onSample y d)).primary.law.map ((drawn y P (onSample y d)).primary.finite j) = pairLaw ((drawn y P (onSample y d)).primary.scale j) := by
  have ip := prob hy
  have hm := onSample_measurable hy hd
  have h1' := onSample_mean hy hd h1
  have hf := finite_law hy j
  refine ⟨hP, hf.2.1.comp (spot_measurable hm j), ?_⟩
  change (y.primary.law.prod (roomLaw y.primary.law (onSample y d))).map (y.primary.finite j ∘ spot (onSample y d) j) = pairLaw (P j)
  rw [← Measure.map_map hf.2.1 (spot_measurable hm j), spot_law hm h1' j, h, ← hf.2.2]
  ext s hs
  rw [Measure.map_apply hf.2.1 hs, withDensity_apply _ (hf.2.1 hs), withDensity_apply _ hs, setLIntegral_map hs (hd j) hf.2.1]
  rfl

include hy hd in
theorem drawn_charts : HasMeasurableCharts (drawn y P (onSample y d)).primary := fun j =>
  have hs := spot_measurable (onSample_measurable hy hd) j
  ⟨(hy.2.1 j).1.comp hs, (hy.2.1 j).2.comp hs⟩

end CriticalFK.P1640
