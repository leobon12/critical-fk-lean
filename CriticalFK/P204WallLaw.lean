import CriticalFK.P209Law

/-! HF7: the regular conditional field law at a wall, using precisely the
joint side prescription and the loop clause of `U6_1c`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P204
open S10 P202

theorem ae_map_of_aemeasurable {X Y : Type}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y}
    (hf : AEMeasurable f μ) {R : Y → Prop}
    (h : ∀ᵐ x ∂μ, R (f x)) : ∀ᵐ y ∂μ.map f, R y := by
  rw [Measure.map_congr hf.ae_eq_mk]
  refine ae_map_of hf.measurable_mk ?_
  filter_upwards [h, hf.ae_eq_mk] with x h1 h2
  rwa [← h2]

/-- The conditional law is simultaneous in all pairs of tests, and includes
regularity of the full field. No independent regularity assumption on a
conditional kernel is introduced. -/
theorem ae_wall_fits_of_loops (hb : U6_1b) (hc : U6_1c_loops) (p : Bool)
    {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)] :
    ∀ᵐ W ∂(jl p E).fst, P209.Fits W (lk p E W) := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 := hc p
  have h2 : ∀ᵐ y ∂jl p E, NegativeRegularity y.2 :=
    ae_map_of_aemeasurable (aem_pair hb p).restrict
      (ae_restrict_of_ae (h1.mono fun _ h => h.1))
  have h3 : ∀ᵐ W ∂(jl p E).fst, SmallCarpet ⊤ (pt ⁻¹' W.loop.trace) := by
    rw [jl_fst hb]
    exact ae_map_of measurable_snd (ae_restrict_of_ae (h1.mono fun _ h => h.2))
  rw [← lk_joint p E] at h2
  filter_upwards [Measure.ae_ae_of_ae_compProd h2, h3,
    P209.pair_law hb p hE hfin, ae_fst_valid hb p E] with W a b c d
  exact ⟨d, inferInstance, c, a, b⟩

theorem ae_wall_fits (hb : U6_1b) (hc : U6_1c) (p : Bool)
    {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)] :
    ∀ᵐ W ∂(jl p E).fst, P209.Fits W (lk p E W) :=
  ae_wall_fits_of_loops hb hc.2.1 p hE hfin

/-- Any other regular probability law with the same two-side prescription
is the conditional wall law. This is the comparison used for the level-line
coupling, before the complementary arm is integrated out. -/
theorem ae_wall_law_unique (hb : U6_1b) (hc : U6_1c) (p : Bool)
    {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)] :
    ∀ᵐ W ∂(jl p E).fst, ∀ Q : Measure PlaneField,
      P209.Fits W Q → lk p E W = Q := by
  filter_upwards [ae_wall_fits hb hc p hE hfin] with W hW Q hQ
  exact P209.fits_unique ⟨rfl, rfl, rfl⟩ hW hQ

end CriticalFK.P204
