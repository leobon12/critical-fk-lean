import CriticalFK.P208TwoSideLaw
import CriticalFK.P208LoopMarkov
import CriticalFK.P204WallLaw
import CriticalFK.P208Campbell

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P208
open S10 P202 LQGMetric

/-- Adding an observation whose intensity reads only the second of two
independent variables preserves the entire first marginal, jointly with
the second variable and the observation. No normalization is needed. -/
theorem map_compProd_local_product
    {X A B C : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure X) [SFinite μ] (ν : Measure A) [SFinite ν]
    (ξ : Measure B) [SFinite ξ] {f : X → A} {g : X → B}
    (hf : Measurable f) (hg : Measurable g)
    (hfg : μ.map (fun x => (f x, g x)) = ν.prod ξ)
    (κ : Kernel X C) [IsSFiniteKernel κ]
    (θ : Kernel B C) [IsSFiniteKernel θ]
    (hκ : ∀ᵐ x ∂μ, κ x = θ (g x)) :
    (μ.compProd κ).map (fun x => (f x.1, (g x.1, x.2))) =
      ν.prod (ξ.compProd θ) := by
  apply Measure.ext_of_lintegral
  intro H hH
  have hm : Measurable fun x : A × B => ∫⁻ z, H (x.1, (x.2, z)) ∂θ x.2 :=
    (hH.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).lintegral_kernel_prod_right'
        (κ := θ.comap Prod.snd measurable_snd)
  have hmap : Measurable fun x : X × C => (f x.1, (g x.1, x.2)) :=
    (hf.comp measurable_fst).prodMk ((hg.comp measurable_fst).prodMk measurable_snd)
  calc
    _ = ∫⁻ x, ∫⁻ z, H (f x, (g x, z)) ∂κ x ∂μ := by
      rw [lintegral_map hH hmap]
      exact Measure.lintegral_compProd (hH.comp hmap)
    _ = ∫⁻ x, ∫⁻ z, H (f x, (g x, z)) ∂θ (g x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hκ] with x hx
      rw [hx]
    _ = ∫⁻ x, ∫⁻ z, H (x.1, (x.2, z)) ∂θ x.2 ∂ν.prod ξ := by
      rw [← hfg, lintegral_map hm (hf.prodMk hg)]
    _ = ∫⁻ a, ∫⁻ b, ∫⁻ z, H (a, (b, z)) ∂θ b ∂ξ ∂ν :=
      lintegral_prod _ hm.aemeasurable
    _ = _ := by
      rw [lintegral_prod _ hH.aemeasurable]
      apply lintegral_congr
      intro a
      exact (Measure.lintegral_compProd (hH.comp measurable_prodMk_left)).symm

/-- The two-side product law with either side distinguished. -/
theorem two_side_product_side (hb : S10.U6_1b) (p : Bool) {E : Set Wall}
    (hE : MeasurableSet E) (hfin : cam p (Prod.snd ⁻¹' E) < ∞)
    [IsFiniteMeasure (jl p E)] (s : Side) :
    ∀ᵐ W ∂(jl p E).fst,
      (lk p E W).map (fun T =>
        (restrictField (sideWindow W s) T, restrictField (sideWindow W s.opp) T)) =
      (gffLaw (sideWindow W s) (fun _ => W.datum s)).prod
        (gffLaw (sideWindow W s.opp) (fun _ => W.datum s.opp)) := by
  filter_upwards [two_side_independent hb p hE hfin,
    side_law hb p hE hfin s, side_law hb p hE hfin s.opp] with W hi hL hR
  rw [← hL.2, ← hR.2]
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (Lib.N25_2.measurable_restrictField le_top).aemeasurable
    (Lib.N25_2.measurable_restrictField le_top).aemeasurable).1
  cases s
  · exact hi
  · exact hi.symm

/-- A conull property of the quotient field remains conull under the
conditional real field at a counted wall. The Campbell count is taken
before the wall and field are disintegrated. -/
theorem ae_wall_field_of (hb : S10.U6_1b) (p : Bool) {E : Set Wall}
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)]
    {R : AuxiliaryField → Prop} (hR : ∀ᵐ J ∂auxiliaryLaw, R J) :
    ∀ᵐ W ∂(jl p E).fst, ∀ᵐ T ∂lk p E W, R (reduceField commonPeriod T) := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hpre : ∀ᵐ x ∂preliminaryLaw p, R x.1 := by
    rw [← (hb p).1.2.1] at hR
    exact ae_of_ae_map measurable_fst.aemeasurable hR
  have hcam : ∀ᵐ x ∂cam p, R x.1.1 :=
    (ae_wallCampbell_iff _ _).2 (hpre.mono fun x hx _ _ => hx)
  have hlift : ∀ᵐ x ∂cam p, R (reduceField commonPeriod (liftAtWall x.1.1 x.2)) := by
    filter_upwards [hcam, P209.ae_valid hb p] with x hx hvalid
    rwa [hvalid.2.1]
  have hj : ∀ᵐ x ∂jl p E, R (reduceField commonPeriod x.2) :=
    P204.ae_map_of_aemeasurable (aem_pair hb p).restrict (ae_restrict_of_ae hlift)
  rw [← lk_joint] at hj
  exact Measure.ae_ae_of_ae_compProd hj

/-- Local reduction commutes with restriction from a side. A unit test
is needed only on the whole plane, so the collar itself may be empty. -/
theorem localField_reduce_restrict (U V : Window) (hUV : U ≤ V) (T : PlaneField) :
    localField U (reduceField commonPeriod T) =
      reduceField commonPeriod (restrictField U (restrictField V T)) := by
  obtain ⟨φ, hφ, -⟩ := P209.exists_unit_test (U := ⊤) Set.univ_nonempty
  change (reduceField commonPeriod T).part U = _
  rw [Lib.N21_2.part_reduce commonPeriod_pos le_top hφ T,
    Lib.N21_2.restrictField_trans hUV le_top]

/-- The exterior-collar observation kernel on an actual real side field. -/
def collarCount (U V : Window) (hUV : U ≤ V)
    (K : Kernel (LocalAuxiliaryField U) Wall) (n : ℕ) : Kernel (Fld V) Wall :=
  (capKernel K n).comap (fun h => reduceField commonPeriod (restrictField U h))
    ((Lib.N22_1Fin.measurable_reduceField commonPeriod).comp
      (Lib.N25_2.measurable_restrictField hUV))

/-- The same observation, read from a full real lift. -/
def liftCount (q : Bool) {F : Set Wall} (hF : MeasurableSet F) (n : ℕ) :
    Kernel PlaneField Wall :=
  (capKernel ((loopIntensity q).restrict hF) n).comap (reduceField commonPeriod)
    (Lib.N22_1Fin.measurable_reduceField commonPeriod)

instance collarCount_finite (U V : Window) (hUV : U ≤ V)
    (K : Kernel (LocalAuxiliaryField U) Wall) (n : ℕ) :
    IsFiniteKernel (collarCount U V hUV K n) := by unfold collarCount; infer_instance

instance liftCount_finite (q : Bool) {F : Set Wall} (hF : MeasurableSet F) (n : ℕ) :
    IsFiniteKernel (liftCount q hF n) := by unfold liftCount; infer_instance

/-- Counting an exterior loop through its local intensity leaves the full
interior Gaussian field independent of the exterior field and counted
loop. The window and cap are fixed before any penetration event. -/
theorem outside_count_product (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)]
    (U : Window) {F : Set Wall} (hF : MeasurableSet F)
    (hFU : ∀ V ∈ F, V.loop.trace ⊆ onSphere U) :
    ∃ K : Kernel (LocalAuxiliaryField U) Wall,
      ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hU : U ≤ sideWindow W s.opp) (n : ℕ),
        ((lk p E W).compProd (liftCount q hF n)).map
          (fun x => (restrictField (sideWindow W s) x.1,
            (restrictField (sideWindow W s.opp) x.1, x.2))) =
        (gffLaw (sideWindow W s) (fun _ => W.datum s)).prod
          ((gffLaw (sideWindow W s.opp) (fun _ => W.datum s.opp)).compProd
            (collarCount U (sideWindow W s.opp) hU K n)) := by
  obtain ⟨K, hK⟩ := loop_window_local hl q U hF hFU
  refine ⟨K, ?_⟩
  filter_upwards [ae_wall_field_of hb p hfin hK,
    ae_all_iff.2 (fun s => two_side_product_side hb p hE hfin s),
    ae_all_iff.2 (fun s => side_law hb p hE hfin s)] with W hlocal hprod hside
  intro s hU n
  have : IsProbabilityMeasure (gffLaw (sideWindow W s) (fun _ => W.datum s)) := by
    rw [← (hside s).2]; infer_instance
  have : IsProbabilityMeasure (gffLaw (sideWindow W s.opp) (fun _ => W.datum s.opp)) := by
    rw [← (hside s.opp).2]; infer_instance
  apply map_compProd_local_product _ _ _
    (Lib.N25_2.measurable_restrictField le_top)
    (Lib.N25_2.measurable_restrictField le_top) (hprod s)
  filter_upwards [hlocal] with T hT
  change capKernel ((loopIntensity q).restrict hF) n (reduceField commonPeriod T) =
    capKernel K n (reduceField commonPeriod
      (restrictField U (restrictField (sideWindow W s.opp) T)))
  rw [← localField_reduce_restrict U (sideWindow W s.opp) hU T]
  exact capKernel_congr hT n

end CriticalFK.P208
