import CriticalFK.P1201Val

/-! P1201: from one wall to the Campbell measure. The identity for one wall is a hypothesis here
(`OneWall`); it is proved in `P1201Fibre`. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1201
open S10 P202

/-- The character identity for one wall and any law with the product side laws. -/
def OneWall (t : Side) : Prop := ∀ (W : Wall), W.Valid → pole ∉ W.loop.trace → ∀ μ : Measure PlaneField,
  μ.map (fun h => (restrictField (sideWindow W .left) h, restrictField (sideWindow W .right) h)) =
    (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
      (gffLaw (sideWindow W .right) (fun _ => W.datum .right)) →
  ∀ B : Set Layer, MeasurableSet B → ∀ φ : PlaneTest,
    tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W t) ∪ points (sideWindow W t.opp) →
    ∫ k in {k | G t (W, k) ∈ B}, cis (k φ) ∂μ = ∫ k in {k | G t (W, k) ∈ B}, val t φ (W, G t (W, k)) ∂μ

/-- The wall and its lift. -/
def rd (x : PalmSample) : Wall × PlaneField := (x.2, liftAtWall x.1.1 x.2)

/-- The pairs of a wall and a lift whose layer lies in `C`. -/
def evt (t : Side) (C : Set (Wall × Layer)) : Set (Wall × PlaneField) := {y | (y.1, G t y) ∈ C}

theorem measurable_wG (hF : S43.U6_1a) (t : Side) : Measurable fun y : Wall × PlaneField => (y.1, G t y) :=
  measurable_fst.prodMk (measurable_G hF t)

theorem measurable_cis_test (φ : PlaneTest) : Measurable fun T : PlaneField => cis (T φ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)

theorem norm_G_le {t : Side} {φ : PlaneTest} {y : Wall × PlaneField} (hW : y.1.Valid)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 t) ∪ points (sideWindow y.1 t.opp)) :
    ‖val t φ (y.1, G t y)‖ ≤ 1 := by
  unfold G
  rw [sw_eq hW]
  exact norm_val_le hW _ hφ

/-- The two integrands, as functions of the wall and the lift. -/
def fL (φ : PlaneTest) (y : Wall × PlaneField) : ℂ := cis (y.2 φ)

def gL (t : Side) (φ : PlaneTest) (y : Wall × PlaneField) : ℂ := val t φ (y.1, G t y)

theorem measurable_fL (φ : PlaneTest) : Measurable (fL φ) := (measurable_cis_test φ).comp measurable_snd

theorem measurable_gL (hF : S43.U6_1a) (t : Side) (φ : PlaneTest) : Measurable (gL t φ) :=
  (measurable_val t φ).comp (measurable_wG hF t)

theorem norm_fL (φ : PlaneTest) (y : Wall × PlaneField) : ‖fL φ y‖ ≤ 1 := (Lib.N27_1Fin.norm_cis_one _).le

theorem mem_evt {t : Side} {C : Set (Wall × Layer)} {y : Wall × PlaneField} : y ∈ evt t C ↔ (y.1, G t y) ∈ C := Iff.rfl

theorem norm_gL {t : Side} {φ : PlaneTest} {y : Wall × PlaneField} (hW : y.1.Valid)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 t) ∪ points (sideWindow y.1 t.opp)) :
    ‖gL t φ y‖ ≤ 1 := norm_G_le hW hφ

/-- Equality on almost every fibre gives equality of the integrals. -/
theorem disint_set {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {J : Measure (X × Y)} [IsFiniteMeasure J]
    {K : Kernel X Y} [IsMarkovKernel K] (hdis : J.fst ⊗ₘ K = J) {S : Set (X × Y)} (hS : MeasurableSet S)
    {f g : X × Y → ℂ} (hf : Measurable f) (hg : Measurable g) (hf1 : ∀ y, ‖f y‖ ≤ 1)
    (hg1 : ∀ᵐ y ∂J, y ∈ S → ‖g y‖ ≤ 1)
    (h : ∀ᵐ x ∂J.fst, ∫ y in {y | (x, y) ∈ S}, f (x, y) ∂K x = ∫ y in {y | (x, y) ∈ S}, g (x, y) ∂K x) :
    ∫ y in S, f y ∂J = ∫ y in S, g y ∂J := by
  have hfi : Integrable (S.indicator f) J :=
    (Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hf1)).indicator hS
  have hgi : Integrable (S.indicator g) J := by
    refine Integrable.of_bound (hg.indicator hS).aestronglyMeasurable 1 ?_
    filter_upwards [hg1] with y hy
    by_cases h : y ∈ S
    · rw [indicator_of_mem h]; exact hy h
    · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one
  have split : ∀ F : X × Y → ℂ, Integrable F J → ∫ y, F y ∂J = ∫ x, ∫ y, F (x, y) ∂K x ∂J.fst := by
    intro F hFi
    rw [← Measure.integral_compProd (by rwa [hdis]), hdis]
  rw [← integral_indicator hS, ← integral_indicator hS, split _ hfi, split _ hgi]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  have hBS : MeasurableSet {y : Y | (x, y) ∈ S} := measurable_prodMk_left hS
  rw [← integral_indicator hBS, ← integral_indicator hBS] at hx
  exact hx

/-- The step on one fibre. -/
theorem fibre_step {t : Side} (h1 : OneWall t) {C : Set (Wall × Layer)} (hC : MeasurableSet C) {φ : PlaneTest}
    (hφ : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 t) ∪ points (sideWindow y.1 t.opp))
    {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {μ : Measure PlaneField}
    (h : μ.map (fun h => (restrictField (sideWindow W .left) h, restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right))) :
    ∫ k in {k | (W, k) ∈ evt t C}, fL φ (W, k) ∂μ = ∫ k in {k | (W, k) ∈ evt t C}, gL t φ (W, k) ∂μ := by
  have hB : MeasurableSet {A : Layer | (W, A) ∈ C} := measurable_prodMk_left hC
  by_cases hne : ∃ A, (W, A) ∈ C
  · obtain ⟨A, hA⟩ := hne
    exact h1 W hW hp μ h _ hB φ (hφ (W, A) hA)
  · have e : {k : PlaneField | (W, k) ∈ evt t C} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun k hk => hne ⟨_, mem_evt.1 hk⟩
    rw [e, setIntegral_empty, setIntegral_empty]

variable {Q : Measure WallSample}

/-- The identity over a set of walls of finite mass. -/
theorem window_id (hF : S43.U6_1a) {t : Side} (h1 : OneWall t)
    (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid) (hp : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace)
    (hL : AEMeasurable rd (wallCampbell Q)) (hG : SideGaussian (wallCampbell Q))
    {E : Set Wall} (hE : MeasurableSet E) (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
    {C : Set (Wall × Layer)} (hC : MeasurableSet C) {φ : PlaneTest}
    (hφ : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 t) ∪ points (sideWindow y.1 t.opp)) :
    ∫ x in rd ⁻¹' evt t C, fL φ (rd x) ∂(wallCampbell Q).restrict (Prod.snd ⁻¹' E) =
      ∫ x in rd ⁻¹' evt t C, gL t φ (rd x) ∂(wallCampbell Q).restrict (Prod.snd ⁻¹' E) := by
  have := P1139.window_finite hfin
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  set N := (wallCampbell Q).restrict (Prod.snd ⁻¹' E) with hN
  have hr : AEMeasurable rd N := hL.restrict
  set J := N.map rd with hJ
  have : IsFiniteMeasure J := by rw [hJ]; infer_instance
  have hfst : J.fst = N.map Prod.snd :=
    Measure.fst_map_prodMk₀ (μ := N) (X := fun x : PalmSample => x.2)
      (Y := fun x : PalmSample => liftAtWall x.1.1 x.2) measurable_snd.aemeasurable hr.snd
  let K : Kernel Wall PlaneField := J.condKernel
  have hdis : J.fst ⊗ₘ K = J := J.disintegrate _
  have hK : N.map Prod.snd ⊗ₘ K = N.map fun x => (x.2, liftAtWall x.1.1 x.2) := by rw [← hfst]; exact hdis
  have hval : ∀ᵐ W ∂J.fst, W.Valid := by rw [hfst]; exact P1139.ae_wall hfin hv
  have hpol : ∀ᵐ W ∂J.fst, pole ∉ W.loop.trace := by
    rw [hfst]; exact P1139.ae_wall (R := fun W => pole ∉ W.loop.trace) hfin hp
  have hS : MeasurableSet (evt t C) := measurable_wG hF t hC
  have hpair := ae_all_iff.2 fun q => ae_all_iff.2 fun r =>
    P1139.pair_one hv hL hG hE hfin hK (P1112.core q) (P1112.core r)
  rw [← hN, ← hfst] at hpair
  rw [← setIntegral_map hS (measurable_fL φ).aestronglyMeasurable hr,
    ← setIntegral_map hS (measurable_gL hF t φ).aestronglyMeasurable hr, ← hJ]
  refine disint_set hdis hS (measurable_fL φ) (measurable_gL hF t φ) (norm_fL φ) ?_ ?_
  · filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hval] with y hy hyS
    exact norm_gL hy (hφ (y.1, G t y) (mem_evt.1 hyS))
  filter_upwards [hval, hpol, hpair] with W hW hpW hq
  simp only [sw_eq hW] at hq
  have hprod := P1112.prod_of_core (P209.sideWindow_adm hW .left) (P209.sideWindow_adm hW .right) _ _ hq
  exact fibre_step h1 hC hφ hW hpW hprod

/-- Two integrable functions with the same integral over every set of walls of finite mass. -/
theorem glue [SigmaFinite ((wallCampbell Q).map Prod.snd)] {ν : Measure PalmSample} {f g : PalmSample → ℂ}
    (hf : Integrable f ν) (hg : Integrable g ν)
    (h : ∀ E : Set Wall, MeasurableSet E → wallCampbell Q (Prod.snd ⁻¹' E) < ∞ →
      ∫ x in Prod.snd ⁻¹' E, f x ∂ν = ∫ x in Prod.snd ⁻¹' E, g x ∂ν) : ∫ x, f x ∂ν = ∫ x, g x ∂ν := by
  set E := disjointed (spanningSets ((wallCampbell Q).map Prod.snd)) with hE
  have hm : ∀ k, MeasurableSet (E k) := fun k => MeasurableSet.disjointed (measurableSet_spanningSets _) k
  have hlt : ∀ k, wallCampbell Q (Prod.snd ⁻¹' E k) < ∞ := fun k => by
    refine (measure_mono (preimage_mono (disjointed_subset _ k))).trans_lt ?_
    rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ k)]
    exact measure_spanningSets_lt_top _ k
  have hu : ⋃ k, (Prod.snd ⁻¹' E k : Set PalmSample) = univ := by
    rw [← preimage_iUnion, hE, iUnion_disjointed, iUnion_spanningSets, preimage_univ]
  have hd : Pairwise (Function.onFun Disjoint fun k => (Prod.snd ⁻¹' E k : Set PalmSample)) := fun i j hij =>
    (disjoint_disjointed _ hij).preimage _
  rw [← setIntegral_univ, ← setIntegral_univ (f := g), ← hu,
    integral_iUnion (fun k => measurable_snd (hm k)) hd hf.integrableOn,
    integral_iUnion (fun k => measurable_snd (hm k)) hd hg.integrableOn]
  exact tsum_congr fun k => h _ (hm k) (hlt k)

theorem gap3_of_oneWall (h1 : S43.U6_1a → ∀ t, OneWall t) : CriticalFK.P1140.Gap3 := by
  intro p Q h hm hI t φ C hC hfin hoff
  have hF := h.field_layers
  have hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid := (P208.ae_wallCampbell_iff Q fun x => x.2.Valid).2 <| by
    filter_upwards [h.geometry.valid] with x hx W hW using P202.valid_of hx hW
  have hp : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace :=
    (P208.ae_wallCampbell_iff Q fun x => pole ∉ x.2.loop.trace).2 h.geometry.avoids_pole
  have hL : AEMeasurable rd (wallCampbell Q) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comp_aemeasurable (hm t)
  have hc : AEMeasurable (fun x : PalmSample => (x.2, P1086.carpetLayer x t)) (wallCampbell Q) :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).comp_aemeasurable (hm t)
  set D : Set PalmSample := (fun x => (x.2, P1086.carpetLayer x t)) ⁻¹' C with hD
  have hDm : NullMeasurableSet D (wallCampbell Q) := hc.nullMeasurableSet_preimage hC
  have hφ : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 t) ∪ points (sideWindow y.1 t.opp) :=
    fun y hy => (hoff y hy).2.trans (union_subset_union_left _ sdiff_subset)
  have hGe : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.side t → P1086.carpetLayer x t = G t (rd x) := by
    filter_upwards [hv, hI] with x hx hi ho
    rw [carpet_eq (hi t ho)]
    unfold G rd
    rw [lay_eq hx]
    simp only [sw_eq hx]
    rfl
  have hiff : (D : Set PalmSample) =ᵐ[wallCampbell Q] rd ⁻¹' evt t C := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hGe] with x hx
    constructor
    · intro hxD
      show (x.2, G t (rd x)) ∈ C
      rw [← hx (hoff _ hxD).1]; exact hxD
    · intro hxS
      show (x.2, P1086.carpetLayer x t) ∈ C
      rw [hx (hoff _ hxS).1]; exact hxS
  have : IsFiniteMeasure ((wallCampbell Q).restrict D) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hs := h.counting.1
  have hr : AEMeasurable rd ((wallCampbell Q).restrict D) := hL.restrict
  have hfi : Integrable (fun x => fL φ (rd x)) ((wallCampbell Q).restrict D) :=
    Integrable.of_bound ((measurable_fL φ).comp_aemeasurable hr).aestronglyMeasurable 1
      (ae_of_all _ fun y => norm_fL φ _)
  have hgi : Integrable (fun x => gL t φ (rd x)) ((wallCampbell Q).restrict D) := by
    refine Integrable.of_bound
      ((measurable_gL hF t φ).comp_aemeasurable hr).aestronglyMeasurable 1 ?_
    refine (ae_restrict_iff'₀ hDm).2 ?_
    filter_upwards [hv] with x hx hxD
    have h2 : (x.2, P1086.carpetLayer x t) ∈ C := hxD
    have h3 := hφ _ h2
    have h4 : (rd x).1 = x.2 := rfl
    refine norm_gL (by rw [h4]; exact hx) ?_
    rw [h4]; exact h3
  have main := glue (Q := Q) hfi hgi fun E hE hEf => by
    have e : ((wallCampbell Q).restrict D).restrict (Prod.snd ⁻¹' E) =
        ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).restrict (rd ⁻¹' evt t C) := by
      rw [Measure.restrict_comm (measurable_snd hE)]
      exact Measure.restrict_congr_set (ae_restrict_of_ae hiff)
    rw [e]
    exact window_id hF (h1 hF t) hv hp hL h.gaussian hE hEf hC hφ
  refine Eq.trans main (integral_congr_ae ((ae_restrict_iff'₀ hDm).2 ?_))
  filter_upwards [hv, hGe] with x hx hg hxD
  show val t φ (x.2, G t (rd x)) = _
  rw [← hg (hoff _ hxD).1]
  unfold val
  simp only [sw_eq hx]
  rfl

end CriticalFK.P1201
