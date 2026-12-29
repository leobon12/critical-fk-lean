import CriticalFK.P644FairLayer

/-! P644, fourth part: the image of a preliminary coupling is a preliminary coupling. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P644.Fair
open S10

/-- A bounded factor which depends on the level only can be put into two integrals which agree on every level. -/
theorem split_level {M : Measure PalmSample} {E : Set PalmSample} (hE : MeasurableSet E) {f g f' g' : PalmSample → ℂ}
    (hf : IntegrableOn f' E M) (hg : IntegrableOn g' E M) (u : ℤ → ℂ)
    (h1 : ∀ᵐ x ∂M, x ∈ E → f' x = u x.2.level * f x) (h2 : ∀ᵐ x ∂M, x ∈ E → g' x = u x.2.level * g x)
    (h : ∀ l, ∫ x in E ∩ {x | x.2.level = l}, f x ∂M = ∫ x in E ∩ {x | x.2.level = l}, g x ∂M) :
    ∫ x in E, f' x ∂M = ∫ x in E, g' x ∂M := by
  have hl : ∀ l : ℤ, MeasurableSet {x : PalmSample | x.2.level = l} := fun l =>
    (P209.measurable_level.comp measurable_snd) (measurableSet_singleton l)
  have hu : ⋃ l : ℤ, E ∩ {x | x.2.level = l} = E := by
    ext x; simp
  have hd : Pairwise (Function.onFun Disjoint fun l : ℤ => E ∩ {x : PalmSample | x.2.level = l}) := by
    intro a b hab
    refine disjoint_left.2 fun x h1 h2 => hab (h1.2.symm.trans h2.2)
  rw [← hu] at hf hg ⊢
  rw [integral_iUnion (fun l => hE.inter (hl l)) hd hf, integral_iUnion (fun l => hE.inter (hl l)) hd hg]
  refine tsum_congr fun l => ?_
  have k : ∀ {q q' : PalmSample → ℂ}, (∀ᵐ x ∂M, x ∈ E → q' x = u x.2.level * q x) →
      ∫ x in E ∩ {x | x.2.level = l}, q' x ∂M = u l * ∫ x in E ∩ {x | x.2.level = l}, q x ∂M := fun {q q'} hq => by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae (hE.inter (hl l)) (hq.mono fun x hq hx => ?_)
    have := hq hx.1
    rwa [show x.2.level = l from hx.2] at this
  rw [k h1, k h2, h l]

theorem green_smul {e : ℝ} (he : e = 1 ∨ e = -1) (U : Set ℂ) (φ : PlaneTest) :
    greenCov U ((e • φ : PlaneTest) : ℂ → ℝ) ((e • φ : PlaneTest) : ℂ → ℝ) = greenCov U φ φ := by
  have h := P201.gv_smul U φ e
  have h2 : e ^ 2 = 1 := by rw [pow_two]; exact sq_one he
  rwa [h2, one_mul] at h

namespace Sym
variable (Y : Sym)

/-- The Gaussian clause for a coupling, read at the tests moved by the symmetry. -/
theorem gauss_moved {M : Measure PalmSample} (hG : SideGaussian M) {B : Set Wall} (hB : MeasurableSet B)
    (hv : ∀ W ∈ B, W.Valid) (hfin : M (Prod.snd ⁻¹' B) < ∞) (φ ψ : PlaneTest)
    (hs : ∀ W ∈ B, tsupport φ ⊆ points (sideWindow (Y.T W) .left) ∧ tsupport ψ ⊆ points (sideWindow (Y.T W) .right)) :
    (∫ x in Prod.snd ⁻¹' B, cis (Y.e * liftAtWall x.1.1 x.2 φ + Y.e * liftAtWall x.1.1 x.2 ψ) ∂M) =
      ∫ x in Prod.snd ⁻¹' B, charGaussian (Y.e * x.2.datum (Y.π .left) * mass φ + Y.e * x.2.datum (Y.π .right) * mass ψ)
        (greenCov (points (sideWindow x.2 (Y.π .left))) φ φ + greenCov (points (sideWindow x.2 (Y.π .right))) ψ ψ) ∂M := by
  have hsm : ∀ (χ : PlaneTest) (U : Set ℂ), tsupport χ ⊆ U → tsupport (Y.e • χ) ⊆ U := fun χ U h =>
    (tsupport_smul_subset_right (fun _ => Y.e) (χ : ℂ → ℝ)).trans h
  have hL : ∀ (h : PlaneField) (χ : PlaneTest), h (Y.e • χ) = Y.e * h χ := fun h χ => map_smul h Y.e χ
  have hs' : ∀ W ∈ B, tsupport φ ⊆ points (sideWindow W (Y.π .left)) ∧ tsupport ψ ⊆ points (sideWindow W (Y.π .right)) :=
    fun W hW => by have := hs W hW; rwa [Y.window (hv W hW), Y.window (hv W hW)] at this
  rcases Y.hπ with h | h
  · simp only [h] at hs' ⊢
    have := hG B hB hfin (Y.e • φ) (Y.e • ψ) fun W hW => ⟨hsm _ _ (hs' W hW).1, hsm _ _ (hs' W hW).2⟩
    simp only [hL, mass_smul', green_smul Y.he] at this
    rw [this]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    congr 1; ring
  · simp only [h, show Side.left.opp = Side.right from rfl, show Side.right.opp = Side.left from rfl] at hs' ⊢
    have := hG B hB hfin (Y.e • ψ) (Y.e • φ) fun W hW => ⟨hsm _ _ (hs' W hW).2, hsm _ _ (hs' W hW).1⟩
    simp only [hL, mass_smul', green_smul Y.he] at this
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (this.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))
    · rw [add_comm]
    · beta_reduce; congr 1 <;> ring

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩
local instance : MeasurableEq S10.Wall := P204.wall_measurableEq

/-- The Gaussian clause for the image. -/
theorem gauss_image {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    SideGaussian ((wallCampbell Q).map Y.G) := by
  intro B hB hfin φ ψ hs
  have hGm := Y.measurable_G
  have hσ : SigmaFinite (wallCampbell Q) := hQ.2.2.2.2.2.1
  have hval := P1013.ae_counted_valid hQ
  have hspec := hQ.2.2.2.2.2.2.1
  obtain ⟨L, hm, he⟩ := P1013.exists_measurable_lift hQ
  have hBm : MeasurableSet (Prod.snd ⁻¹' B : Set PalmSample) := measurable_snd hB
  rw [Measure.map_apply hGm hBm] at hfin
  -- a measurable set of valid walls
  obtain ⟨V, hV, hVv, hVc⟩ : ∃ V : Set Wall, MeasurableSet V ∧ (∀ W ∈ V, W.Valid) ∧
      ∀ᵐ x ∂wallCampbell Q, x.2 ∈ V := by
    have h1 : ∀ᵐ W ∂(wallCampbell Q).map Prod.snd, W.Valid := P202.ae_map_of measurable_snd hval
    refine ⟨(toMeasurable ((wallCampbell Q).map Prod.snd) {W | ¬ W.Valid})ᶜ, (measurableSet_toMeasurable _ _).compl,
      fun W hW => ?_, ae_of_ae_map measurable_snd.aemeasurable (measure_eq_zero_iff_ae_notMem.1 ?_)⟩
    · by_contra h
      exact hW (subset_toMeasurable _ _ h)
    · rw [measure_toMeasurable]; exact h1
  set E : Set PalmSample := Prod.snd ⁻¹' (Y.T ⁻¹' B ∩ V) with hEdef
  have hE : MeasurableSet E := measurable_snd ((Y.mT hB).inter hV)
  have hEG : (Y.G ⁻¹' (Prod.snd ⁻¹' B) : Set PalmSample) =ᵐ[wallCampbell Q] E := by
    filter_upwards [hVc] with x hx
    exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  have hEf : wallCampbell Q E < ∞ := (measure_mono fun x hx => hx.1).trans_lt hfin
  have hfr : IsFiniteMeasure ((wallCampbell Q).restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let f : PalmSample → ℂ := fun y => cis (liftAtWall y.1.1 y.2 φ + liftAtWall y.1.1 y.2 ψ)
  let g : PalmSample → ℂ := fun y => charGaussian (y.2.datum .left * mass φ + y.2.datum .right * mass ψ)
    (greenCov (points (sideWindow y.2 .left)) φ φ + greenCov (points (sideWindow y.2 .right)) ψ ψ)
  have hlift : ∀ᵐ x ∂wallCampbell Q, liftAtWall (Y.G x).1.1 (Y.G x).2 = mv Y.e (Y.c x.2) (liftAtWall x.1.1 x.2) := by
    filter_upwards [hval, hspec] with x h1 h2 using Y.lift_eq h1 h2
  have hla : AEMeasurable (fun y : PalmSample => liftAtWall y.1.1 y.2) ((wallCampbell Q).map Y.G) := by
    refine P205.aem_descend hGm ⟨fun x => mv Y.e (Y.c x.2) (L x), measurable_distOn_iff.2 fun χ => ?_, ?_⟩
    · simp only [mv_apply]
      exact (((measurable_distOn_apply χ).comp hm).const_mul _).add
        ((Y.measurable_c.comp measurable_snd).mul_const _)
    · filter_upwards [hlift, he] with x h1 h2
      rw [h1, h2]
  have hf : AEStronglyMeasurable f ((wallCampbell Q).map Y.G) := by
    have h1 : Measurable fun T : PlaneField => cis (T φ + T ψ) := Lib.N27_1Fin.cis_cont.measurable.comp
      ((measurable_distOn_apply φ).add (measurable_distOn_apply ψ))
    exact (h1.comp_aemeasurable hla).aestronglyMeasurable
  have hvG : ∀ᵐ y ∂(wallCampbell Q).map Y.G, y.2.Valid :=
    P202.ae_map_of hGm (hval.mono fun x hx => Y.valid _ hx)
  have hg : AEStronglyMeasurable g ((wallCampbell Q).map Y.G) := by
    have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
    have h1 : Measurable fun W : Wall => charGaussian (W.datum .left * mass φ + W.datum .right * mass ψ)
        (greenCov (points (P202.sw .left W)) φ φ + greenCov (points (P202.sw .right W)) ψ ψ) := hcc.measurable.comp
      ((((P202.measurable_datum .left).mul_const _).add ((P202.measurable_datum .right).mul_const _)).prodMk
        ((P202.measurable_green_sw .left φ).add (P202.measurable_green_sw .right ψ)))
    refine (h1.comp measurable_snd).aestronglyMeasurable.congr ?_
    filter_upwards [hvG] with y hy
    simp only [Function.comp, P202.sw_eq hy]; rfl
  have i1 : IntegrableOn (fun x => f (Y.G x)) E (wallCampbell Q) :=
    Integrable.of_bound (hf.comp_measurable hGm).restrict 1 (ae_of_all _ fun x => (Lib.N27_1Fin.norm_cis_one _).le)
  have i2 : IntegrableOn (fun x => g (Y.G x)) E (wallCampbell Q) := by
    refine Integrable.of_bound (hg.comp_measurable hGm).restrict 1 ((ae_restrict_iff' hE).2 (ae_of_all _ fun x hx => ?_))
    have hv := Y.valid _ (hVv _ hx.2)
    have := hs _ hx.1
    exact P202.norm_charGaussian_le _ (add_nonneg (P209.var_nonneg hv this.1) (P209.var_nonneg hv this.2))
  show ∫ y in Prod.snd ⁻¹' B, f y ∂(wallCampbell Q).map Y.G = ∫ y in Prod.snd ⁻¹' B, g y ∂(wallCampbell Q).map Y.G
  rw [setIntegral_map hBm hf hGm.aemeasurable, setIntegral_map hBm hg hGm.aemeasurable,
    setIntegral_congr_set hEG, setIntegral_congr_set hEG]
  refine split_level hE i1 i2 (fun l => cis ((Y.c₀ + Y.k l * commonPeriod) * (mass φ + mass ψ)))
    (f := fun x => cis (Y.e * liftAtWall x.1.1 x.2 φ + Y.e * liftAtWall x.1.1 x.2 ψ))
    (g := fun x => charGaussian (Y.e * x.2.datum (Y.π .left) * mass φ + Y.e * x.2.datum (Y.π .right) * mass ψ)
        (greenCov (points (sideWindow x.2 (Y.π .left))) φ φ + greenCov (points (sideWindow x.2 (Y.π .right))) ψ ψ))
    ?_ ?_ fun l => ?_
  · filter_upwards [hlift] with x hx _
    show cis (liftAtWall (Y.G x).1.1 (Y.G x).2 φ + liftAtWall (Y.G x).1.1 (Y.G x).2 ψ) = _
    rw [hx, mv_apply, mv_apply, ← P201.cis_add]
    unfold c
    congr 1; ring
  · refine ae_of_all _ fun x hx => ?_
    show charGaussian ((Y.T x.2).datum .left * mass φ + (Y.T x.2).datum .right * mass ψ)
      (greenCov (points (sideWindow (Y.T x.2) .left)) φ φ + greenCov (points (sideWindow (Y.T x.2) .right)) ψ ψ) = _
    rw [Y.window (hVv _ hx.2), Y.window (hVv _ hx.2), Y.datum, Y.datum, P212.cis_mul_charG]
    congr 1; ring
  · have hl : MeasurableSet {W : Wall | W.level = l} := P209.measurable_level (measurableSet_singleton l)
    exact Y.gauss_moved hQ.2.2.2.2.2.2.2.1 (((Y.mT hB).inter hV).inter hl) (fun W hW => hVv _ hW.1.2)
      ((measure_mono fun x hx => hx.1).trans_lt hEf) φ ψ fun W hW => hs _ hW.1.1

end Sym
end CriticalFK.P644.Fair
