import CriticalFK.P1202Names
import CriticalFK.P209Disint

/-! P1202: the characters on every side of a counted wall (`P1140.Gap4`). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1202
open S10 P202 P209 P801 P1086 P1140

theorem ae_good {p : Bool} {Q : Measure WallSample} (h : Inputs p Q)
    (hI : ∀ᵐ x ∂wallCampbell Q, ∀ t, pole ∉ x.2.side t → InnerGood x t)
    (hR : ∀ᵐ x ∂Q, RootExhaustion pole x.2) : ∀ᵐ ω ∂Q, Good p ω := by
  filter_upwards [h.geometry.valid, h.geometry.avoids_pole, hR,
    (P208.ae_wallCampbell_iff Q _).1 hI, (P208.ae_wallCampbell_iff Q _).1 h.lift] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h5, h4, h3⟩

/-- The character of the lift. -/
def fc (φ : PlaneTest) (x : PalmSample) : ℂ := cis (liftAtWall x.1.1 x.2 φ)

/-- The Gaussian value on one side. -/
def gc (φ : PlaneTest) (s : Side) (x : PalmSample) : ℂ :=
  charGaussian (∫ z, layerMean (sideWindow x.2 s) (carpetLayer x s) z * φ z)
    (greenCov (points (sideWindow x.2 s) \ (carpetLayer x s).trace) φ φ)

/-- The Gaussian value on both sides. -/
def gt (φ : PlaneTest) (t : Side) (x : PalmSample) : ℂ :=
  charGaussian ((∫ z, layerMean (sideWindow x.2 t) (carpetLayer x t) z * φ z) +
      x.2.datum t.opp * ∫ z in points (sideWindow x.2 t.opp), φ z)
    (greenCov (points (sideWindow x.2 t) \ (carpetLayer x t).trace) φ φ +
      greenCov (points (sideWindow x.2 t.opp)) φ φ)

/-- On an event for tests inside the side the other side does not count. -/
theorem gt_eq_gc {φ : PlaneTest} {s : Side} {x : PalmSample} (hv : x.2.Valid)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow x.2 s) \ (carpetLayer x s).trace) :
    gt φ s x = gc φ s x := by
  have hd : Disjoint (tsupport (φ : ℂ → ℝ)) (points (sideWindow x.2 s.opp)) := by
    rw [points_sideWindow hv]
    refine Disjoint.mono_left (hφ.trans sdiff_subset) ?_
    rw [points_sideWindow hv]
    exact (sides hv s).disj.preimage pt
  have h1 : ∫ z in points (sideWindow x.2 s.opp), φ z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hd.le_bot ⟨h, hz⟩
  have h2 : greenCov (points (sideWindow x.2 s.opp)) φ φ = 0 :=
    green_off (sideWindow x.2 s.opp).isOpen hd
  unfold gt gc
  rw [h1, h2, mul_zero, add_zero, add_zero]

section
variable {Q : Measure WallSample} {φ : PlaneTest}

theorem aem_fc {s : Side} (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) :
    AEStronglyMeasurable (fc φ) (wallCampbell Q) := by
  have h1 : Measurable fun y : CarpetSample => cis (y.2.1 φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp
      ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd.fst)
  exact (h1.comp_aemeasurable hm).aestronglyMeasurable

theorem aem_rcd {s : Side} (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) :
    AEMeasurable (rcd s) (wallCampbell Q) :=
  (measurable_fst.prodMk measurable_snd.snd : Measurable fun y : CarpetSample =>
    (y.1, y.2.2)).comp_aemeasurable hm

theorem gc_eq_LP {s : Side} {x : PalmSample} (hv : x.2.Valid) : gc φ s x = LP s φ (rcd s x) := by
  unfold gc LP rcd
  simp only
  rw [sw_eq hv, points_offL]

theorem aem_gc {s : Side} (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid)
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) :
    AEStronglyMeasurable (gc φ s) (wallCampbell Q) :=
  (((measurable_LP s φ).comp_aemeasurable (aem_rcd hm)).congr
    (hv.mono fun _ hx => (gc_eq_LP hx).symm)).aestronglyMeasurable

variable {C : Set (Wall × Layer)} {s : Side}

theorem int_fc (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) {S : Set PalmSample}
    (hS : wallCampbell Q S < ∞) : IntegrableOn (fc φ) S (wallCampbell Q) :=
  Measure.integrableOn_of_bounded hS.ne (aem_fc hm) (M := 1)
    (ae_of_all _ fun _ => (Lib.N27_1Fin.norm_cis_one _).le)

theorem int_gc (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid)
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) (hC : MeasurableSet C)
    (hφ : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 s) \ y.2.trace)
    (hS : wallCampbell Q (rcd s ⁻¹' C) < ∞) :
    IntegrableOn (gc φ s) (rcd s ⁻¹' C) (wallCampbell Q) := by
  refine Measure.integrableOn_of_bounded hS.ne (aem_gc hv hm) (M := 1) ?_
  filter_upwards [ae_restrict_of_ae hv,
    ae_restrict_mem₀ ((aem_rcd hm).nullMeasurableSet_preimage hC)] with x hx hxC
  rw [gc_eq_LP hx]
  refine LP_one hx _ ?_
  rw [sw_eq hx]
  exact (hφ _ hxC).trans sdiff_subset

/-- `TwoSideOff` in the present words. -/
theorem two_side {t : Side} (hT : TwoSideOff Q t) (hC : MeasurableSet C)
    (hS : wallCampbell Q (rcd t ⁻¹' C) < ∞)
    (h : ∀ y ∈ C, pole ∉ y.1.side t ∧ tsupport (φ : ℂ → ℝ) ⊆
      (points (sideWindow y.1 t) \ y.2.trace) ∪ points (sideWindow y.1 t.opp)) :
    ∫ x in rcd t ⁻¹' C, fc φ x ∂wallCampbell Q = ∫ x in rcd t ⁻¹' C, gt φ t x ∂wallCampbell Q :=
  hT φ C hC hS h

theorem ae_gt_gc (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid)
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) (hC : MeasurableSet C)
    (hφ : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 s) \ y.2.trace) :
    ∀ᵐ x ∂(wallCampbell Q).restrict (rcd s ⁻¹' C), gt φ s x = gc φ s x := by
  have hn := (aem_rcd hm).nullMeasurableSet_preimage hC
  filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem₀ hn] with x hx hxC
  have h1 : tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow x.2 s) \ (carpetLayer x s).trace :=
    hφ (rcd s x) hxC
  exact gt_eq_gc hx h1

/-- The bounded side. -/
theorem inner_eq (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid)
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) (hC : MeasurableSet C)
    (hφ : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 s) \ y.2.trace)
    (hp : ∀ y ∈ C, pole ∉ y.1.side s) (hS : wallCampbell Q (rcd s ⁻¹' C) < ∞)
    (hT : TwoSideOff Q s) :
    ∫ x in rcd s ⁻¹' C, fc φ x ∂wallCampbell Q = ∫ x in rcd s ⁻¹' C, gc φ s x ∂wallCampbell Q := by
  have h1 : ∀ y ∈ C, pole ∉ y.1.side s ∧ tsupport (φ : ℂ → ℝ) ⊆
      (points (sideWindow y.1 s) \ y.2.trace) ∪ points (sideWindow y.1 s.opp) :=
    fun y hy => ⟨hp y hy, (hφ y hy).trans subset_union_left⟩
  exact (two_side hT hC hS h1).trans (integral_congr_ae (ae_gt_gc hv hm hC hφ))

/-- An integral over a sum of images. -/
theorem integral_names {J : Type} [Countable J] {M : Measure PalmSample} {A : Set PalmSample}
    {D : J → Set PalmSample} {G : J → PalmSample → PalmSample} (hG : ∀ j, Measurable (G j))
    (he : M.restrict A = Measure.sum fun j => (M.restrict (D j)).map (G j))
    {f : PalmSample → ℂ} (hf : IntegrableOn f A M) :
    ∫ x in A, f x ∂M = ∑' j, ∫ x in D j, f (G j x) ∂M := by
  have h1 : Integrable f (Measure.sum fun j => (M.restrict (D j)).map (G j)) := by
    rw [← he]; exact hf
  rw [he, integral_sum_measure h1]
  refine tsum_congr fun j => ?_
  exact integral_map (hG j).aemeasurable (h1.mono_measure (Measure.le_sum _ j)).aestronglyMeasurable

theorem lt_top_names {J : Type} {M : Measure PalmSample} {A : Set PalmSample}
    {D : J → Set PalmSample} {G : J → PalmSample → PalmSample} (hG : ∀ j, Measurable (G j))
    (he : M.restrict A = Measure.sum fun j => (M.restrict (D j)).map (G j)) (hA : M A < ∞) (j : J) :
    M (D j) < ∞ := by
  have h1 : (M.restrict (D j)).map (G j) univ ≤ M.restrict A univ := by
    rw [he]; exact Measure.le_sum (fun j => (M.restrict (D j)).map (G j)) j univ
  rw [Measure.map_apply (hG j) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ] at h1
  exact h1.trans_lt hA

/-- The side with the pole. -/
theorem outer_eq {p : Bool} (hg : ∀ᵐ ω ∂Q, Good p ω)
    (hm : ∀ s, AEMeasurable (carpetReadout s) (wallCampbell Q)) (hC : MeasurableSet C)
    (hφ : ∀ y ∈ C, tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow y.1 s) \ y.2.trace)
    (hp : ∀ y ∈ C, pole ∈ y.1.side s) (hS : wallCampbell Q (rcd s ⁻¹' C) < ∞)
    (hT : ∀ t, TwoSideOff Q t) :
    ∫ x in rcd s ⁻¹' C, fc φ x ∂wallCampbell Q = ∫ x in rcd s ⁻¹' C, gc φ s x ∂wallCampbell Q := by
  set M := wallCampbell Q with hM
  have hgM : ∀ᵐ x ∂M, Good p x.1 ∧ Occurs x.1.2 x.2 :=
    (P208.ae_wallCampbell_iff Q fun x => Good p x.1 ∧ Occurs x.1.2 x.2).2
      (hg.mono fun ω h W hW => ⟨h, hW⟩)
  have hv : ∀ᵐ x ∂M, x.2.Valid := hgM.mono fun x hx => hx.1.val hx.2
  let F : Side → PalmSample → Wall × Layer := fun t => (aem_rcd (hm t)).mk _
  have hFm : ∀ t, Measurable (F t) := fun t => (aem_rcd (hm t)).measurable_mk
  have hFe : ∀ t, rcd t =ᵐ[M] F t := fun t => (aem_rcd (hm t)).ae_eq_mk
  let D : Nm → Set PalmSample := fun j => {x | F j.1 x ∈ parentSet φ C s j.1 j.2.1 j.2.2}
  let g : Nm → PalmSample → Wall := fun j x => childWall j.1 j.2.1 (F j.1 x)
  let A : Set PalmSample := {x | pole ∈ x.2.side s ∧ F s x ∈ C}
  have hDm : ∀ j, MeasurableSet (D j) := fun j => hFm _ (measurableSet_parentSet φ hC _ _ _ _)
  have hgm : ∀ j, Measurable (g j) := fun j => (measurable_childWall _ _).comp (hFm _)
  have hAm : MeasurableSet A :=
    (measurable_snd (P1139.measurableSet_pole_side s)).inter (hFm s hC)
  have hN : ∀ᵐ ω ∂Q, Names A D g ω := by
    filter_upwards [hg, (P208.ae_wallCampbell_iff Q _).1 (hFe .left),
      (P208.ae_wallCampbell_iff Q _).1 (hFe .right)] with ω h h1 h2
    refine h.names (F := F) (fun t W hW => ?_) hφ
    cases t
    · exact (h1 W hW).symm
    · exact (h2 W hW).symm
  have he := reindex hAm hDm hgm hN
  have hG : ∀ j, Measurable fun x : PalmSample => (x.1, g j x) := fun j =>
    measurable_fst.prodMk (hgm j)
  have hA : (rcd s ⁻¹' C : Set PalmSample) =ᵐ[M] A := by
    refine eventuallyEqSet_iff.2 ((hFe s).mono fun x hx => ?_)
    show rcd s x ∈ C ↔ pole ∈ x.2.side s ∧ F s x ∈ C
    rw [← hx]
    exact ⟨fun h => ⟨hp _ h, h⟩, fun h => h.2⟩
  have hAf : M A < ∞ := by rwa [← measure_congr hA]
  rw [setIntegral_congr_set hA, setIntegral_congr_set hA,
    integral_names hG he ((int_fc (hm s) hS).congr_set_ae hA.symm),
    integral_names hG he ((int_gc hv (hm s) hC hφ hS).congr_set_ae hA.symm)]
  refine tsum_congr ?_
  rintro ⟨t, i, k⟩
  have hD : (rcd t ⁻¹' parentSet φ C s t i k : Set PalmSample) =ᵐ[M] D (t, i, k) := by
    refine eventuallyEqSet_iff.2 ((hFe t).mono fun x hx => ?_)
    show rcd t x ∈ parentSet φ C s t i k ↔ F t x ∈ parentSet φ C s t i k
    rw [← hx]
  have hDf : M (rcd t ⁻¹' parentSet φ C s t i k) < ∞ := by
    rw [measure_congr hD]; exact lt_top_names hG he hAf (t, i, k)
  have key : ∀ᵐ x ∂M.restrict (D (t, i, k)),
      fc φ (x.1, g (t, i, k) x) = cis (-(k * heightGap * mass φ)) * fc φ x ∧
      gc φ s (x.1, g (t, i, k) x) = cis (-(k * heightGap * mass φ)) * gt φ t x := by
    filter_upwards [ae_restrict_of_ae hgM, ae_restrict_of_ae (hFe t), ae_restrict_mem (hDm _)]
      with x hx hxF hxD
    change F t x ∈ parentSet φ C s t i k at hxD
    have hw : childWall t i (rcd t x) = g (t, i, k) x := by
      show _ = childWall t i (F t x)
      rw [hxF]
    rw [← hxF] at hxD
    exact hx.1.transfer hφ hx.2 hxD hw
  rw [integral_congr_ae (key.mono fun x hx => hx.1), integral_congr_ae (key.mono fun x hx => hx.2),
    integral_const_mul, integral_const_mul, ← setIntegral_congr_set hD, ← setIntegral_congr_set hD]
  congr 1
  refine two_side (hT t) (measurableSet_parentSet φ hC s t i k) hDf fun y hy => ⟨hy.1, ?_⟩
  refine hy.2.2.2.2.2.trans ?_
  rw [← points_offL]
  exact Subset.rfl

end

theorem Gap4_of : CriticalFK.P1140.Gap4 := by
  intro p Q h hm hI hR hT s φ C hC hS hφ
  have hg := ae_good h hI hR
  have hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid :=
    (P208.ae_wallCampbell_iff Q fun x => x.2.Valid).2 (hg.mono fun ω h W hW => h.val hW)
  change wallCampbell Q (rcd s ⁻¹' C) < ∞ at hS
  show ∫ x in rcd s ⁻¹' C, fc φ x ∂wallCampbell Q = ∫ x in rcd s ⁻¹' C, gc φ s x ∂wallCampbell Q
  have hB : MeasurableSet {y : Wall × Layer | pole ∈ y.1.side s} :=
    measurable_fst (P1139.measurableSet_pole_side s)
  have hBn := (aem_rcd (hm s)).nullMeasurableSet_preimage hB
  rw [← integral_inter_add_sdiff₀ hBn (int_fc (hm s) hS),
    ← integral_inter_add_sdiff₀ hBn (int_gc hv (hm s) hC hφ hS), ← preimage_inter, ← preimage_sdiff]
  congr 1
  · exact outer_eq hg hm (hC.inter hB) (fun y hy => hφ y hy.1) (fun y hy => hy.2)
      ((measure_mono (preimage_mono inter_subset_left)).trans_lt hS) hT
  · exact inner_eq hv (hm s) (hC.diff hB) (fun y hy => hφ y hy.1) (fun y hy => hy.2)
      ((measure_mono (preimage_mono sdiff_subset)).trans_lt hS) (hT s)

end CriticalFK.P1202
