import CriticalFK.S01StatementsLocalLaws
import IGBlueprint.Lib.N22_1CollarProduct
import IGBlueprint.Lib.N22_1PlaneLocal

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P51
open IGBlueprint.Lib Lib.N25_2 LQGMetric InteractingSLE.GFF

/-- All components of a finite disjoint union have independent Dirichlet laws. -/
theorem disjoint_gff_restrictions {ι : Type} [Fintype ι]
    (W V : ι → Window) (hb : Bornology.IsBounded (points (⨆ i, W i)))
    (hd : Pairwise fun i j => Disjoint (points (W i)) (points (W j)))
    (hV : ∀ i, V i ≤ W i) :
    (gffLaw (⨆ i, W i) (fun _ => 0)).map (fun T i => restrictDist (V i) T) =
      Measure.pi (fun i => (gffLaw (W i) (fun _ => 0)).map (restrictDist (V i))) := by
  let U := ⨆ i, W i
  have hU : ZBAdmissible U := zbAdmissible_of_isBounded hb
  haveI := isProbabilityMeasure_gffLaw hU (m := fun _ => 0) locallyIntegrableOn_zero
  obtain ⟨Ω, _, P, h, hP, hh⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP
  obtain ⟨z, _, _, hzm, hza, _, _, _, _⟩ :=
    exists_markovMap_of_wholePlane hh (le_refl U) hU
  let T (ω : Ω) := restrictTo U (z ω)
  have hT := SupercriticalConformalCovariance.Markov.isZeroBoundaryGFF_restrict_of_version
    hh hU hzm hza
  have hTm : Measurable T := hT.measurable
  have hLaw : P.map T = gffLaw U (fun _ => 0) := map_eq_gffLaw_zero hU hT
  have hW (i : ι) : W i ≤ U := le_iSup W i
  have hsplit (i : ι) : IsOpen (points U \ points (W i)) := by
    have he : points U \ points (W i) = ⋃ j, ⋃ (_ : j ≠ i), points (W j) := by
      ext x
      simp only [U, points, TopologicalSpace.Opens.coe_iSup, mem_diff, mem_iUnion]
      constructor
      · rintro ⟨⟨j, hj⟩, hi⟩
        exact ⟨j, fun e => hi (e ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩
        exact ⟨⟨j, hj⟩, fun hi => (hd hji).le_bot ⟨hj, hi⟩⟩
    rw [he]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => (W j).isOpen
  have hInd := GM.iIndepFun_restrictTo_of_zeroBoundary hb W hW hd hsplit hT
  have hZ (i : ι) := GM.isZeroBoundaryGFF_restrict_component (hW i) (hsplit i) hT
  have hL (i : ι) : P.map (fun ω => restrictTo (W i) (z ω)) =
      gffLaw (W i) (fun _ => 0) :=
    map_eq_gffLaw_zero (zbAdmissible_mono (hW i) hU) (hZ i)
  have hR {B A : Window} (hBA : B ≤ A) (ω : Ω) :
      restrictDist B (restrictTo A (z ω)) = restrictTo B (z ω) := by
    apply fld_ext
    intro φ
    rw [restrictDist_apply]
    exact (GM.restrictTo_apply_testIncl hBA (z ω) φ).symm
  have hm (i : ι) : Measurable (fun ω => restrictDist (V i) (restrictTo (W i) (z ω))) :=
    (measurable_restrictDist (V i)).comp (hZ i).measurable
  have hi := (hInd.comp (fun i => restrictDist (V i))
    (fun i => measurable_restrictDist (V i))).map_fun_eq_pi_map
      (fun i => (hm i).aemeasurable)
  change (gffLaw U (fun _ => 0)).map _ = _
  rw [← hLaw, Measure.map_map (measurable_pi_iff.2 fun i =>
    measurable_restrictDist (V i)) hTm]
  have he : (fun ω i => restrictDist (V i) (T ω)) =
      (fun ω i => restrictDist (V i) (restrictTo (W i) (z ω))) := by
    funext ω i
    exact (hR ((hV i).trans (hW i)) ω).trans (hR (hV i) ω).symm
  change P.map (fun ω i => restrictDist (V i) (T ω)) = _
  rw [he, hi]
  congr 1
  funext i
  rw [← hL i, Measure.map_map (measurable_restrictDist (V i)) (hZ i).measurable]
  rfl

#print axioms disjoint_gff_restrictions

/-- A local observable invariant under adding constants has equivalent laws
under a whole-plane GFF and the interior of a bounded Dirichlet GFF. -/
theorem invariant_local_equiv {V W : Window}
    (hWb : Bornology.IsBounded (points W)) (hWne : (points W).Nonempty)
    (hV : insideCompactly V W) {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField}
    (hh : IsWholePlaneGFF h P) {F : Fld V → Y} (hF : Measurable F)
    (hshift : ∀ T c, F (shift T c) = F T) :
    Equivalent (P.map (fun x => F (restrictDist V (h x))))
      ((gffLaw W (fun _ => 0)).map (fun T => F (restrictDist V T))) := by
  have he := equivalent_map hF
    (Lib.N22_1.unpinned_local_equiv hWb hWne hV hh)
  have hfr : Measurable (fun T : PlaneField => F (restrictDist V T)) :=
    hF.comp (measurable_restrictDist V)
  have hfh : Measurable (fun x => F (restrictDist V (h x))) := hfr.comp hh.measurable
  rw [Measure.map_map hF (measurable_restrictDist V),
    Measure.map_map hF (measurable_restrictDist V)] at he
  rw [Measure.map_map (show Measurable (F ∘ restrictDist V) from hfr)
    (measurable_model 1 hh.measurable)] at he
  have hm (x : Ω × ℝ) : model 1 h x = shift (h x.1) x.2 := by
    ext φ
    simp only [model, GFFInv.addConst_apply, Lib.N21_2.shift_apply, one_mul]
    unfold mass
    ring
  have heq : (fun x : Ω × ℝ => F (restrictDist V (model 1 h x))) =
      (fun x => F (restrictDist V (h x.1))) := by
    funext x
    rw [hm x, ← restrictField_eq (show V ≤ ⊤ from le_top),
      Lib.N21_2.restrict_shift le_top, hshift, restrictField_eq le_top]
  change Equivalent ((P.prod volume).map (fun x => F (restrictDist V (model 1 h x))))
    ((gffLaw W (fun _ => 0)).map (fun T => F (restrictDist V T))) at he
  rw [heq] at he
  have heq' : (P.prod (volume : Measure ℝ)).map (fun x => F (restrictDist V (h x.1))) =
      (volume : Measure ℝ) univ • P.map (fun x => F (restrictDist V (h x))) := by
    change (P.prod (volume : Measure ℝ)).map
      ((fun x => F (restrictDist V (h x))) ∘ Prod.fst) = _
    rw [← Measure.map_map hfh measurable_fst, Measure.map_fst_prod,
      Measure.map_smul _ hfh.aemeasurable]
  rw [heq'] at he
  exact ⟨(Measure.absolutelyContinuous_smul (by simp)).trans he.1,
    he.2.trans Measure.smul_absolutelyContinuous⟩

#print axioms invariant_local_equiv

/-- Joint local observables on separated regions have a law equivalent to the
product of the corresponding Dirichlet laws, if each observable ignores constants. -/
theorem invariant_joint_equiv_product {ι : Type} [Fintype ι]
    (W V : ι → Window) (hb : Bornology.IsBounded (points (⨆ i, W i)))
    (hne : (points (⨆ i, W i)).Nonempty)
    (hd : Pairwise fun i j => Disjoint (points (W i)) (points (W j)))
    (hi : insideCompactly (⨆ i, V i) (⨆ i, W i)) (hV : ∀ i, V i ≤ W i)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → PlaneField} (hh : IsWholePlaneGFF h P)
    {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
    (F : ∀ i, Fld (V i) → Y i) (hF : ∀ i, Measurable (F i))
    (hshift : ∀ i T c, F i (shift T c) = F i T) :
    Equivalent (P.map (fun x i => F i (restrictDist (V i) (h x))))
      (Measure.pi (fun i => (gffLaw (W i) (fun _ => 0)).map
        (fun T => F i (restrictDist (V i) T)))) := by
  let A := ⨆ i, V i
  let B := ⨆ i, W i
  have hAB : A ≤ B := iSup_mono hV
  have hVA (i : ι) : V i ≤ A := le_iSup V i
  let G (T : Fld A) := fun i => F i (restrictDist (V i) T)
  have hG : Measurable G := Measurable.of_eval fun i =>
    (hF i).comp (measurable_restrictDist (V i))
  have hGs (T : Fld A) (c : ℝ) : G (shift T c) = G T := by
    funext i
    dsimp [G]
    rw [← restrictField_eq (hVA i), Lib.N21_2.restrict_shift (hVA i), hshift,
      restrictField_eq (hVA i)]
  have he := invariant_local_equiv hb hne hi hh hG hGs
  have hc {C : Window} (hAC : A ≤ C) (T : Fld C) :
      G (restrictDist A T) = fun i => F i (restrictDist (V i) T) := by
    funext i
    dsimp [G]
    rw [N25_2.restrictDist_restrictDist (hVA i) hAC]
  change Equivalent (P.map (fun x => G (restrictDist A (h x))))
    ((gffLaw B (fun _ => 0)).map (fun T => G (restrictDist A T))) at he
  simp only [hc (show A ≤ ⊤ from le_top), hc hAB] at he
  let J (x : ∀ i, Fld (V i)) := fun i => F i (x i)
  have hJ : Measurable J := Measurable.of_eval fun i =>
    (hF i).comp (measurable_pi_apply i)
  have hR : Measurable (fun T : Fld B => fun i => restrictDist (V i) T) :=
    Measurable.of_eval fun i => measurable_restrictDist (V i)
  have hWb (i : ι) : Bornology.IsBounded (points (W i)) :=
    hb.subset (le_iSup W i)
  haveI (i : ι) : IsProbabilityMeasure (gffLaw (W i) (fun _ => 0)) :=
    isProbabilityMeasure_gffLaw (zbAdmissible_of_isBounded (hWb i)) locallyIntegrableOn_zero
  have hmap : (gffLaw B (fun _ => 0)).map
      (fun T i => F i (restrictDist (V i) T)) =
      Measure.pi (fun i => (gffLaw (W i) (fun _ => 0)).map
        (fun T => F i (restrictDist (V i) T))) := by
    change (gffLaw B (fun _ => 0)).map (J ∘ (fun T i => restrictDist (V i) T)) = _
    rw [← Measure.map_map hJ hR, disjoint_gff_restrictions W V hb hd hV]
    rw [Measure.pi_map_pi (fun i => (hF i).aemeasurable)]
    congr 1
    funext i
    exact Measure.map_map (hF i) (measurable_restrictDist (V i))
  rwa [hmap] at he

#print axioms invariant_joint_equiv_product

end CriticalFK.P51
