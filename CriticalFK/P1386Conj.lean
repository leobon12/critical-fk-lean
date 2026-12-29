import CriticalFK.P1386Rect

/-! P1386: a complex conjugation of the target sphere is an isometry which keeps the area, so it changes no test. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P1386
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P541 CriticalFK.P703 CriticalFK.P30

theorem sdist_conj (x y : ST1.Sphere) : sdist (conjSphere x) (conjSphere y) = sdist x y := by
  have h1 : ∀ z : ℂ, ‖conj z‖ = ‖z‖ := Complex.norm_conj
  have h2 : ∀ z w : ℂ, ‖conj z - conj w‖ = ‖z - w‖ := fun z w => by rw [← map_sub, h1]
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change sdist pole (pt (conj w)) = sdist pole (pt w)
      rw [Lib.N1_1.sdist_pole_pt, Lib.N1_1.sdist_pole_pt, h1]
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      change sdist (pt (conj z)) pole = sdist (pt z) pole
      rw [Lib.N1_1.sdist_pt_pole, Lib.N1_1.sdist_pt_pole, h1]
    | coe w =>
      change sdist (pt (conj z)) (pt (conj w)) = sdist (pt z) (pt w)
      rw [Lib.N1_1.sdist_pt_pt, Lib.N1_1.sdist_pt_pt, h1, h1, h2]

theorem conj_isometry : Isometry (conjSphere : ST1.Sphere → ST1.Sphere) :=
  Isometry.of_dist_eq sdist_conj

theorem conj_round : MeasurePreserving (conjSphere : ST1.Sphere → ST1.Sphere) roundArea roundArea := by
  refine ⟨conjSphere.continuous.measurable, ?_⟩
  have hg : Measurable fun z : ℂ => ENNReal.ofReal (ST2.ground z) := by unfold ST2.ground; fun_prop
  have hpt : Measurable (pt : ℂ → ST1.Sphere) := P30.isOpenEmbedding_pt.continuous.measurable
  have hc : Measurable fun z : ℂ => conj z := Complex.continuous_conj.measurable
  unfold roundArea
  rw [Measure.map_map conjSphere.continuous.measurable hpt]
  have e : (conjSphere : ST1.Sphere → ST1.Sphere) ∘ pt = pt ∘ fun z : ℂ => conj z := rfl
  rw [e, ← Measure.map_map hpt hc]
  congr 1
  ext A hA
  rw [Measure.map_apply hc hA, withDensity_apply _ (hc hA), withDensity_apply _ hA]
  have h : MeasurePreserving (fun z : ℂ => conj z) volume volume := Complex.conjLIE.measurePreserving
  rw [← h.setLIntegral_comp_preimage hA hg]
  refine setLIntegral_congr_fun (hc hA) fun z _ => ?_
  simp [ST2.ground]

def sphereConj : ConfChart (X := ST1.Sphere) (Y := ST1.Sphere) roundArea roundArea univ univ where
  g := conjSphere
  h := conjSphere
  lam := fun _ => 1
  hg := conjSphere.continuous.measurable
  hh := conjSphere.continuous.measurable
  hlam := measurable_const
  hS := MeasurableSet.univ
  hT := MeasurableSet.univ
  gmem := fun _ _ => mem_univ _
  hmem := fun _ _ => mem_univ _
  hgx := fun x _ => P1383.conj_conj x
  ghy := fun x _ => P1383.conj_conj x
  pos := fun _ _ => one_ne_zero
  fin := fun _ _ => ENNReal.one_ne_top
  len := fun F hF => by
    have h := (IsometryEquiv.mk' (conjSphere : ST1.Sphere → ST1.Sphere) conjSphere P1383.conj_conj
      conj_isometry).measurePreserving_hausdorffMeasure 1
    simp only [Measure.restrict_univ, mul_one]
    exact (h.lintegral_comp hF).symm
  area := fun F hF => by
    simp only [Measure.restrict_univ, one_pow, mul_one]
    exact (conj_round.lintegral_comp hF).symm

/-- **The tests do not see a conjugation of the target.** -/
theorem val_conj (f : ST1.Sphere ≃ₜ ST1.Sphere) (q k : ℕ) : val (f.trans conjSphere) q k = val f q k := by
  refine sphereConj.extremalLength_eq exists_density_round exists_density_round ?_ ?_
  · intro γ hγ
    refine ⟨(⟨conjSphere, conjSphere.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ, ?_, fun t _ _ => ⟨mem_univ _, rfl⟩⟩
    change (tests q k).Accepts _
    have e : (⟨(f.trans conjSphere).symm, (f.trans conjSphere).symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp
        ((⟨conjSphere, conjSphere.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ) =
        (⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ := by
      ext t
      change f.symm (conjSphere.symm (conjSphere (γ t))) = f.symm (γ t)
      rw [conjSphere.symm_apply_apply]
    rw [e]; exact hγ
  · intro γ hγ
    refine ⟨(⟨conjSphere, conjSphere.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ, ?_, fun t _ _ => ⟨mem_univ _, ?_⟩⟩
    · change (tests q k).Accepts _
      have e : (⟨f.symm, f.symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp
          ((⟨conjSphere, conjSphere.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ) =
          (⟨(f.trans conjSphere).symm, (f.trans conjSphere).symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)).comp γ := by
        ext t
        change f.symm (conjSphere (γ t)) = f.symm (conjSphere.symm (γ t))
        exact congrArg f.symm ((Homeomorph.symm_apply_eq conjSphere).2 (P1383.conj_conj (γ t)).symm).symm
      rw [e]; exact hγ
    · exact (P1383.conj_conj _).symm

end CriticalFK.P1386
