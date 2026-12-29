import CriticalFK.P541Trans
import CriticalFK.P703Assemble

/-! P1383: complex conjugation of the target does not change the readings of a chart. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P1383
open CriticalFK.S15 CriticalFK.P30 CriticalFK.P541

def conjC : C(ℂ, ℂ) := ⟨fun z => conj z, Complex.continuous_conj⟩

/-- Conjugation of the plane as a chart with factor one. -/
def conjChart : ConfChart (volume : Measure ℂ) (volume : Measure ℂ) univ univ where
  g := fun z => conj z
  h := fun z => conj z
  lam := fun _ => 1
  hg := Complex.continuous_conj.measurable
  hh := Complex.continuous_conj.measurable
  hlam := measurable_const
  hS := MeasurableSet.univ
  hT := MeasurableSet.univ
  gmem := fun _ _ => mem_univ _
  hmem := fun _ _ => mem_univ _
  hgx := fun x _ => Complex.conj_conj x
  ghy := fun x _ => Complex.conj_conj x
  pos := fun _ _ => one_ne_zero
  fin := fun _ _ => ENNReal.one_ne_top
  len := fun F hF => by
    have h : MeasurePreserving (fun z : ℂ => conj z) (Measure.hausdorffMeasure 1) (Measure.hausdorffMeasure 1) :=
      Complex.conjLIE.toIsometryEquiv.measurePreserving_hausdorffMeasure 1
    simp only [Measure.restrict_univ, mul_one]
    exact (h.lintegral_comp hF).symm
  area := fun F hF => by
    have h : MeasurePreserving (fun z : ℂ => conj z) volume volume := Complex.conjLIE.measurePreserving
    simp only [Measure.restrict_univ, one_pow, mul_one]
    exact (h.lintegral_comp hF).symm

theorem EL_conj (Γ : Set (Curve ℂ)) :
    extremalLength volume ((fun γ : Curve ℂ => conjC.comp γ) '' Γ) = extremalLength volume Γ := by
  refine conjChart.extremalLength_eq exists_density_univ exists_density_univ ?_ ?_
  · intro γ hγ
    exact ⟨_, ⟨γ, hγ, rfl⟩, fun t _ _ => ⟨mem_univ _, rfl⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, fun t _ _ => ⟨mem_univ _, rfl⟩⟩

theorem conj_pt (z : ℂ) : P703.conjSphere (pt z) = pt (conj z) := rfl
theorem conj_pole : P703.conjSphere pole = pole := rfl
theorem conj_conj (p : ST2.Sphere) : P703.conjSphere (P703.conjSphere p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (Complex.conj_conj z)

theorem conj_frac (a b c d : ℂ) (p : ST2.Sphere) :
    P703.conjSphere (P10.frac a b c d (P703.conjSphere p)) = P10.frac (conj a) (conj b) (conj c) (conj d) p := by
  induction p using OnePoint.rec with
  | infty =>
    change P703.conjSphere (P10.frac a b c d pole) = P10.frac _ _ _ _ pole
    rw [P10.frac_pole, P10.frac_pole]
    by_cases h : c = 0
    · simp [h, conj_pole]
    · simp [h, conj_pt]
  | coe z =>
    change P703.conjSphere (P10.frac a b c d (pt (conj z))) = P10.frac _ _ _ _ (pt z)
    rw [P10.frac_pt, P10.frac_pt]
    have e : conj c * z + conj d = conj (c * conj z + d) := by simp
    rw [e]
    by_cases h : c * conj z + d = 0
    · simp [h, conj_pole]
    · have h' : conj (c * conj z + d) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 h
      rw [ite_eq_right h, ite_eq_right h', conj_pt]
      simp

/-- Conjugation on both sides keeps the Möbius maps. -/
theorem conj_mobius {N : ST2.Sphere ≃ₜ ST2.Sphere} (hN : ST2.IsMobius N) :
    ST2.IsMobius ((P703.conjSphere.trans N).trans P703.conjSphere) := by
  obtain ⟨a, b, c, d, hd, h⟩ := hN
  refine ⟨conj a, conj b, conj c, conj d, ?_, fun p => ?_⟩
  · have := (map_ne_zero (starRingEnd ℂ)).2 hd
    simpa using this
  · change P703.conjSphere (N (P703.conjSphere p)) = _
    rw [h]; exact conj_frac a b c d p

/-- **The readings do not see a conjugation of the target.** -/
theorem imageEL_conj (f : ST2.Sphere ≃ₜ ST2.Sphere) (U E F : Set ℂ) :
    S16.imageEL (f.trans P703.conjSphere) (crossingFamily (X := ST2.Sphere) (pt '' U) (pt '' E) (pt '' F)) =
      S16.imageEL f (crossingFamily (X := ST2.Sphere) (pt '' U) (pt '' E) (pt '' F)) := by
  obtain ⟨N, hN, hNp⟩ := exists_mobius_pole (f pole)
  have hne : ∀ z : ℂ, N.symm (f (pt z)) ≠ pole := fun z e => by
    rw [Homeomorph.symm_apply_eq, hNp] at e
    exact OnePoint.coe_ne_infty z (f.injective e)
  let k : C(ℂ, ℂ) := ⟨fun z => val (N.symm (f (pt z))), continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := val) (f := fun z : ℂ => N.symm (f (pt z))) (continuousAt_val (hne z))
      (N.symm.continuous.comp (f.continuous.comp isOpenEmbedding_pt.continuous)).continuousAt⟩
  have hk : ∀ z : ℂ, N (pt (k z)) = f (pt z) := fun z => by
    have : (pt (k z) : ST2.Sphere) = N.symm (f (pt z)) := pt_val (hne z)
    rw [this, Homeomorph.apply_symm_apply]
  have key : ∀ (g M : ST2.Sphere ≃ₜ ST2.Sphere) (k : C(ℂ, ℂ)), ST2.IsMobius M → (∀ z : ℂ, M (pt (k z)) = g (pt z)) →
      S16.imageEL g (crossingFamily (X := ST2.Sphere) (pt '' U) (pt '' E) (pt '' F)) =
        extremalLength volume ((fun γ : Curve ℂ => k.comp γ) '' crossingFamily U E F) := by
    intro g M k hM hg
    rw [← EL_mobius hM, crossing_lift, S16.imageEL, S16.mappedFamily, image_image, image_image]
    refine (P703.EL_metric _ _).trans (congrArg _ (image_congr fun γ _ => ContinuousMap.ext fun t => ?_))
    exact (hg _).symm
  rw [key f N k hN hk, key (f.trans P703.conjSphere) _ (conjC.comp k) (conj_mobius hN) fun z => ?_]
  · rw [← EL_conj ((fun γ : Curve ℂ => k.comp γ) '' _), image_image]; rfl
  · change P703.conjSphere (N (P703.conjSphere (pt (conj (k z))))) = P703.conjSphere (f (pt z))
    rw [conj_pt, Complex.conj_conj, hk]

end CriticalFK.P1383
