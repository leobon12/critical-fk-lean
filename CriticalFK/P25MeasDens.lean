import CriticalFK.P25Dens
import CriticalFK.P25Germ
import CriticalFK.P25Gauss
import CriticalFK.P25CellCmp

/-! P25: joint measurability of the bump quantities in the sample and the point; the conditional
Gaussian law of one bump. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open LQGMetric (DistOn TestOn measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P25
open Disc
universe u

section Joint
variable {Ω : Type u} [MeasurableSpace Ω] {A : Ω → Set ℂ}

theorem bumpTestH_apply {δ : ℝ} (hδ : 0 < δ) (y w : ℂ) :
    bumpTestH δ hδ y w = if δ < y.im then bumpFun y δ w else 0 := by
  split_ifs with h
  · rw [coe_bumpTestH_of_lt hδ h]
  · have : ¬ closedBall y δ ⊆ (upperHalfPlaneOpens : Set ℂ) := fun hc =>
      h ((closedBall_subset_upper_iff hδ.le).1 hc)
    simp only [bumpTestH, this, dite_false]; rfl

theorem measurable_bump {δ : ℝ} (hδ : 0 < δ) (w : ℂ) :
    Measurable fun p : Ω × ℂ => bumpTestH δ hδ p.2 w := by
  simp_rw [bumpTestH_apply]
  refine Measurable.ite (measurableSet_lt measurable_const
    (Complex.measurable_im.comp measurable_snd)) ?_ measurable_const
  have : Continuous fun y : ℂ => bumpFun y δ w :=
    (LQGMetric.GM.contDiff_radProf 1).continuous.comp (by fun_prop)
  exact this.measurable.comp measurable_snd

/-- The covariance of the complement at two moving bumps. -/
def covJ (δ : ℝ) (hδ : 0 < δ) (S : Set ℂ) (z y : ℂ) : ℝ :=
  zeroGFFTestCov (H \ S) (bumpTestH δ hδ z) (bumpTestH δ hδ y)

theorem measurable_covJ (hA : Measurable[_, hittingSigma] A) (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω))
    {δ : ℝ} (hδ : 0 < δ) {Z : Ω × ℂ → ℂ} (hZ : ∀ w, Measurable fun p => bumpTestH δ hδ (Z p) w) :
    Measurable fun p : Ω × ℂ => covJ δ hδ (A p.1) (Z p) p.2 :=
  LocalExt.measurable_zeroGFFTestCov_compl_random (Ω := Ω × ℂ) (A := fun p => A p.1)
    (hA.comp measurable_fst) (fun p => hAc p.1) hZ (measurable_bump hδ)

theorem covJ_eq {δ : ℝ} (hδ : 0 < δ) (S : Set ℂ) {z y : ℂ} (hz : δ < z.im) (hy : δ < y.im) :
    covJ δ hδ S z y = zeroGFFTestCov (H \ S) (bumpFun z δ) (bumpFun y δ) := by
  rw [covJ, coe_bumpTestH_of_lt hδ hz, coe_bumpTestH_of_lt hδ hy]

/-- The comparison of the radii at one point. -/
def rd (δ : ℝ) (hδ : 0 < δ) (S S' : Set ℂ) (y : ℂ) : ℝ :=
  (covJ δ hδ S y y - covJ δ hδ S' y y) / (δ ^ 2 * bumpMass) ^ 2

theorem measurable_rd {C : Ω → Set ℂ} (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCc : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : Ω × ℂ => rd δ hδ (A p.1) (C p.1) p.2 :=
  ((measurable_covJ hA hAc hδ (measurable_bump hδ)).sub
    (measurable_covJ hC hCc hδ (measurable_bump hδ))).div_const _

theorem measurableSet_Fr' (hA : Measurable[_, hittingSigma] A) (hAc : ∀ ω, A ω ⊆ H) (δ : ℝ) :
    MeasurableSet {p : Ω × ℂ | Fr δ (A p.1) p.2} := by
  have := measurableSet_Fr hA δ
  simpa only [inter_eq_left.2 (hAc _)] using this

theorem measurable_densA (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) {δ : ℝ} (hδ : 0 < δ) (ρ : ℝ) (z : ℂ) :
    Measurable fun p : Ω × ℂ => densA δ ρ (A p.1) z p.2 := by
  classical
  set m := (δ ^ 2 * bumpMass) ^ 2 with hm
  have h1 : MeasurableSet {p : Ω × ℂ | Fr (2 * δ) (A p.1) p.2} :=
    measurableSet_Fr' hA (fun ω => (hAc ω).1) _
  have h0 : MeasurableSet {p : Ω × ℂ | Fr (2 * δ) (A p.1) z} :=
    h1.preimage (f := fun p : Ω × ℂ => (p.1, z)) (measurable_fst.prodMk measurable_const)
  have c1 : Measurable fun p : Ω × ℂ => covJ δ hδ (A p.1) z p.2 :=
    measurable_covJ hA hAc hδ (Z := fun _ => z) fun w => measurable_const
  have c2 : Measurable fun p : Ω × ℂ => covJ δ hδ (A p.1) p.2 p.2 :=
    measurable_covJ hA hAc hδ (measurable_bump hδ)
  have c3 : Measurable fun p : Ω × ℂ => covJ δ hδ (∅ : Set ℂ) p.2 p.2 :=
    measurable_covJ (A := fun _ : Ω => (∅ : Set ℂ)) (@measurable_const _ _ hittingSigma _ _)
      (fun _ => ⟨empty_subset _, by rw [sdiff_empty]; exact QuantumZipper.isOpen_H⟩) hδ
      (measurable_bump hδ)
  have hE : MeasurableSet {p : Ω × ℂ | Fr (2 * δ) (A p.1) z ∧ Fr (2 * δ) (A p.1) p.2 ∧
      Real.exp (-(covJ δ hδ (A p.1) z p.2 / m)) < ρ} :=
    h0.inter (h1.inter (measurableSet_lt (Real.measurable_exp.comp (c1.div_const _).neg)
      measurable_const))
  have hF : Measurable fun p : Ω × ℂ =>
      ENNReal.ofReal ((1 - Real.exp (-(2 * (covJ δ hδ (A p.1) z p.2 / m)))) *
      Real.exp (2 * ((covJ δ hδ (∅ : Set ℂ) p.2 p.2 - covJ δ hδ (A p.1) p.2 p.2) / m)) /
        (2 * p.2.im) ^ 2) := by
    refine ENNReal.measurable_ofReal.comp (((measurable_const.sub (Real.measurable_exp.comp
      ((c1.div_const _).const_mul 2).neg)).mul (Real.measurable_exp.comp
      (((c3.sub c2).div_const _).const_mul 2))).div
      (((Complex.measurable_im.comp measurable_snd).const_mul 2).pow_const 2))
  have hG := @Measurable.ite (Ω × ℂ) ℝ≥0∞ _ (fun _ => 0) _ _ (fun p : Ω × ℂ =>
      Fr (2 * δ) (A p.1) z ∧ Fr (2 * δ) (A p.1) p.2 ∧
      Real.exp (-(covJ δ hδ (A p.1) z p.2 / m)) < ρ) (fun _ => Classical.propDecidable _) hE hF
      measurable_const
  refine (congrArg Measurable (funext fun p => ?_)).mpr hG
  by_cases a1 : Fr (2 * δ) (A p.1) z
  swap
  · rw [densA, if_neg fun h => a1 h.1, if_neg fun h => a1 h.1]
  by_cases a2 : Fr (2 * δ) (A p.1) p.2
  swap
  · rw [densA, if_neg fun h => a2 h.2.1, if_neg fun h => a2 h.2.1]
  have i1 : δ < z.im := by have := a1.1; linarith
  have i2 : δ < p.2.im := by have := a2.1; linarith
  simp only [densA, gr, rcov, covJ_eq hδ _ i1 i2, covJ_eq hδ _ i2 i2, sdiff_empty, ← hm]

end Joint

section Law
variable {Ω : Type u} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h g : Ω → DistOn upperHalfPlaneOpens} {A : Ω → Set ℂ}

omit [IsProbabilityMeasure P] in
/-- One bump, divided by its mass, given the record. -/
theorem condGauss_bump (hle : 𝒢 ≤ mΩ) (hA : Measurable[𝒢, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hg : Measurable[𝒢] g)
    (hc : IsCondZeroBoundaryGFF P 𝒢 (fun ω => H \ A ω) fun ω => h ω - g ω)
    {δ : ℝ} (hδ : 0 < δ) (y : ℂ) :
    CondGauss 𝒢 P (fun ω => h ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass))
      (fun ω => g ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass))
      (fun ω => covJ δ hδ (A ω) y y / (δ ^ 2 * bumpMass) ^ 2) := by
  have hcov : Measurable[𝒢] fun ω => covJ δ hδ (A ω) y y :=
    @LocalExt.measurable_zeroGFFTestCov_compl_random Ω 𝒢 A hA hAc (fun _ => bumpTestH δ hδ y)
      (fun _ => bumpTestH δ hδ y) (fun _ => measurable_const) fun _ => measurable_const
  refine ⟨hle, ((measurable_distOn_apply _).comp hg).div_const _, hcov.div_const _,
    fun ω => div_nonneg (zeroGFFTestCov_self_nonneg (hAc ω).2 sdiff_subset _)
      (sq_nonneg _), fun t => ?_⟩
  have hopen : ∀ᵐ ω ∂P, IsOpen (H \ A ω) ∧ H \ A ω ⊆ H :=
    Eventually.of_forall fun ω => ⟨(hAc ω).2, sdiff_subset⟩
  have := condCharFun_of_isCondZeroBoundaryGFF hc hopen (bumpTestH δ hδ y)
    (V := fun ω => covJ δ hδ (A ω) y y) (Eventually.of_forall fun ω => rfl) (t / (δ ^ 2 * bumpMass))
  have hm : δ ^ 2 * bumpMass ≠ 0 := by have := bumpMass_pos; positivity
  have e1 : (fun ω => Complex.exp (Complex.I * ((t * (h ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass) -
      g ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass)) : ℝ) : ℂ))) = fun ω => Complex.exp (Complex.I *
      ((t / (δ ^ 2 * bumpMass) * (h ω (bumpTestH δ hδ y) - g ω (bumpTestH δ hδ y)) : ℝ) : ℂ)) := by
    funext ω; congr 3; field_simp
  rw [e1]
  refine this.trans (Eventually.of_forall fun ω => ?_)
  simp only
  congr 3; field_simp

end Law
end CriticalFK.P25
