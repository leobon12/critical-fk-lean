import CriticalFK.P285List
import MoT.S04J0A
import LQGMetric.Prob.PolishContinuousMap

/-! P285, 7: images of explicit Poisson sequences, and the smallest mark of a Poisson process on `(0,1] × (0,∞)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk04
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285

instance polishPar : PolishSpace C(Par, ℝ) := LQGMetric.polishSpace_continuousMap _ _

/-- The image of a list. -/
def im {X Y : Type} (φ : X → Y) (r : ℕ → Option X) : ℕ → Option Y := fun m => (r m).map φ

theorem measurable_im {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {φ : X → Y} (h : Measurable φ) :
    Measurable (im φ) := measurable_pi_iff.2 fun m => (measurable_option_map h).comp (measurable_pi_apply m)

theorem pointMeasure_im {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {φ : X → Y} (h : Measurable φ)
    (r : ℕ → Option X) : pointMeasure (im φ r) = (pointMeasure r).map φ := by
  ext A hA
  rw [Measure.map_apply h hA, S04J0.pointMeasure_apply _ hA, S04J0.pointMeasure_apply _ (h hA)]
  refine tsum_congr fun m => ?_
  unfold im
  cases r m <;> rfl

/-- **Two Poisson sequences with the same image of the intensity** have the same integrals of functions which do not see
the enumeration. -/
theorem integral_im {X X' Y : Type} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Inhabited X] [Inhabited X'] [Inhabited Y] {μ : Measure X} {μ' : Measure X'} [SigmaFinite μ] [SigmaFinite μ']
    {φ : X → Y} {φ' : X' → Y} (h : Measurable φ) (h' : Measurable φ') (e : μ.map φ = μ'.map φ') (hs : SigmaFinite (μ'.map φ'))
    {Q : (ℕ → Option Y) → ℝ} (hQ : Measurable Q) (hi : ∀ r s, SamePoints r s → Q r = Q s) :
    ∫ r, Q (im φ r) ∂poissonSeq μ = ∫ r, Q (im φ' r) ∂poissonSeq μ' := by
  have key : ∀ (X : Type) (_ : MeasurableSpace X) (_ : Inhabited X) (μ : Measure X) (_ : SigmaFinite μ) (φ : X → Y)
      (_ : Measurable φ) (ρ : Measure Y) (_ : SigmaFinite ρ) (_ : μ.map φ = ρ),
      ∫ r, Q (im φ r) ∂poissonSeq μ = ∫ x, x ∂(poissonSeq ρ).map Q := by
    intro X _ _ μ _ φ h ρ _ hρ
    have hN : Lev.IsPoisson (fun r => pointMeasure (im φ r)) ρ (poissonSeq μ) := by
      simp only [pointMeasure_im h]
      rw [← hρ]
      exact POIA.isPoisson_map (S04J0.isPoisson_poissonSeq μ) h
    have hl := S04J1.law_of_samePoints (measurable_im h).aemeasurable hN hQ hi
    rw [← hl.2]
    exact (integral_map (φ := fun r => Q (im φ r)) (f := fun x : ℝ => x) (hQ.comp (measurable_im h)).aemeasurable
      measurable_id.aestronglyMeasurable).symm
  rw [key X _ _ μ inferInstance φ h _ hs e, key X' _ _ μ' inferInstance φ' h' _ hs rfl]

/-! ## The driving process -/

variable {Ω : Type} [MeasurableSpace Ω] [Inhabited Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- `du dv P(dω)` on `u, v > 0`. -/
def lam : Measure (ℝ × Ω) := (volume.restrict (Ioi 0)).prod P
def drv : Measure (ℝ × (ℝ × Ω)) := (volume.restrict (Ioi 0)).prod (lam P)
instance : SigmaFinite (lam P) := by unfold lam; infer_instance
instance : SigmaFinite (drv P) := by unfold drv; infer_instance

theorem label_one : volume.restrict (Ioi (0 : ℝ)) (Iic 1) = 1 := by
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc]; simp

/-- Campbell's formula for the points with label at most 1. -/
theorem campbell_gen {Z : Type} [MeasurableSpace Z] [Inhabited Z] (ν : Measure Z) [SigmaFinite ν] {F : Z → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ r, ∑' m, (r m).elim 0 (fun p : ℝ × Z => if p.1 ≤ 1 then F p.2 else 0)
      ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν) = ∫⁻ z, F z ∂ν := by
  have hG : Measurable fun p : ℝ × Z => if p.1 ≤ 1 then F p.2 else 0 :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const) (hF.comp measurable_snd) measurable_const
  have h1 := POIA.lintegral_lintegral (S04J0.isPoisson_poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)) hG
  simp only [S04J0.lintegral_pointMeasure _ hG] at h1
  rw [h1, lintegral_prod _ hG.aemeasurable]
  have h2 : ∀ u : ℝ, ∫⁻ z, (if u ≤ 1 then F z else 0) ∂ν = (Iic (1 : ℝ)).indicator (fun _ => ∫⁻ z, F z ∂ν) u := by
    intro u; by_cases hu : u ≤ 1 <;> simp [hu]
  simp only [h2]
  rw [lintegral_indicator_const measurableSet_Iic, label_one, mul_one]

theorem campbell_one {F : ℝ × Ω → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, ∑' m, (r m).elim 0 (fun p : ℝ × (ℝ × Ω) => if p.1 ≤ 1 then F p.2 else 0) ∂poissonSeq (drv P) = ∫⁻ z, F z ∂lam P :=
  campbell_gen (lam P) hF

/-- There are points with label at most 1 if the intensity is infinite. -/
theorem active_gen {Z : Type} [MeasurableSpace Z] [Inhabited Z] (ν : Measure Z) [SigmaFinite ν] (h : ν univ = ⊤) :
    ∀ᵐ r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν), ∃ m q, r m = some q ∧ q.1 ≤ 1 := by
  have hA : MeasurableSet (Iic (1 : ℝ) ×ˢ (univ : Set Z)) := measurableSet_Iic.prod MeasurableSet.univ
  have h := S04J0.ae_exists_point ((volume.restrict (Ioi (0 : ℝ))).prod ν) hA (by
    rw [Measure.prod_prod, label_one, one_mul, h])
  filter_upwards [h] with r ⟨m, q, h1, h2⟩ using ⟨m, q, h1, h2.1⟩

/-- Measurable sums over the points with label at most 1. -/
theorem measurable_sum1 {Z : Type} [MeasurableSpace Z] {F : Z → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun r : ℕ → Option (ℝ × Z) => ∑' m, (r m).elim 0 (fun p : ℝ × Z => if p.1 ≤ 1 then F p.2 else 0) :=
  Measurable.tsum fun m => (S04J0.measurable_elim 0 (f := fun p : ℝ × Z => if p.1 ≤ 1 then F p.2 else 0)
    (Measurable.ite (measurableSet_le measurable_fst measurable_const) (hF.comp measurable_snd) measurable_const)).comp
      (measurable_pi_apply m)

/-- Smallest mark of the points with label at most 1. -/
def low (r : ℕ → Option (ℝ × (ℝ × Ω))) : ℝ≥0∞ :=
  ⨅ m, (r m).elim ⊤ fun p => if p.1 ≤ 1 then ENNReal.ofReal p.2.1 else ⊤

theorem measurable_low : Measurable (low (Ω := Ω)) := by
  refine Measurable.iInf fun m => ?_
  exact (S04J0.measurable_elim ⊤ (f := fun p : ℝ × (ℝ × Ω) => if p.1 ≤ 1 then ENNReal.ofReal p.2.1 else ⊤)
    (Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_snd.fst.ennreal_ofReal
      measurable_const)).comp (measurable_pi_apply m)

theorem low_tail (j : ℕ) : poissonSeq (drv P) {r | (j : ℝ≥0∞) ≤ low r} ≤ ENNReal.ofReal (Real.exp (-j)) := by
  rcases j.eq_zero_or_pos with rfl | hj
  · simp only [Nat.cast_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]; exact prob_le_one
  set A : Set (ℝ × (ℝ × Ω)) := Iic 1 ×ˢ (Iio (j : ℝ) ×ˢ univ)
  have hA : MeasurableSet A := measurableSet_Iic.prod (measurableSet_Iio.prod MeasurableSet.univ)
  have hv : drv P A = ENNReal.ofReal j := by
    rw [drv, Measure.prod_prod, lam, Measure.prod_prod, label_one, measure_univ, one_mul, mul_one,
      Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  have h1 := POIA.void (S04J0.isPoisson_poissonSeq (drv P)) hA
  rw [hv, POIA.nexp_ofReal (Nat.cast_nonneg j)] at h1
  rw [← h1]
  refine measure_mono fun r hr => (S04J0.pointMeasure_eq_zero hA).2 fun m p hp hpA => ?_
  have h2 : (j : ℝ≥0∞) ≤ (r m).elim ⊤ fun p => if p.1 ≤ 1 then ENNReal.ofReal p.2.1 else ⊤ := le_trans hr (iInf_le _ m)
  rw [hp] at h2
  simp only [Option.elim_some, show p.1 ≤ 1 from hpA.1, ite_true] at h2
  rw [← ENNReal.ofReal_natCast] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff' ).1 h2
  have h4 : p.2.1 < j := hpA.2.1
  have h5 : (0 : ℝ) < j := by exact_mod_cast hj
  rcases h3 with h | h <;> linarith

theorem low_int : ∫⁻ r, low r ∂poissonSeq (drv P) ≠ ⊤ := by
  have h1 : ∀ x : ℝ≥0∞, x ≤ ∑' j : ℕ, if (j : ℝ≥0∞) ≤ x then 1 else 0 := by
    intro x
    refine ENNReal.le_of_forall_nnreal_lt fun a ha => ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊a⌋₊ := ⟨_, rfl⟩
    have h2 : (a : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
      have := (Nat.lt_floor_add_one a).le
      rw [hn]; exact_mod_cast this
    have h3 : ∀ j ∈ Finset.range (n + 1), (if (j : ℝ≥0∞) ≤ x then 1 else 0 : ℝ≥0∞) = 1 := by
      intro j hj
      refine if_pos (le_trans ?_ ha.le)
      have h4 : j ≤ ⌊a⌋₊ := hn ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h5 : (j : ℝ≥0) ≤ a := (Nat.cast_le.2 h4).trans (Nat.floor_le zero_le)
      exact_mod_cast h5
    refine h2.trans (le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (Finset.range (n + 1))))
    rw [Finset.sum_congr rfl h3]; simp
  have h2 : ∫⁻ r, low r ∂poissonSeq (drv P) ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (-j)) := by
    have hm : ∀ j : ℕ, MeasurableSet {r : ℕ → Option (ℝ × (ℝ × Ω)) | (j : ℝ≥0∞) ≤ low r} := fun j =>
      measurableSet_le measurable_const measurable_low
    refine (lintegral_mono fun r => h1 (low r)).trans ?_
    have h3 : ∀ j : ℕ, Measurable fun r : ℕ → Option (ℝ × (ℝ × Ω)) => (if (j : ℝ≥0∞) ≤ low r then 1 else 0 : ℝ≥0∞) := fun j =>
      Measurable.ite (hm j) measurable_const measurable_const
    rw [lintegral_tsum fun j => (h3 j).aemeasurable]
    refine ENNReal.tsum_le_tsum fun j => ?_
    have e : (fun r : ℕ → Option (ℝ × (ℝ × Ω)) => (if (j : ℝ≥0∞) ≤ low r then 1 else 0 : ℝ≥0∞)) =
        {r | (j : ℝ≥0∞) ≤ low r}.indicator 1 := by
      funext r; by_cases h : (j : ℝ≥0∞) ≤ low r <;> simp [h]
    rw [e, lintegral_indicator_one (hm j)]
    exact low_tail P j
  refine ne_top_of_le_ne_top ?_ h2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (Real.summable_exp_neg_nat)]
  exact ENNReal.ofReal_ne_top

end CriticalFK.P285
