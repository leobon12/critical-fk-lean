import CriticalFK.S03StatementsFresh
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! U3.fresh: product law of the fillings on a skeleton fibre. No hypothesis is
needed: positivity and finiteness of all partition sums follow from the fibre
having positive and finite mass. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P74
open CriticalFK.S03

/-- The unnormalized disk measure. -/
def rawDisk (p : ℕ) (x : ℝ) : Measure (Disk p) :=
  Measure.sum (fun D => diskWeight x D • Measure.dirac D)

lemma diskWeight_ne_top {p : ℕ} (x : ℝ) (D : Disk p) : diskWeight x D ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.pow_ne_top (by simp))

lemma rawDisk_singleton (p : ℕ) (x : ℝ) (D : Disk p) :
    rawDisk p x {D} = diskWeight x D := by
  rw [rawDisk, Measure.sum_apply _ (measurableSet_singleton D), tsum_eq_single D]
  · simp
  · intro E hE
    simp [hE]

lemma rawDisk_univ (p : ℕ) (x : ℝ) : rawDisk p x univ = diskPartition p x := by
  rw [rawDisk, Measure.sum_apply _ MeasurableSet.univ]
  simp [diskPartition]

instance rawDisk_sigmaFinite (p : ℕ) (x : ℝ) : SigmaFinite (rawDisk p x) := by
  have h : rawDisk p x = Measure.count.withDensity (diskWeight x) := by
    apply Measure.ext_of_singleton
    intro D
    rw [rawDisk_singleton, withDensity_apply _ (measurableSet_singleton D)]
    simp
  rw [h]
  exact SigmaFinite.withDensity_of_ne_top (.of_forall (diskWeight_ne_top x))

lemma boltzmann_eq (p : ℕ) (x : ℝ) :
    boltzmannDisk p x = (diskPartition p x)⁻¹ • rawDisk p x := rfl

theorem fresh_product {S : Type} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {j : S → ℕ} {p : ∀ s, Fin (j s) → ℕ} {x : ℝ}
    (μ : Measure (Σ s, Fillings (p s))) (C : S → ℝ≥0∞) [IsProbabilityMeasure μ]
    (hμ : ∀ s D, μ {⟨s,D⟩} = C s * ∏ i, diskWeight x (D i))
    (s : S) (hs : 0 < μ {q | q.1 = s}) :
    skeletonConditional μ s = fillingLaw (p s) x := by
  have hall : ∀ t : Set (Σ s, Fillings (p s)), MeasurableSet t := fun t =>
    MeasurableSpace.measurableSet_iInf.mpr fun a => by
      change MeasurableSet (Sigma.mk a ⁻¹' t)
      exact (Set.to_countable _).measurableSet
  have happ : ∀ t : Set (Fillings (p s)), MeasurableSet t →
      μ.comap (Sigma.mk s) t = μ (Sigma.mk (β := fun s => Fillings (p s)) s '' t) :=
    fun t ht => Measure.comap_apply (Sigma.mk (β := fun s => Fillings (p s)) s)
      sigma_mk_injective (fun _ _ => hall _) μ ht
  have hco : μ.comap (Sigma.mk s) = C s • Measure.pi (fun i => rawDisk (p s i) x) := by
    apply Measure.ext_of_singleton
    intro D
    rw [happ _ (measurableSet_singleton D),
      image_singleton, hμ, Measure.smul_apply, Measure.pi_singleton]
    simp [rawDisk_singleton]
  have hfib : μ {q | q.1 = s} = C s * ∏ i, diskPartition (p s i) x := by
    have : μ.comap (Sigma.mk s) univ =
        (C s • Measure.pi (fun i => rawDisk (p s i) x)) univ := by rw [hco]
    rw [happ _ MeasurableSet.univ] at this
    have hset : {q : Σ s, Fillings (p s) | q.1 = s} = Sigma.mk s '' univ := by
      ext ⟨a, D⟩
      constructor
      · rintro rfl; exact ⟨D, mem_univ _, rfl⟩
      · rintro ⟨E, -, h⟩; exact (congrArg Sigma.fst h).symm
    rw [hset, this, Measure.smul_apply, Measure.pi_univ]
    simp [rawDisk_univ]
  have hne : μ {q | q.1 = s} ≠ ⊤ := measure_ne_top _ _
  have hC0 : C s ≠ 0 := by
    intro h; rw [hfib, h, zero_mul] at hs; exact hs.false
  have hP0 : (∏ i, diskPartition (p s i) x) ≠ 0 := by
    intro h; rw [hfib, h, mul_zero] at hs; exact hs.false
  have hCt : C s ≠ ⊤ := by
    intro h; rw [hfib, h, ENNReal.top_mul hP0] at hne; exact hne rfl
  have hZ0 : ∀ i, diskPartition (p s i) x ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp hP0) i (Finset.mem_univ i)
  have hfin : ∀ i, IsFiniteMeasure (boltzmannDisk (p s i) x) := fun i => ⟨by
    rw [boltzmann_eq, Measure.smul_apply, rawDisk_univ, smul_eq_mul]
    exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top⟩
  apply Measure.ext_of_singleton
  intro D
  rw [skeletonConditional, hco, hfib, fillingLaw, Measure.pi_singleton]
  simp only [boltzmann_eq, Measure.smul_apply, smul_eq_mul, Measure.pi_singleton,
    rawDisk_singleton]
  rw [Finset.prod_mul_distrib, ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt),
    ENNReal.prod_inv_distrib (fun i _ k _ _ => Or.inl (hZ0 i))]
  calc _ = ((C s)⁻¹ * C s) * ((∏ i, (diskPartition (p s i) x)⁻¹) *
        ∏ i, diskWeight x (D i)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hC0 hCt, one_mul]

/-- U3.fresh holds without any hypothesis. -/
theorem U3_fresh_of : CriticalFK.S03.U3_fresh := by
  intro S _
  let _ : MeasurableSpace S := ⊤
  intro j p x _ _ μ C hprob hμ s hs
  have h := fresh_product μ C hμ s hs
  refine ⟨h, fun N _ => ?_⟩
  simp only [h]
  rfl

end CriticalFK.P74
#print axioms CriticalFK.P74.U3_fresh_of
