import CriticalFK.P553Assembly

/-! Balancing an affine origin by column reduction. Remote discrepancies may
be arbitrarily large; only the sum of absolute local discrepancies is bounded. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P553

theorem column_sum {d r B : ℕ} {dim : Fin B → ℕ}
    (p : S12.LocalProjection d r B dim) (δ : IntVec r) :
    (∑ a, δ a • p.column a) = p.C δ := by
  simp only [S12.LocalProjection.column, ← map_smul, ← map_sum]
  congr 1
  simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using (Finset.univ_sum_single δ)

theorem reduce_origin {d r B : ℕ} {dim : Fin B → ℕ}
    (p : S12.LocalProjection d r B dim) (b : Fin B) (R T : ℕ)
    (hc : ∀ a, (a ∉ p.localColumns b → p.column a b ∈ p.lattice b) ∧
      (a ∈ p.localColumns b → ∃ v ∈ intBox (dim b) R,
        p.column a b - v ∈ p.lattice b))
    (y : IntVec d) (δ : IntVec r)
    (hδ : ∑ a ∈ p.localColumns b, |δ a| ≤ (T : ℤ))
    (hy : p.M y b + p.C δ b + p.c b ∈ intBox (dim b) T) :
    ∃ y' : IntVec d, p.M y' b + p.c b ∈ intBox (dim b) (T + T * R) := by
  have hv : ∀ a, ∃ v : IntVec (dim b),
      (a ∉ p.localColumns b → v = 0) ∧ v ∈ intBox (dim b) R ∧
        p.column a b - v ∈ p.lattice b := by
    intro a
    by_cases ha : a ∈ p.localColumns b
    · obtain ⟨v, hv, hmem⟩ := (hc a).2 ha
      exact ⟨v, fun hn => (hn ha).elim, hv, hmem⟩
    · exact ⟨0, fun _ => rfl, by simp [intBox], by simpa using (hc a).1 ha⟩
  choose v hv₀ hv₁ hv₂ using hv
  have ht : ∀ a, ∃ t : IntVec d, p.M t b = p.column a b - v a := hv₂
  choose t ht using ht
  let s : IntVec (dim b) := ∑ a ∈ p.localColumns b, δ a • v a
  have hs : (∑ a, δ a • v a) = s := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp [hv₀ a ha]
  have he : p.M (y + ∑ a, δ a • t a) b + p.c b =
      (p.M y b + p.C δ b + p.c b) - s := by
    have ht' : p.M (∑ a, δ a • t a) b = p.C δ b - s := by
      calc
        p.M (∑ a, δ a • t a) b = ∑ a, δ a • (p.column a b - v a) := by
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, ht]
        _ = (∑ a, δ a • p.column a b) - s := by
          simp only [smul_sub, Finset.sum_sub_distrib, hs]
        _ = p.C δ b - s := by
          have := congrFun (column_sum p δ) b
          exact congrArg (fun x => x - s) (by
            simpa only [Finset.sum_apply, Pi.smul_apply] using this)
    rw [map_add, Pi.add_apply, ht']
    abel
  refine ⟨y + ∑ a, δ a • t a, ?_⟩
  rw [he]
  intro i
  apply abs_le.mp
  have hsi : |s i| ≤ (T : ℤ) * R := by
    calc
      |s i| = |∑ a ∈ p.localColumns b, δ a * v a i| := by
        simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ a ∈ p.localColumns b, |δ a * v a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ p.localColumns b, |δ a| * (R : ℤ) := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr (hv₁ a i)) (abs_nonneg _)
      _ = (∑ a ∈ p.localColumns b, |δ a|) * R := (Finset.sum_mul _ _ _).symm
      _ ≤ T * R := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
  have hsi' := abs_le.mp hsi
  have hyi := hy i
  change -(T : ℤ) ≤ p.M y b i + p.C δ b i + p.c b i ∧
    p.M y b i + p.C δ b i + p.c b i ≤ T at hyi
  change |p.M y b i + p.C δ b i + p.c b i - s i| ≤ _
  rw [Nat.cast_add, Nat.cast_mul]
  apply abs_le.mpr
  constructor <;> linarith

def identitySlots (d r : ℕ) : S12.WeightedSlotData d r d where
  first i := [(1,i)]
  discrepancy _ := []
  mandatory := ∅
  localSlots := ∅

theorem slots_of_bounded_origin {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) {B : ℕ} (buffers : S12.PrivateBuffers B ST1.Sphere)
    (β : ℕ → ℕ)
    (h : ∀ k, ∀ᵐ _z ∂I01.compiledChartLaw p buffers k, ∀ b,
      ∃ y, (I01.compiledProgram (I01.chartIndex k).1).compile.M y b +
        (I01.compiledProgram (I01.chartIndex k).1).compile.c b ∈
          intBox ((I01.chartIndex k).1.dim b)
            (β ((I01.compiledProgram (I01.chartIndex k).1).complexity b))) :
    ∃ A : I01.ChartAtoms Ω, S12.U7_12a (I01.chartProjections p buffers A) := by
  let A : I01.ChartAtoms Ω :=
    { I01.noAtoms Ω with
      slotCount := fun k _ _ => (I01.chartIndex k).1.key.schema.first.length
      slots := fun k _ _ _ => identitySlots _ _ }
  refine ⟨A, β, fun k => ?_⟩
  filter_upwards [h k] with z hz
  intro b
  obtain ⟨y, hy⟩ := hz b
  refine .of_forall fun n => ⟨y, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (Finset.notMem_empty i hi).elim
  · ext i
    rfl
  · change 0 ≤ _
    exact Nat.zero_le _
  · have hid : (identitySlots _ (I01.chartIndex k).1.key.schema.chunks).Y y = y := by
      funext i
      simp [identitySlots, S12.WeightedSlotData.Y, S12.weightedCount]
    change (I01.compiledProgram (I01.chartIndex k).1).compile.M
      ((identitySlots _ (I01.chartIndex k).1.key.schema.chunks).Y y) b + _ ∈ _
    rw [hid]
    exact hy

#print axioms reduce_origin
#print axioms slots_of_bounded_origin

end CriticalFK.P553
