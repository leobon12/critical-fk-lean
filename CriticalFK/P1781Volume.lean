import CriticalFK.P1335Tree
import CriticalFK.P659Intensity
import CriticalFK.P494Finite
import CriticalFK.P660MixedLaw

/-! P1781: the sum over the number of edges removes the volume constraint. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1781
open S03

/-- The weight of a sphere with `n` edges. -/
def edgeWeight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (normalizedZ (n + 1) / (4 * (n + 1)))

/-- Codes with perimeters `k`, `l` and with disks in `S`. -/
def codes {k l : ℕ} (S : Set (Disk k × Disk l)) : Set P191.CutCode := Sigma.mk (k, l) '' (Prod.snd ⁻¹' S)

theorem intensity_codes (n : ℕ) {k l : ℕ} (S : Set (Disk k × Disk l)) :
    P191.fillingIntensity n (codes S) = if 0 < k + l then
      ENNReal.ofReal (ringPrefactor n k l) * independentDisks k l (S ∩ volumeConstraint n k l) else 0 := by
  rw [P191.fillingIntensity, Measure.sum_apply _ .of_discrete, tsum_eq_single (k, l)]
  · by_cases hp : 0 < k + l
    · rw [ite_eq_left hp, ite_eq_left (show 0 < (k, l).1 + (k, l).2 from hp), Measure.smul_apply, smul_eq_mul,
        Measure.map_apply .of_discrete .of_discrete]
      congr 1
      have he : Sigma.mk (k, l) ⁻¹' (codes S) = (Prod.snd ⁻¹' S : Set (RingWord k l × (Disk k × Disk l))) :=
        preimage_image_eq _ sigma_mk_injective
      rw [he, Measure.restrict_apply .of_discrete]
      have h2 : (Prod.snd ⁻¹' S ∩ {q | q.2 ∈ volumeConstraint n k l} : Set (RingWord k l × (Disk k × Disk l))) =
          univ ×ˢ (S ∩ volumeConstraint n k l) := by ext q; simp
      rw [h2, ringFillings]
      have := (P660.ring_law.2.2.2 k l).1
      have := (P660.ring_law.2.2.2 k l).2.1
      rw [Measure.prod_prod, measure_univ, one_mul]
    · rw [ite_eq_right hp, ite_eq_right (show ¬ 0 < (k, l).1 + (k, l).2 from hp)]; rfl
  · intro p hp
    split_ifs
    · rw [Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete]
      have he : Sigma.mk p ⁻¹' (codes S) = ∅ := by
        ext r
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨q, -, h⟩
        exact hp (congrArg Sigma.fst h).symm
      rw [he, measure_empty, smul_zero]
    · rfl

theorem weight_cancel (n : ℕ) {k l : ℕ} (h : 0 < k + l) :
    edgeWeight n * ENNReal.ofReal (ringPrefactor (n + 1) k l) =
      ENNReal.ofReal (ringKernel k l * f k * f l / (k + l : ℕ)) := by
  have hZ := P659.normalizedZ_pos (Nat.succ_pos n)
  rw [edgeWeight, ← ENNReal.ofReal_mul (div_nonneg hZ.le (by positivity))]
  congr 1
  have hk : ((k + l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hZ' := hZ.ne'
  change normalizedZ (n + 1) ≠ 0 at hZ'
  unfold ringPrefactor
  rw [Nat.cast_succ]
  field_simp

/-- **Summing over the number of edges.** The total volume is fixed on `S`, so exactly one number of edges is possible. -/
theorem sum_edges {k l : ℕ} (S : Set (Disk k × Disk l))
    (hS : ∀ q ∈ S, ∀ q' ∈ S, diskVolume q.1 + diskVolume q.2 = diskVolume q'.1 + diskVolume q'.2) :
    ∑' n : ℕ, edgeWeight n * P191.fillingIntensity (n + 1) (codes S) =
      ENNReal.ofReal (ringKernel k l * f k * f l / (k + l : ℕ)) * independentDisks k l S := by
  simp_rw [intensity_codes]
  by_cases h : 0 < k + l
  swap
  · have h0 : k + l = 0 := by omega
    simp [h0]
  simp only [h, ite_true, ← mul_assoc]
  simp_rw [weight_cancel _ h]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  obtain ⟨n, hn, hu⟩ := P659.unique_volume h q.1 q.2
  have key : ∀ m, ∀ q' ∈ S, (q' ∈ volumeConstraint (m + 1) k l ↔ q ∈ volumeConstraint (m + 1) k l) := by
    intro m q' hq'
    have h1 := hS q hq q' hq'
    change (_ : ℤ) = _ ↔ (_ : ℤ) = _
    have h2 : (diskVolume q.1 : ℤ) + diskVolume q.2 = diskVolume q'.1 + diskVolume q'.2 := by exact_mod_cast h1
    rw [h2]
  rw [tsum_eq_single n]
  · congr 1
    exact inter_eq_left.2 fun q' hq' => (key n q' hq').2 hn
  · intro m hm
    have : S ∩ volumeConstraint (m + 1) k l = ∅ :=
      eq_empty_of_forall_notMem fun q' hq' => hm (hu m ((key m q' hq'.1).1 hq'.2))
    rw [this, measure_empty]

theorem volume_law (l v : ℕ) : criticalDisk l {E | diskVolume E = v} = volumeLaw l {(v : ℤ)} := by
  rw [volumeLaw, Measure.map_apply .of_discrete (measurableSet_singleton _)]
  congr 1
  ext E
  simp

theorem kernel_symm (k l : ℕ) : ringKernel l k = ringKernel k l := by
  unfold ringKernel
  rw [Nat.add_comm l k, Nat.choose_symm_add]

theorem split_weight (k l : ℕ) : ENNReal.ofReal (ringKernel k l * f k * f l / (k + l : ℕ)) =
    ENNReal.ofReal (f k) * P1335.ringWeight k l := by
  unfold P1335.ringWeight
  rw [← ENNReal.ofReal_mul (P659.f_pos k).le]
  congr 1
  push_cast
  ring

/-- The front disk is the blue one. -/
theorem blue_mass {k : ℕ} (D : Disk k) (l v : ℕ) :
    ∑' n : ℕ, edgeWeight n * P191.fillingIntensity (n + 1) (codes ({D} ×ˢ {E : Disk l | diskVolume E = v})) =
      ENNReal.ofReal (f k) * criticalDisk k {D} * P1335.farMass k l {(v : ℤ)} := by
  rw [sum_edges, split_weight, independentDisks, Measure.prod_prod, volume_law, P1335.farMass]
  · ring
  · rintro ⟨a, b⟩ ⟨h1, h2⟩ ⟨a', b'⟩ ⟨h1', h2'⟩
    obtain rfl : a = D := h1
    obtain rfl : a' = a := h1'
    change diskVolume b = v at h2
    change diskVolume b' = v at h2'
    rw [h2, h2']

/-- The front disk is the red one. -/
theorem red_mass {k : ℕ} (D : Disk k) (l v : ℕ) :
    ∑' n : ℕ, edgeWeight n * P191.fillingIntensity (n + 1) (codes ({E : Disk l | diskVolume E = v} ×ˢ {D})) =
      ENNReal.ofReal (f k) * criticalDisk k {D} * P1335.farMass k l {(v : ℤ)} := by
  have e : ringKernel l k * f l * f k / (l + k : ℕ) = ringKernel k l * f k * f l / (k + l : ℕ) := by
    rw [kernel_symm, Nat.add_comm l k]; ring
  rw [sum_edges, e, split_weight, independentDisks, Measure.prod_prod, volume_law, P1335.farMass]
  · ring
  · rintro ⟨b, a⟩ ⟨h2, h1⟩ ⟨b', a'⟩ ⟨h2', h1'⟩
    obtain rfl : a = D := h1
    obtain rfl : a' = a := h1'
    change diskVolume b = v at h2
    change diskVolume b' = v at h2'
    rw [h2, h2']

end CriticalFK.P1781
