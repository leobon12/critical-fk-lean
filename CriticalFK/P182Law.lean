import CriticalFK.P182Equiv
import CriticalFK.P71Disks
import CriticalFK.P70Units
import CriticalFK.S09StatementsBoundary

/-! The law of the two pieces of a cut critical disk: U5.12a and the exterior
selection. Only the exact recursion E3.3 is used. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P182
open S03 S09

/-- Positive finite partition functions at the critical fugacity. -/
def CriticalFinite : Prop := ∀ p, diskPartition p X ≠ 0 ∧ diskPartition p X ≠ ⊤

theorem X_pos : 0 < X := by unfold X; positivity
theorem ofReal_X_ne : ENNReal.ofReal X ≠ 0 := (ENNReal.ofReal_pos.mpr X_pos).ne'

theorem gasket_term_le (j l : ℕ) :
    ENNReal.ofReal X ^ (j + 1 + l) * diskPartition l X ≤ gasketWeight (j + 1) X := by
  rw [gasketWeight, if_neg (Nat.succ_ne_zero j)]
  have h1 : (1 : ℝ≥0∞) ≤ (Nat.choose (j + 1 + l - 1) l : ℝ≥0∞) := by
    exact_mod_cast Nat.choose_pos (by omega : l ≤ j + 1 + l - 1)
  calc ENNReal.ofReal X ^ (j + 1 + l) * diskPartition l X
      ≤ (Nat.choose (j + 1 + l - 1) l : ℝ≥0∞) * ENNReal.ofReal X ^ (j + 1 + l) * diskPartition l X := by
        gcongr; exact le_mul_of_one_le_left zero_le h1
    _ ≤ ∑' l : ℕ, (Nat.choose (j + 1 + l - 1) l : ℝ≥0∞) * ENNReal.ofReal X ^ (j + 1 + l) *
          diskPartition l X := ENNReal.le_tsum (f := fun l : ℕ =>
            (Nat.choose (j + 1 + l - 1) l : ℝ≥0∞) * ENNReal.ofReal X ^ (j + 1 + l) *
              diskPartition l X) l
    _ ≤ _ := le_mul_of_one_le_left zero_le (by norm_num)

/-- The recursion at perimeter two excludes infinite partition functions. -/
theorem criticalFinite_of (h : S03.E3_3) : CriticalFinite := by
  have hstep : ∀ p, gasketWeight 1 X * diskPartition p X ≤ diskPartition (p + 1) X := by
    intro p
    rw [h.1 (p + 1) (by omega) X X_pos.le]
    exact (ENNReal.le_tsum (f := fun j : ℕ => gasketWeight (j + 1) X * diskPartition (p + 1 + j - 1) X) 0).trans
      le_add_self
  have hg : gasketWeight 1 X ≠ 0 := by
    have := gasket_term_le 0 0
    rw [P71.partition_zero, mul_one] at this
    exact fun h0 => pow_ne_zero _ ofReal_X_ne (le_antisymm (this.trans h0.le) zero_le)
  have hpos : ∀ p, diskPartition p X ≠ 0 := by
    intro p
    induction p with
    | zero => rw [P71.partition_zero]; exact one_ne_zero
    | succ p ih => exact fun h0 => mul_ne_zero hg ih (le_antisymm ((hstep p).trans h0.le) zero_le)
  refine fun p => ⟨hpos p, fun htop => ?_⟩
  have hgt : ∀ j, gasketWeight (j + 1) X = ⊤ := by
    intro j
    have := gasket_term_le j p
    rwa [htop, ENNReal.mul_top (pow_ne_zero _ ofReal_X_ne), top_le_iff] at this
  have h2 : F 2 X = 0 := by
    have := hstep 1
    rw [hgt 0, ENNReal.top_mul (hpos 1), top_le_iff] at this
    rw [F, this, ENNReal.toReal_top]
  have h3 := h.2 2 (by omega) X X_pos.le le_rfl
  simp only [g, hgt, ENNReal.toReal_top, zero_mul, tsum_zero, add_zero] at h3
  rw [h2] at h3
  simp [F, P71.partition_zero] at h3

section
variable (H : CriticalFinite)
include H

theorem F_pos (p : ℕ) : 0 < F p X := ENNReal.toReal_pos (H p).1 (H p).2
theorem f_pos (p : ℕ) : 0 < f p := by
  have h8 : 0 < cStar := P70.units_constants.2.1
  exact mul_pos (zpow_pos h8 _) (F_pos H p)

theorem criticalDisk_prob (p : ℕ) : IsProbabilityMeasure (criticalDisk p) :=
  ⟨by rw [criticalDisk, P71.boltzmann_univ, ENNReal.inv_mul_cancel (H p).1 (H p).2]⟩

theorem ratio_eq {p d : ℕ} (hdp : d ≤ p) :
    f d * f (p - d) / f p = F d X * F (p - d) X / F p X := by
  have h8 : cStar ≠ 0 := P70.units_constants.2.1.ne'
  have h : cStar ^ (-(p : ℤ)) = cStar ^ (-(d : ℤ)) * cStar ^ (-((p - d : ℕ) : ℤ)) := by
    rw [← zpow_add₀ h8]; congr 1; omega
  have hp := (F_pos H p).ne'
  have h1 := zpow_ne_zero (-(d : ℤ)) h8
  have h2 := zpow_ne_zero (-((p - d : ℕ) : ℤ)) h8
  unfold f
  rw [h]
  field_simp

theorem ratio_ofReal {p d : ℕ} (hdp : d ≤ p) :
    ENNReal.ofReal (f d * f (p - d) / f p) =
      diskPartition d X * diskPartition (p - d) X / diskPartition p X := by
  rw [ratio_eq H hdp, ENNReal.ofReal_div_of_pos (F_pos H p), ENNReal.ofReal_mul (F_pos H d).le]
  unfold F
  rw [ENNReal.ofReal_toReal (H _).2, ENNReal.ofReal_toReal (H _).2, ENNReal.ofReal_toReal (H _).2]

/-- Law of the pieces. -/
theorem cut_law {p i d j : ℕ} (hdp : d < p)
    (cut : {D : Disk p // boundaryEqual D i j} ≃ Disk d × Disk (p - d))
    (hc : ∀ D, CutSpec i D.val (cut D)) :
    ((criticalDisk p).comap Subtype.val).map cut =
      ENNReal.ofReal (f d * f (p - d) / f p) • (criticalDisk d).prod (criticalDisk (p - d)) := by
  have := criticalDisk_prob H d
  have := criticalDisk_prob H (p - d)
  refine Measure.ext_of_singleton fun x => ?_
  have hx : cut ⁻¹' {x} = {cut.symm x} := by
    ext D; exact (Equiv.eq_symm_apply cut).symm
  have hw := hc (cut.symm x)
  rw [Equiv.apply_symm_apply] at hw
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x), hx,
    Measure.comap_apply _ Subtype.val_injective (fun _ _ => MeasurableSpace.measurableSet_top) _
      (measurableSet_singleton _), image_singleton, Measure.smul_apply, smul_eq_mul,
    ratio_ofReal H hdp.le]
  have hs : ({x} : Set (Disk d × Disk (p - d))) = {x.1} ×ˢ {x.2} := by simp
  rw [hs, Measure.prod_prod]
  simp only [criticalDisk, P71.boltzmann_atom]
  have hweight : diskWeight X (cut.symm x).val = diskWeight X x.1 * diskWeight X x.2 := by
    unfold diskWeight; rw [hw.volume, hw.loops, pow_add, pow_add]; ring
  rw [hweight]
  obtain ⟨h1, h1'⟩ := H d
  obtain ⟨h2, h2'⟩ := H (p - d)
  simp only [div_eq_mul_inv]
  calc _ = (diskPartition d X * (diskPartition d X)⁻¹) *
        (diskPartition (p - d) X * (diskPartition (p - d) X)⁻¹) *
        (diskWeight X x.1 * diskWeight X x.2 * (diskPartition p X)⁻¹) := by
        rw [ENNReal.mul_inv_cancel h1 h1', ENNReal.mul_inv_cancel h2 h2', one_mul, one_mul]
    _ = _ := by ring

/-- Probabilities on the event of the cut. -/
theorem cut_prob {p i d j : ℕ} (hdp : d < p)
    (cut : {D : Disk p // boundaryEqual D i j} ≃ Disk d × Disk (p - d))
    (hc : ∀ D, CutSpec i D.val (cut D)) (B : Set (Disk d)) (A : Set (Disk (p - d))) :
    criticalDisk p {D | ∃ h : boundaryEqual D i j, (cut ⟨D, h⟩).1 ∈ B ∧ (cut ⟨D, h⟩).2 ∈ A} =
      ENNReal.ofReal (f d * f (p - d) / f p) * (criticalDisk d B * criticalDisk (p - d) A) := by
  have := criticalDisk_prob H d
  have := criticalDisk_prob H (p - d)
  have h := congrArg (fun μ => μ (B ×ˢ A)) (cut_law H hdp cut hc)
  rw [Measure.map_apply (measurable_of_countable _)
      ((MeasurableSpace.measurableSet_top (s := B)).prod (MeasurableSpace.measurableSet_top (s := A))),
    Measure.comap_apply _ Subtype.val_injective (fun _ _ => MeasurableSpace.measurableSet_top) _
      (Set.to_countable _).measurableSet, Measure.smul_apply, smul_eq_mul, Measure.prod_prod] at h
  rw [← h]
  congr 1
  ext D
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨⟨D, h⟩, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨⟨D, h⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨h, h1, h2⟩

theorem equal_prob {p i d j : ℕ} (hi : i < p) (hd : 0 < d) (hdp : d < p) (hj : j = (i + d) % p) :
    criticalDisk p {D | boundaryEqual D i j} = ENNReal.ofReal (f d * f (p - d) / f p) := by
  have := criticalDisk_prob H d
  have := criticalDisk_prob H (p - d)
  obtain ⟨cut, hc⟩ := exists_diskCut hi hd hdp hj
  have h := cut_prob H hdp cut hc univ univ
  rw [measure_univ, measure_univ, mul_one, mul_one] at h
  rw [← h]; congr 1; ext D; simp
end

theorem U5_12a_of (h : S03.E3_3) : S09.U5_12a := by
  have H := criticalFinite_of h
  intro p i d _ hi hd hdp E
  have hE : criticalDisk p E = ENNReal.ofReal (f d * f (p - d) / f p) := equal_prob H hi hd hdp rfl
  have hpos : 0 < ENNReal.ofReal (f d * f (p - d) / f p) :=
    ENNReal.ofReal_pos.mpr (div_pos (mul_pos (f_pos H _) (f_pos H _)) (f_pos H _))
  obtain ⟨cut, hc⟩ := exists_diskCut hi hd hdp (rfl : (i + d) % p = _)
  refine ⟨hE, hE ▸ hpos, cut, fun D => (hc D).volume, fun D => (hc D).loops, ?_⟩
  have hl := cut_law H hdp cut hc
  rw [Measure.map_smul _ (measurable_of_countable _).aemeasurable, hE]
  refine (congrArg _ hl).trans ?_
  rw [smul_smul, ENNReal.inv_mul_cancel hpos.ne' ENNReal.ofReal_ne_top, one_smul]

/-- The selection of the least first and then greatest second index, read outside. -/
def exterior {p d : ℕ} (I J : Finset ℕ) (i j : ℕ) : Set (Disk (p - d)) :=
  {D₂ | (∀ i' ∈ I, i' < i → ∀ j' ∈ J, j ≤ j' → ¬ boundaryEqual D₂ (j' - j) (p - j + i')) ∧
    ∀ j' ∈ J, j < j' → ¬ boundaryEqual D₂ 0 (j' - j)}

theorem selection_iff {p : ℕ} (I J : Finset ℕ) (hIJ : ∀ i ∈ I, ∀ j ∈ J, i < j ∧ j < p)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ J) (D : Disk p) (x : Disk (j - i) × Disk (p - (j - i)))
    (hx : CutSpec i D x) :
    ((∀ i' ∈ I, ∀ j' ∈ J, boundaryEqual D i' j' → i ≤ i') ∧
      (∀ j' ∈ J, boundaryEqual D i j' → j' ≤ j)) ↔ x.2 ∈ exterior I J i j := by
  have hij := hIJ i hi j hj
  -- outside positions
  have ho : ∀ i' j', i' < i → j ≤ j' → j' < p →
      (boundaryEqual D i' j' ↔ boundaryEqual x.2 (j' - j) (p - j + i')) := by
    intro i' j' h1 h2 h3
    rw [← hx.outer _ _ (by omega) (by omega), show i + (j - i + (j' - j)) = j' by omega,
      show i + (j - i + (p - j + i')) = p + i' by omega, boundaryEqual_symm,
      boundaryEqual_mod D j' (p + i'), Nat.add_mod_left, ← boundaryEqual_mod]
  have ho' : ∀ j', j ≤ j' → j' < p → (boundaryEqual D i j' ↔ boundaryEqual x.2 0 (j' - j)) := by
    intro j' h2 h3
    have h := hx.mixed 0 (j' - j) (by omega) (by omega)
    rw [show i + (j - i + (j' - j)) = j' by omega, add_zero] at h
    rw [h]; exact and_iff_right (boundaryEqual_refl _ _)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i' hi' hlt j' hj' hle he => ?_, fun j' hj' hlt he => ?_⟩
    · have := h1 i' hi' j' hj' ((ho i' j' hlt hle (hIJ i' hi' j' hj').2).mpr he)
      omega
    · have := h2 j' hj' ((ho' j' hlt.le (hIJ i hi j' hj').2).mpr he)
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun i' hi' j' hj' he => ?_, fun j' hj' he => ?_⟩
    · by_contra hlt
      have hb := hIJ i hi j' hj'
      by_cases hle : j ≤ j'
      · exact h1 i' hi' (by omega) j' hj' hle ((ho i' j' (by omega) hle hb.2).mp he)
      · -- a crossing pair has the same vertex, which gives an exterior pair
        have h := hx.mixed (j' - i) (p - j + i') (by omega) (by omega)
        rw [show i + (j' - i) = j' by omega, show i + (j - i + (p - j + i')) = p + i' by omega,
          boundaryEqual_mod, Nat.add_mod_left, ← boundaryEqual_mod, boundaryEqual_symm] at h
        exact h1 i' hi' (by omega) j hj le_rfl (by rw [Nat.sub_self]; exact (h.mp he).2)
    · by_contra hlt
      exact h2 j' hj' (by omega) ((ho' j' (by omega) (hIJ i hi j' hj').2).mp he)

theorem SelectedPinchExterior_of (h : S03.E3_3) : S09.SelectedPinchExterior := by
  have H := criticalFinite_of h
  intro p I J hIJ i hi j hj
  have hij := hIJ i hi j hj
  obtain ⟨cut, hc⟩ := exists_diskCut (p := p) (i := i) (d := j - i) (j := j) (by omega) (by omega)
    (by omega) (by rw [Nat.add_sub_cancel' hij.1.le, Nat.mod_eq_of_lt hij.2])
  exact ⟨cut, exterior I J i j, fun D => selection_iff I J hIJ hi hj D.val (cut D) (hc D),
    cut_law H (by omega) cut hc⟩
end CriticalFK.P182
