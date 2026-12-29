import CriticalFK.P1158Borel

/-! P1158: the exchange of fillings, in the abstract. Points z carry a filling; R relates points with the
same outside. If the weight is (outside) times (weight of the filling), and all fillings occur, then
the filling is free: the volume may be drawn again. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1158
open S03 P480

/-- The volume law as a sum over disks. -/
theorem volume_sum (p : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' v : ℕ, g v * volumeLaw p {(v : ℤ)} =
      ∑' D : Disk p, g (diskVolume D) * ((diskPartition p X)⁻¹ * diskWeight X D) := by
  have h : ∀ v : ℕ, volumeLaw p {(v : ℤ)} =
      ∑' D : Disk p, if diskVolume D = v then (diskPartition p X)⁻¹ * diskWeight X D else 0 := by
    intro v
    unfold volumeLaw criticalDisk boltzmannDisk
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), Measure.smul_apply,
      Measure.sum_apply _ (Set.to_countable _).measurableSet, smul_eq_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun D => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ (Set.to_countable _).measurableSet, smul_eq_mul]
    by_cases hv : diskVolume D = v <;> simp [indicator, hv]
  simp_rw [h, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun D => ?_
  rw [tsum_eq_single (diskVolume D) fun v hv => by rw [ite_eq_right (Ne.symm hv), mul_zero], ite_eq_left rfl]

theorem fill_mass {p : ℕ} (h0 : diskPartition p X ≠ 0) (h1 : diskPartition p X ≠ ⊤) :
    ∑' D : Disk p, (diskPartition p X)⁻¹ * diskWeight X D = 1 := by
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.inv_mul_cancel h0 h1

/-- Pairs of a point and a filling of the same perimeter. -/
abbrev Pairs {Z : Type*} (fill : Z → S08.Filling) := Σ z : Z, Disk (fill z).1

theorem swap_sum {Z : Type*} (W : Z → ℝ≥0∞) (fill : Z → S08.Filling) (R : Z → Z → Prop)
    (I : Z → ℕ → ℝ≥0∞) (hs : ∀ {a b}, R a b → R b a) (ht : ∀ {a b c}, R a b → R b c → R a c)
    (hu : ∀ {a b}, R a b → fill a = fill b → a = b) (hI : ∀ {a b}, R a b → I a = I b)
    (hr : ∀ z, (∃ v, I z v ≠ 0) → ∀ F : Disk (fill z).1, ∃ z', R z z' ∧ fill z' = ⟨(fill z).1,F⟩ ∧
      W z' * fWeight (fill z) = W z * fWeight ⟨(fill z).1,F⟩)
    (h0 : ∀ p, diskPartition p X ≠ 0) (h1 : ∀ p, diskPartition p X ≠ ⊤) :
    ∑' z, W z * I z (diskVolume (fill z).2) =
      ∑' z, W z * ∑' v : ℕ, I z v * volumeLaw (fill z).1 {(v : ℤ)} := by
  have e1 : ∑' z, W z * I z (diskVolume (fill z).2) = ∑' q : Pairs fill,
      W q.1 * I q.1 (diskVolume (fill q.1).2) * ((diskPartition (fill q.1).1 X)⁻¹ * diskWeight X q.2) := by
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun z => ?_
    dsimp only
    rw [ENNReal.tsum_mul_left, fill_mass (h0 _) (h1 _), mul_one]
  have e2 : ∑' z, W z * ∑' v : ℕ, I z v * volumeLaw (fill z).1 {(v : ℤ)} = ∑' q : Pairs fill,
      W q.1 * I q.1 (diskVolume q.2) * ((diskPartition (fill q.1).1 X)⁻¹ * diskWeight X q.2) := by
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun z => ?_
    rw [volume_sum, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun D => by rw [mul_assoc]
  rw [e1, e2]
  -- the exchange (z,F) ↦ (z with F, old filling)
  have key : ∀ q : Pairs fill, (∃ v, I q.1 v ≠ 0) → ∃ q' : Pairs fill, R q.1 q'.1 ∧
      fill q'.1 = ⟨(fill q.1).1,q.2⟩ ∧ (⟨(fill q'.1).1,q'.2⟩ : S08.Filling) = fill q.1 ∧
      W q'.1 * fWeight (fill q.1) = W q.1 * fWeight ⟨(fill q.1).1,q.2⟩ := by
    rintro ⟨z, F⟩ h
    obtain ⟨z', h2, h3, h4⟩ := hr z h F
    have h5 : (fill z).1 = (fill z').1 := by rw [h3]
    refine ⟨⟨z', h5 ▸ (fill z).2⟩, h2, h3, ?_, h4⟩
    exact Sigma.ext h5.symm (eqRec_heq h5 (fill z).2)
  have inj : ∀ a b : Pairs fill, a.1 = b.1 →
      (⟨(fill a.1).1,a.2⟩ : S08.Filling) = ⟨(fill b.1).1,b.2⟩ → a = b := by
    rintro ⟨z, F⟩ ⟨z', F'⟩ h h'
    obtain rfl : z = z' := h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h' ⊢
    exact h'
  set f : Pairs fill → ℝ≥0∞ := fun q =>
    W q.1 * I q.1 (diskVolume (fill q.1).2) * ((diskPartition (fill q.1).1 X)⁻¹ * diskWeight X q.2)
  set g : Pairs fill → ℝ≥0∞ := fun q =>
    W q.1 * I q.1 (diskVolume q.2) * ((diskPartition (fill q.1).1 X)⁻¹ * diskWeight X q.2)
  have val : ∀ q q' : Pairs fill, R q.1 q'.1 → fill q'.1 = ⟨(fill q.1).1,q.2⟩ →
      (⟨(fill q'.1).1,q'.2⟩ : S08.Filling) = fill q.1 →
      W q'.1 * fWeight (fill q.1) = W q.1 * fWeight ⟨(fill q.1).1,q.2⟩ → f q' = g q := by
    intro q q' a1 a2 a3 a4
    have b1 : diskVolume (fill q'.1).2 = diskVolume q.2 :=
      congrArg (fun F : S08.Filling => diskVolume F.2) a2
    have b2 : diskWeight X q'.2 = fWeight (fill q.1) := congrArg fWeight a3
    have b3 : (fill q'.1).1 = (fill q.1).1 := by rw [a2]
    simp only [f, g]
    rw [b1, b2, b3, ← hI a1]
    calc _ = W q'.1 * fWeight (fill q.1) * (I q.1 (diskVolume q.2) * (diskPartition (fill q.1).1 X)⁻¹) := by ring
      _ = _ := by rw [a4]; unfold fWeight; ring
  have supp : ∀ q : Pairs fill, g q ≠ 0 → ∃ v, I q.1 v ≠ 0 := fun q h =>
    ⟨_, right_ne_zero_of_mul (left_ne_zero_of_mul h)⟩
  have supp' : ∀ q : Pairs fill, f q ≠ 0 → ∃ v, I q.1 v ≠ 0 := fun q h =>
    ⟨_, right_ne_zero_of_mul (left_ne_zero_of_mul h)⟩
  let i : Function.support g → Pairs fill := fun q => (key q.1 (supp q.1 q.2)).choose
  have hi : ∀ q : Function.support g, R q.1.1 (i q).1 ∧ fill (i q).1 = ⟨(fill q.1.1).1,q.1.2⟩ ∧
      (⟨(fill (i q).1).1,(i q).2⟩ : S08.Filling) = fill q.1.1 ∧
      W (i q).1 * fWeight (fill q.1.1) = W q.1.1 * fWeight ⟨(fill q.1.1).1,q.1.2⟩ :=
    fun q => (key q.1 (supp q.1 q.2)).choose_spec
  refine tsum_eq_tsum_of_ne_zero_bij i ?_ ?_ fun q => val q.1 _ (hi q).1 (hi q).2.1 (hi q).2.2.1 (hi q).2.2.2
  · intro a b hab
    have a1 := hi a
    have b1 := hi b
    rw [hab] at a1
    have c1 : a.1.1 = b.1.1 := hu (ht a1.1 (hs b1.1)) (a1.2.2.1.symm.trans b1.2.2.1)
    exact Subtype.ext (inj _ _ c1 (a1.2.1.symm.trans b1.2.1))
  · intro q hq
    obtain ⟨q', a1, a2, a3, a4⟩ := key q (supp' q hq)
    have hv : I q'.1 = I q.1 := (hI a1).symm
    -- the exchange applied to q' gives q back
    have hq' : ∃ v, I q'.1 v ≠ 0 := by rw [hv]; exact supp' q hq
    obtain ⟨q2, c1, c2, c3, c4⟩ := key q' hq'
    have d1 : q = q2 := by
      have h2 : fill q.1 = fill q2.1 := (c2.trans a3).symm
      exact inj _ _ (hu (ht a1 c1) h2) (a2.symm.trans c3.symm)
    subst d1
    have hg : g q' ≠ 0 := by rw [← val q' q c1 c2 c3 c4]; exact hq
    refine ⟨⟨q', hg⟩, ?_⟩
    have e := hi ⟨q', hg⟩
    exact inj _ _ (hu (ht (hs e.1) c1) (e.2.1.trans c2.symm)) (e.2.2.1.trans c3.symm)

end CriticalFK.P1158
