import CriticalFK.P200Bands

/-! The two laws of one mode: independent copies, and one path read in all bands. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace CriticalFK.P200
open MoT.S03F3 CriticalFK.P07 CriticalFK.P07.OU

variable {m : ℕ}

theorem std_endG : EndG (stdGaussian (Ends m)) (fun p q => if p = q then 1 else 0) := by
  refine ⟨inferInstance, inferInstance, fun p => ?_, fun p q => ?_⟩
  · exact integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) p)
  · have h := congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (covarianceBilin_stdGaussian (E := Ends m)))
        (EuclideanSpace.single p (1 : ℝ)))) (EuclideanSpace.single q (1 : ℝ))
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id] at h
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h
    rw [h]
    show inner ℝ (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ)) = _
    rw [EuclideanSpace.inner_single_left]
    simp

theorem ends_endG {n : ℕ} (hn : 0 < n) (w : ℝ) (a : Fin m → ℝ) :
    EndG (endpointsLaw n w a) (fun p q => endpointCov n w (a p.1) (a q.1) p.2 q.2) := by
  refine ⟨inferInstance, (endpointVector_gaussian hn w a).isGaussian_map,
    endpointsLaw_mean hn w a, fun p q => ?_⟩
  rw [endpointsLaw_covariance hn w a]
  simp only [endpointError, Matrix.one_apply]
  ring

theorem cov_translate (κ s t b : ℝ) : OU.covariance κ (s - b) (t - b) = OU.covariance κ s t := by
  unfold OU.covariance
  rw [show s - b - (t - b) = s - t by ring]

/-- Independent endpoint pairs and independent bridges give independent stationary modes. -/
theorem rebuild_product {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) (a : Fin m → ℝ) :
    ((stdGaussian (Ends m)).prod (bridges m n w)).map (rebuild n w a) =
      Measure.pi fun _ : Fin m => modeLaw 2 n := by
  have H := mode_pathG hn
  have := H.prob
  rw [← Measure.map_id (μ := Measure.pi fun _ : Fin m => modeLaw 2 n)]
  refine family_eq (measurable_rebuild n w a) measurable_id
    (rebuild_gaussian std_endG hn hw a) (pi_gaussian H) (rebuild_mean std_endG hn hw a)
    (pi_mean H) fun i s j t => ?_
  rw [rebuild_cov std_endG hn hw a]
  refine Eq.trans ?_ (pi_cov H i j s t).symm
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Prod.mk.injEq, true_and, covO_eq, ← cov_translate (n : ℝ) s t (a i)]
    congr 1
    simp only [bridgeCov, Fintype.sum_bool]
    simp
  · simp [hij]

/-- The whole covariance between two bands passes through the endpoints. -/
theorem band_kernel {κ w L : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hL : 0 ≤ L) {a : Fin m → ℝ}
    (ha : SeparatedBands w L a) (i j : Fin m) {s t : ℝ} (hs : s ∈ Icc (a i) (a i + w))
    (ht : t ∈ Icc (a j) (a j + w)) :
    ((if i = j then bridgeCov κ w (s - a i) (t - a j) else 0) +
        ∑ b : Bool, ∑ c : Bool, coefficient κ w (s - a i) b *
          endpointCov κ w (a i) (a j) b c * coefficient κ w (t - a j) c) =
      OU.covariance κ s t := by
  have key (i j : Fin m) (hij : i < j) {s t : ℝ} (hs : s ∈ Icc (a i) (a i + w))
      (ht : t ∈ Icc (a j) (a j + w)) : ∑ b : Bool, ∑ c : Bool, coefficient κ w (s - a i) b *
          endpointCov κ w (a i) (a j) b c * coefficient κ w (t - a j) c =
      OU.covariance κ s t := by
    have h := cross_kernel hκ hw (by linarith [ha i j hij] : a i + w ≤ a j)
      (s := s - a i) (t := t - a j) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← h]
    congr 1 <;> ring
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right hij.ne, zero_add, key i j hij hs ht]
  · rw [ite_eq_left rfl, endpointCov_self hκ hw, ← cov_translate κ s t (a i)]
    simp only [bridgeCov, Fintype.sum_bool, Matrix.one_apply]
    simp
  · rw [ite_eq_right hij.ne', zero_add, OU.covariance_symm, ← key j i hij ht hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [endpointCov_symm c b]
    ring

/-- Freeze a path outside the closed band `[b, b + w]`. -/
def freeze (w b : ℝ) (X : C(ℝ, ℝ)) : C(ℝ, ℝ) := X.comp ⟨fun t => max b (min t (b + w)), by fun_prop⟩

theorem freeze_apply (w b : ℝ) (X : C(ℝ, ℝ)) (t : ℝ) :
    freeze w b X t = X (max b (min t (b + w))) := rfl

theorem freeze_mem {w : ℝ} (hw : 0 < w) (b t : ℝ) : max b (min t (b + w)) ∈ Icc b (b + w) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem freeze_eq {w b t : ℝ} (ht : t ∈ Icc b (b + w)) (X : C(ℝ, ℝ)) : freeze w b X t = X t := by
  rw [freeze_apply, min_eq_left ht.2, max_eq_right ht.1]

theorem measurable_freeze (w b : ℝ) : Measurable (freeze w b) :=
  measurable_pathMap fun _ => measurable_coord _

/-- With the actual endpoint law the rebuilt paths, inside the bands, are one path. -/
theorem rebuild_joint {n : ℕ} (hn : 0 < n) {w L : ℝ} (hw : 0 < w) (hL : 0 ≤ L)
    {a : Fin m → ℝ} (ha : SeparatedBands w L a) :
    ((endpointsLaw n w a).prod (bridges m n w)).map
        (fun p i => freeze w (a i) (rebuild n w a p i)) =
      (modeLaw 2 n).map (fun X i => freeze w (a i) X) := by
  have H := mode_pathG hn
  have := H.prob
  have E := ends_endG hn w a
  refine family_eq
    (measurable_pi_iff.2 fun i => (measurable_freeze w (a i)).comp
      ((measurable_pi_apply i).comp (measurable_rebuild n w a)))
    (measurable_pi_iff.2 fun i => measurable_freeze w (a i)) (fun J => ?_) (fun J => ?_)
    (fun i t => rebuild_mean E hn hw a i _) (fun i t => H.mean _) fun i s j t => ?_
  · classical
    let J' : Finset (Fin m × ℝ) := J.image fun k => (k.1, max (a k.1) (min k.2 (a k.1 + w)))
    exact (rebuild_gaussian E hn hw a J').map
      { toFun := fun x (k : J) => x ⟨(k.1.1, max (a k.1.1) (min k.1.2 (a k.1.1 + w))),
          Finset.mem_image.2 ⟨k.1, k.2, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  · exact P07.Gaussian.finite_process (H.gauss.comp_right fun k : J =>
      max (a k.1.1) (min k.1.2 (a k.1.1 + w)))
  · simp only [freeze_apply]
    rw [rebuild_cov E hn hw a, band_kernel (Nat.cast_pos.2 hn) hw hL ha i j
      (freeze_mem hw _ _) (freeze_mem hw _ _), H.cov, covO_eq]

end CriticalFK.P200
