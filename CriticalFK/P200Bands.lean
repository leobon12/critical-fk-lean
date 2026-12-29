import CriticalFK.P200PathLaw

/-! One sine mode read in several bands: endpoint values and independent bridges. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace CriticalFK.P200
open MoT.S03F3 CriticalFK.P07 CriticalFK.P07.OU

theorem bridge_pathG {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    PathG (bridgeLaw n w) (bridgeCov n w) := by
  have hb := measurable_bridge (n : ℝ) w
  refine ⟨inferInstance, ⟨fun I => ?_⟩, fun t => ?_, fun s t => ?_⟩
  · have hr : Measurable fun X : C(ℝ, ℝ) => I.restrict fun t => X t :=
      measurable_pi_iff.2 fun i => measurable_coord _
    refine ⟨hr.aemeasurable, ?_⟩
    show IsGaussian (((unitLaw n).map (bridge n w)).map fun X : C(ℝ, ℝ) => I.restrict fun t => X t)
    rw [Measure.map_map hr hb]
    exact (((endpoint_bridge_gaussian hn w).comp_right Sum.inr).hasGaussianLaw I).isGaussian_map
  · unfold bridgeLaw
    rw [integral_map hb.aemeasurable (measurable_coord t).aestronglyMeasurable]
    show ∫ Y, (Y t - ∑ b : Bool, coefficient n w t b * endpoint n w Y b) ∂unitLaw n = 0
    rw [integral_sub (((unitLaw_spec hn).memLp t).integrable one_le_two)
      (integrable_finsetSum _ fun b _ =>
        ((endpoint_memLp hn w b).integrable one_le_two).const_mul _),
      integral_finsetSum _ fun b _ =>
        ((endpoint_memLp hn w b).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, endpoint_mean hn, (unitLaw_spec hn).mean]
    simp
  · unfold bridgeLaw
    rw [covariance_map (measurable_coord s).aestronglyMeasurable
      (measurable_coord t).aestronglyMeasurable hb.aemeasurable]
    exact covariance_bridges hn hw s t

theorem mode_pathG {n : ℕ} (hn : 0 < n) : PathG (modeLaw 2 n) (covO 2 n) :=
  have H := gpath_mode (by norm_num : (0 : ℝ) ≤ 2) hn
  ⟨H.prob, H.gauss, H.mean, H.cov⟩

theorem covO_eq (n : ℕ) (s t : ℝ) : covO 2 n s t = 2 / n * OU.covariance n s t := by
  simp only [covO, OU.covariance, neg_mul]

variable {m : ℕ}

abbrev Ends (m : ℕ) := EuclideanSpace ℝ (Fin m × Bool)

/-- Whole-line paths rebuilt from the endpoint coordinates and the bridges. -/
def rebuild (n : ℕ) (w : ℝ) (a : Fin m → ℝ) (p : Ends m × (Fin m → C(ℝ, ℝ))) (i : Fin m) :
    C(ℝ, ℝ) :=
  ⟨fun t => √(2 / n) * (p.2 i (t - a i) + ∑ b : Bool, coefficient n w (t - a i) b * p.1 (i, b)),
    continuous_const.mul (((p.2 i).continuous.comp (by fun_prop)).add
      (continuous_finsetSum _ fun b _ =>
        ((continuous_coefficient n w b).comp (by fun_prop)).mul continuous_const))⟩

theorem measurable_rebuild (n : ℕ) (w : ℝ) (a : Fin m → ℝ) : Measurable (rebuild n w a) := by
  refine measurable_pi_iff.2 fun i => measurable_pathMap fun t => ?_
  refine Measurable.const_mul (Measurable.add ?_ (Finset.measurable_sum _ fun b _ =>
    Measurable.const_mul ?_ _)) _
  · exact (measurable_coord _).comp ((measurable_pi_apply i).comp measurable_snd)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, b)).continuous.measurable.comp measurable_fst

/-- Hypotheses on the endpoint law: centered Gaussian with covariance `M`. -/
structure EndG (ν : Measure (Ends m)) (M : Fin m × Bool → Fin m × Bool → ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  gauss : IsGaussian ν
  mean : ∀ p, ∫ x : Ends m, x p ∂ν = 0
  cov : ∀ p q, cov[fun x : Ends m => x p, fun x => x q; ν] = M p q

section Law
variable {ν : Measure (Ends m)} {M : Fin m × Bool → Fin m × Bool → ℝ} (E : EndG ν M)
  {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) (a : Fin m → ℝ)

def bridges (m n : ℕ) (w : ℝ) : Measure (Fin m → C(ℝ, ℝ)) := Measure.pi fun _ => bridgeLaw n w

instance (n : ℕ) (w : ℝ) : IsProbabilityMeasure (bridges m n w) := by
  unfold bridges; infer_instance

include E hn hw

theorem rebuild_gaussian (J : Finset (Fin m × ℝ)) :
    HasGaussianLaw (fun p (k : J) => rebuild n w a p k.1.1 k.1.2) (ν.prod (bridges m n w)) := by
  have := E.prob
  have := E.gauss
  classical
  let J' : Finset (Fin m × ℝ) := J.image fun k => (k.1, k.2 - a k.1)
  have hr : Measurable fun (Z : Fin m → C(ℝ, ℝ)) (k : J') => Z k.1.1 k.1.2 :=
    measurable_pi_iff.2 fun k => (measurable_coord _).comp (measurable_pi_apply _)
  have h2 : HasGaussianLaw (fun p : Ends m × (Fin m → C(ℝ, ℝ)) =>
      fun k : J' => p.2 k.1.1 k.1.2) (ν.prod (bridges m n w)) :=
    ((pi_gaussian (bridge_pathG hn hw) J').isGaussian_map |> fun h =>
      ⟨(hr.comp measurable_snd).aemeasurable, by
        have e : (ν.prod (bridges m n w)).map (fun p => fun k : J' => p.2 k.1.1 k.1.2) =
            (bridges m n w).map (fun (Z : Fin m → C(ℝ, ℝ)) (k : J') => Z k.1.1 k.1.2) := by
          rw [← measurePreserving_snd (μ := ν) (ν := bridges m n w) |>.map_eq,
            Measure.map_map hr measurable_snd, measurePreserving_snd.map_eq]
          rfl
        rw [e]; exact h⟩)
  have h1 : HasGaussianLaw (fun p : Ends m × (Fin m → C(ℝ, ℝ)) => p.1)
      (ν.prod (bridges m n w)) :=
    ⟨measurable_fst.aemeasurable, by
      rw [measurePreserving_fst (μ := ν) (ν := bridges m n w) |>.map_eq]; infer_instance⟩
  have hi : IndepFun (fun p : Ends m × (Fin m → C(ℝ, ℝ)) => p.1)
      (fun p => fun k : J' => p.2 k.1.1 k.1.2) (ν.prod (bridges m n w)) :=
    indepFun_prod measurable_id hr
  let L : (Ends m × (J' → ℝ)) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x k => √(2 / n) * (x.2 ⟨(k.1.1, k.1.2 - a k.1.1),
          Finset.mem_image.2 ⟨k.1, k.2, rfl⟩⟩ +
          ∑ b : Bool, coefficient n w (k.1.2 - a k.1.1) b * x.1 (k.1.1, b))
      map_add' := fun x y => by
        funext k
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, PiLp.add_apply, Fintype.sum_bool]
        ring
      map_smul' := fun c x => by
        funext k
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
          Fintype.sum_bool, RingHom.id_apply]
        ring }
  exact (hi.hasGaussianLaw h1 h2).map L.toContinuousLinearMap

omit hn hw in
theorem ends_memLp (p : Fin m × Bool) :
    MemLp (fun x : Ends m × (Fin m → C(ℝ, ℝ)) => x.1 p) 2 (ν.prod (bridges m n w)) := by
  have := E.gauss
  exact (P07.Gaussian.gaussian_coordinate_memLp ν p).comp_measurePreserving measurePreserving_fst

omit hn hw in
theorem line_memLp (i : Fin m) (t : ℝ) :
    MemLp (fun x : Ends m × (Fin m → C(ℝ, ℝ)) =>
      ∑ b : Bool, coefficient n w t b * x.1 (i, b)) 2 (ν.prod (bridges m n w)) :=
  memLp_finsetSum _ fun b _ => (ends_memLp E (i, b)).const_mul _

theorem noise_memLp (i : Fin m) (t : ℝ) :
    MemLp (fun x : Ends m × (Fin m → C(ℝ, ℝ)) => x.2 i t) 2 (ν.prod (bridges m n w)) := by
  have := E.prob
  exact (pi_memLp (bridge_pathG hn hw) i t).comp_measurePreserving measurePreserving_snd

theorem rebuild_mean (i : Fin m) (t : ℝ) :
    ∫ p, rebuild n w a p i t ∂(ν.prod (bridges m n w)) = 0 := by
  have := E.prob
  show ∫ p : Ends m × (Fin m → C(ℝ, ℝ)), √(2 / n) * (p.2 i (t - a i) +
    ∑ b : Bool, coefficient n w (t - a i) b * p.1 (i, b)) ∂(ν.prod (bridges m n w)) = 0
  rw [integral_const_mul, integral_add ((noise_memLp E hn hw i _).integrable one_le_two)
    ((line_memLp E i _).integrable one_le_two),
    integral_finsetSum _ fun b _ =>
      ((ends_memLp E (i, b)).integrable one_le_two).const_mul _]
  have h1 : ∫ p : Ends m × (Fin m → C(ℝ, ℝ)), p.2 i (t - a i) ∂(ν.prod (bridges m n w)) = 0 := by
    rw [integral_fun_snd (fun Z : Fin m → C(ℝ, ℝ) => Z i (t - a i))]
    simp [bridges, pi_mean (bridge_pathG hn hw)]
  have h2 (b : Bool) : ∫ p : Ends m × (Fin m → C(ℝ, ℝ)), p.1 (i, b)
      ∂(ν.prod (bridges m n w)) = 0 := by
    rw [integral_fun_fst (fun x : Ends m => x (i, b))]
    simp [E.mean]
  simp only [h1, integral_const_mul, h2]
  simp

theorem rebuild_cov (i j : Fin m) (s t : ℝ) :
    cov[fun p => rebuild n w a p i s, fun p => rebuild n w a p j t; ν.prod (bridges m n w)] =
      2 / n * ((if i = j then bridgeCov n w (s - a i) (t - a j) else 0) +
        ∑ b : Bool, ∑ c : Bool, coefficient n w (s - a i) b * M (i, b) (j, c) *
          coefficient n w (t - a j) c) := by
  have := E.prob
  have hN := noise_memLp E hn hw
  have hL := line_memLp E (n := n) (w := w)
  have hNL : MemLp (fun p : Ends m × (Fin m → C(ℝ, ℝ)) => p.2 j (t - a j) +
      ∑ b : Bool, coefficient n w (t - a j) b * p.1 (j, b)) 2 (ν.prod (bridges m n w)) :=
    (hN j _).add (hL j _)
  have hind : IndepFun (fun p : Ends m × (Fin m → C(ℝ, ℝ)) => p.1) (fun p => p.2)
      (ν.prod (bridges m n w)) := indepFun_prod measurable_id measurable_id
  have hx (i : Fin m) (s : ℝ) (j : Fin m) (t : ℝ) :
      cov[fun p : Ends m × (Fin m → C(ℝ, ℝ)) => ∑ b : Bool, coefficient n w s b * p.1 (i, b),
        fun p => p.2 j t; ν.prod (bridges m n w)] = 0 := by
    have h := hind.comp (φ := fun x : Ends m => ∑ b : Bool, coefficient n w s b * x (i, b))
      (ψ := fun Z : Fin m → C(ℝ, ℝ) => Z j t)
      (Finset.measurable_sum _ fun b _ => Measurable.const_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (i, b)).continuous.measurable) _)
      ((measurable_coord t).comp (measurable_pi_apply j))
    exact h.covariance_eq_zero (hL i s) (hN j t)
  have hx' (i : Fin m) (s : ℝ) (j : Fin m) (t : ℝ) :
      cov[fun p : Ends m × (Fin m → C(ℝ, ℝ)) => p.2 j t,
        fun p => ∑ b : Bool, coefficient n w s b * p.1 (i, b); ν.prod (bridges m n w)] = 0 := by
    rw [covariance_comm]; exact hx i s j t
  have h1 (s t : ℝ) : cov[fun p : Ends m × (Fin m → C(ℝ, ℝ)) => p.2 i s, fun p => p.2 j t;
      ν.prod (bridges m n w)] = if i = j then bridgeCov n w s t else 0 := by
    rw [← pi_cov (bridge_pathG hn hw) i j s t]
    have h := covariance_map (μ := ν.prod (bridges m n w)) (Z := Prod.snd)
      (X := fun Z : Fin m → C(ℝ, ℝ) => Z i s) (Y := fun Z : Fin m → C(ℝ, ℝ) => Z j t)
      ((measurable_coord s).comp (measurable_pi_apply i)).aestronglyMeasurable
      ((measurable_coord t).comp (measurable_pi_apply j)).aestronglyMeasurable
      measurable_snd.aemeasurable
    exact h.symm.trans (by rw [measurePreserving_snd.map_eq]; rfl)
  have h2 (p q : Fin m × Bool) : cov[fun x : Ends m × (Fin m → C(ℝ, ℝ)) => x.1 p,
      fun x => x.1 q; ν.prod (bridges m n w)] = M p q := by
    rw [← E.cov p q]
    have h := covariance_map (μ := ν.prod (bridges m n w)) (Z := Prod.fst)
      (X := fun x : Ends m => x p) (Y := fun x : Ends m => x q)
      (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.aestronglyMeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.aestronglyMeasurable
      measurable_fst.aemeasurable
    exact h.symm.trans (by rw [measurePreserving_fst.map_eq])
  show cov[fun p : Ends m × (Fin m → C(ℝ, ℝ)) => √(2 / n) * (p.2 i (s - a i) +
      ∑ b : Bool, coefficient n w (s - a i) b * p.1 (i, b)),
    fun p => √(2 / n) * (p.2 j (t - a j) +
      ∑ b : Bool, coefficient n w (t - a j) b * p.1 (j, b)); ν.prod (bridges m n w)] = _
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_add_left (hN i _) (hL i _) hNL,
    covariance_fun_add_right (hN i _) (hN j _) (hL j _),
    covariance_fun_add_right (hL i _) (hN j _) (hL j _), hx, hx', h1, covariance_fun_sum_fun_sum
      (fun b => (ends_memLp E (i, b)).const_mul _)
      (fun b => (ends_memLp E (j, b)).const_mul _), ← mul_assoc,
    Real.mul_self_sqrt (by positivity)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, h2]
  congr 1
  rw [add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

end Law
end CriticalFK.P200
