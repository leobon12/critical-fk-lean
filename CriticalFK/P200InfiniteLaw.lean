import CriticalFK.P200BandLaw
import CriticalFK.P200SpectralSum
import CriticalFK.P07DensityProduct
import CriticalFK.P07GaussianProduct
import CriticalFK.P07SineStrip

/-! All modes together: laws of the rebuilt paths and the density of the endpoints. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace CriticalFK.P200
open MoT.S03F3 CriticalFK.P07 CriticalFK.P07.OU

/-- A product of two countable products is a countable product of pairs. -/
theorem zip_law {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (α : ℕ → Measure X) (β : ℕ → Measure Y) [∀ n, IsProbabilityMeasure (α n)]
    [∀ n, IsProbabilityMeasure (β n)] :
    ((Measure.infinitePi α).prod (Measure.infinitePi β)).map (fun p n => (p.1 n, p.2 n)) =
      Measure.infinitePi fun n => (α n).prod (β n) := by
  have hz : Measurable fun (p : (ℕ → X) × (ℕ → Y)) n => (p.1 n, p.2 n) := by fun_prop
  refine IsProjectiveLimit.unique (P := fun I : Finset ℕ =>
    Measure.pi fun i : I => (α i).prod (β i)) (fun I => ?_)
    (Measure.isProjectiveLimit_infinitePi _)
  have h1 := (measurePreserving_arrowProdEquivProdArrow X Y I (fun i => α i)
    (fun i => β i)).symm.map_eq
  show _ = Measure.pi fun i : I => (α i).prod (β i)
  rw [← h1, ← Measure.infinitePi_map_restrict α, ← Measure.infinitePi_map_restrict β,
    Measure.map_prod_map _ _ (Finset.measurable_restrict I) (Finset.measurable_restrict I),
    Measure.map_map (Finset.measurable_restrict I) hz]
  have hs : Measurable fun (p : (I → X) × (I → Y)) i => (p.1 i, p.2 i) := by fun_prop
  have hr : Measurable fun p : (ℕ → X) × (ℕ → Y) =>
      ((fun i : I => p.1 i, fun i : I => p.2 i) : (I → X) × (I → Y)) := by fun_prop
  exact (Measure.map_map (μ := (Measure.infinitePi α).prod (Measure.infinitePi β)) hs hr).symm

/-- Exchange the order of a countable and a finite product. -/
theorem swap_law {X : Type} [MeasurableSpace X] {m : ℕ} (α : ℕ → Measure X)
    [∀ n, IsProbabilityMeasure (α n)] :
    (Measure.infinitePi fun n => Measure.pi fun _ : Fin m => α n).map (fun P i n => P n i) =
      Measure.pi fun _ : Fin m => Measure.infinitePi α := by
  simp only [← Measure.infinitePi_eq_pi]
  have h : (Measure.infinitePi fun p : ℕ × Fin m => α p.1).map (fun x (q : Fin m × ℕ) => x q.swap) =
      Measure.infinitePi fun q : Fin m × ℕ => α q.2 :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun p : ℕ × Fin m => α p.1)
      (f := Prod.swap) Prod.swap_injective
  rw [← Measure.infinitePi_map_curry (fun (n : ℕ) (_ : Fin m) => α n),
    ← Measure.infinitePi_map_curry (fun (_ : Fin m) (n : ℕ) => α n), ← h,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

variable {m : ℕ}

def endsStd (m : ℕ) : Measure (ℕ → Ends m) := Measure.infinitePi fun _ => stdGaussian (Ends m)
def endsJoint (w : ℝ) (a : Fin m → ℝ) : Measure (ℕ → Ends m) :=
  Measure.infinitePi fun n => endpointsLaw (n + 1) w a
def noise (m : ℕ) (w : ℝ) : Measure (ℕ → Fin m → C(ℝ, ℝ)) :=
  Measure.infinitePi fun n => bridges m (n + 1) w

instance : IsProbabilityMeasure (endsStd m) := by unfold endsStd; infer_instance
instance (w : ℝ) (a : Fin m → ℝ) : IsProbabilityMeasure (endsJoint w a) := by
  unfold endsJoint; infer_instance
instance (w : ℝ) : IsProbabilityMeasure (noise m w) := by unfold noise; infer_instance

theorem endpointsLaw_diagonal' {n : ℕ} (hn : 0 < n) {w L : ℝ} (hw : 0 < w) (hL : 16 ≤ L)
    {a : Fin m → ℝ} (ha : SeparatedBands w L a) (κ : ℝ) (hκ : κ = n) :
    endpointsLaw n w a = P07.Gaussian.diagonalLaw (endpointError_hermitian κ w a).eigenvectorBasis
      (fun i => 1 + (endpointError_hermitian κ w a).eigenvalues i) := by
  subst hκ
  exact endpointsLaw_diagonal hn hw hL ha

/-- The endpoint values of all modes have a joint density with the claimed second moment. -/
theorem ends_density (hm : 1 ≤ m) {w L : ℝ} (hw : 0 < w) (hL : 16 ≤ L)
    {a : Fin m → ℝ} (ha : SeparatedBands w L a) :
    ∃ q : (ℕ → Ends m) → ℝ≥0∞, Measurable q ∧ endsJoint w a = (endsStd m).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂endsStd m) ≤
        ENNReal.ofReal (Real.exp (32 * (m : ℝ) * Real.exp (-2 * L))) := by
  have : Nonempty (Fin m × Bool) := ⟨(⟨0, hm⟩, true)⟩
  obtain ⟨q, hq, he, hb⟩ := P07.Gaussian.countable_gaussian_product_density (eigenError w a)
    (summable_eigenError hw hL ha) (eigenError_small hw hL ha)
  let b (n : ℕ) := (endpointError_hermitian ((n : ℝ) + 1) w a).eigenvectorBasis
  let g : (n : ℕ) → (Fin m × Bool → ℝ) → Ends m := fun n x => ∑ p, x p • b n p
  have hg (n : ℕ) : Measurable (g n) := by fun_prop
  let f : (ℕ × (Fin m × Bool) → ℝ) → ℕ → Ends m := fun x n => g n fun p => x (n, p)
  have hf : Measurable f := measurable_pi_iff.2 fun n => (hg n).comp (by fun_prop)
  have law (α : ℕ → Fin m × Bool → Measure ℝ) [∀ n p, IsProbabilityMeasure (α n p)] :
      (Measure.infinitePi fun p : ℕ × (Fin m × Bool) => α p.1 p.2).map f =
        Measure.infinitePi fun n => (Measure.pi (α n)).map (g n) := by
    have hG : Measurable fun (x : ℕ → Fin m × Bool → ℝ) n => g n (x n) :=
      measurable_pi_iff.2 fun n => (hg n).comp (measurable_pi_apply n)
    calc _ = ((Measure.infinitePi fun p : ℕ × (Fin m × Bool) => α p.1 p.2).map
            (MeasurableEquiv.curry ℕ (Fin m × Bool) ℝ)).map (fun x n => g n (x n)) :=
          (Measure.map_map hG (MeasurableEquiv.measurable _)).symm
      _ = _ := by
        rw [Measure.infinitePi_map_curry α, Measure.infinitePi_map_pi _ hg]
        simp only [Measure.infinitePi_eq_pi]
  obtain ⟨Q, hQ, hQe, hQb⟩ := P07.Gaussian.map_density_secondMoment _ _ q hq he _ hb f hf
  have e1 : (Measure.infinitePi fun _ : ℕ × (Fin m × Bool) => gaussianReal 0 1).map f =
      endsStd m := by
    rw [law fun _ _ => gaussianReal 0 1]
    unfold endsStd
    congr 1
    funext n
    exact (stdGaussian_eq_map_pi_orthonormalBasis (b n)).symm
  have e2 : (Measure.infinitePi fun p : ℕ × (Fin m × Bool) =>
      gaussianReal 0 (1 + eigenError w a p).toNNReal).map f = endsJoint w a := by
    rw [law fun n p => gaussianReal 0 (1 + eigenError w a (n, p)).toNNReal]
    unfold endsJoint
    congr 1
    funext n
    exact (endpointsLaw_diagonal' n.succ_pos hw hL ha ((n : ℝ) + 1) (by push_cast; ring)).symm
  rw [e1] at hQe hQb
  rw [e2] at hQe
  exact ⟨Q, hQ, hQe, hQb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (eigenError_square_sum hw hL ha).2))⟩

/-- Rebuilt paths of all modes in all bands. -/
def paths (w : ℝ) (a : Fin m → ℝ) (p : (ℕ → Ends m) × (ℕ → Fin m → C(ℝ, ℝ))) (n : ℕ) :
    Fin m → C(ℝ, ℝ) := rebuild (n + 1) w a (p.1 n, p.2 n)

theorem measurable_paths (w : ℝ) (a : Fin m → ℝ) : Measurable (paths w a) :=
  measurable_pi_iff.2 fun n => (measurable_rebuild (n + 1) w a).comp (by fun_prop)

theorem paths_law (α : ℕ → Measure (Ends m)) [∀ n, IsProbabilityMeasure (α n)] (w : ℝ)
    (a : Fin m → ℝ) {T : (Fin m → C(ℝ, ℝ)) → Fin m → C(ℝ, ℝ)} (hT : Measurable T) :
    ((Measure.infinitePi α).prod (noise m w)).map (fun p n => T (paths w a p n)) =
      Measure.infinitePi fun n => ((α n).prod (bridges m (n + 1) w)).map
        (fun p => T (rebuild (n + 1) w a p)) := by
  have hn (n : ℕ) := hT.comp (measurable_rebuild (n + 1) w a)
  have h := Measure.infinitePi_map_pi (fun n => (α n).prod (bridges m (n + 1) w)) hn
  have hm : Measurable fun (x : ℕ → Ends m × (Fin m → C(ℝ, ℝ))) n =>
      (T ∘ rebuild (n + 1) w a) (x n) :=
    measurable_pi_iff.2 fun n => (hn n).comp (measurable_pi_apply n)
  rw [← zip_law, Measure.map_map hm (by fun_prop)] at h
  exact h

theorem paths_product {w : ℝ} (hw : 0 < w) (a : Fin m → ℝ) :
    ((endsStd m).prod (noise m w)).map (fun p i n => paths w a p n i) =
      Measure.pi fun _ : Fin m => Sine.modeMeasure := by
  have h := paths_law (m := m) (fun _ => stdGaussian (Ends m)) w a measurable_id
  simp only [id, rebuild_product (Nat.succ_pos _) hw a] at h
  have hs := swap_law (m := m) (fun n => modeLaw 2 (n + 1))
  rw [← h, Measure.map_map (by fun_prop) (measurable_paths w a)] at hs
  exact hs

/-- The bandwise frozen family is that of one sequence of modes. -/
theorem paths_joint {w L : ℝ} (hw : 0 < w) (hL : 0 ≤ L) {a : Fin m → ℝ}
    (ha : SeparatedBands w L a) :
    ((endsJoint w a).prod (noise m w)).map (fun p n i => freeze w (a i) (paths w a p n i)) =
      Sine.modeMeasure.map (fun A n i => freeze w (a i) (A n)) := by
  have hT : Measurable fun (X : Fin m → C(ℝ, ℝ)) i => freeze w (a i) (X i) :=
    measurable_pi_iff.2 fun i => (measurable_freeze w (a i)).comp (measurable_pi_apply i)
  have h := paths_law (fun n => endpointsLaw (n + 1) w a) w a hT
  simp only [rebuild_joint (Nat.succ_pos _) hw hL ha] at h
  refine h.trans ?_
  exact (Measure.infinitePi_map_pi (fun n => modeLaw 2 (n + 1)) fun n =>
    measurable_pi_iff.2 fun i => measurable_freeze w (a i)).symm

end CriticalFK.P200
