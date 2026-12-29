import CriticalFK.P1754Lattice
import CriticalFK.P1754Layer
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1429
import CriticalFK.P1431Total

/-! P1754: the limit of the normalizer of the nuisance stage. With the duration cutoff m it is `low m`, a
continuous function of the base point; without the cutoff it is `top`. Off finitely many hyperplanes of
base points the two are uniformly close. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1754
open I01 P1298 P1429 P1428

theorem sweepLimit (m : ℕ) : IsSweepLimit m (P1426.limitLayer m) := by
  open P1426 in
  refine ⟨P1426.limit_ne_zero m, P1426.limit_continuous m, fun P z ζ hP1 hP hz =>
    ⟨fun j => layer_finite m (hP1 j) (z j), inferInstance, fun f => ?_⟩⟩
  simp only [P1426.limit_integral]
  refine Tendsto.congr (fun j => (P1426.layer_integral m (hP1 j) (z j) f).symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun j => ?_) ?_
    (P1426.box_integrable (2 * ((m : ℝ) + 1) + 1) ((P1426.densBound m + 1) * ‖f‖)) ?_
  · have hs : Measurable fun t : ℝ => S12.stepCount (P j) t := by
      unfold S12.stepCount; fun_prop
    exact ((measurable_of_countable
      (P1426.lengthTerm m (P j) (z j) f)).comp hs).aestronglyMeasurable
  · filter_upwards [P1426.term_bound m hP1 hP hz f] with j hj
    filter_upwards [P1426.ae_positive] with t ht
    exact hj t ht.le
  · filter_upwards [P1426.ae_positive] with t ht
    exact P1426.term_tendsto m hP1 hP hz f ht

variable (c : FiniteChartCode)

/-- Mass of all sweeps at given real coordinates, with the cutoff. -/
def lowAt (m : ℕ) (y : Fin c.firsts → ℝ) : ℝ≥0∞ :=
  ∏ i, P1429.limitLayer c (P1426.limitLayer m) y i univ
def topAt (y : Fin c.firsts → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then 1 else full (endsReal c y i)
def singAt (y : Fin c.firsts → ℝ) : ℝ≥0∞ :=
  ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then 1 else ends (endsReal c y i)

theorem kernel_univ (m : ℕ) (u : Coord c) :
    sweepKernel c (sweepLimit m) u univ = lowAt c m u.2 := by
  have : ∀ i, IsFiniteMeasure (P1429.limitLayer c (P1426.limitLayer m) u.2 i) := fun i =>
    (limitLayer_weak (sweepLimit m) (fun _ => u.2) u.2 tendsto_const_nhds i).2.1
  rw [sweepKernel_apply, Measure.pi_univ]; rfl

theorem low_measurable (m : ℕ) : Measurable fun u : Coord c => lowAt c m u.2 := by
  simp only [← kernel_univ]
  exact (sweepKernel c (sweepLimit m)).measurable_coe MeasurableSet.univ

theorem low_ne (m : ℕ) (y) : lowAt c m y ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => limitLayer_ne (sweepLimit m) y i

theorem low_bound (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ y, lowAt c m y ≤ ENNReal.ofReal D := by
  obtain ⟨B, P₀, hB0, hB⟩ := layer_bound P1427.Gap2_of m
  let D : ℝ := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  refine ⟨D ^ c.key.schema.sweeps, by positivity, fun y => ?_⟩
  have := fun i => (limitLayer_weak (sweepLimit m) (fun _ => y) y tendsto_const_nhds i).2.1
  have h := pi_bound (P1429.limitLayer c (P1426.limitLayer m) y) hD0 (limitLayer_mass hD
    (fun ζ => (limit_bound (sweepLimit m) hB hB0 ζ).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))) y)
  rwa [Measure.pi_univ] at h

theorem low_le_top (m : ℕ) (y) : lowAt c m y ≤ topAt c y := by
  refine Finset.prod_le_prod fun i _ => ?_
  unfold P1429.limitLayer
  split_ifs
  · simp
  · exact layer_le m _

/-- Constant of the error. -/
def errC : ℝ≥0∞ := (1 + 2 * max all 1) ^ c.key.schema.sweeps

theorem errC_ne : errC c ≠ ∞ := by
  have : max all 1 ≠ ∞ := (max_lt all_finite ENNReal.one_lt_top).ne
  unfold errC; finiteness

theorem top_le (m : ℕ) (y) : topAt c y ≤ lowAt c m y + tail m * (errC c * singAt c y) := by
  have h := prod_close (Finset.univ : Finset (Fin c.key.schema.sweeps))
    (fun i => P1429.limitLayer c (P1426.limitLayer m) y i univ)
    (fun i => if c.sweepRetained i.val then 1 else full (endsReal c y i))
    (fun i => if c.sweepRetained i.val then 1 else ends (endsReal c y i)) (tail m) (max all 1)
    ((tail_le m).trans (le_max_left _ _)) (fun i => ?_) (fun i => ?_)
  · rwa [Finset.card_univ, Fintype.card_fin] at h
  · unfold P1429.limitLayer
    split_ifs
    · simp
    · exact full_close m _
  · unfold P1429.limitLayer
    split_ifs
    · simp
    · exact ((layer_le m _).trans (full_le _)).trans (mul_le_mul_left (le_max_left _ _) _)

/-- The singular factors belong to different coordinates. -/
theorem sing_coordinates : ∃ Q : Finset (Fin c.firsts), ∀ y, singAt c y = ∏ k ∈ Q, sing (y k) := by
  obtain ⟨φ, hφ, hv⟩ := P1431.sweep_coordinates c
  have key : ∀ (q : S12.CoordinateKey) (k : Fin c.firsts), (∀ Y : F07.IntVec c.firsts,
      firstValue c Y q = Y k) → ∀ y, firstReal c y q = y k := by
    intro q k h y
    by_cases hq : ∃ i : Fin c.firsts, c.key.schema.first[i] = q
    · have h1 := h (Pi.single k 1)
      simp only [firstValue, dite_eq_left hq, Pi.single_eq_same] at h1
      have h2 : hq.choose = k := by
        by_contra hn
        rw [Pi.single_eq_of_ne hn] at h1; exact zero_ne_one h1
      simp only [firstReal, dite_eq_left hq, h2]
    · have h1 := h (Pi.single k 1)
      simp only [firstValue, dite_eq_right hq, Pi.single_eq_same] at h1
      exact absurd h1 zero_ne_one
  refine ⟨Finset.univ.image φ, fun y => ?_⟩
  rw [Finset.prod_image fun _ _ _ _ h => hφ h, Fintype.prod_sum_type, ← Finset.prod_mul_distrib,
    singAt, ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin c.key.schema.sweeps =>
      ¬ c.sweepRetained i.val)]
  have e2 : ∏ i : {i : Fin c.key.schema.sweeps // ¬ ¬ c.sweepRetained i.val},
      (if c.sweepRetained i.1.val then 1 else ends (endsReal c y i.1)) = 1 :=
    Finset.prod_eq_one fun i _ => ite_eq_left (not_not.1 i.2)
  rw [e2, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ite_eq_right i.2, ends, endsReal]
  dsimp only
  rw [key _ _ fun Y => (hv Y i).1, key _ _ fun Y => (hv Y i).2]

end CriticalFK.P1754
