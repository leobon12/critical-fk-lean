import CriticalFK.P05CeilingCrossing
import CriticalFK.P05BoundaryBallot

noncomputable section
open Set
namespace CriticalFK.P05.Boundary

/-- Locate the first failing time block. All preceding times obey the barrier. -/
lemma first_crossing_block {X : Type*} (F : ℝ → X → ℝ) (K : Set X)
    {d M b : ℝ} (hd : 0 < d) (hb : M ≤ b)
    (hinit : ∀ t ∈ Icc (0 : ℝ) (3 * d), ∀ x ∈ K, F t x ≤ M)
    (hbad : ∃ t ≥ (0 : ℝ), ∃ x ∈ K, slope * t + b < F t x) :
    ∃ n : ℕ, ∃ t ∈ Icc (((n : ℝ) + 3) * d) (((n : ℝ) + 4) * d),
      ∃ x ∈ K, slope * t + b < F t x ∧
      ∀ u ∈ Icc (0 : ℝ) (((n : ℝ) + 1) * d), ∀ y ∈ K,
        F u y ≤ slope * u + b := by
  classical
  let A : ℕ → Prop := fun n => ∃ t ∈ Icc (0 : ℝ) (((n : ℝ) + 4) * d),
    ∃ x ∈ K, slope * t + b < F t x
  have hex : ∃ n, A n := by
    obtain ⟨t, ht, x, hx, htx⟩ := hbad
    obtain ⟨n, hn⟩ := exists_nat_gt (t / d)
    refine ⟨n, t, ⟨ht, ?_⟩, x, hx, htx⟩
    have := (div_lt_iff₀ hd).1 hn
    nlinarith
  let n := Nat.find hex
  have hpast : ∀ u ∈ Icc (0 : ℝ) (((n : ℝ) + 3) * d), ∀ y ∈ K,
      F u y ≤ slope * u + b := by
    intro u hu y hy
    by_cases hn : n = 0
    · have hu' : u ≤ 3 * d := by simpa [hn] using hu.2
      have := hinit u ⟨hu.1, hu'⟩ y hy
      nlinarith [hu.1, slope_pos]
    · by_contra! hfail
      have hm : n - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide)
      apply Nat.find_min hex hm
      refine ⟨u, ⟨hu.1, ?_⟩, y, hy, hfail⟩
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
      rw [Nat.cast_sub hn1, Nat.cast_one]
      nlinarith [hu.2]
  obtain ⟨t, ht, x, hx, htx⟩ := Nat.find_spec hex
  have htlow : ((n : ℝ) + 3) * d ≤ t := by
    by_contra! hlt
    have := hpast t ⟨ht.1, hlt.le⟩ x hx
    linarith
  refine ⟨n, t, ⟨htlow, ht.2⟩, x, hx, htx, ?_⟩
  intro u hu y hy
  exact hpast u ⟨hu.1, by nlinarith [hu.2]⟩ y hy



open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open LQGMetric DFGPS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

def ceilingBad (H : ℝ → ℂ → Ω → ℝ) (K : Set ℂ) (b : ℝ) : Set Ω :=
  {ω | ∃ t ≥ (0 : ℝ), ∃ x ∈ K, slope * t + b < H (Real.exp (-t)) x ω}

def ceilingCell (H : ℝ → ℂ → Ω → ℝ) (n : ℕ) (w : ℂ) (L a : ℝ) : Set Ω :=
  {ω | (∀ u ≤ ceilingTime n,
      H (Real.exp (-(u : ℝ))) w ω - H 1 w ω < L + slope * u) ∧
    a ≤ H (4 * ceilingRadius n) w ω - H 1 w ω +
      blockSup H (ceilingRadius n) w 1 ω - slope * ceilingTime n}

lemma ceiling_bad_subset_cell_union (hH : IsCircleAvgVersion h P H)
    (K : Set ℂ) (m : ℕ → ℕ) (w : ∀ n, Fin (m n) → ℂ)
    (hw : ∀ n i, w n i ∈ K)
    (hnet : ∀ n x, x ∈ K → ∃ i, ‖x - w n i‖ ≤ ceilingRadius n)
    {M b : ℝ} (hb : M ≤ b) :
    ceilingInitial H K M ∩ ceilingBad H K b ⊆
      ⋃ n, ⋃ i, ceilingCell H n (w n i) (b + M + 1) (b - M) := by
  intro ω hω
  obtain ⟨n, t, ht, x, hx, htx, hpast⟩ := first_crossing_block
    (fun t x => H (Real.exp (-t)) x ω) K (Real.log_pos (by norm_num)) hb
    (fun t ht x hx => (le_abs_self _).trans (hω.1 t ht x hx)) hω.2
  obtain ⟨i, hi⟩ := hnet n x hx
  have hbase : |H 1 (w n i) ω| ≤ M := by
    simpa using hω.1 0 ⟨le_rfl, by positivity⟩ (w n i) (hw n i)
  have hbase' := abs_le.1 hbase
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, ?_⟩⟩
  constructor
  · intro u hu
    have hp := hpast u ⟨u.2, hu⟩ (w n i) (hw n i)
    linarith
  · have ho := circleBlock_dominates hH (ceilingRadius_pos n)
      (ceilingRadius_interval ht) hi ω
    have htime : (ceilingTime n : ℝ) ≤ t := by
      change ((n : ℝ) + 1) * Real.log 2 ≤ t
      nlinarith [ht.1, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    change b - M ≤ _
    nlinarith [slope_pos]

end CriticalFK.P05.Boundary
