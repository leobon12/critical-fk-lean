import CriticalFK.P474DyadicClock
import CriticalFK.P230Good
import CriticalFK.P151Readout

/-! The intrinsic clock gives the dyadic counting hypothesis for raw cuts. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05 S07 P230

theorem intrinsic_count_tendsto {v : CornerPath} (hv : IntrinsicClock v)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) (a : Side) :
    Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n *
      S07.positiveCount v a ((1 / 2 : ℝ) ^ n) t) atTop (𝓝 (t : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(hv t ht a).2 ε hε] with n hn
  simpa only [Real.dist_eq] using hn t le_rfl

theorem count_side_eq {v : CornerPath} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < v.1) (a : Side) {ε : ℝ} (hε : 0 < ε) :
    S11.positiveJumpCount v a 0 t ε ∅ = S07.positiveCount v a ε t := by
  rw [P151.count_eq v a ht hε]
  unfold S11.positiveJumpCount P229.bigJumps
  congr 2
  ext u
  exact ⟨fun h => ⟨h.1, h.2.2.1⟩,
    fun h => ⟨h.1, (ENNReal.coe_le_coe.2 h.1.2).trans_lt ht, h.2,
      Finset.notMem_empty _⟩⟩

theorem intrinsic_both_tendsto {v : CornerPath} (hv : IntrinsicClock v)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n *
      S11.bothPositiveCount v 0 t ((1 / 2 : ℝ) ^ n) ∅) atTop (𝓝 (t : ℝ)) := by
  have h := ((intrinsic_count_tendsto hv ht .left).add
    (intrinsic_count_tendsto hv ht .right)).div_const 2
  convert h using 1
  · funext n
    rw [S11.bothPositiveCount, count_side_eq ht .left (by positivity),
      count_side_eq ht .right (by positivity)]
    ring
  · congr 1
    ring

theorem window_dyadic_tendsto {d : MarkedD} {g : Geometry}
    (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < duration 2 d g) :
    Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n *
      cnt (size d g) {k | k ∈ posi d g ∧ qT d g k ≤ t} ((1 / 2 : ℝ) ^ n))
      atTop (𝓝 (t : ℝ)) := by
  have h1 := intrinsic_both_tendsto hI ht
  have h2 := ((h1.comp (tendsto_add_atTop_nat 1)).const_mul 2).sub h1
  rw [show 2 * (t : ℝ) - t = t by ring] at h2
  have h3 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ (n + 1) *
      cnt (size d g) {k | k ∈ posi d g ∧ qT d g k ≤ t} ((1 / 2 : ℝ) ^ (n + 1)))
      atTop (𝓝 (t : ℝ)) := by
    refine h2.congr fun n => ?_
    let ε : ℝ := (1 / 2 : ℝ) ^ (n + 1)
    have hε : 0 < ε := by positivity
    have he : (1 / 2 : ℝ) ^ n = 2 * ε := by dsimp [ε]; rw [pow_succ]; ring
    obtain ⟨f1, e1⟩ := big_count hM t hε
    obtain ⟨f2, e2⟩ := big_count hM t (mul_pos two_pos hε)
    have hsub : big d g t (2 * ε) ⊆ big d g t ε := fun k hk =>
      ⟨hk.1, hk.2.1, lt_of_le_of_lt (by linarith) hk.2.2⟩
    have e3 : {k | k ∈ {k | k ∈ posi d g ∧ qT d g k ≤ t} ∧
        size d g k ∈ Ioc ε (2 * ε)} = big d g t ε \ big d g t (2 * ε) := by
      ext k
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨h1, h2, h3⟩, fun h => h.2.2.not_ge h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h2⟩, h3, not_lt.1 fun h => h4 ⟨h1, h2, h⟩⟩
    change 2 * (ε * S11.bothPositiveCount _ 0 t ε ∅) -
      (1 / 2 : ℝ) ^ n * S11.bothPositiveCount _ 0 t ((1 / 2 : ℝ) ^ n) ∅ = _
    rw [he, ← e1, ← e2]
    change _ = 2 * ε * cnt _ _ ε
    unfold cnt
    rw [e3, ncard_sdiff hsub f2, Nat.cast_sub (ncard_le_ncard hsub f1)]
    ring
  exact (tendsto_add_atTop_iff_nat 1).1 h3

def DyadicKey (d : MarkedD) (g : Geometry) : Prop :=
  ∀ s : ℝ≥0, Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n *
    cnt (size d g) (born (posi d g) (rawT d g) s) ((1 / 2 : ℝ) ^ n))
      atTop (𝓝 (quantumClock 2 d g s))

theorem dyadicKey_of {d : MarkedD} {g : Geometry}
    (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) (hL : Late d g) :
    DyadicKey d g := by
  intro s
  rw [clock_eq]
  refine raw_dyadic_clock_of (q := qT d g) (ζ := duration 2 d g)
    (fun n _ => by rw [qT, clock_eq]) (fun n hn => ?_) (fun n hn => ?_)
    (fun t => ?_) (fun t ht => window_dyadic_tendsto hM hI ht) hL s
  · obtain ⟨a, c, -, -, -, hj, -⟩ := posi_jump hM hn
    exact hj.1
  · obtain ⟨a, c, -, -, -, hj, -⟩ := posi_jump hM hn
    exact hj.2.1
  · refine Set.Finite.of_injOn
      (f := fun n => ((cutReadout 2 (d, g)).exploration.offspring n).map PinchDisk.side)
      (t := (univ : Set (Option Bool))) (fun _ _ => mem_univ _) ?_ finite_univ
    rintro n ⟨hn, h1⟩ m ⟨hm, h2⟩ h
    obtain ⟨-, c, hc, ht, -⟩ := posi_jump hM hn
    obtain ⟨-, e, he, ht', -⟩ := posi_jump hM hm
    simp only [hc, he, Option.map_some, Option.some.injEq] at h
    exact jump_unique hM hc he (by rw [ht, ht', h1, h2]) h

end CriticalFK.P474
