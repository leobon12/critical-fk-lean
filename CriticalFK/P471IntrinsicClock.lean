import CriticalFK.P471DyadicClock
import CriticalFK.P230Good
import CriticalFK.P151Readout

/-! The intrinsic dyadic clock suffices to recover the clock at every raw time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S07 P230

theorem intrinsic_tendsto {v : CornerPath} (h : IntrinsicClock v)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) (a : Side) :
    Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * S07.positiveCount v a
      ((1 / 2 : ℝ) ^ n) t) atTop (𝓝 (t : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(h t ht a).2 ε hε] with n hn
  simpa only [Real.dist_eq] using hn t le_rfl

theorem count_initial {v : CornerPath} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < v.1) {ε : ℝ} (hε : 0 < ε) (a : Side) :
    S11.positiveJumpCount v a 0 t ε ∅ = S07.positiveCount v a ε t := by
  rw [P151.count_eq v a ht hε]
  unfold S11.positiveJumpCount P229.bigJumps
  congr 2
  ext u
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  exact ⟨fun h => ⟨h.1, h.2.2⟩,
    fun h => ⟨h.1, (ENNReal.coe_le_coe.2 h.1.2).trans_lt ht, h.2⟩⟩

variable {d : MarkedD} {g : Geometry}

theorem big_dyadic_tendsto (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g))))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * (big d g t ((1 / 2 : ℝ) ^ n)).ncard)
      atTop (𝓝 (2 * (t : ℝ))) := by
  have h := (intrinsic_tendsto hI ht .left).add (intrinsic_tendsto hI ht .right)
  rw [← two_mul] at h
  refine h.congr fun n => ?_
  rw [(big_count hM t (by positivity : 0 < (1 / 2 : ℝ) ^ n)).2,
    S11.bothPositiveCount, count_initial ht (by positivity), count_initial ht (by positivity)]
  ring

theorem window_dyadic_tendsto (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g))))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n *
      cnt (size d g) {j | j ∈ posi d g ∧ qT d g j ≤ t} ((1 / 2 : ℝ) ^ n))
      atTop (𝓝 (t : ℝ)) := by
  have h := big_dyadic_tendsto hM hI ht
  have h' := (h.comp (tendsto_add_atTop_nat 1)).sub (h.const_mul (1 / 2))
  have he : 2 * (t : ℝ) - 1 / 2 * (2 * t) = t := by ring
  rw [he] at h'
  rw [← tendsto_add_atTop_iff_nat 1]
  refine h'.congr fun n => ?_
  dsimp only [Function.comp_def]
  set ε : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hε : 0 < ε := by positivity
  have e : (1 / 2 : ℝ) ^ n = 2 * ε := by dsimp [ε]; rw [pow_succ]; ring
  obtain ⟨f1, -⟩ := big_count hM t hε
  obtain ⟨f2, -⟩ := big_count hM t (mul_pos two_pos hε)
  have hs : big d g t (2 * ε) ⊆ big d g t ε := fun j hj =>
    ⟨hj.1, hj.2.1, lt_of_le_of_lt (by linarith) hj.2.2⟩
  have es : {j | j ∈ {j | j ∈ posi d g ∧ qT d g j ≤ t} ∧
      size d g j ∈ Ioc ε (2 * ε)} = big d g t ε \ big d g t (2 * ε) := by
    ext j
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, fun k => k.2.2.not_ge h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h2⟩, h3, not_lt.1 fun k => h4 ⟨h1, h2, k⟩⟩
  change 2 * ε * _ - 1 / 2 * (2 * (1 / 2 : ℝ) ^ n * _) = 2 * ε * _
  rw [e, cnt, es, ncard_sdiff hs f2, Nat.cast_sub (ncard_le_ncard hs f1)]
  ring

def DyadicKey (d : MarkedD) (g : Geometry) : Prop := ∀ s, Tendsto
  (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n *
    cnt (size d g) (born (posi d g) (rawT d g) s) ((1 / 2 : ℝ) ^ n))
  atTop (𝓝 (quantumClock 2 d g s))

theorem dyadicKey_of (hM : MatchedJumps (cutReadout 2 (d, g)))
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
  · refine Set.Finite.of_injOn (f := fun n => ((cutReadout 2 (d, g)).exploration.offspring n).map
      PinchDisk.side) (t := (univ : Set (Option Bool))) (fun _ _ => mem_univ _) ?_ finite_univ
    rintro n ⟨hn, h1⟩ m ⟨hm, h2⟩ he
    obtain ⟨-, c, hc, ht, -⟩ := posi_jump hM hn
    obtain ⟨-, e, he', ht', -⟩ := posi_jump hM hm
    simp only [hc, he', Option.map_some, Option.some.injEq] at he
    exact jump_unique hM hc he' (by rw [ht, ht', h1, h2]) he

#print axioms dyadicKey_of
end CriticalFK.P471
