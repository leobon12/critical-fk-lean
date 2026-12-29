import CriticalFK.P471IntrinsicClock

/-! Order properties of the recovered dyadic clock and its right inverse. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S07 P230
variable {d : MarkedD} {g : Geometry}

theorem DyadicKey.nonneg (hK : DyadicKey d g) (s : ℝ≥0) :
    0 ≤ quantumClock 2 d g s := by
  exact ge_of_tendsto (hK s) (Eventually.of_forall fun _ => by unfold cnt; positivity)

theorem positive_clock (hM : MatchedJumps (cutReadout 2 (d, g)))
    {n : ℕ} (hn : n ∈ posi d g) : 0 < quantumClock 2 d g (rawT d g n) := by
  obtain ⟨a, c, -, -, -, hj, -⟩ := posi_jump hM hn
  exact Real.toNNReal_pos.1 hj.1

theorem DyadicKey.windows (hK : DyadicKey d g)
    (hM : MatchedJumps (cutReadout 2 (d, g))) (hL : Late d g) (s : ℝ≥0) :
    ∀ᶠ m : ℕ in atTop, {n | n ∈ born (posi d g) (rawT d g) s ∧
      size d g n ∈ Ioc ((1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)}.Finite := by
  obtain ⟨n, hn, hsn⟩ := hL s
  filter_upwards [(hK (rawT d g n)).eventually (lt_mem_nhds (positive_clock hM hn))] with m hm
  have hf : {j | j ∈ born (posi d g) (rawT d g) (rawT d g n) ∧
      size d g j ∈ Ioc ((1 / 2 : ℝ) ^ m) (2 * (1 / 2 : ℝ) ^ m)}.Finite := by
    by_contra h
    unfold cnt at hm
    rw [Set.Infinite.ncard h] at hm
    simp at hm
  exact hf.subset fun j hj => ⟨born_mono hsn.le hj.1, hj.2⟩

theorem DyadicKey.monotone (hK : DyadicKey d g)
    (hM : MatchedJumps (cutReadout 2 (d, g))) (hL : Late d g) :
    Monotone (quantumClock 2 d g) := by
  intro s t hst
  refine le_of_tendsto_of_tendsto (hK s) (hK t) ?_
  filter_upwards [hK.windows hM hL t] with m hm
  exact mul_le_mul_of_nonneg_left (cnt_le (born_mono hst) hm) (by positivity)

theorem positive_clock_fiber (hM : MatchedJumps (cutReadout 2 (d, g))) (t : ℝ≥0) :
    {n | n ∈ posi d g ∧ qT d g n = t}.Finite := by
  refine Set.Finite.of_injOn (f := fun n => ((cutReadout 2 (d, g)).exploration.offspring n).map
    PinchDisk.side) (t := (univ : Set (Option Bool))) (fun _ _ => mem_univ _) ?_ finite_univ
  rintro n ⟨hn, h1⟩ m ⟨hm, h2⟩ he
  obtain ⟨-, c, hc, ht, -⟩ := posi_jump hM hn
  obtain ⟨-, e, he', ht', -⟩ := posi_jump hM hm
  simp only [hc, he', Option.map_some, Option.some.injEq] at he
  exact jump_unique hM hc he' (by rw [ht, ht', h1, h2]) he

/-- Infinitely many cuts in a raw interval force strict growth of the clock. -/
theorem DyadicKey.strict (hK : DyadicKey d g)
    (hM : MatchedJumps (cutReadout 2 (d, g))) (hL : Late d g)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hcuts : {n | n ∈ posi d g ∧ rawT d g n ∈ Icc s t}.Infinite) :
    quantumClock 2 d g s < quantumClock 2 d g t := by
  refine lt_of_le_of_ne (hK.monotone hM hL hst) ?_
  intro he
  apply hcuts
  refine (positive_clock_fiber hM (quantumClock 2 d g s).toNNReal).subset ?_
  intro n hn
  refine ⟨hn.1, congrArg Real.toNNReal ?_⟩
  exact le_antisymm ((hK.monotone hM hL hn.2.2).trans he.ge)
    (hK.monotone hM hL hn.2.1)

/-- Dense positive cuts immediately after a raw time identify the right inverse there. -/
theorem complete_of_cuts (hK : DyadicKey d g)
    (hM : MatchedJumps (cutReadout 2 (d, g))) (hL : Late d g)
    (s : ℝ≥0)
    (hcuts : ∀ t, s < t → {n | n ∈ posi d g ∧ rawT d g n ∈ Icc s t}.Infinite) :
    completeAt 2 d g (quantumClock 2 d g s).toNNReal = s := by
  have he : ((quantumClock 2 d g s).toNNReal : ℝ) = quantumClock 2 d g s :=
    Real.coe_toNNReal _ (hK.nonneg s)
  have hgt : ∀ t, s < t → ((quantumClock 2 d g s).toNNReal : ℝ) < quantumClock 2 d g t := by
    intro t ht
    rw [he]
    exact hK.strict hM hL ht.le (hcuts t ht)
  have hne : {t | ((quantumClock 2 d g s).toNNReal : ℝ) < quantumClock 2 d g t}.Nonempty :=
    ⟨s + 1, hgt _ (lt_add_of_pos_right _ zero_lt_one)⟩
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    exact csInf_le (OrderBot.bddBelow _) (hgt t ht)
  · apply le_csInf hne
    intro t ht
    rw [mem_ofPred_eq, he] at ht
    exact le_of_not_gt fun h => ht.not_ge (hK.monotone hM hL h.le)

#print axioms complete_of_cuts
end CriticalFK.P471
