import CriticalFK.P230Run
import CriticalFK.S07DefsEndpoints

/-! P230: matched jumps and the uniform clock of the length path give the law of large numbers
at every raw time; a simple completed trunk has positive births at arbitrarily late raw times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S05 S07 S11

variable {d : MarkedD} {g : Geometry}

/-- The jump time of the cut `n` in the recovered clock. -/
def qT (d : MarkedD) (g : Geometry) (n : ℕ) : ℝ≥0 := (quantumClock 2 d g (rawT d g n)).toNNReal

theorem toBool_inj : Function.Injective S07.toBool := by
  intro a b h; cases a <;> cases b <;> simp_all [S07.toBool]

theorem posi_jump (hM : MatchedJumps (cutReadout 2 (d, g))) {n : ℕ} (hn : n ∈ posi d g) :
    ∃ a c, (cutReadout 2 (d, g)).exploration.offspring n = some c ∧ c.time = qT d g n ∧
      c.side = toBool a ∧ IsJump (branchPath (cutReadout 2 (d, g))) (qT d g n, a) ∧
      size d g n = sideJump (branchPath (cutReadout 2 (d, g))) a (qT d g n) := by
  obtain ⟨c, hc, hp⟩ := hn
  obtain ⟨-, e1, e2⟩ := raw_fields hc
  have ho : (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g c) := by
    show (rawCut 2 d g n).map _ = _
    rw [hc]; rfl
  have et : (pinchChild 2 d g c).time = qT d g n := by
    show (quantumClock 2 d g c.time).toNNReal = _
    rw [e1]; rfl
  obtain ⟨a, h1, h2, h3, h4⟩ := hM.1 n _ ho
  rw [et] at h2 h3 h4
  refine ⟨a, _, ho, et, h1.symm, h2, ?_⟩
  rw [← e2]
  exact h3.trans (abs_of_pos (h4.1 hp))

theorem jump_posi (hM : MatchedJumps (cutReadout 2 (d, g))) {u : ℝ≥0} {a : Side}
    (hj : IsJump (branchPath (cutReadout 2 (d, g))) (u, a))
    (hp : 0 < sideJump (branchPath (cutReadout 2 (d, g))) a u) :
    ∃ n ∈ posi d g, qT d g n = u ∧ ∃ c, (cutReadout 2 (d, g)).exploration.offspring n = some c ∧
      c.side = toBool a := by
  obtain ⟨n, ⟨c, hc, h1, h2⟩, -⟩ := hM.2 _ hj
  dsimp only at h1 h2
  obtain ⟨a', h3, -, -, h4⟩ := hM.1 n c hc
  obtain rfl : a' = a := toBool_inj (h3.trans h2)
  have hpos : c.positive = true := h4.2 (by rw [h1]; exact hp)
  have hc' := hc
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some c at hc
  obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.1 hc
  refine ⟨n, ⟨c₀, hc₀, hpos⟩, ?_, _, hc', h2⟩
  rw [← h1]
  show _ = (quantumClock 2 d g c₀.time).toNNReal
  rw [(raw_fields hc₀).2.1]; rfl

/-- Two cuts with the same jump time and side are equal. -/
theorem jump_unique (hM : MatchedJumps (cutReadout 2 (d, g))) {n m : ℕ} {c e : PinchDisk S05.D}
    (hc : (cutReadout 2 (d, g)).exploration.offspring n = some c)
    (he : (cutReadout 2 (d, g)).exploration.offspring m = some e)
    (ht : c.time = e.time) (hs : c.side = e.side) : n = m := by
  obtain ⟨a, h1, h2, -⟩ := hM.1 n c hc
  exact (hM.2 _ h2).unique ⟨c, hc, rfl, h1.symm⟩ ⟨e, he, ht.symm, hs.symm.trans h1.symm⟩

/-- Positive cuts up to time `t` with size above `ε`. -/
def big (d : MarkedD) (g : Geometry) (t : ℝ≥0) (ε : ℝ) : Set ℕ :=
  {n | n ∈ posi d g ∧ qT d g n ≤ t ∧ ε < size d g n}

def bigS (d : MarkedD) (g : Geometry) (t : ℝ≥0) (ε : ℝ) (a : Side) : Set ℕ :=
  {n | n ∈ big d g t ε ∧ ∃ c, (cutReadout 2 (d, g)).exploration.offspring n = some c ∧
    c.side = toBool a}

theorem jump_set (hM : MatchedJumps (cutReadout 2 (d, g))) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε)
    (a : Side) : BijOn (qT d g) (bigS d g t ε a)
      {u : ℝ≥0 | u ∈ Ioc 0 t ∧ (u : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1 ∧
        ε < sideJump (branchPath (cutReadout 2 (d, g))) a u ∧ (u, a) ∉ (∅ : Finset (ℝ≥0 × Side))} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n ⟨⟨hn, h1, h2⟩, c, hc, hs⟩
    obtain ⟨a', c', hc', -, hs', hj, hz⟩ := posi_jump hM hn
    obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
    obtain rfl : a' = a := toBool_inj (hs'.symm.trans hs)
    exact ⟨⟨hj.1, h1⟩, hj.2.1, hz ▸ h2, Finset.notMem_empty _⟩
  · rintro n ⟨⟨hn, -, -⟩, c, hc, hs⟩ m ⟨⟨hm, -, -⟩, e, he, hs'⟩ h
    obtain ⟨-, c', hc', ht, -⟩ := posi_jump hM hn
    obtain ⟨-, e', he', ht', -⟩ := posi_jump hM hm
    obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
    obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
    exact jump_unique hM hc he (ht.trans (h.trans ht'.symm)) (hs.trans hs'.symm)
  · rintro u ⟨h1, h2, h3, -⟩
    have h0 := hε.trans h3
    obtain ⟨n, hn, rfl, c, hc, hs⟩ := jump_posi hM (a := a) ⟨h1.1, h2, h0.ne'⟩ h0
    refine ⟨n, ⟨⟨hn, h1.2, ?_⟩, c, hc, hs⟩, rfl⟩
    obtain ⟨a', c', hc', -, hs', -, hz⟩ := posi_jump hM hn
    obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
    obtain rfl : a' = a := toBool_inj (hs'.symm.trans hs)
    rw [hz]; exact h3

theorem big_count (hM : MatchedJumps (cutReadout 2 (d, g))) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    (big d g t ε).Finite ∧ ((big d g t ε).ncard : ℝ) =
      bothPositiveCount (branchPath (cutReadout 2 (d, g))) 0 t ε ∅ := by
  have hu : big d g t ε = bigS d g t ε .left ∪ bigS d g t ε .right := by
    ext n
    refine ⟨fun hn => ?_, fun hn => hn.elim (·.1) (·.1)⟩
    obtain ⟨a, c, hc, -, hs, -⟩ := posi_jump hM hn.1
    cases a
    · exact .inl ⟨hn, c, hc, hs⟩
    · exact .inr ⟨hn, c, hc, hs⟩
  have hf : ∀ a, (bigS d g t ε a).Finite := fun a =>
    (jump_set hM t hε a).finite_iff_finite.2 ((P229.finite_bigJumps
      (P164.coord_cadlag a (branchPath (cutReadout 2 (d, g))).2) hε t).subset
        fun u hu => ⟨hu.1, hu.2.2.1⟩)
  have hd : Disjoint (bigS d g t ε .left) (bigS d g t ε .right) := by
    refine disjoint_left.2 ?_
    rintro n ⟨-, c, hc, hs⟩ ⟨-, e, he, hs'⟩
    obtain rfl : c = e := Option.some.inj (hc.symm.trans he)
    have := toBool_inj (hs.symm.trans hs')
    cases this
  refine ⟨hu ▸ (hf _).union (hf _), ?_⟩
  rw [hu, ncard_union_eq hd (hf _) (hf _), Nat.cast_add]
  unfold bothPositiveCount positiveJumpCount
  rw [← (jump_set hM t hε .left).ncard_eq, ← (jump_set hM t hε .right).ncard_eq]

theorem window_tendsto (hM : MatchedJumps (cutReadout 2 (d, g))) {t : ℝ≥0}
    (hU : UniformClock (branchPath (cutReadout 2 (d, g))) t) :
    Tendsto (fun ε => 2 * ε * cnt (size d g) {n | n ∈ posi d g ∧ qT d g n ≤ t} ε) (𝓝[>] 0)
      (𝓝 (t : ℝ)) := by
  have h1 : Tendsto (fun ε => ε * bothPositiveCount (branchPath (cutReadout 2 (d, g))) 0 t ε ∅)
      (𝓝[>] 0) (𝓝 (t : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, k⟩ := hU ∅ η hη
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have := (k ε hε 0 ⟨le_rfl, zero_le⟩ t ⟨zero_le, le_rfl⟩).2
    rwa [tsub_zero] at this
  have h2 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using mul_pos two_pos (mem_Ioi.1 hε)
  have h3 := (h1.const_mul 2).sub (h1.comp h2)
  rw [show 2 * (t : ℝ) - t = t by ring] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨f1, e1⟩ := big_count hM t hε'
  obtain ⟨f2, e2⟩ := big_count hM t (mul_pos two_pos hε')
  have hsub : big d g t (2 * ε) ⊆ big d g t ε := fun n hn =>
    ⟨hn.1, hn.2.1, lt_of_le_of_lt (by linarith) hn.2.2⟩
  have e3 : {n | n ∈ {n | n ∈ posi d g ∧ qT d g n ≤ t} ∧ size d g n ∈ Ioc ε (2 * ε)} =
      big d g t ε \ big d g t (2 * ε) := by
    ext n
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, fun k => k.2.2.not_ge h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨h1, h2⟩, h3, not_lt.1 fun k => h4 ⟨h1, h2, k⟩⟩
  unfold cnt
  rw [e3, ncard_sdiff hsub f2, Nat.cast_sub (ncard_le_ncard hsub f1), Function.comp, ← e1, ← e2]
  ring

/-- Positive cuts at arbitrarily late raw times: a property of the marks and the branch. -/
def Late (d : MarkedD) (g : Geometry) : Prop := ∀ s, ∃ n ∈ posi d g, s < rawT d g n

/-- **The law of large numbers at every raw time.** -/
theorem key_of (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hU : ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 d g →
      UniformClock (branchPath (cutReadout 2 (d, g))) T) (hL : Late d g) : Key d g := by
  intro s
  rw [clock_eq]
  refine raw_clock_of (q := qT d g) (ζ := duration 2 d g) (fun n _ => by rw [qT, clock_eq])
    (fun n hn => ?_) (fun n hn => ?_) (fun t => ?_) (fun t ht => window_tendsto hM (hU t ht)) hL s
  · obtain ⟨a, c, -, -, -, hj, -⟩ := posi_jump hM hn
    exact hj.1
  · obtain ⟨a, c, -, -, -, hj, -⟩ := posi_jump hM hn
    exact hj.2.1
  · refine Set.Finite.of_injOn (f := fun n => ((cutReadout 2 (d, g)).exploration.offspring n).map
      PinchDisk.side) (t := (univ : Set (Option Bool))) (fun _ _ => mem_univ _) ?_ finite_univ
    rintro n ⟨hn, h1⟩ m ⟨hm, h2⟩ h
    obtain ⟨-, c, hc, ht, -⟩ := posi_jump hM hn
    obtain ⟨-, e, he, ht', -⟩ := posi_jump hM hm
    simp only [hc, he, Option.map_some, Option.some.injEq] at h
    exact jump_unique hM hc he (by rw [ht, ht', h1, h2]) h

/-- The trace does not reach the target at a finite raw time, so positive cuts go on. -/
theorem late_of (hd : P112.Marks d) (hg : P100.Fair g) (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hU : ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 d g →
      UniformClock (branchPath (cutReadout 2 (d, g))) T)
    (h0 : 0 < duration 2 d g) (h1 : duration 2 d g < ⊤)
    (hT : CompletedSimpleTrunk (cutReadout 2 (d, g))) : Late d g := by
  intro s
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ≥0, (ζ : ℝ≥0∞) = duration 2 d g := ⟨_, ENNReal.coe_toNNReal h1.ne⟩
  have hζ0 : 0 < ζ := by rw [← hζ] at h0; exact ENNReal.coe_pos.1 h0
  -- the clock stays below a surviving time up to `s`
  obtain ⟨t, ht, hA⟩ : ∃ t : ℝ≥0, t < ζ ∧ ∀ u ≤ s, quantumClock 2 d g u ≤ t := by
    by_contra hn
    push Not at hn
    have hK : IsCompact (parentTrace d g '' Icc 0 s) :=
      isCompact_Icc.image (P103.parentTrace_continuous d hg.1)
    have hmem : ∀ t < ζ, completedTrunk (cutReadout 2 (d, g)) t ∈ parentTrace d g '' Icc 0 s := by
      intro t ht
      obtain ⟨u, hu, hA⟩ := hn t ht
      rw [completedTrunk_before _ _ (show (t : ℝ≥0∞) < duration 2 d g by
        rw [← hζ]; exact ENNReal.coe_lt_coe.2 ht)]
      exact ⟨completeAt 2 d g t, ⟨zero_le, (show completeAt 2 d g t ≤ u from csInf_le (OrderBot.bddBelow _) (show u ∈ {s | (t : ℝ) < quantumClock 2 d g s} from hA)).trans hu⟩, rfl⟩
    have hz : (cutReadout 2 (d, g)).exploration.lifetime.toNNReal = ζ := by
      show (duration 2 d g).toNNReal = ζ
      rw [← hζ, ENNReal.toNNReal_coe]
    have hc := hT.1
    rw [hz] at hc
    have hnb : (𝓝[<] ζ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hζ0⟩
    have hl : Tendsto (completedTrunk (cutReadout 2 (d, g))) (𝓝[<] ζ)
        (𝓝 (completedTrunk (cutReadout 2 (d, g)) ζ)) := by
      refine (hc ζ ⟨zero_le, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht using ⟨zero_le, le_of_lt ht⟩
    have h2 := hK.isClosed.mem_of_tendsto hl
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hmem t ht)
    rw [completedTrunk_after _ _ (show duration 2 d g ≤ ζ by rw [hζ])] at h2
    obtain ⟨u, -, hu⟩ := h2
    exact P112.trace_ne hd hg.1 u hu
  -- a positive jump after `t`
  obtain ⟨T, h2, h3⟩ := exists_between ht
  have hTd : (T : ℝ≥0∞) < duration 2 d g := by rw [← hζ]; exact ENNReal.coe_lt_coe.2 h3
  have hpos : (0 : ℝ) < ((T - t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (tsub_pos_of_lt h2)
  obtain ⟨δ, hδ, k⟩ := hU T hTd ∅ _ hpos
  have h4 := (k (δ / 2) ⟨by positivity, by linarith⟩ t ⟨zero_le, h2.le⟩ T ⟨h2.le, le_rfl⟩).1 .left
  have h5 : positiveJumpCount (branchPath (cutReadout 2 (d, g))) .left t T (δ / 2) ∅ ≠ 0 := by
    intro h; rw [h, mul_zero, zero_sub, abs_neg, abs_of_pos hpos] at h4; exact lt_irrefl _ h4
  obtain ⟨u, hu, hu1, hu2, -⟩ := nonempty_of_ncard_ne_zero (Nat.cast_ne_zero.1 h5)
  have h6 : 0 < sideJump (branchPath (cutReadout 2 (d, g))) .left u := lt_trans (by positivity) hu2
  obtain ⟨n, hn, hq, -⟩ := jump_posi hM ⟨zero_le.trans_lt hu.1, hu1, h6.ne'⟩ h6
  refine ⟨n, hn, not_le.1 fun hle => hu.1.not_ge ?_⟩
  rw [← hq]
  exact Real.toNNReal_le_iff_le_coe.2 (hA _ hle)

end CriticalFK.P230
