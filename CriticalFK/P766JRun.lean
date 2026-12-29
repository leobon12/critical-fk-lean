import CriticalFK.P766JDefs

/-! P766: cuts and jumps of the path `jumpReadout`; copies of lemmas of `P230Good`, `P470Clock` with the readouts of `P766JDefs`. -/

set_option autoImplicit false
noncomputable section
namespace CriticalFK.P766.J
open CriticalFK.P470

/-! ### From `P230Good` -/

section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
open S05 S07 S11
open P230

variable {d : MarkedD} {g : Geometry}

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

end

/-! ### From `P470Clock` -/

section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open S05 S07 S11 S44
open S04 (DiskAut autMap)
open P230 (rawT size posi qT cnt born)
open P112 (Cht Marks)
open P100 (Fine2 Cuts)

variable {d : MarkedD} {g : Geometry}

/-- What is known of almost every branch at a typical split, without the remaining disks. -/
structure Clk (d : MarkedD) (g : Geometry) : Prop where
  marks : Marks d
  fin : Fine2 g
  key : P230.Key d g
  late : P230.Late d g
  matched : MatchedJumps (cutReadout 2 (d, g))
  uniform : ∀ T : ℝ≥0, (T : ℝ≥0∞) < S05.duration 2 d g → UniformClock (branchPath (cutReadout 2 (d, g))) T

theorem clock_nonneg (A : Clk d g) (s : ℝ≥0) : 0 ≤ quantumClock 2 d g s := by
  refine ge_of_tendsto (A.key s) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have : (0 : ℝ) < ε := hε
  unfold cnt; positivity

theorem qT_coe (A : Clk d g) (n : ℕ) : (qT d g n : ℝ) = quantumClock 2 d g (rawT d g n) :=
  Real.coe_toNNReal _ (clock_nonneg A _)

theorem qT_pos (A : Clk d g) {n : ℕ} (hn : n ∈ posi d g) :
    0 < quantumClock 2 d g (rawT d g n) ∧ (qT d g n : ℝ≥0∞) < duration 2 d g := by
  obtain ⟨a, c, -, -, -, hj, -⟩ := J.posi_jump A.matched hn
  exact ⟨by rw [← qT_coe A]; exact NNReal.coe_pos.2 hj.1, hj.2.1⟩

/-- The windows are finite for small sizes. -/
theorem windows (A : Clk d g) (s : ℝ≥0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    {n | n ∈ born (posi d g) (rawT d g) s ∧ size d g n ∈ Ioc ε (2 * ε)}.Finite := by
  obtain ⟨n, hn, h⟩ := A.late s
  refine (P230.finite_of_tendsto (qT_pos A hn).1 (A.key _)).mono fun ε hε =>
    hε.subset fun m hm => ⟨P230.born_mono h.le hm.1, hm.2⟩

theorem clock_mono (A : Clk d g) : Monotone (quantumClock 2 d g) := by
  intro s t h
  refine le_of_tendsto_of_tendsto (A.key s) (A.key t) ?_
  filter_upwards [windows A t, self_mem_nhdsWithin] with ε h1 hε
  have : (0 : ℝ) < ε := hε
  exact mul_le_mul_of_nonneg_left (P230.cnt_le (P230.born_mono h) h1) (by positivity)

theorem clock_lt (A : Clk d g) (s : ℝ≥0) :
    ((quantumClock 2 d g s).toNNReal : ℝ≥0∞) < duration 2 d g := by
  obtain ⟨n, hn, h⟩ := A.late s
  exact (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (clock_mono A h.le))).trans_lt (qT_pos A hn).2

/-- There are cuts in every interval of quantum times. -/
theorem between (A : Clk d g) {α β : ℝ≥0} (h : α < β) (hβ : (β : ℝ≥0∞) < duration 2 d g) :
    ∃ n ∈ posi d g, qT d g n ∈ Ioc α β := by
  have hpos : (0 : ℝ) < ((β - α : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (tsub_pos_of_lt h)
  obtain ⟨δ, hδ, k⟩ := A.uniform β hβ ∅ _ hpos
  have h4 := (k (δ / 2) ⟨by positivity, by linarith⟩ α ⟨zero_le, h.le⟩ β ⟨h.le, le_rfl⟩).1 .left
  have h5 : positiveJumpCount (branchPath (cutReadout 2 (d, g))) .left α β (δ / 2) ∅ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_sub, abs_neg, abs_of_pos hpos] at h4
    exact lt_irrefl _ h4
  obtain ⟨u, hu, hu1, hu2, -⟩ := nonempty_of_ncard_ne_zero (Nat.cast_ne_zero.1 h5)
  have h6 : 0 < sideJump (branchPath (cutReadout 2 (d, g))) .left u := lt_trans (by positivity) hu2
  obtain ⟨n, hn, hq, -⟩ := J.jump_posi A.matched ⟨zero_le.trans_lt hu.1, hu1, h6.ne'⟩ h6
  exact ⟨n, hn, hq ▸ hu⟩

theorem lt_clock (A : Clk d g) {t r : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g)
    (h : completeAt 2 d g t < r) : (t : ℝ) < quantumClock 2 d g r := by
  obtain ⟨s, hs, hsr⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (complete_ne ht)).1 h
  exact lt_of_lt_of_le hs (clock_mono A hsr.le)

/-- **The clock takes every value.** -/
theorem clock_complete (A : Clk d g) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    quantumClock 2 d g (completeAt 2 d g t) = t := by
  set x := completeAt 2 d g t with hx
  have e : ((quantumClock 2 d g x).toNNReal : ℝ) = quantumClock 2 d g x :=
    Real.coe_toNNReal _ (clock_nonneg A _)
  rcases lt_trichotomy (quantumClock 2 d g x) t with h | h | h
  · exfalso
    obtain ⟨n, hn, h1, h2⟩ := between A (α := (quantumClock 2 d g x).toNNReal) (β := t)
      (NNReal.coe_lt_coe.1 (by rw [e]; exact h)) ht
    have h1' : quantumClock 2 d g x < quantumClock 2 d g (rawT d g n) := by
      rw [← e, ← qT_coe A]; exact NNReal.coe_lt_coe.2 h1
    have h2' : quantumClock 2 d g (rawT d g n) ≤ t := by
      rw [← qT_coe A]; exact NNReal.coe_le_coe.2 h2
    rcases le_or_gt (rawT d g n) x with h3 | h3
    · exact absurd (clock_mono A h3) (not_le.2 h1')
    · exact absurd (lt_clock A ht h3) (not_lt.2 h2')
  · exact h
  · exfalso
    obtain ⟨β, h1, h2⟩ := exists_between (show t < (quantumClock 2 d g x).toNNReal from
      NNReal.coe_lt_coe.1 (by rw [e]; exact h))
    obtain ⟨n, hn, h3, h4⟩ := between A h1 ((ENNReal.coe_lt_coe.2 h2).trans (clock_lt A x))
    have h3' : (t : ℝ) < quantumClock 2 d g (rawT d g n) := by
      rw [← qT_coe A]; exact NNReal.coe_lt_coe.2 h3
    have h4' : quantumClock 2 d g (rawT d g n) < quantumClock 2 d g x := by
      rw [← e, ← qT_coe A]; exact NNReal.coe_lt_coe.2 (h4.trans_lt h2)
    exact absurd (clock_mono A (complete_le h3')) (not_le.2 h4')

theorem le_complete (A : Clk d g) {r t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g)
    (h : quantumClock 2 d g r ≤ t) : r ≤ completeAt 2 d g t :=
  le_csInf (complete_ne ht) fun s hs => by
    by_contra hn
    exact absurd (clock_mono A (not_le.1 hn).le) (not_le.2 (lt_of_le_of_lt h hs))

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d' : MarkedD} {g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

/-- The elapsed clock is a count (`P229.elapsed`). -/
theorem elapsed (A : Clk d g) {x₀ x : ℝ≥0} (h : x₀ ≤ x) : Tendsto (fun ε => 2 * ε * cnt (size d g) (P229.span d g x₀ x) ε) (𝓝[>] 0)
      (𝓝 (quantumClock 2 d g x - quantumClock 2 d g x₀)) := by
  refine ((A.key x).sub (A.key x₀)).congr' ?_
  filter_upwards [windows A x] with ε hf
  have e : {n | n ∈ P229.span d g x₀ x ∧ size d g n ∈ Ioc ε (2 * ε)} =
      {n | n ∈ born (posi d g) (rawT d g) x ∧ size d g n ∈ Ioc ε (2 * ε)} \
        {n | n ∈ born (posi d g) (rawT d g) x₀ ∧ size d g n ∈ Ioc ε (2 * ε)} := by
    ext n
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨⟨h1, zero_le.trans_lt h2, h3⟩, h4⟩, fun k => absurd k.1.2.2 (not_le.2 h2)⟩
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
      exact ⟨⟨h1, not_le.1 fun k => h5 ⟨⟨h1, h2, k⟩, h4⟩, h3⟩, h4⟩
  have hsub : {n | n ∈ born (posi d g) (rawT d g) x₀ ∧ size d g n ∈ Ioc ε (2 * ε)} ⊆
      {n | n ∈ born (posi d g) (rawT d g) x ∧ size d g n ∈ Ioc ε (2 * ε)} := fun n hn => ⟨P230.born_mono h hn.1, hn.2⟩
  unfold cnt
  rw [e, ncard_sdiff hsub (hf.subset hsub), Nat.cast_sub (ncard_le_ncard hsub hf)]
  ring

/-- **The clocks of linked explorations.** -/
theorem link_clock (P : Par f φ d d' g g' x₀ X X') {h h' : HField} (H : IsTour h g) (L : Lps h) (H' : IsTour h' g') (L' : Lps h')
    (h0 : ¬ InTour g x₀) (C : FineCuts d g) (A : Clk d g) (A' : Clk d' g') {s : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) :
    quantumClock 2 d g s = quantumClock 2 d g x₀ + quantumClock 2 d' g' (φ s) := by
  have h1 := elapsed A hs
  have h2 := (A'.key (φ s)).congr fun ε => by rw [← link_count P H L H' L' h0 C hs hs' ε]
  linarith [tendsto_nhds_unique h1 h2]

end

end CriticalFK.P766.J
