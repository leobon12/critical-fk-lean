import CriticalFK.P470Same
import CriticalFK.P229Link

/-! P470, part 12: the clock of one branch without regularity of the remaining disks (`P229Order` with fewer properties), and the clocks of
two linked explorations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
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
  obtain ⟨a, c, -, -, -, hj, -⟩ := P230.posi_jump A.matched hn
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
  obtain ⟨n, hn, hq, -⟩ := P230.jump_posi A.matched ⟨zero_le.trans_lt hu.1, hu1, h6.ne'⟩ h6
  exact ⟨n, hn, hq ▸ hu⟩

theorem complete_ne {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    {s : ℝ≥0 | (t : ℝ) < quantumClock 2 d g s}.Nonempty := by
  obtain ⟨u, hu⟩ := lt_iSup_iff.1 ht
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hu
  exact ⟨u, Real.lt_toNNReal_iff_coe_lt.1 hu⟩

theorem lt_clock (A : Clk d g) {t r : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g)
    (h : completeAt 2 d g t < r) : (t : ℝ) < quantumClock 2 d g r := by
  obtain ⟨s, hs, hsr⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (complete_ne ht)).1 h
  exact lt_of_lt_of_le hs (clock_mono A hsr.le)

theorem complete_le {t r : ℝ≥0} (h : (t : ℝ) < quantumClock 2 d g r) : completeAt 2 d g t ≤ r :=
  csInf_le (OrderBot.bddBelow _) h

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


/-! ### Two linked explorations -/

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d' : MarkedD} {g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

/-- All disks which are cut off are fine. -/
def FineCuts (d : MarkedD) (g : Geometry) : Prop := ∀ n x, rawCut 2 d g n = some x → FineD x.disk.1

theorem raw_state {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    x.disk.1 = S04.diskState 2 x.disk.1.1 ∧ x.perimeter = ((x.disk.1.2.2 : Measure ℂ) univ).toReal ∧
      x.side = birthSide d g (rationalPoint n) ∧ x.positive = decide (isPositiveBirth g x.time) ∧ x.time = rawT d g n ∧
      x.perimeter = size d g n := by
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The mate of a cut**: time, region, sign, side, perimeter, disk and root correspond. -/
theorem link_mate (P : Par f φ d d' g g' x₀ X X') {h h' : HField} (H : IsTour h g) (L : Lps h) (H' : IsTour h' g') (L' : Lps h')
    (h0 : ¬ InTour g x₀) (C : FineCuts d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hx0 : x₀ < x.time)
    (h1 : (x.time : ℝ≥0∞) < X) :
    ∃ n' x', rawCut 2 d' g' n' = some x' ∧ x'.time = φ x.time ∧
      bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint n') ∧ x'.positive = x.positive ∧ x'.side = x.side ∧
      x'.perimeter = x.perimeter ∧ ∀ F : S05.D → ℝ≥0∞, RootInvariant 2 F →
        F (x.disk.1, incomingPrime d g x) = F (x'.disk.1, incomingPrime d' g' x') := by
  obtain ⟨n', x', hx', et, -, hR, θ, hθ, hu, hp, hp1⟩ := P.partner hx hx0 h1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := raw_state hx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := raw_state hx'
  obtain ⟨c, hn, ex⟩ := P100.raw_iff.1 hx
  obtain ⟨c', hn', ex'⟩ := P100.raw_iff.1 hx'
  have hf := C n x hx
  have hu' := hu
  rw [a1, b1] at hu'
  refine ⟨n', x', hx', et, hR, ?_, ?_, ?_, fun F hF => ?_⟩
  · rw [a4, b4, et]
    exact decide_eq_decide.2 (P.positive (ends_tour H) (ends_tour H') h0 hx0 h1).symm
  · rw [a3, b3]
    have et2 : x.time = (birthTime d g (rationalPoint n)).toNNReal := by rw [ex]; rfl
    obtain ⟨z, hz, ez, hb, hr, cz⟩ := P.cut_back c (et2 ▸ hx0) (by rw [Par.cut_time c, ← et2]; exact h1)
    have k := link_side P H L H' L' h0 (z := z) (T := x.time) (by rw [ez]; exact c) cz hx0 h1 (by rw [ez, et2]; exact Par.cut_time c)
      (by rw [hb, et2])
    rw [ez] at k
    have hsame : bornRegion d' g' (rationalPoint n') = bornRegion d' g' z := by
      refine Set.Subset.antisymm ?_ ?_
      · intro w hw
        obtain ⟨v, hv, e⟩ := (hR.symm.trans hr).subset (mem_image_of_mem f hw)
        rwa [P.injD (P100.region_sub d' g' _ hw) (P100.mem_D.1 (P100.region_sub d' g' _ hv)).le e.symm]
      · intro w hw
        obtain ⟨v, hv, e⟩ := (hr.symm.trans hR).subset (mem_image_of_mem f hw)
        rwa [P.injD (P100.region_sub d' g' _ hw) (P100.mem_D.1 (P100.region_sub d' g' _ hv)).le e.symm]
    rw [k]
    exact P231.side_same' P.marks' P.fin' cz (hsame ▸ c'.2.2.1)
  · rw [a2, b2, a1, b1]
    exact congrArg ENNReal.toReal (fine_len (θ := θ) hf hu').symm
  · rw [a1, b1]
    exact fine_root (θ := θ) hf hu' hp1.le hp hF

/-- The other way round. -/
theorem link_mate' (P : Par f φ d d' g g' x₀ X X') {n' : ℕ} {x' : PinchDisk S05.D} (hx' : rawCut 2 d' g' n' = some x')
    (h1 : (x'.time : ℝ≥0∞) < X') : ∃ n x, rawCut 2 d g n = some x ∧ x₀ < x.time ∧ (x.time : ℝ≥0∞) < X ∧ φ x.time = x'.time ∧
      bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint n') := P.onto_cut hx' h1

theorem link_region_inj (P : Par f φ d d' g g' x₀ X X') {n m : ℕ} {x y : PinchDisk S05.D} (hx : rawCut 2 d' g' n = some x)
    (hy : rawCut 2 d' g' m = some y) (e : f '' bornRegion d' g' (rationalPoint n) = f '' bornRegion d' g' (rationalPoint m)) : n = m := by
  refine P100.raw_index hx hy (Set.Subset.antisymm ?_ ?_)
  · intro w hw
    obtain ⟨v, hv, e⟩ := e.subset (mem_image_of_mem f hw)
    rwa [P.injD (P100.region_sub d' g' _ hw) (P100.mem_D.1 (P100.region_sub d' g' _ hv)).le e.symm]
  · intro w hw
    obtain ⟨v, hv, e⟩ := e.symm.subset (mem_image_of_mem f hw)
    rwa [P.injD (P100.region_sub d' g' _ hw) (P100.mem_D.1 (P100.region_sub d' g' _ hv)).le e.symm]

theorem link_count (P : Par f φ d d' g g' x₀ X X') {h h' : HField} (H : IsTour h g) (L : Lps h) (H' : IsTour h' g') (L' : Lps h')
    (h0 : ¬ InTour g x₀) (C : FineCuts d g) {s : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) (ε : ℝ) :
    cnt (size d g) (P229.span d g x₀ s) ε = cnt (size d' g') (born (posi d' g') (rawT d' g') (φ s)) ε := by
  have key : ∀ n ∈ P229.span d g x₀ s, ∃ m ∈ born (posi d' g') (rawT d' g') (φ s),
      bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint m) ∧ size d g n = size d' g' m := by
    rintro n ⟨⟨x, hx, hp⟩, h1, h2⟩
    have e1 := (raw_state hx).2.2.2.2.1
    rw [← e1] at h1 h2
    have hX := (ENNReal.coe_le_coe.2 h2).trans_lt hs'
    obtain ⟨m, y, hy, a1, a2, a3, -, a5, -⟩ := link_mate P H L H' L' h0 C hx h1 hX
    have e2 := (raw_state hy).2.2.2.2.1
    refine ⟨m, ⟨⟨y, hy, a3.trans hp⟩, ?_, ?_⟩, a2, ?_⟩
    · rw [← e2, a1, ← P.zero]; exact P.mono _ _ le_rfl h1 hX
    · rw [← e2, a1]
      rcases h2.lt_or_eq with k | k
      · exact (P.mono _ _ h1.le k hs').le
      · rw [k]
    · rw [← (raw_state hx).2.2.2.2.2, ← (raw_state hy).2.2.2.2.2, a5]
  choose! ψ k1 k2 k3 using key
  have hraw : ∀ n ∈ born (posi d' g') (rawT d' g') (φ s), ∃ y, rawCut 2 d' g' n = some y := fun n hn => hn.1.imp fun _ h => h.1
  unfold cnt
  congr 1
  refine BijOn.ncard_eq (f := ψ) ⟨?_, ?_, ?_⟩
  · rintro n ⟨hn, hl⟩
    exact ⟨k1 n hn, by rw [← k3 n hn]; exact hl⟩
  · rintro n ⟨hn, -⟩ m ⟨hm, -⟩ e
    refine P229.posi_index hn.1 hm.1 ?_
    rw [k2 n hn, k2 m hm, e]
  · rintro m ⟨hm, hl⟩
    obtain ⟨y, hy, hyp⟩ := hm.1
    have e2 := (raw_state hy).2.2.2.2.1
    have ht : y.time ≤ φ s := by rw [e2]; exact hm.2.2
    obtain ⟨n, x, hx, a1, a2, a3, a4⟩ := link_mate' P hy ((ENNReal.coe_le_coe.2 ht).trans_lt (P.maps s hs hs'))
    have e1 := (raw_state hx).2.2.2.2.1
    obtain ⟨m', y', hy', b1, b2, b3, -, b5, -⟩ := link_mate P H L H' L' h0 C hx a1 a2
    have hm' : m' = m := link_region_inj P hy' hy (b2.symm.trans a4)
    subst hm'
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    have hn : n ∈ P229.span d g x₀ s := by
      refine ⟨⟨x, hx, b3.symm.trans hyp⟩, by rw [← e1]; exact a1, ?_⟩
      rw [← e1]
      by_contra hc
      exact absurd (P.mono _ _ hs (not_le.1 hc) a2) (not_lt.2 (a3 ▸ ht))
    have : ψ n = m' := by
      obtain ⟨y2, hy2⟩ := hraw _ (k1 n hn)
      exact link_region_inj P hy2 hy ((k2 n hn).symm.trans a4)
    exact ⟨n, ⟨hn, by rw [k3 n hn, this]; exact hl⟩, this⟩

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

end CriticalFK.P470
