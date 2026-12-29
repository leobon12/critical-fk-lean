import CriticalFK.P1787
import CriticalFK.P560Shared
import CriticalFK.P1695Same
import CriticalFK.P1694Defs

/-! P593: the limiting times of a named caller are read from the durations of its sweeps, so two runs with equal axes have equal times. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 S08 P1153 P1163 P560 P1695

/-- **Tilings.** Intervals [l i, r i] and [l' i, r' i] of equal lengths; each of them begins at 0 in both families or where a fixed other one ends.
Then the families are equal. -/
theorem tile_eq {R : Finset ℕ} {l r l' r' : ℕ → ℝ} (h1 : ∀ i ∈ R, l i < r i) (h2 : ∀ i ∈ R, r i - l i = r' i - l' i)
    (h3 : ∀ i ∈ R, (l i = 0 ∧ l' i = 0) ∨ ∃ j ∈ R, r j = l i ∧ r' j = l' i) : ∀ i ∈ R, l i = l' i ∧ r i = r' i := by
  have key : ∀ i ∈ R, l i = l' i := by
    by_contra hc
    push Not at hc
    obtain ⟨i, hi, hne⟩ := hc
    obtain ⟨i₀, hm, hmin⟩ := (R.filter fun i => l i ≠ l' i).exists_min_image l ⟨i, Finset.mem_filter.2 ⟨hi, hne⟩⟩
    obtain ⟨hi₀, hn⟩ := Finset.mem_filter.1 hm
    rcases h3 i₀ hi₀ with ⟨a, b⟩ | ⟨j, hj, a, b⟩
    · exact hn (a.trans b.symm)
    · have hj' : l j = l' j := by
        by_contra h
        have := hmin j (Finset.mem_filter.2 ⟨hj, h⟩)
        linarith [h1 j hj]
      exact hn (by linarith [h2 j hj])
  exact fun i hi => ⟨key i hi, by linarith [h2 i hi, key i hi]⟩

section
variable {q : MosaicRequests} {e : S12.Address} {W W' : ℕ → S12.SidePath} {R R' X X' : S12.SidePath} {s : MosaicTime} {val val' : MosaicTime → ℝ≥0}

/-- Where a sweep or the stop begins, another sweep ends. -/
theorem prev_sweep (K : Chain q e W R X s val) {β : ℝ≥0} (h0 : 0 < β) (hs : β ≤ val s)
    (hn : ∀ (n : ℕ) y z, q[n]? = some (MosaicRequest.sweep e y z) → val y < β → val z ≤ β) :
    ∃ (n : ℕ) (y z : _), q[n]? = some (MosaicRequest.sweep e y z) ∧ val z = β := by
  let A : Set (MosaicTime) := {z | ∃ (n : ℕ) (y : _), q[n]? = some (MosaicRequest.sweep e y z) ∧ val y < β}
  have fin : A.Finite := by
    refine (q.toFinset.finite_toSet.biUnion fun r _ => (r.times.finite_toSet)).subset ?_
    rintro z ⟨n, y, h, -⟩
    exact mem_biUnion (by simpa using List.mem_of_getElem? h) (by simp [MosaicRequest.times])
  have ne : A.Nonempty := by
    obtain ⟨n, y, z, h1, h2, -⟩ := K.cover 0 (h0.trans_le hs)
    exact ⟨z, n, y, h1, h2.trans_lt h0⟩
  obtain ⟨z, ⟨n, y, h1, h2⟩, hmax⟩ := Set.exists_max_image A val fin ne
  refine ⟨n, y, z, h1, (hn n y z h1 h2).antisymm ?_⟩
  by_contra hc
  rw [not_le] at hc
  obtain ⟨n', y', z', g1, g2, g3⟩ := K.cover (val z) (hc.trans_le hs)
  exact absurd (hmax z' ⟨n', y', g1, g2.trans_lt hc⟩) (not_le.2 g3)

/-- **Two chains with the same durations have the same times.** -/
theorem chain_times (K : Chain q e W R X s val) (K' : Chain q e W' R' X' s val') (hS : SameTimes q e val val')
    (hD : ∀ (n : ℕ) y z, q[n]? = some (MosaicRequest.sweep e y z) → ((val z - val y : ℝ≥0) : ℝ) = ((val' z - val' y : ℝ≥0) : ℝ)) :
    (∀ (n : ℕ) y z, q[n]? = some (MosaicRequest.sweep e y z) → val y = val' y ∧ val z = val' z) ∧ val s = val' s := by
  have sw : ∀ (n : ℕ) y z, q[n]? = some (MosaicRequest.sweep e y z) → val y = val' y ∧ val z = val' z := by
    let I : Finset ℕ := (Finset.range q.length).filter fun n => ∃ y z, q[n]? = some (MosaicRequest.sweep e y z)
    let L : ℕ → MosaicTime := fun n => match q[n]? with | some (.sweep _ y _) => y | _ => .start
    let Z : ℕ → MosaicTime := fun n => match q[n]? with | some (.sweep _ _ z) => z | _ => .start
    have hL : ∀ {n y z}, q[n]? = some (MosaicRequest.sweep e y z) → L n = y ∧ Z n = z := fun h => by simp only [L, Z, h, and_self]
    have hI : ∀ {n y z}, q[n]? = some (MosaicRequest.sweep e y z) → n ∈ I := fun h =>
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1, _, _, h⟩
    have t := tile_eq (R := I) (l := fun n => val (L n)) (r := fun n => val (Z n)) (l' := fun n => val' (L n)) (r' := fun n => val' (Z n)) ?_ ?_ ?_
    · intro n y z h
      have := t n (hI h)
      rw [(hL h).1, (hL h).2] at this
      exact ⟨NNReal.coe_injective this.1, NNReal.coe_injective this.2⟩
    · intro n hn
      obtain ⟨-, y, z, h⟩ := Finset.mem_filter.1 hn
      rw [(hL h).1, (hL h).2]
      exact_mod_cast (K.sweep n y z h).2.2.1
    · intro n hn
      obtain ⟨-, y, z, h⟩ := Finset.mem_filter.1 hn
      rw [(hL h).1, (hL h).2]
      have := hD n y z h
      rwa [NNReal.coe_sub (K.sweep n y z h).2.2.1.le, NNReal.coe_sub (K'.sweep n y z h).2.2.1.le] at this
    · intro n hn
      obtain ⟨-, y, z, h⟩ := Finset.mem_filter.1 hn
      rw [(hL h).1]
      obtain ⟨b1, -, b3, b4, -⟩ := K.sweep n y z h
      by_cases hy : y = .start
      · left; rw [hy, K.start, K'.start]; simp
      · right
        have h0 := K.pos y hy (by rintro rfl; exact b1) (.inl b1) (uses_left h)
        obtain ⟨n', y', z', g1, g2⟩ := prev_sweep K h0 (b3.le.trans b4) fun n' y' z' g1 g2 => by
          by_contra hc
          obtain rfl := K.apart n' y' z' n y z g1 h (g2.trans b3) (not_le.1 hc)
          rw [h] at g1; cases g1
          exact absurd g2 (lt_irrefl _)
        refine ⟨n', hI g1, ?_⟩
        rw [(hL g1).2]
        exact ⟨by rw [g2], by rw [hS y z' b1 (K.sweep _ _ _ g1).2.1 (uses_left h) (uses_right g1) g2]⟩
  refine ⟨sw, ?_⟩
  by_cases h : s = .start
  · rw [h, K.start, K'.start]
  obtain ⟨b1, -⟩ := K.stop
  have h0 := K.pos s h (by rintro rfl; exact b1) (.inl b1) K.time_mem
  obtain ⟨n, y, z, g1, g2⟩ := prev_sweep K h0 le_rfl fun n y z g _ => (K.sweep n y z g).2.2.2.1
  rw [← g2, (sw n y z g1).2]
  exact (hS s z b1 (K.sweep _ _ _ g1).2.1 K.time_mem (uses_right g1) g2)
end

variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {m m' : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C C' : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {val : MosaicTime → ℝ≥0}

/-- **Two runs with equal axes have equal times**, and each has a chain. -/
theorem run_times (S : Spot c P x m t C e a v) (S' : Spot c P' x' m' t C' e a v) (hC : C.1 = C'.1) :
    ∃ (s : MosaicTime) (val val' : MosaicTime → ℝ≥0) (W W' : ℕ → S12.SidePath) (R R' : S12.SidePath),
      Times c P x m e val ∧ Times c P' x' m' e val' ∧ Chain (reqs c) e W R (path v) s val ∧ Chain (reqs c) e W' R' (path v) s val' ∧
      ∀ y, Uses (reqs c) e y → val y = val' y := by
  obtain ⟨s, b, ι, h⟩ := P1787.Gap1_of P560.Gap1_of_shared c e ⟨_, _, _, _, _, _, _, S⟩
  obtain ⟨val, T, K, D, -⟩ := h _ _ _ _ _ _ _ S
  obtain ⟨val', T', K', D', -⟩ := h _ _ _ _ _ _ _ S'
  obtain ⟨h1, h2⟩ := chain_times K K' (same_times S S' T T' K K') fun n y z hn => (D n y z hn).trans ((congrArg (fun A => A.2.1 (sweepRank (reqs c) n)) hC).trans (D' n y z hn).symm)
  refine ⟨s, val, val', _, _, _, _, T, T', K, K', ?_⟩
  rintro y (⟨z, hy⟩ | ⟨z, hy⟩ | hy)
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
    exact (h1 n _ _ hn).1
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
    exact (h1 n _ _ hn).2
  · obtain ⟨n, hn⟩ := List.getElem?_of_mem hy
    obtain ⟨-, n', hn'⟩ := K.stop
    obtain rfl := P1787.one_terminal (S.run.run.real 0) hn hn'
    rw [hn] at hn'; cases hn'
    exact h2

/-- **The jump which a request designates is a cut of the clock.** -/
theorem jump_used (S : Spot c P x m t C e a v) (T : Times c P x m e val) {s : MosaicTime} {W : ℕ → S12.SidePath} {R : S12.SidePath}
    (K : Chain (reqs c) e W R (path v) s val) {H : ∀ j, P1159.Placement (x j)} (g : P1374.Base (P1159.seqData P x t H) ()) {i : ℕ} {r : MosaicRequest}
    (hr : (reqs c)[i]? = some r) (hj : r.isJump = true) (ha : r.address = e) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0) (i' : ℕ), P1374.At (P1159.seqData P x t H) () a v I τ ∧
      (∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) (m n) e i = some (I n)) ∧
      Uses (reqs c) e (.afterJump i') ∧ val (.afterJump i') = τ ∧ OneJump c P x m e i i' := by
  obtain ⟨u, hu, -, -⟩ := S.run.marks
  have d := fun n => desig (x := x n) (P := P n) (m := m n) hr hj ha (P1159.valid_at S.run.run.real hr n)
  obtain ⟨I, τ, -, hG, hA, h3⟩ := P1374.designated_limit (p := P1159.seqData P x t H) (ω := ()) g (n := e) S.node S.spot
    (P1159.positive_of S.run.run.real) (m := u) (i := i) (by
      filter_upwards [hu] with n hn
      have := d n
      rw [designated_congr hn] at this
      exact Option.isSome_iff_exists.2 ⟨_, this⟩)
  have hd : ∀ᶠ n in atTop, designatedStep (x n) (P n) (reqs c) (m n) e i = some (I n) := by
    filter_upwards [hu, h3] with n hn h5
    rw [designated_congr hn]; exact h5
  have hI : Tendsto (fun n => (I n : ℝ) / F05.peelingTime (P n)) atTop (𝓝 (τ : ℝ)) := P1374.at_tendsto g S.node hA
  have hT := (P1787.clock S).eventually_gt_atTop 0
  have hτ : τ ≠ 0 := by rintro rfl; exact hG (P1153.G_zero _)
  -- a beginning at τ is after a jump
  have fin : ∀ y, Uses (reqs c) e y → Begins y → val y = τ → ∃ i', Uses (reqs c) e (.afterJump i') ∧ val (.afterJump i') = τ := by
    intro y hy hb hv
    cases y with
    | stop | beforeJump => cases hb
    | start => rw [K.start] at hv; exact absurd hv.symm hτ
    | mark lo hi k => exact absurd (hv ▸ (P1787.mark_quiet S T hy).1) hG
    | afterJump i' => exact ⟨i', hy, hv⟩
  obtain ⟨i', h1, h2⟩ : ∃ i', Uses (reqs c) e (.afterJump i') ∧ val (.afterJump i') = τ := by
    obtain ⟨b1, k, hk⟩ := K.stop
    have hle : τ ≤ val s := by
      refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hI (T s K.time_mem) ?_)
      filter_upwards [hd, hT] with n h1 h2
      have := P1787.stop_jump (S.run.run.real n) hk h1
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ _).trans this) h2.le
    rcases hle.eq_or_lt with h | h
    · exact fin s K.time_mem b1 h.symm
    obtain ⟨n, y, z, h1, h2, h3⟩ := K.cover τ h
    refine fin y (uses_left h1) (K.sweep _ _ _ h1).1 (h2.antisymm ?_)
    by_contra hc
    obtain ⟨j, q1, q2, q3, q4⟩ := (hd.and (hT.and (((T y (uses_left h1)).eventually_lt hI (NNReal.coe_lt_coe.2 (not_le.1 hc))).and
      (hI.eventually_lt (T z (uses_right h1)) (NNReal.coe_lt_coe.2 h3))))).exists
    rw [div_lt_div_iff_of_pos_right q2, Nat.cast_lt] at q3 q4
    rcases P1787.apart_jump (S.run.run.real j) h1 q1 with h | h <;> omega
  refine ⟨I, τ, i', hA, hd, h1, h2, ?_⟩
  obtain ⟨H', I', h4, -, h6⟩ := jump_time S T h1 (.inr rfl)
  rw [h2] at h4
  have h7 : ∀ᶠ n in atTop, I n = I' n := P1374.At.same (p := P1159.seqData P x t H) (ω := ()) g S.node hA h4
  filter_upwards [hd, h6, h7] with n q1 q2 q3 using ⟨I n, q1, by rw [q2, q3]⟩

end CriticalFK.P593
