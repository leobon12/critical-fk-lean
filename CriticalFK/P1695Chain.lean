import CriticalFK.P1695Defs

/-! P1695: the route of a named caller as a chain of sweeps, read backwards from its stop. `Chain` says what one repaired run gives in the limit:
each sweep has a beginning `val y` and an end `val z`, it repeats the increments of its path in the axes, the sweeps fill the time up to the stop,
and the rest of the route is the route of the entry of the terminal. `chain_unique`: two chains with the same axes, the same entry and
the same jumps between the sweeps have the same route. This is pure bookkeeping, no maps and no limits. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P1153 P1163 P560

abbrev reqs (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests

/-- A time at which a piece begins. -/
def Begins : MosaicTime → Prop
  | .start | .mark _ _ _ | .afterJump _ => True
  | _ => False

/-- A time at which a sweep ends. -/
def Ends : MosaicTime → Prop
  | .mark _ _ _ | .beforeJump _ => True
  | _ => False

/-- y is a time on the clock of e: an end of a sweep, or the stop. The marks which cut a ring of e are not meant. -/
def Uses (q : MosaicRequests) (e : S12.Address) (y : MosaicTime) : Prop :=
  (∃ z, MosaicRequest.sweep e y z ∈ q) ∨ (∃ z, MosaicRequest.sweep e z y ∈ q) ∨ MosaicRequest.terminal e y ∈ q

/-- The chain of the caller e, whose limiting node is v. `W n`, `D n`: path and duration of the sweep of request n; `R`, `L`: route and duration of the
entry of the terminal; s: the time of the terminal. -/
structure Chain (q : MosaicRequests) (e : S12.Address) (W : ℕ → S12.SidePath) (R : S12.SidePath) (X : S12.SidePath)
    (s : MosaicTime) (val : MosaicTime → ℝ≥0) : Prop where
  start : val .start = 0
  pos : ∀ y, y ≠ .start → y ≠ .stop → (Begins y ∨ Ends y) → Uses q e y → 0 < val y
  cut : ∀ i, val (.beforeJump i) = val (.afterJump i)
  stop : Begins s ∧ ∃ i : ℕ, q[i]? = some (MosaicRequest.terminal e s)
  sweep : ∀ (n : ℕ) y z, q[n]? = some (MosaicRequest.sweep e y z) → Begins y ∧ Ends z ∧ val y < val z ∧ val z ≤ val s ∧
    (∀ w, val y + w < val z → X (val y + w) = X (val y) + W n w) ∧
    Tendsto X (𝓝[<] (val z)) (𝓝 (X (val y) + W n (val z - val y)))
  tail : ∀ w, X (val s + w) = R w
  cover : ∀ ρ < val s, ∃ (n : ℕ) (y z : _), q[n]? = some (MosaicRequest.sweep e y z) ∧ val y ≤ ρ ∧ ρ < val z
  apart : ∀ (n : ℕ) y z (n' : ℕ) y' z', q[n]? = some (MosaicRequest.sweep e y z) → q[n']? = some (MosaicRequest.sweep e y' z') → val y < val z' → val y' < val z → n = n'
  mark : ∀ lo hi k, Uses q e (.mark lo hi k) → Tendsto X (𝓝[<] (val (.mark lo hi k))) (𝓝 (X (val (.mark lo hi k))))

/-- Equal limiting times come from the text of the chart. -/
def SameTimes (q : MosaicRequests) (e : S12.Address) (val val' : MosaicTime → ℝ≥0) : Prop :=
  ∀ y z, Begins y → Ends z → Uses q e y → Uses q e z →
    val z = val y → val' z = val' y

/-- The jump of the route at the time τ. -/
def leap (X : S12.SidePath) (τ : ℝ≥0) : EuclideanSpace ℝ (Fin 2) := X τ - Function.leftLim (fun r => X r) τ

theorem left_lim (X : S12.SidePath) {τ : ℝ≥0} (h : 0 < τ) {l} (hl : Tendsto X (𝓝[<] τ) (𝓝 l)) : Function.leftLim (fun r => X r) τ = l :=
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
  leftLim_eq_of_tendsto hl

variable {q : MosaicRequests} {e : S12.Address} {W : ℕ → S12.SidePath} {R X X' : S12.SidePath} {s : MosaicTime} {val val' : MosaicTime → ℝ≥0}

theorem uses_left {n : ℕ} {y z} (h : q[n]? = some (MosaicRequest.sweep e y z)) : Uses q e y := .inl ⟨z, List.mem_of_getElem? h⟩
theorem uses_right {n : ℕ} {y z} (h : q[n]? = some (MosaicRequest.sweep e y z)) : Uses q e z := .inr (.inl ⟨y, List.mem_of_getElem? h⟩)

theorem Chain.time_mem (h : Chain q e W R X s val) : Uses q e s := by
  obtain ⟨-, i, hi⟩ := h.stop
  exact .inr (.inr (List.mem_of_getElem? hi))

/-- After a sweep comes the next one, or the stop. -/
theorem Chain.next (h : Chain q e W R X s val) {n : ℕ} {y z} (hn : q[n]? = some (MosaicRequest.sweep e y z)) :
    val z = val s ∨ ∃ (n' : ℕ) (y' z' : _), q[n']? = some (MosaicRequest.sweep e y' z') ∧ val y' = val z := by
  obtain ⟨-, -, h1, h2, -⟩ := h.sweep n y z hn
  rcases h2.eq_or_lt with h2 | h2
  · exact .inl h2
  obtain ⟨n', y', z', h3, h4, h5⟩ := h.cover _ h2
  refine .inr ⟨n', y', z', h3, h4.antisymm ?_⟩
  by_contra h6
  obtain rfl := h.apart n y z n' y' z' hn h3 (h1.trans h5) (not_le.1 h6)
  rw [hn] at h3; cases h3
  exact absurd h5 (lt_irrefl _)

/-- **Two chains with the same data have the same route and the same stop.** -/
theorem chain_unique (h : Chain q e W R X s val) (h' : Chain q e W R X' s val') (hS : SameTimes q e val val')
    (hD : ∀ (n : ℕ) y z, q[n]? = some (MosaicRequest.sweep e y z) → val z - val y = val' z - val' y)
    (hJ : ∀ i, Uses q e (.beforeJump i) → leap X (val (.afterJump i)) = leap X' (val' (.afterJump i))) :
    X = X' ∧ val s = val' s := by
  -- the values at the beginnings, from the last sweep to the first
  have ends : ∀ (n : ℕ) y z, q[n]? = some (MosaicRequest.sweep e y z) → X (val z) = X' (val' z) → X (val y) = X' (val' y) := by
    intro n y z hn hz
    obtain ⟨-, b2, b3, b4, b5, b6⟩ := h.sweep n y z hn
    obtain ⟨-, -, b3', b4', b5', b6'⟩ := h'.sweep n y z hn
    have hm : Uses q e z := uses_right hn
    have p1 : 0 < val z := (zero_le).trans_lt b3
    have p2 : 0 < val' z := (zero_le).trans_lt b3'
    have key : Function.leftLim (fun r => X r) (val z) = Function.leftLim (fun r => X' r) (val' z) := by
      cases z with
      | mark lo hi k => rw [left_lim X p1 (h.mark _ _ _ hm), left_lim X' p2 (h'.mark _ _ _ hm), hz]
      | beforeJump i =>
        have := hJ i hm
        rw [← h.cut, ← h'.cut, leap, leap, hz] at this
        exact sub_right_injective this
      | start => cases b2
      | stop => cases b2
      | afterJump i => cases b2
    rw [left_lim X p1 b6, left_lim X' p2 b6', hD n y z hn] at key
    exact add_right_cancel key
  have fin : {y | ∃ (n : ℕ) (z : _), q[n]? = some (MosaicRequest.sweep e y z)}.Finite := by
    refine (q.toFinset.finite_toSet.biUnion fun r _ => (r.times.finite_toSet)).subset ?_
    rintro y ⟨n, z, hn⟩
    exact mem_biUnion (by simpa using List.mem_of_getElem? hn) (by simp [MosaicRequest.times])
  have stopX : X (val s) = X' (val' s) := by
    have h1 := h.tail 0
    have h2 := h'.tail 0
    rw [add_zero] at h1 h2
    rw [h1, h2]
  have back : ∀ y ∈ {y | ∃ (n : ℕ) (z : _), q[n]? = some (MosaicRequest.sweep e y z)}, X (val y) = X' (val' y) ∧ (val s : ℝ) - val y = val' s - val' y := by
    intro y hy
    by_contra hbad
    obtain ⟨y₀, ⟨⟨n, z, hn⟩, hb⟩, hmax⟩ := Set.exists_max_image _ val (fin.subset fun y hy => hy.1)
      (⟨y, hy, hbad⟩ : {y | y ∈ {y | ∃ (n : ℕ) (z : _), q[n]? = some (MosaicRequest.sweep e y z)} ∧
        ¬ (X (val y) = X' (val' y) ∧ (val s : ℝ) - val y = val' s - val' y)}.Nonempty)
    obtain ⟨-, b2, b3, -⟩ := h.sweep n y₀ z hn
    obtain ⟨-, -, b3', -⟩ := h'.sweep n y₀ z hn
    have hm : Uses q e z := uses_right hn
    have hd : (val z : ℝ) - val y₀ = val' z - val' y₀ := by
      have := congrArg NNReal.toReal (hD n y₀ z hn)
      rwa [NNReal.coe_sub b3.le, NNReal.coe_sub b3'.le] at this
    have hz : X (val z) = X' (val' z) ∧ (val s : ℝ) - val z = val' s - val' z := by
      rcases h.next hn with h1 | ⟨n', y', z', h1, h2⟩
      · have h3 := hS s z h.stop.1 b2 h.time_mem hm h1
        rw [h1, h3]
        exact ⟨stopX, by ring⟩
      · have h3 := hS y' z (h.sweep _ _ _ h1).1 b2 (uses_left h1) hm h2.symm
        rw [← h2, h3]
        by_contra hc
        have := hmax y' ⟨⟨n', z', h1⟩, hc⟩
        rw [h2] at this
        exact absurd b3 (not_lt.2 this)
    exact hb ⟨ends n y₀ z hn hz.1, by linarith [hz.2]⟩
  -- the beginning
  have total : val s = val' s := by
    by_cases h0 : val s = 0
    · have h1 : s = .start := by
        by_contra hc
        have h2 : s ≠ .stop := fun h2 => by have := h.stop.1; rw [h2] at this; exact this
        exact (h.pos s hc h2 (.inl h.stop.1) h.time_mem).ne' h0
      rw [h1, h.start, h'.start]
    · obtain ⟨n, y, z, h1, h2, -⟩ := h.cover 0 (pos_iff_ne_zero.2 h0)
      have h3 : y = .start := by
        by_contra hc
        have h4 : y ≠ .stop := fun h4 => by have := (h.sweep n y z h1).1; rw [h4] at this; exact this
        exact (h.pos y hc h4 (.inl (h.sweep n y z h1).1) (uses_left h1)).not_ge h2
      have h4 := (back y ⟨n, z, h1⟩).2
      rw [h3, h.start, h'.start] at h4
      exact NNReal.coe_injective (by simpa using h4)
  refine ⟨GMCTilings.CadlagPath.ext (funext fun ρ => ?_), total⟩
  rcases lt_or_ge ρ (val s) with h1 | h1
  · obtain ⟨n, y, z, h2, h3, h4⟩ := h.cover ρ h1
    obtain ⟨-, -, b3, -, b5, -⟩ := h.sweep n y z h2
    obtain ⟨-, -, b3', -, b5', -⟩ := h'.sweep n y z h2
    obtain ⟨g1, g2⟩ := back y ⟨n, z, h2⟩
    rw [total] at g2
    have g3 : val y = val' y := NNReal.coe_injective (by linarith)
    have g4 : val z = val' z := by
      have := hD n y z h2
      rw [g3] at this b3
      have h5 := congrArg (fun u => u + val' y) this
      simpa [tsub_add_cancel_of_le b3.le, tsub_add_cancel_of_le b3'.le] using h5
    obtain ⟨w, rfl⟩ := exists_add_of_le h3
    rw [b5 w h4, g1, g3, b5' w (by rwa [← g3, ← g4])]
  · obtain ⟨w, rfl⟩ := exists_add_of_le h1
    rw [h.tail, total, h'.tail]

end CriticalFK.P1695
#print axioms CriticalFK.P1695.chain_unique
