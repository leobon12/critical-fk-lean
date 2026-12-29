import CriticalFK.P1491Plan
import CriticalFK.P2012Parts

/-! P2012, plan: the main limit from seven independent pieces. Proved in the files `P2012*`: the
two limit sets, compact, connected and disjoint (`Field.inner`, `Field.outer_conn`, `Field.arc_off`), and here the assembly. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2012
open I01 P579 P1491

/-- THE FOUR CUTS. The numbers of the retained blocks pass to the limit (`Cut` in `P2012Stage`); no chart, no detached disk is used.
Proof. `base / peelingTime` and the cuts tend to `at' s q` (`Stage.base`, `Traced.time`; `P2013Time.cut_ratio`), and `0 < τ - outerBefore` since `outerBefore * r < ⌊τ r⌋` in `S20.Buffered`. No jump there (`quiet`), so one position on each side (`P183`:
`contourBefore = contourAfter`), strictly increasing (`P183.after_lt_before`); `T₂ ≤` lifetime by `Traced.steps`, so `S₂ <` lifetime. Heights: `Traced.path` with `P2013Words.lens`, `P2013Flow.mid_side`, `exists_flow` (ultrafilter),
`P142.height_tips`. `osc`: `P1492.room_of` (kinds without helper) and `P1928.buff_of`, `P1930.raw_of`; between two tips a height lies between the ends of the aperture (`P228.aperture_height`). `base`: a tip at the time `at' s τ`, which has no jump.
`left`, `right`: the dips of `RegularRecord` (`cutValue`, read as in `P1492.nums_of`), a limit time in the closed interval, before or after a jump; if this time is the lifetime, take the end with height 0. The numbers of ONE tested sample are ready: `P2012.rec_of`
(`lean/CriticalFK/P2012Read.lean`). -/
def Gap1 : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (ρ : ℕ → ℝ) (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (τ : ℚ) (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere)
    (σ : ℕ → ℕ → ℕ), Stage red d e ρ w J h τ s X view σ → Cut e τ s X

/-- THE GATE. Along a subsequence the disk in use is the detached disk of ONE jump `j`, and this jump is a gate (`Gated` in `P2012Stage`).
Proof. Kind `none`: `half e = none`, everything is empty. Initial wall: `g₀ = 0`, `g₁ = 1`, the heights on `[0,1]` are linear; clearance by `P1492.room_of` (`wall`). Helper: by `intact` (`P1928.buff_of`; margin at most the perimeter) the disk in use
has more than `D P` slots, so by `Traced.others` with `ε = D/(2s)` its step is `σ j n` for a `j` in a finite set; the survivor is excluded, since `σ j n < steps.length` (`Traced.jump`); pigeonhole gives `j` and `θ`. Its time is not a cut time (`quiet`) and by
`P1928.past_read`, `future_read` it lies outside of the outer cuts. `ends`, `clear` in `P1928.Buff` give the heights with the clearance `exterior > 10 D`; the label lies at least `10 D P` above the target, so the jump is on the side of the label, up for
a gain and down for a loss. `Gates`: heights are linear in the aperture (`P228.height_param`), no tip strictly inside (`P183.after_lt_before`). `P489.exists_isJ` for `Pc` (`pc_exists`). -/
def Gap2 : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (ρ : ℕ → ℝ) (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (τ : ℚ) (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere)
    (σ : ℕ → ℕ → ℕ), Stage red d e ρ w J h τ s X view σ → Cut e τ s X → ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ g₀ g₁ : ℝ,
      Gated e τ s X (fun n => (w (θ n)).2) (fun n => ρ (θ n)) (fun j n => σ j (θ n)) g₀ g₁

/-- NEAR PIECES. Trunk and detached disks of the gap and the bands at the inner cuts tend to `nearSet` (positions between the inner cuts, pieces with their times there, labels down to `3 v` below the base), and do not shrink to a point.
Proof. By contradiction with an ultrafilter, as in `P2013` (`exists_flow`): a point of `exposed u` is close to the child or to one of the first slots (`Traced.exposed`), a child is the disk of a fixed jump or small (`P2013Flow.child_cases`, `kid_mid`,
`step_time`), a first slot tends to a tip (`tip_mid`), a slot of a frontier to a label (`slot_mid`). The bands are at labels within `2 v P` of the two ends at the base, by `Cut.osc` at height at least `mid - 2 v`; the ends of the closed time interval have no jump. Closures: finite unions
of closed sets (`P1491.trace_closed`, `cell_closed`, `range_closed`) or `P1491.near_closure`. `Spread`: the tips at two times of the gap are different points (`S07.CompletedSimpleTrunk`), or one detached disk of the gap. -/
def Gap3 : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (ρ : ℕ → ℝ) (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (τ : ℚ) (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere)
    (σ : ℕ → ℕ → ℕ), Stage red d e ρ w J h τ s X view σ → Cut e τ s X →
      Tends (fun n => closure (nearCore red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n))) h (view '' nearSet e τ s X) ∧
      Spread (fun n => closure (nearCore red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n))) h

/-- FAR PIECES. Trunk and detached disks outside of the outer cuts without the disk in use, the survivor, the slots at the disk in use and the rim of the whole disk tend to `farSet` at `D - v`; the far set does not shrink to a point.
Proof. As for the near pieces: tips and pieces with times `≤ T₁` or `≥ T₂` (closed conditions), late steps and the survivor tend to the target (`P2013Flow.late_mid`), whose position is the end. A tip is never strictly inside the gate and the ends of the gate are `10 D` away from the label (`Gated`), so tips
are in `Far`; a piece with number different from the step of the disk in use is not `InUse` (two jumps of one side have disjoint apertures, `P183.after_lt_before`). Rim: `closure cellᶜ ∩ cell` consists of slots of the state 0 (`P506.DiskGeometry` from `Drawing`, `P1487.slotTrace_some`);
slots of the state 0 tend to positions in `[0,1]` (`slot_mid`), outside of the window and, with a helper, before the gate. `Spread`: the first slot tends to the root (a rim point, or in `retainedPinch` if the disk in use is the step 0), the survivor to the target, and they differ. -/
def Gap4 : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (ρ : ℕ → ℝ) (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (τ : ℚ) (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere)
    (σ : ℕ → ℕ → ℕ) (g₀ g₁ : ℝ), Stage red d e ρ w J h τ s X view σ → Cut e τ s X → Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁ →
      Tends (fun n => closure (farCore red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n))) h (view '' farSet e τ s X g₀ g₁ (DD e s - vv e s)) ∧
      (e.kind ≠ .initialWall → Tends (fun n => closure ((Coloured.interiorAt red (J n)).cell)ᶜ ∩ (Coloured.interiorAt red (J n)).cell) h
        (view '' farSet e τ s X g₀ g₁ (DD e s - vv e s))) ∧
      Spread (fun n => closure (farMain red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n)) ∩ (Coloured.interiorAt red (J n)).cell) h

/-- THE RIM OF THE DISK IN USE. Its slots within `κ v P` of the slot of the label tend to the gate at heights within `κ v` of the label, the slots beyond to the rest of the gate.
Proof. `Traced.jump` puts slot `i` close to `c.image` at `i / filling` (turned by `S48.forward`), and `P489.aperture_point`, `P228.aperture_height` turn this into a position of the gate with a height linear in `i`. The slot of the label (`I01.SegmentTrace.apertureSlot`, `some` by `P1928.buff_of`, `P1930.charge_read`)
has the height of the label up to `o(P)`: exact for bridges; for faces `innerSlot` is a partial sum of the runs, close to the number of runs by `¬ S08.RingDiscrepancy` in `S48.JumpNear`. Cyclic distance (`P1491.cyc_eq`) equals the difference of heights up to `o(P)`, as long as it is below `10 D P`: both ends of the
gate are at least `10 D` away from the label (`Gated`), so there is no short way round; in the second clause the cyclic distance is at most the difference of heights. Then a compactness argument on the closed sets. -/
def Gap5 : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (ρ : ℕ → ℝ) (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (τ : ℚ) (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere)
    (σ : ℕ → ℕ → ℕ) (g₀ g₁ : ℝ), Stage red d e ρ w J h τ s X view σ → Cut e τ s X → Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁ → e.hasHelper = true →
      ∀ κ : ℝ, 0 ≤ κ → κ * vv e s < 10 * DD e s →
        Tends (fun n => usedArc red e (ρ n) (w n).2 (J n) {i | (i : ℝ) ≤ κ * (e.regime.v : ℝ) * unitPerimeter (ρ n)}) h (view '' arcSet e τ s X g₀ g₁ (κ * vv e s)) ∧
        Tends (fun n => usedArc red e (ρ n) (w n).2 (J n) {i | κ * (e.regime.v : ℝ) * unitPerimeter (ρ n) ≤ (i : ℝ)}) h (view '' offSet e τ s X g₀ g₁ (κ * vv e s))

/-- THE SEAM ON THE FRONTIER. For an initial wall (state 0) and for a gain (the state behind the disk in use) the edges of the frontier at labels within `v P` of the label of the base tend to the gate near the label, those at distance `≥ D P` to the far set.
Proof. `P2013Flow.slot_mid` for the state 0, or for the state behind the step `σ j n` (time `c.time`, after the jump): the slot tends to the label `S09.B a (after) h`, which is `branchPoint` at the last position before with height `h` and nothing lower after it (`P183.choices_nonempty`, `P183.point_eq_B`).
Heights within `v` of the label on the side of the label: this position is in the gate, because the gate goes from `mid - 10 D` to `mid + 10 D` (`Gated`), so it is in `Arc`. Heights at distance `≥ D`: the position is before the high end of the gate, so outside of the window, and if it is in the gate, its height is `≥ D` away: `Far`.
The other side: positions before the gate time, outside of the window, not on the side of the gate. The label belongs to its side since `mid ≥ 10 D`. -/
def Gap6 : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (ρ : ℕ → ℝ) (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere) (τ : ℚ) (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere)
    (σ : ℕ → ℕ → ℕ) (g₀ g₁ : ℝ), Stage red d e ρ w J h τ s X view σ → Cut e τ s X → Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁ →
      e.kind = .initialWall ∨ e.kind = .positive →
        Tends (fun n => closure (seam red e (ρ n) (w n).2 (J n) {x | x ≤ (e.regime.v : ℝ) * unitPerimeter (ρ n)})) h (view '' arcSet e τ s X g₀ g₁ (4 * vv e s)) ∧
        Tends (fun n => closure (seam red e (ρ n) (w n).2 (J n) {x | (e.regime.D : ℝ) * unitPerimeter (ρ n) ≤ x})) h (view '' farSet e τ s X g₀ g₁ (DD e s - vv e s))

/-- EXACT INCIDENCES OF ONE DRAWN SAMPLE. No limit, no chart. All near pieces lie in the whole disk, for an initial wall also the far ones; near pieces, far pieces and the rest of the whole disk meet the disk in use in its rim only; its arcs are connected.
Proof. `Drawing` (as in `P2013Draw.drew_main`: `Drawn` for the main trace, `P506.DiskGeometry` for the states). The cells decrease and are closed (`P1491.cell_closed`), so closures of the pieces stay in the whole cell. A point of a cell which also lies in the disk in use: for steps before it use the last clause of `Drawn` (rim of
the state) and that a rim point of a state in its child is a rim point of the child; for later steps and the frontier behind it, that child and next polygon of one step meet in their rims (`EmbeddedStep`: `EmbeddedBridge`, `EmbeddedFaceModel`; flags of different cells meet in edges only). Interior flags: the closure of the complement of a cell meets the
cell in the rim (slots of `boundaryDart`). Arcs: neighbouring slots share a vertex (`P506.sideOrigin_mem_trace`), and the slots with cyclic distance `> 8 v P` from one slot are consecutive; there are some, and one at distance `≥ (D - v) P` for `touch`, since the rim has at least `2 D P` slots. -/
def Gap7 : Prop := Drawing → ∀ (red : Bool) (d : ℕ) (e : PassageCase), e.Valid d → ∀ (r : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2),
  Tested e r (unitPerimeter r) y → Coloured.joinedAt red y.main.2 = some J → 1 ≤ (e.regime.v : ℝ) * unitPerimeter r →
    closure (nearMain red e r (unitPerimeter r) y J) ⊆ (Coloured.interiorAt red J).cell ∧
    (e.kind = .initialWall → closure (farMain red e r (unitPerimeter r) y J) ⊆ (Coloured.interiorAt red J).cell) ∧
    (e.hasHelper = true → 2 * (e.regime.D : ℝ) * unitPerimeter r ≤ (usedDisk red e r y J).filling.1 → RimFacts red e r (unitPerimeter r) y J)

/-! ### The assembly -/

section Split
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}

theorem kinds (e : PassageCase) : (e.kind = .initialWall ∧ e.hasHelper = false) ∨ (e.kind ≠ .initialWall ∧ (e.hasHelper = true ∨ e.hasHelper = false)) := by
  by_cases h : e.kind = .initialWall
  · exact .inl ⟨h, by simp [PassageCase.hasHelper, h]⟩
  · exact .inr ⟨h, by cases e.hasHelper <;> simp⟩

/-- The near pieces: trunk, arc, seam. -/
theorem near_split : nearMain red e r P y J ⊆ nearCore red e r P y J ∪
    ((if e.hasHelper = true then usedArc red e r y J {i | (i : ℝ) ≤ 2 * (e.regime.v : ℝ) * P} else ∅) ∪
      if e.kind = .initialWall ∨ e.kind = .positive then seam red e r y J {x | x ≤ (e.regime.v : ℝ) * P} else ∅) := by
  rintro p (hp | hp)
  · exact .inl hp
  right
  change p ∈ (if e.kind = .initialWall then _ else (if e.hasHelper then _ else ∅)) at hp
  rcases kinds e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1] at hp
    right
    rw [ite_eq_left (.inl h1)]
    unfold seam seamState
    rw [ite_eq_left h1]; exact hp
  rw [ite_eq_right h1] at hp
  rcases h2 with h2 | h2
  swap
  · rw [h2] at hp; exact absurd hp (by simp)
  rw [ite_eq_left h2] at hp ⊢
  rcases hp with hp | hp
  · left
    have hS : {k : ℕ | (k : ℝ) ≤ 2 * ((e.regime.v : ℝ) * P)} = {i : ℕ | (i : ℝ) ≤ 2 * (e.regime.v : ℝ) * P} := by simp only [mul_assoc]
    rw [hS] at hp
    exact hp
  · right
    by_cases h3 : e.kind = .positive
    · rw [ite_eq_left h3] at hp
      rw [ite_eq_left (.inr h3)]
      unfold seam seamState
      rw [ite_eq_right h1]; exact hp
    · rw [ite_eq_right h3] at hp; exact absurd hp (notMem_empty p)

/-- The far pieces: trunk, arc, seam, rim. -/
theorem far_split (hvP : 0 ≤ (e.regime.v : ℝ) * P) : farMain red e r P y J ⊆ (farCore red e r P y J ∪
    ((if e.hasHelper = true then usedArc red e r y J {i | ((e.regime.D : ℝ) - e.regime.v) * P ≤ (i : ℝ)} else ∅) ∪
      if e.kind = .initialWall ∨ e.kind = .positive then seam red e r y J {x | (e.regime.D : ℝ) * P ≤ x} else ∅)) ∪
      if e.kind = .initialWall then ∅ else closure ((Coloured.interiorAt red J).cell)ᶜ := by
  rintro p ((hp | hp) | hp)
  · exact .inl (.inl (.inl hp))
  · left; right
    change p ∈ (if e.hasHelper then _ else ∅) at hp
    rcases kinds e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hp; exact absurd hp (by simp)
    rcases h2 with h2 | h2
    swap
    · rw [h2] at hp; exact absurd hp (by simp)
    rw [ite_eq_left h2] at hp ⊢
    rcases hp with hp | hp
    · left
      have hS : {k : ℕ | min ((e.regime.D : ℝ) * P) (((e.regime.D : ℝ) - (e.regime.v : ℝ)) * P) ≤ (k : ℝ)} = {i : ℕ | ((e.regime.D : ℝ) - e.regime.v) * P ≤ (i : ℝ)} := by
        rw [min_eq_right (by linarith)]
      rw [hS] at hp
      exact hp
    · right
      by_cases h3 : e.kind = .positive
      · rw [ite_eq_left h3] at hp
        rw [ite_eq_left (.inr h3)]
        unfold seam seamState
        rw [ite_eq_right h1]; exact hp
      · rw [ite_eq_right h3] at hp; exact absurd hp (notMem_empty p)
  · change p ∈ (if e.kind = .initialWall then _ else _) at hp
    by_cases h1 : e.kind = .initialWall
    · rw [ite_eq_left h1] at hp
      left
      rcases hp with hp | hp
      · exact .inl (.inr hp)
      · right; right
        rw [ite_eq_left (.inl h1)]
        unfold seam seamState
        rw [ite_eq_left h1]; exact hp
    · rw [ite_eq_right h1] at hp ⊢; exact .inr hp
end Split

/-- The arc is closed: finitely many edges. -/
theorem arc_closed {n : ℕ+} {M : ST1.Decorated n} (T : EmbeddedDisk M) (x : ℕ) (S : Set ℕ) : IsClosed (T.arc x S) := by
  have h1 : T.arc x S = ⋃ i ∈ {i : ℕ | i < T.filling.1 ∧ min ((i+(T.filling.1-x%T.filling.1))%T.filling.1) ((x+(T.filling.1-i))%T.filling.1) ∈ S}, T.slotTrace i := rfl
  rw [h1]
  refine ((finite_lt_nat T.filling.1).subset fun i hi => hi.1).isClosed_biUnion fun i _ => ?_
  unfold EmbeddedDisk.slotTrace
  cases S03.boundaryDart T.filling.2 i with
  | none =>
    have : T2Space (ST1.FlagSphere M.1.val) := P70.flagSphere_t2 _
    exact isClosed_singleton
  | some a => exact trace_closed _

/-- **The main limit from the seven pieces.** -/
theorem MainLimitRepaired_plan (g1 : CriticalFK.P2012.Gap1) (g2 : CriticalFK.P2012.Gap2) (g3 : CriticalFK.P2012.Gap3) (g4 : CriticalFK.P2012.Gap4)
    (g5 : CriticalFK.P2012.Gap5) (g6 : CriticalFK.P2012.Gap6) (g7 : CriticalFK.P2012.Gap7) : CriticalFK.P2012.MainLimitRepaired := by
  rintro hd red d e he ρ hρ w J h hT ⟨τ, hτ⟩ hJ hC s X view σ H hq
  have S0 : Stage red d e ρ w J h τ s X view σ := ⟨hd, he, hρ, hT, hτ, hJ, hC, H, hq⟩
  have C := g1 _ _ _ _ _ _ _ _ _ _ _ _ S0
  obtain ⟨θ, hθ, γ₀, γ₁, D⟩ := g2 _ _ _ _ _ _ _ _ _ _ _ _ S0 C
  have S := S0.comp hθ
  refine ⟨θ, hθ, fun hh => ?_, ?_⟩
  · obtain ⟨j, c, hc, hσ, -⟩ := D.used hh
    exact ⟨j, c, hc.1, hσ⟩
  have hg := S.traced.geometry
  have hR := S.rims
  have F := S.field C D
  have hG := D.gates
  obtain ⟨k0, k1⟩ := S.nums
  have hD := S.traced.disc
  have hv : (0:ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  have hU := unit_tendsto S.clock
  obtain ⟨N, n1, n2, n3, n4, n5, n6, n7⟩ := F.inner hG hg hR C.base
  set Q := farSet e τ s X γ₀ γ₁ (DD e s - vv e s) with hQ
  have q1 : IsCompact Q := F.outer_compact hG hg hR (by linarith)
  have q2 : IsConnected Q := F.outer_conn hG hg hR (by linarith) (by linarith)
  have q3 : Q ⊆ closedBall 0 1 := F.outer_sub hG hg hR (by linarith)
  have q5 : IsCompact (farSet e τ s X γ₀ γ₁ (5 * vv e s)) := F.outer_compact hG hg hR (by linarith)
  have q6 : farSet e τ s X γ₀ γ₁ (5 * vv e s) ⊆ closedBall 0 1 := F.outer_sub hG hg hR (by linarith)
  have q7 : Q ⊆ farSet e τ s X γ₀ γ₁ (5 * vv e s) := outer_anti (by linarith)
  have dj : ∀ {A B : Set ℂ}, A ⊆ closedBall 0 1 → B ⊆ closedBall 0 1 → Disjoint A B → Disjoint (view '' A) (view '' B) := by
    rintro A B hA hB hAB
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    exact disjoint_left.1 hAB hu (hD.inj (hB hv) (hA hu) e ▸ hv)
  -- the parts of `N`
  have a1 : nearSet e τ s X ⊆ N := union_subset n4 (iUnion_subset fun a => union_subset (n5 a).1 (n5 a).2)
  have a2 : arcSet e τ s X γ₀ γ₁ (4 * vv e s) ⊆ N := iUnion_subset fun a => by
    rintro _ ⟨r, hr, rfl⟩; exact n6 a r hr
  have arc_mono : ∀ {l l' : ℝ}, l ≤ l' → arcSet e τ s X γ₀ γ₁ l ⊆ arcSet e τ s X γ₀ γ₁ l' := fun hl =>
    iUnion_mono fun a => image_mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.trans hl⟩
  have a8 : IsCompact (arcSet e τ s X γ₀ γ₁ (8 * vv e s)) := by
    refine isCompact_iUnion fun a => ?_
    by_cases hP : ∃ b, half e = some (a, b)
    · obtain ⟨b, hP⟩ := hP; exact (F.arc_ok hG hP (by linarith)).1
    · have : {r | Arc X.branch (mid τ s X) (half e) γ₀ γ₁ (8 * vv e s) a r} = ∅ := eq_empty_of_forall_notMem fun r hr => hP hr.2.1.1
      rw [this, image_empty]; exact isCompact_empty
  have a9 : arcSet e τ s X γ₀ γ₁ (8 * vv e s) ⊆ closedBall 0 1 := iUnion_subset fun a => by
    rintro _ ⟨r, hr, rfl⟩; exact inside hg hR a hr.1
  have a10 : Disjoint (arcSet e τ s X γ₀ γ₁ (8 * vv e s)) Q := disjoint_left.2 fun x hx hx' => by
    obtain ⟨a, r, hr, rfl⟩ := mem_iUnion.1 hx
    exact F.arc_off hG hg hR hr hx'
  -- the finite pieces
  obtain ⟨p1, p2⟩ := g3 _ _ _ _ _ _ _ _ _ _ _ _ S C
  obtain ⟨p3, p4, p5⟩ := g4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ S C D
  have p6 := fun hh => g5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ S C D hh
  have p7 := g6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ S C D
  have hvP : ∀ᶠ n in atTop, 1 ≤ (e.regime.v : ℝ) * unitPerimeter (ρ (θ n)) := (hU.const_mul_atTop hv).eventually_ge_atTop 1
  have ex := fun n => g7 hd red d e he (ρ (θ n)) (w (θ n)).2 (J (θ n)) (S.tested n) (S.joined n)
  have near : Tends (fun n => closure (nearMain red e (ρ (θ n)) (unitPerimeter (ρ (θ n))) (w (θ n)).2 (J (θ n)))) (fun n => h (θ n)) (view '' N) := by
    refine tends_mono (A := fun n => closure (nearCore red e (ρ (θ n)) (unitPerimeter (ρ (θ n))) (w (θ n)).2 (J (θ n))) ∪
      ((if e.hasHelper = true then usedArc red e (ρ (θ n)) (w (θ n)).2 (J (θ n)) {i | (i : ℝ) ≤ 2 * (e.regime.v : ℝ) * unitPerimeter (ρ (θ n))} else ∅) ∪
      if e.kind = .initialWall ∨ e.kind = .positive then closure (seam red e (ρ (θ n)) (w (θ n)).2 (J (θ n)) {x | x ≤ (e.regime.v : ℝ) * unitPerimeter (ρ (θ n))}) else ∅))
      (tends_union (tends_mono p1 (.of_forall fun n => subset_rfl) (image_mono a1)) (tends_union ?_ ?_)) (.of_forall fun n => ?_) subset_rfl
    · by_cases hh : e.hasHelper = true
      · simp only [hh, ite_true]
        exact tends_mono (p6 hh 2 (by norm_num) (by linarith)).1 (.of_forall fun n => subset_rfl) (image_mono ((arc_mono (by linarith)).trans a2))
      · exact tends_empty fun n => ite_eq_right hh
    · by_cases hk : e.kind = .initialWall ∨ e.kind = .positive
      · simp only [hk, ite_true]
        exact tends_mono (p7 hk).1 (.of_forall fun n => subset_rfl) (image_mono a2)
      · exact tends_empty fun n => ite_eq_right hk
    · refine (closure_mono near_split).trans ?_
      rw [closure_union, closure_union]
      refine union_subset_union_right _ (union_subset_union ?_ ?_)
      · split_ifs
        · exact (arc_closed _ _ _).closure_subset
        · exact closure_empty.subset
      · split_ifs
        · exact subset_rfl
        · exact closure_empty.subset
  have far : Tends (fun n => closure (farMain red e (ρ (θ n)) (unitPerimeter (ρ (θ n))) (w (θ n)).2 (J (θ n))) ∩ (Coloured.interiorAt red (J (θ n))).cell)
      (fun n => h (θ n)) (view '' Q) := by
    have hκ : 0 ≤ (e.regime.D : ℝ) / e.regime.v - 1 := by
      have h1 : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast he.1.2.2.2.2.2.1
      rw [sub_nonneg, one_le_div hv]; linarith
    have e1 : ((e.regime.D : ℝ) / e.regime.v - 1) * e.regime.v = e.regime.D - e.regime.v := by field_simp
    have e2 : ((e.regime.D : ℝ) / e.regime.v - 1) * vv e s = DD e s - vv e s := by
      unfold vv DD; rw [← mul_div_assoc, e1, sub_div]
    refine tends_mono (A := fun n => (closure (farCore red e (ρ (θ n)) (unitPerimeter (ρ (θ n))) (w (θ n)).2 (J (θ n))) ∪
      ((if e.hasHelper = true then usedArc red e (ρ (θ n)) (w (θ n)).2 (J (θ n)) {i | ((e.regime.D : ℝ) - e.regime.v) * unitPerimeter (ρ (θ n)) ≤ (i : ℝ)} else ∅) ∪
      if e.kind = .initialWall ∨ e.kind = .positive then closure (seam red e (ρ (θ n)) (w (θ n)).2 (J (θ n)) {x | (e.regime.D : ℝ) * unitPerimeter (ρ (θ n)) ≤ x}) else ∅)) ∪
      if e.kind = .initialWall then ∅ else closure ((Coloured.interiorAt red (J (θ n))).cell)ᶜ ∩ (Coloured.interiorAt red (J (θ n))).cell)
      (tends_union (tends_union p3 (tends_union ?_ ?_)) ?_) (hvP.mono fun n hn => ?_) subset_rfl
    · by_cases hh : e.hasHelper = true
      · simp only [hh, ite_true]
        have h2 := (p6 hh _ hκ (by rw [e2]; linarith)).2
        rw [e2, e1] at h2
        exact tends_mono h2 (.of_forall fun n => subset_rfl) (image_mono (off_far S C D _))
      · exact tends_empty fun n => ite_eq_right hh
    · by_cases hk : e.kind = .initialWall ∨ e.kind = .positive
      · simp only [hk, ite_true]; exact (p7 hk).2
      · exact tends_empty fun n => ite_eq_right hk
    · by_cases hk : e.kind = .initialWall
      · exact tends_empty fun n => ite_eq_left hk
      · simp only [hk, ite_false]; exact p4 hk
    · rintro p ⟨hp, hp'⟩
      have h1 := closure_mono (far_split (by linarith)) hp
      rw [closure_union, closure_union, closure_union] at h1
      rcases h1 with (h1 | h1 | h1) | h1
      · exact .inl (.inl h1)
      · refine .inl (.inr (.inl ?_))
        split_ifs at h1 ⊢
        · exact (arc_closed _ _ _).closure_subset h1
        · exact closure_empty.subset h1
      · refine .inl (.inr (.inr ?_))
        split_ifs at h1 ⊢
        · exact h1
        · exact closure_empty.subset h1
      · right
        split_ifs at h1 ⊢
        · exact closure_empty.subset h1
        · exact ⟨isClosed_closure.closure_subset h1, hp'⟩
  exact ⟨view '' N, view '' Q,
    { compact_near := n1.image_of_continuousOn (hD.cont.mono n3)
      conn_near := n2.image _ (hD.cont.mono n3)
      sub_near := image_mono n3
      compact_far := q1.image_of_continuousOn (hD.cont.mono q3)
      conn_far := q2.image _ (hD.cont.mono q3)
      sub_far := image_mono q3
      disj := dj n3 q3 (n7.mono_right q7)
      wall := hvP.mono fun n hn => (ex n hn).2.1
      near_cell := hvP.mono fun n hn => (ex n hn).1
      near := near
      far := far
      spread_near := spread_mono p2 fun n => closure_mono fun p hp => .inl hp
      spread_far := p5
      arc := fun hh => tends_mono (p6 hh 4 (by norm_num) (by linarith)).1 (.of_forall fun n => subset_rfl) (image_mono a2)
      arc_far := fun hh => away_of (p6 hh 8 (by norm_num) (by linarith)).1 (a8.image_of_continuousOn (hD.cont.mono a9))
        (q1.image_of_continuousOn (hD.cont.mono q3)) (dj a9 q3 a10)
      arc_near := fun hh => away_of (tends_mono (p6 hh 5 (by norm_num) (by linarith)).2
          (.of_forall fun n => P1491.arc_mono _ _ fun i (hi : 5 * (e.regime.v : ℝ) * unitPerimeter (ρ (θ n)) < (i : ℝ)) => hi.le) (image_mono (off_far S C D _)))
        (q5.image_of_continuousOn (hD.cont.mono q6)) (n1.image_of_continuousOn (hD.cont.mono n3)) (dj q6 n3 n7.symm)
      rim := fun hh => by
        filter_upwards [hvP, used_large S D hh] with n h1 h2 using (ex n h1).2.2 hh h2 }⟩

/-- **`P1491.GapMainLimit` from the seven pieces.** -/
theorem GapMainLimit_plan (g1 : CriticalFK.P2012.Gap1) (g2 : CriticalFK.P2012.Gap2) (g3 : CriticalFK.P2012.Gap3) (g4 : CriticalFK.P2012.Gap4)
    (g5 : CriticalFK.P2012.Gap5) (g6 : CriticalFK.P2012.Gap6) (g7 : CriticalFK.P2012.Gap7) : CriticalFK.P1491.GapMainLimit :=
  fun hd red d e he ρ hρ w J h hT hτ hJ hC s X view σ H =>
    MainLimitRepaired_plan g1 g2 g3 g4 g5 g6 g7 hd red d e he ρ hρ w J h hT hτ hJ hC s X view σ H H.quiet

end CriticalFK.P2012
