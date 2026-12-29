import CriticalFK.P491Positions

/-! P489: the step of a jump lies between the two copies of its time; every other step near a time before the end has
no size in the limit. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S03 S08 S09 S48 P187 F14

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {𝒱 : Ultrafilter ℕ}

theorem exists_cs (a : S07.Side) : ∃ a₀ : F14.Side, cs a₀ = a := by cases a; exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]
theorem cs_inj {a a' : F14.Side} (h : cs a = cs a') : a = a' := by cases a <;> cases a' <;> first | rfl | cases h

/-- The scaled height of a side at a state. -/
abbrev hs (L : LevelData) (n : ℕ) (a : F14.Side) (i : ℕ) : ℝ := sd (L.size n) (L.split n) (asSequence (L.word n)) a i

theorem hs_eq {n i : ℕ} {c : SideLengths} (h : beforeLengths (L.split n) (asSequence (L.word n)) i = some c) (a : F14.Side) :
    hs L n a i = (c.get a : ℝ) / L.size n := by
  rw [hs, sd, ← ht_eq h]; simp

theorem hs_succ {n i : ℕ} {s : Step} (h : (L.word n)[i]? = some s) (a : F14.Side) :
    hs L n a (i+1) = hs L n a i + (if s.side = a then (s.increment : ℝ) else 0) / L.size n := by
  have h1 : sequenceMove (asSequence (L.word n)) i = (s.side, s.increment) := by
    unfold sequenceMove asSequence; rw [h]; cases s <;> rfl
  rw [hs, hs, sd, sd, ht, ht, P165.disp_succ, h1, ← add_div]
  congr 1
  push_cast
  ring

theorem jump_near (hL : Level T ω L) {j : ℕ} {d : S05.PinchDisk S05.D} {a : S07.Side} (hj : T.piece ω j = some d)
    (hJ : IsJ (T.branch ω) d a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, JumpNear ε (L.size n) (L.split n) (L.word n) (L.step j n) (T.path ω) d.time a := by
  filter_upwards [hL.2.2.2.2.2.1 j d hj ε hε] with n ⟨a', h1, h2⟩
  obtain rfl : a' = a := by
    have := h1.trans hJ.side.symm
    cases a <;> cases a' <;> first | rfl | cases this
  exact h2

/-- The limits at the step of a jump. -/
theorem jump_lims (hL : Level T ω L) {j : ℕ} {d : S05.PinchDisk S05.D} {a : F14.Side} (hj : T.piece ω j = some d)
    (hJ : IsJ (T.branch ω) d (cs a)) :
    Tendsto (fun n => ut L n (L.step j n)) atTop (𝓝 (d.time : ℝ)) ∧
    Tendsto (fun n => hs L n a (L.step j n)) atTop (𝓝 (S07.sideLeft (T.path ω) (cs a) d.time)) ∧
    Tendsto (fun n => hs L n a (L.step j n + 1)) atTop (𝓝 (S07.sidePath (T.path ω) (cs a) d.time)) ∧
    ∀ᶠ n in atTop, ∃ s, (L.word n)[L.step j n]? = some s ∧ s.side = a ∧
      SignType.sign (s.increment : ℝ) = SignType.sign (S07.sideJump (T.path ω) (cs a) d.time) := by
  have k1 : Tendsto (fun n => stepTime (L.size n) (L.step j n)) atTop (𝓝 (d.time : ℝ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [jump_near hL hj hJ hε] with n ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ using h5
  have k2 : Tendsto (fun n => hs L n a (L.step j n)) atTop (𝓝 (S07.sideLeft (T.path ω) (cs a) d.time)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [jump_near hL hj hJ hε] with n ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    obtain rfl := cs_inj h3
    rw [hs_eq h2]; exact h8
  have k3 : ∀ᶠ n in atTop, ∃ s, (L.word n)[L.step j n]? = some s ∧ s.side = a ∧
      SignType.sign (s.increment : ℝ) = SignType.sign (S07.sideJump (T.path ω) (cs a) d.time) := by
    filter_upwards [jump_near hL hj hJ one_pos] with n ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨s, h1, cs_inj h3, h4⟩
  refine ⟨?_, k2, ?_, k3⟩
  · have := k1.sub (mesh hL)
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    unfold stepTime ut; ring
  · have e : S07.sidePath (T.path ω) (cs a) d.time = S07.sideLeft (T.path ω) (cs a) d.time + S07.sideJump (T.path ω) (cs a) d.time := by
      unfold S07.sideJump; ring
    rw [e]
    have k4 : Tendsto (fun n => hs L n a (L.step j n + 1) - hs L n a (L.step j n)) atTop (𝓝 (S07.sideJump (T.path ω) (cs a) d.time)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [jump_near hL hj hJ hε] with n ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      obtain rfl := cs_inj h3
      rw [hs_succ h1, ite_eq_left rfl, add_sub_cancel_left]; exact h6
    exact (k2.add k4).congr fun n => by ring

variable {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

abbrev AtS (L : LevelData) (𝒱 : Ultrafilter ℕ) (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0) (i : ℕ → ℕ) (t : ℝ≥0) (p : Bool) : Prop :=
  At 𝒱 (fun n => (L.size n : ℝ)) H l i t p

/-- The step of a jump is between the two copies of the time of the jump. -/
theorem jump_at (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) (F : Fr T ω L 𝒱 H l) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) (hd : d.time < H) :
    AtS L 𝒱 H l (L.step j) d.time false ∧ AtS L 𝒱 H l (fun n => L.step j n + 1) d.time true := by
  obtain ⟨a, -, hJ⟩ := exists_isJ hL.2.2.2.1 hj
  obtain ⟨a, rfl⟩ := exists_cs a
  obtain ⟨h1, h2, h3, -⟩ := jump_lims hL hj hJ
  obtain ⟨q, hq⟩ := F.exists_at hd (h1.mono_left h𝒱)
  have h4 : Tendsto (fun n => ut L n (L.step j n + 1)) 𝒱 (𝓝 (d.time : ℝ)) := by
    have := (h1.add (mesh hL)).mono_left h𝒱
    rw [add_zero] at this
    refine this.congr fun n => ?_
    unfold ut; push_cast; ring
  obtain ⟨q', hq'⟩ := F.exists_at (i := fun n => L.step j n + 1) hd h4
  have e1 := tendsto_nhds_unique (F.at_limit hq a) (h2.mono_left h𝒱)
  have e2 := tendsto_nhds_unique (F.at_limit hq' a) (h3.mono_left h𝒱)
  have hne : S07.sidePath (T.path ω) (cs a) d.time ≠ S07.sideLeft (T.path ω) (cs a) d.time := sub_ne_zero.1 hJ.jump.2.2
  constructor
  · cases q
    · exact hq
    · exact absurd e1 hne
  · cases q'
    · exact absurd e2.symm hne
    · exact hq'

end CriticalFK.P491
