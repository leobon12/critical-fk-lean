import CriticalFK.P489Vals

/-! P489: the step of a jump lies between the two copies of its time; every other step near a time before the end has
no size in the limit. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R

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

/-- The next state of a step which is not the step of a jump has the same heights in the limit. -/
theorem step_class (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) (F : Fr T ω L 𝒱 H l) {s : ℕ → ℕ} {σ : ℝ≥0} {q : Bool}
    (A : AtS L 𝒱 H l s σ q) (hs' : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in 𝒱, L.step j n ≠ s n) :
    ∃ q', AtS L 𝒱 H l (fun n => s n + 1) σ q' ∧
      ∀ a, stateHeight (T.path ω) (cs a) σ q' = stateHeight (T.path ω) (cs a) σ q := by
  have h1 := next_time F A.1 A.2.1
  obtain ⟨q', hq'⟩ := F.exists_at (i := fun n => s n + 1) A.1 ((F.time_limit (i := fun n => s n + 1) A.1).1 h1)
  refine ⟨q', hq', fun a => ?_⟩
  by_cases hqq : q' = q
  · rw [hqq]
  have hb := at_before A hq' (.of_forall fun n => Nat.le_succ _)
  have hb := (hb.resolve_left (lt_irrefl _)).2
  obtain ⟨rfl, rfl⟩ : q = false ∧ q' = true := by
    cases q <;> cases q'
    · exact absurd rfl hqq
    · exact ⟨rfl, rfl⟩
    · exact absurd (hb rfl) (by decide)
    · exact absurd rfl hqq
  by_contra hne
  have hσ : (σ : ℝ≥0∞) < (T.path ω).1 := lt_trans (by exact_mod_cast A.1) F.life
  have hjump : S07.IsJump (T.path ω) (σ, cs a) := ⟨A.pos rfl, hσ, sub_ne_zero.2 hne⟩
  obtain ⟨j, d, hj, rfl, -⟩ := exists_piece hL.2.2.2.1 hjump
  obtain ⟨B, B'⟩ := jump_at hL h𝒱 F hj A.1
  have c1 := (B.2.2.resolve_left (by simp)).2
  have c2 := (B'.2.2.resolve_right (by simp)).2
  have c3 := (A.2.2.resolve_left (by simp)).2
  have c4 := (hq'.2.2.resolve_right (by simp)).2
  obtain ⟨n, d1, d2, d3, d4, d5⟩ := (c1.and (c2.and (c3.and (c4.and (hs' j (by rw [hj]; rfl)))))).exists
  have m1 : s n < L.step j n + 1 := by
    by_contra hlt
    exact absurd (d2.trans (clock_mono (not_lt.1 hlt))) (not_le.2 d3)
  have m2 : L.step j n < s n + 1 := by
    by_contra hlt
    exact absurd (d4.trans (clock_mono (not_lt.1 hlt))) (not_le.2 d1)
  omega

/-- Before the end of the time every state has a next step. -/
theorem step_exists (hL : Level T ω L) (F : Fr T ω L 𝒱 H l) {s : ℕ → ℕ} {σ : ℝ≥0} {q : Bool}
    (A : AtS L 𝒱 H l s σ q) : ∀ᶠ n in 𝒱, s n < (L.word n).length := by
  obtain ⟨H', h1, h2⟩ := exists_between A.1
  filter_upwards [survive F hL.2.2.2.1.2.2.1 hL.2.2.2.1.2.2.2.1 (legal hL) h2, (next_time F A.1 A.2.1).eventually (gt_mem_nhds h1)]
    with n e1 e2
  have e3 := e1 _ e2.le
  obtain ⟨c, c', a, -, ha, -⟩ := alive_succ e3
  exact (List.getElem?_eq_some_iff.1 ha).1

theorem map_label (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    Continuous fun θ => T.map ω j ((T.disk (T.shift j ω)).label θ) := by
  have hR := hL.2.2.2.2.1 j
  exact (P485.map_chart hL.2.2.2.1 hj).cont.comp_continuous (P91.label_cont one_pos hR.2.1 (root_circle hR)) fun θ => label_ball hR θ

/-- Slot values on the piece of a fixed jump. -/
theorem Vals.slot_limit (V : Vals T ω L) (hL : Level T ω L) (h𝒱 : (𝒱 : Filter ℕ) ≤ atTop) {j : ℕ} {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) {s : ℕ → ℕ} (hs' : ∀ᶠ n in 𝒱, L.step j n = s n) {k idx : ℕ → ℕ} {θ : ℝ} {x : ℕ → ℂ}
    (hx : ∀ᶠ n in 𝒱, ∃ P, (L.pieces n)[s n]? = some P ∧ P.filling.1 = k n ∧
      x n = sv P.filling.2 (V.g n (s n) P) (pt T ω L n (s n)) (idx n))
    (hθ : Tendsto (fun n => (idx n : ℝ) / k n) 𝒱 (𝓝 θ)) :
    Tendsto x 𝒱 (𝓝 (T.map ω j ((T.disk (T.shift j ω)).label θ))) := by
  have h1 := ((map_label hL (j := j) (by rw [hj]; rfl)).tendsto θ).comp hθ
  rw [tendsto_iff_dist_tendsto_zero] at h1 ⊢
  have h2 := h1.add (V.e0.mono_left h𝒱)
  rw [add_zero] at h2
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [hx, hs', h𝒱 (V.fixed j d hj)] with n ⟨P, hP, hk, e⟩ h3 h4
  have h5 := (h4 P (by rw [h3]; exact hP)).2.2 (idx n)
  rw [h3, ← e, hk] at h5
  rw [add_comm]
  exact (dist_triangle _ _ _).trans (add_le_add h5.le le_rfl)

end CriticalFK.P489
