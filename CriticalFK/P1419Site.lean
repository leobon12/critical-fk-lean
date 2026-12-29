import CriticalFK.P1419Step
import CriticalFK.P490
import CriticalFK.P491RingConvergence
import CriticalFK.P491Times
import CriticalFK.P489Paints
import CriticalFK.P489Vals

/-! P1419, one level along an ultrafilter: what a sequence of steps takes off tends to the trunk at the limit time, or to the image of
one jump disk. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1419
open S03 I01 S48 S08 F14 P490
open P491 (levelLengths levelSurvivor levelTrack ut fin LevelRing RingProbe)

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L} {U : Ultrafilter ℕ}
  {H : ∀ n, Frame (L.x n).1} {G : ∀ n, Cap (H n).cap → ℂ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

/-- The capped times of the steps `i n` tend to `σ`. -/
def Tm (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (U : Ultrafilter ℕ) (i : ℕ → ℕ) (σ : ℝ≥0) : Prop :=
  Tendsto (fun n => min (ut L n (i n)).toNNReal (fin T ω)) U (𝓝 σ)

/-- The trunk, with the target after the end. -/
abbrev tr (T : TreeSpace Ω) (ω : Ω) (σ : ℝ≥0) : ℂ := S07.completedTrunk (T.branch ω) σ

/-- The image of a jump disk. -/
abbrev im (T : TreeSpace Ω) (ω : Ω) (j : ℕ) : Set ℂ := T.map ω j '' closedBall 0 1

theorem level_setup (hL : Level T ω L) (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ l, Setup T ω L F (fun n => (H n).cap) G U (levelLengths hL) (levelSurvivor hL) l := by
  obtain ⟨c, E, l, S⟩ := exists_setup hL (fun n => (H n).exact) hG hU
  exact ⟨l, S.lvl, S.ex, S.map, S.ultra, fun n => track_of (levelTrack hL n), S.frame⟩

theorem tm_time (hL : Level T ω L) {i : ℕ → ℕ} {σ : ℝ≥0} (hσ : Tm T ω L U i σ) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (T.path ω).1) (h : Tendsto (fun n => ut L n (i n)) U (𝓝 (t : ℝ))) : σ = t := by
  have h1 : t < fin T ω := by rw [← ENNReal.coe_lt_coe, P491.fin_coe hL]; exact ht
  have h2 := ((continuous_real_toNNReal.tendsto (t : ℝ)).comp h).min (tendsto_const_nhds (x := fin T ω))
  rw [Real.toNNReal_coe, min_eq_left h1.le] at h2
  exact tendsto_nhds_unique hσ h2

/-- **Tips.** -/
theorem tip_limit (hL : Level T ω L)
    (S : Setup T ω L F (fun n => (H n).cap) G U (levelLengths hL) (levelSurvivor hL) l) {i : ℕ → ℕ} {σ : ℝ≥0}
    (hi : ∀ᶠ n in U, i n ≤ (L.word n).length) (hσ : Tm T ω L U i σ) (a : Side) :
    Tendsto (fun n => G n (fr (H n).cap (L.word n) (levelLengths hL n) (levelSurvivor hL n) (i n) ⟨a, (levelLengths hL n (i n)).get a⟩)) U
      (𝓝 (tr T ω σ)) := by
  rcases S.mid_or_late i with ⟨t, p, h⟩ | h
  · obtain rfl := tm_time hL hσ h.1 (S.mid_time h)
    rw [tr, S07.completedTrunk_before (T.branch ω) _ h.1]
    exact S.tip_label h a
  · have h1 : fin T ω ≤ σ := by
      refine le_of_forall_lt fun t ht => ?_
      obtain ⟨t', h2, h3⟩ := exists_between ht
      refine h2.trans_le (ge_of_tendsto hσ ?_)
      filter_upwards [h t' (by rw [← P491.fin_coe hL]; exact_mod_cast h3)] with n hn
      refine le_min ?_ h3.le
      rw [Real.le_toNNReal_iff_coe_le (P491.ut_nonneg hL n _)]
      exact (le_div_iff₀ (P165.time_pos (P491.size_one hL n))).2 hn
    rw [tr, S07.completedTrunk_after (T.branch ω) _ ((P491.fin_coe hL).ge.trans (by exact_mod_cast h1))]
    exact S.late_limit h (hi.mono fun n hn => ⟨hn, le_rfl⟩)

/-- The outer vertices of the ring of the step `i`. -/
def Ring (hL : Level T ω L) (n i : ℕ) (Q : DiskDart (L.x n).1.2 → Prop) : Prop :=
  ∀ side runs (hw : (L.word n)[i]? = some (.face side runs)) k, Q ((levelSurvivor hL n i).dart (((levelTrack hL n).face hw).equiv (.inr (k, true))))

theorem ring_pick (hL : Level T ω L) {i : ℕ → ℕ} {Q : ℕ → ℂ → Prop}
    (h : ¬ ∀ᶠ n in U, Ring hL n (i n) fun d => Q n (G n (origin (H n).cap d))) :
    ∃ q : ∀ n, RingProbe L n, ∀ᶠ n in U, (q n).Valid hL (H n) ∧ (q n).index = i n ∧ ¬ Q n (G n (origin (H n).cap (q n).dart)) := by
  refine P491.pick_dep (Q := fun n q => q.Valid hL (H n) ∧ q.index = i n ∧ ¬ Q n (G n (origin (H n).cap q.dart))) (RingProbe.nonempty hL) ((Ultrafilter.eventually_not.2 h).mono fun n hn => ?_)
  unfold Ring at hn
  push Not at hn
  obtain ⟨side, runs, hw, k, hn⟩ := hn
  let r : LevelRing L n := ⟨i n, side, runs, hw⟩
  refine ⟨RingProbe.ofRing hL (H n) r k false 0, ⟨r, k, false, 0, rfl⟩, rfl, ?_⟩
  have := r.dart_origin hL (H n) k
  change ¬ Q n (G n (origin (H n).cap (r.dart hL (H n) k)))
  rw [← this]; exact hn

theorem ring_tail (hL : Level T ω L) (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hU : (U : Filter ℕ) ≤ atTop) {i : ℕ → ℕ} {σ : ℝ≥0}
    (hσ : Tm T ω L U i σ) (hj : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in U, L.step j n ≠ i n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, Ring hL n (i n) fun d => Nr {tr T ω σ} ε (G n (origin (H n).cap d)) := by
  by_contra hcon
  obtain ⟨q, hq⟩ := ring_pick (Q := fun _ => Nr {tr T ω σ} ε) hL hcon
  have h1 : σ ≤ fin T ω := le_of_tendsto' hσ fun n => min_le_right _ _
  have h2 := P491.probe_tail_label hL F H G hG hU q (hq.mono fun _ h => h.1)
    (fun j h => by filter_upwards [hq, hj j h] with n h3 h4; rw [h3.2.1]; exact h4) h1
    (hσ.congr' (hq.mono fun n h => by dsimp only; rw [h.2.1]))
  obtain ⟨n, h3, h4⟩ := (hq.and (Metric.tendsto_nhds.1 h2 ε hε)).exists
  exact h3.2.2 ⟨_, rfl, h4⟩

theorem image_mem (hL : Level T ω L) {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    d.image (t * d.perimeter) ∈ im T ω j := by
  obtain ⟨-, -, -, h2, -⟩ := hL.2.2.2.1.2.2.2.2.2.2.2.2.2.1 j d hj
  rw [← h2 t ht]
  exact ⟨_, P489.label_ball (hL.2.2.2.2.1 j) _, rfl⟩

theorem ring_fixed (hL : Level T ω L) (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hU : (U : Filter ℕ) ≤ atTop) {i : ℕ → ℕ}
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d) (hi : ∀ᶠ n in U, L.step j n = i n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, Ring hL n (i n) fun d => Nr (im T ω j) ε (G n (origin (H n).cap d)) := by
  by_contra hcon
  obtain ⟨q, hq⟩ := ring_pick (Q := fun _ => Nr (im T ω j) ε) hL hcon
  obtain ⟨a, -, hJ⟩ := P491.exists_isJ hL.2.2.2.1 hj
  obtain ⟨a, rfl⟩ := P491.exists_cs a
  obtain ⟨ρ, hρ, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds (U.map fun n => (q n).rank) (by
    simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact hq.mono fun n hn => hn.1.rank)
  have hlim : Tendsto (fun n => (q n).rank) U (𝓝 ρ) := hlim
  have he : ∀ᶠ n in U, (q n).Valid hL (H n) ∧ (q n).index = L.step j n := by
    filter_upwards [hq, hi] with n h1 h2; exact ⟨h1.1, h1.2.1.trans h2.symm⟩
  have h2 := P491.outer_label hL hU F (fun n => (H n).cap) G hG hj hJ (t := fun n => (q n).side) (runs := fun n => (q n).runs)
    (m := fun n => (q n).k.val + 1) (c := fun n => levelLengths hL n (q n).index)
    (he.mono fun n hn => by rw [← hn.2]; exact hn.1.word) (he.mono fun n hn => by rw [← hn.2]; exact hn.1.lens)
    (he.mono fun n hn => hn.1.counts) hρ hlim (fun n => (q n).dart) (he.mono fun n hn => by rw [← hn.2]; exact hn.1.occ)
  obtain ⟨n, h3, h4⟩ := (hq.and (Metric.tendsto_nhds.1 h2 ε hε)).exists
  refine h3.2.2 ⟨_, image_mem hL hj ?_, h4⟩
  split_ifs
  · exact ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  · exact hρ

/-- The piece of a fixed jump lies near the image of the jump disk. -/
theorem piece_fixed (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) {j : ℕ} (hj : (T.piece ω j).isSome) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P, (L.pieces n)[L.step j n]? = some P → 0 < P.filling.1 → (∀ a, diskCrossed P.filling.2 a ↔ diskCrossed (L.x n).1.2 (P.dart a)) →
      ∀ a, ∀ u ∈ dartCell (H n).cap (P.dart a), Nr (im T ω j) ε (G n u) := by
  filter_upwards [hG.2.2.1 j hj ε hε] with n hn P hP hp hc a u hu
  obtain ⟨h1, h2⟩ := hn P hP hp
  rcases P489.mem_cell hu with ⟨t', p, h3, rfl⟩ | rfl
  · have h4 : diskCrossed P.filling.2 a := (hc a).2 (by
      have := ((H n).exact.2.2.2.1 (.inl t')).1 ⟨t', rfl⟩
      rw [h3] at this; exact this)
    obtain ⟨t, ht⟩ := darts_inl h4 (F n _ P hP hp).exact
    have h5 := h1 t t' ⟨a, ht, h3⟩ (samePoint t t' p)
    rw [P489.same_same] at h5
    exact ⟨_, P489.ph_image j _ (spot_side (F n _ P hP hp).exact ht _), h5⟩
  · exact ⟨_, P489.ph_image j _ (P489.origin_side (F n _ P hP hp).exact a), h2 a⟩

theorem Nr.single {z y : ℂ} {r : ℝ} : Nr {z} r y ↔ dist y z < r := by simp [Nr]

/-- **What the steps `i n` take off.** -/
theorem site (hL : Level T ω L) (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hU : (U : Filter ℕ) ≤ atTop)
    {i : ℕ → ℕ} {σ : ℝ≥0} (hσ : Tm T ω L U i σ) (hi : ∀ᶠ n in U, i n ≤ (L.word n).length) {d : ∀ n, DiskDart (L.x n).1.2}
    (hd : ∀ᶠ n in U, d n ∈ range (levelSurvivor hL n (i n)).dart ∧
      (i n < (L.word n).length → d n ∉ range (levelSurvivor hL n (i n + 1)).dart))
    {u : ∀ n, Cap (H n).cap} (hu : ∀ᶠ n in U, u n ∈ dartCell (H n).cap (d n)) :
    (∀ ε > 0, ∀ᶠ n in U, dist (G n (u n)) (tr T ω σ) < ε) ∨
    ∃ j c, T.piece ω j = some c ∧ c.time = σ ∧ (∀ᶠ n in U, L.step j n = i n) ∧ ∀ ε > 0, ∀ᶠ n in U, Nr (im T ω j) ε (G n (u n)) := by
  obtain ⟨l, S⟩ := level_setup hL hG hU
  have htip : ∀ ε > 0, ∀ᶠ n in U, ∀ a, dist (G n (fr (H n).cap (L.word n) (levelLengths hL n) (levelSurvivor hL n) (i n)
      ⟨a, (levelLengths hL n (i n)).get a⟩)) (tr T ω σ) < ε := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 (tip_limit hL S hi hσ .left) ε hε, Metric.tendsto_nhds.1 (tip_limit hL S hi hσ .right) ε hε]
      with n h1 h2 a
    cases a; exacts [h1, h2]
  by_cases hfix : ∃ j, (T.piece ω j).isSome ∧ ∀ᶠ n in U, L.step j n = i n
  · right
    obtain ⟨j, hj', hij⟩ := hfix
    obtain ⟨c, hj⟩ := Option.isSome_iff_exists.1 hj'
    obtain ⟨a, -, hJ⟩ := P491.exists_isJ hL.2.2.2.1 hj
    obtain ⟨a, rfl⟩ := P491.exists_cs a
    obtain rfl : σ = c.time := tm_time hL hσ hJ.jump.2.1
      (((P491.jump_lims hL hj hJ).1.mono_left hU).congr' (hij.mono fun n hn => by rw [hn]))
    refine ⟨j, c, hj, rfl, hij, fun ε hε => ?_⟩
    have he : 0 < ε / 3 := by positivity
    filter_upwards [hij, hU (hL.steps hj), hd, hu, htip _ he, S.free_small he, ring_fixed hL hG hU hj hij he,
      hU (piece_fixed hG hj' hε)] with n h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1] at h2 h8
    rcases step_near (H n).exact (levelTrack hL n) h6 he h2 (fun a => ⟨_, (P489.trunk_image hL hj).2, h5 a⟩) h7 h3.1 (h3.2 h2) with h9 | ⟨P, a, a', h9, h10, -⟩
    · obtain ⟨z, hz, h10⟩ := h9 _ h4
      exact ⟨z, hz, by linarith⟩
    · rw [h10] at h4
      have hP := ((track_of (levelTrack hL n)).piece (Sub.whole _) (whole_turn (H n).exact (track_of (levelTrack hL n))) h9).2
      exact h8 P h9 (pos_of_dart a) hP.cross a _ h4
  · left
    push Not at hfix
    have hj : ∀ j, (T.piece ω j).isSome → ∀ᶠ n in U, L.step j n ≠ i n := hfix
    intro ε hε
    have he : 0 < ε / 4 := by positivity
    obtain ⟨N, hN⟩ := hG.2.2.2.2.2.2 _ he
    have h0 : ∀ᶠ n in U, ∀ j ∈ {j | j < N ∧ (T.piece ω j).isSome}, L.step j n ≠ i n :=
      (((finite_lt_nat N).subset fun j h => h.1).eventually_all).2 fun j h => hj j h.2
    filter_upwards [h0, hU hN, hi, hd, hu, htip _ he, S.free_small he, ring_tail hL hG hU hσ hj he] with n h1 h2 hi h3 h4 h5 h6 h7
    have hsm : ∀ P, (L.pieces n)[i n]? = some P → ∀ a a', d n = P.dart a →
        dist (G n (u n)) (G n (origin (H n).cap (P.dart a'))) < ε / 4 := by
      intro P hP a a' h8
      rw [h8] at h4
      exact h2 _ P hP (fun j hjN hj' => h1 j ⟨hjN, hj'⟩) a a' _ h4 _ (origin_cell (H n).exact _)
    rcases hi.lt_or_eq with hi | hi
    · rcases step_near (H n).exact (levelTrack hL n) h6 he hi (fun a => Nr.single.2 (h5 a)) h7 h3.1 (h3.2 hi) with h9 | ⟨P, a, a', h9, h10, h11⟩
      · have := Nr.single.1 (h9 _ h4); linarith
      · have h12 := Nr.single.1 h11
        have h13 := hsm P h9 a a' h10
        linarith [dist_triangle (G n (u n)) (G n (origin (H n).cap (P.dart a'))) (tr T ω σ)]
    · obtain ⟨-, -, a', -, h8⟩ := fr_spec (J := (H n).cap) (track_of (levelTrack hL n)) hi.le
        (o := ⟨.left, (levelLengths hL n (i n)).get .left⟩) le_rfl
      obtain ⟨a, ha⟩ := h3.1
      have h9 : (L.pieces n)[i n]? = some (levelSurvivor hL n (i n)) := by rw [hi]; exact (levelTrack hL n).last
      have h12 := hsm _ h9 a a' ha.symm
      have h13 := h5 .left
      rw [← h8] at h13
      have h14 : dist (G n (origin (H n).cap ((levelSurvivor hL n (i n)).dart a'))) (tr T ω σ) < ε / 4 := h13
      linarith [dist_triangle (G n (u n)) (G n (origin (H n).cap ((levelSurvivor hL n (i n)).dart a'))) (tr T ω σ)]
#print axioms site
end CriticalFK.P1419
