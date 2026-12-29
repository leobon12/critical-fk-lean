import CriticalFK.P489Step
import CriticalFK.P489Cap
import CriticalFK.P490Near
import CriticalFK.P481Cap
import CriticalFK.S48StatementsLevel

/-! P489: for every disk of the level the jumps with a small number whose pieces are already near their limits. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

/-- The closure map of the jump `j` after a frame. -/
def ph (T : TreeSpace Ω) (ω : Ω) (j : ℕ) {D : Filling} (F : Frame D) (x : Cap F.cap) : ℂ := T.map ω j (plane (F.place x))

theorem plane_cont : ContinuousOn plane closedDisc := by
  rintro _ ⟨w, -, rfl⟩
  exact ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.2 (by exact continuousAt_id))

theorem plane_ball {x : ST3.Sphere} (h : x ∈ closedDisc) : plane x ∈ Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨w, hw, rfl⟩ := h; exact hw

theorem ph_cont (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) {D : Filling} (F : Frame D) :
    ContinuousOn (ph T ω j F) (capSide F.cap) := by
  refine (P485.map_chart hL.2.2.2.1 hj).cont.comp (plane_cont.comp F.place.continuous.continuousOn fun x hx => (P481.frame_side F x).1 hx) ?_
  exact fun x hx => plane_ball ((P481.frame_side F x).1 hx)

theorem ph_image (j : ℕ) {D : Filling} (F : Frame D) {x : Cap F.cap} (hx : x ∈ capSide F.cap) :
    ph T ω j F x ∈ T.map ω j '' Metric.closedBall 0 1 := ⟨_, plane_ball ((P481.frame_side F x).1 hx), rfl⟩

theorem image_sub (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    T.map ω j '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 1 := (P484.map_mapsTo hL.2.2.2.1 hj).image_subset

/-- The initial vertex, as a function of darts. -/
theorem origin_vf {D : Filling} {J : JoinedDisk D.1 D.2} (h : J.Exact) : VF D.2 (origin J) := by
  intro a
  have := P490.origin_Turn h (diskFlip D.2 a)
  rwa [flip_flip] at this

theorem origin_side {D : Filling} {J : JoinedDisk D.1 D.2} (h : J.Exact) (a : DiskDart D.2) : origin J a ∈ capSide J := by
  refine (P481.cells J h h.1).1 a ?_
  unfold origin dartCell
  rcases e : J.darts.symm (.inl (.inl a)) with t | q
  · exact ⟨_, rfl⟩
  · rfl

/-- The ring of the frame of a piece carries the boundary labels of the jump disk, up to `e`. -/
def RingNear (T : TreeSpace Ω) (ω : Ω) (e : ℝ) (j : ℕ) {D : Filling} (F : Frame D) : Prop :=
  ∀ i b t, ringFlag F.cap i b = some t → ∀ p, spot F.cap t p ∈ capSide F.cap →
    dist (ph T ω j F (spot F.cap t p)) (T.map ω j ((T.disk (T.shift j ω)).label (i / D.1))) < e

theorem ring_near (hL : Level T ω L) {F : ChildFrames L} {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦) {j : ℕ}
    (hj : (T.piece ω j).isSome) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1), RingNear T ω e j (F n _ P h hp) := by
  have hc : IsCompact (closedDisc) := (isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe
  have hu := hc.uniformContinuousOn_of_continuous ((P485.map_chart hL.2.2.2.1 hj).cont.comp plane_cont fun x hx => plane_ball hx)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 hu e he
  filter_upwards [hK.2 j hj δ hδ] with n hn P h hp i b t ht p hside
  have h2 := (P481.frame_side _ _).1 hside
  have h3 := (hn P h hp).1 i b t ht p h2
  have h4 := h1 _ h2 _ ⟨_, label_ball (hL.2.2.2.2.1 j) _, rfl⟩ h3
  rw [Function.comp_apply, Function.comp_apply] at h4
  exact h4

/-- The jumps with number below `N` are ready in the disk `n`. -/
def Ready (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L) (N n : ℕ) : Prop :=
  ∀ j < N, (T.piece ω j).isSome →
    (∃ d, T.piece ω j = some d ∧ |stepTime (L.size n) (L.step j n) - d.time| < 1 / ((N : ℝ) + 1)) ∧
    (∃ P, (L.pieces n)[L.step j n]? = some P ∧ 0 < P.filling.1) ∧
    (∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1), RingNear T ω (1 / ((N : ℝ) + 1)) j (F n _ P h hp)) ∧
    ∀ j' < N, (T.piece ω j').isSome → L.step j n = L.step j' n → j = j'

/-- Different jumps have different steps. -/
theorem steps_ne (hL : Level T ω L) {j j' : ℕ} (hj : (T.piece ω j).isSome) (hj' : (T.piece ω j').isSome) (hne : j ≠ j') :
    ∀ᶠ n in atTop, L.step j n ≠ L.step j' n := by
  have h := hL.2.2.2.1
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 hj'
  obtain ⟨a, e1, hJ⟩ := exists_isJ h hd
  obtain ⟨a', e1', hJ'⟩ := exists_isJ h hd'
  obtain ⟨a, rfl⟩ := exists_cs a
  obtain ⟨a', rfl⟩ := exists_cs a'
  obtain ⟨j1, -, -, j4⟩ := jump_lims hL hd hJ
  obtain ⟨j1', -, -, j4'⟩ := jump_lims hL hd' hJ'
  by_cases ht : d.time = d'.time
  · have ha : a ≠ a' := by
      rintro rfl
      rw [ht] at e1
      exact hne ((P142.isJumpEnumeration.2 (T.path ω)).2 j j' _ e1 e1')
    filter_upwards [j4, j4'] with n ⟨s, k1, k2, _⟩ ⟨s', k1', k2', _⟩ e
    rw [e, k1'] at k1
    obtain rfl := Option.some.inj k1
    exact ha (k2.symm.trans k2')
  · have h1 := j1.sub j1'
    have h2 : (d.time : ℝ) - d'.time ≠ 0 := sub_ne_zero.2 fun e => ht (NNReal.coe_injective e)
    filter_upwards [h1.eventually_ne h2] with n h3 e
    exact h3 (by rw [e, sub_self])

/-- The pieces of a jump have positive perimeters. -/
theorem piece_pos (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    ∀ᶠ n in atTop, ∃ P, (L.pieces n)[L.step j n]? = some P ∧ 0 < P.filling.1 := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hj
  obtain ⟨a, -, hJ⟩ := exists_isJ hL.2.2.2.1 hd
  have hp : 0 < |S07.sideJump (T.path ω) a d.time| := abs_pos.2 hJ.jump.2.2
  filter_upwards [jump_near hL hd hJ hp] with n ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨c', E, hT⟩ := exists_track (hL.2.1 n).2.2.1
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨C, E', k1, -, -, k2, -⟩ := hT.step _ hi
  refine ⟨_, k1, ?_⟩
  change 0 < C.filling.1
  rw [k2]
  by_contra h0
  rw [Nat.pos_iff_ne_zero, not_not] at h0
  rw [h0, Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_abs] at h7
  exact lt_irrefl _ h7

theorem ready_ev (hL : Level T ω L) {F : ChildFrames L} {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦) (N : ℕ) :
    ∀ᶠ n in atTop, Ready T ω L F N n := by
  have hN : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  have h1 : ∀ j ∈ {j | j < N}, ∀ᶠ n in atTop, (T.piece ω j).isSome →
      (∃ d, T.piece ω j = some d ∧ |stepTime (L.size n) (L.step j n) - d.time| < 1 / ((N : ℝ) + 1)) ∧
      (∃ P, (L.pieces n)[L.step j n]? = some P ∧ 0 < P.filling.1) ∧
      (∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1), RingNear T ω (1 / ((N : ℝ) + 1)) j (F n _ P h hp)) ∧
      ∀ j' ∈ {j | j < N}, (T.piece ω j').isSome → L.step j n = L.step j' n → j = j' := by
    intro j _
    by_cases hj : (T.piece ω j).isSome
    swap
    · exact .of_forall fun n h => absurd h hj
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨a, -, hJ⟩ := exists_isJ hL.2.2.2.1 hd
    have h2 : ∀ᶠ n in atTop, ∀ j' ∈ {j | j < N}, (T.piece ω j').isSome → L.step j n = L.step j' n → j = j' := by
      refine (Set.finite_lt_nat N).eventually_all.2 fun j' _ => ?_
      by_cases hj' : (T.piece ω j').isSome
      · by_cases hne : j = j'
        · exact .of_forall fun n _ _ => hne
        · exact (steps_ne hL hj hj' hne).mono fun n hn _ e => absurd e hn
      · exact .of_forall fun n h => absurd h hj'
    filter_upwards [jump_near hL hd hJ hN, piece_pos hL hj, ring_near hL hK hj hN, h2] with n ⟨s, c, k1, k2, k3, k4, k5, k6⟩ k7 k8 k9 _
    exact ⟨⟨d, hd, k5⟩, k7, k8, k9⟩
  exact ((Set.finite_lt_nat N).eventually_all.2 h1).mono fun n hn j hj => hn j hj

/-- The number of jumps used in the disk `n`. -/
def num (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L) (n : ℕ) : ℕ := Nat.findGreatest (fun N => Ready T ω L F N n) n

theorem num_ready (F : ChildFrames L) (n : ℕ) : Ready T ω L F (num T ω L F n) n :=
  Nat.findGreatest_spec (P := fun N => Ready T ω L F N n) (Nat.zero_le n) fun j hj => absurd hj (Nat.not_lt_zero j)

theorem num_lim (hL : Level T ω L) {F : ChildFrames L} {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦) :
    Tendsto (num T ω L F) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [ready_ev hL hK N, eventually_ge_atTop N] with n h1 h2
  exact Nat.le_findGreatest h2 h1

/-- The error in the disk `n`. -/
def err (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L) (n : ℕ) : ℝ := 1 / ((num T ω L F n : ℝ) + 1)

theorem err_lim (hL : Level T ω L) {F : ChildFrames L} {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦) :
    Tendsto (err T ω L F) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp (num_lim hL hK)

theorem err_pos (F : ChildFrames L) (n : ℕ) : 0 < err T ω L F n := by unfold err; positivity

end CriticalFK.P489
