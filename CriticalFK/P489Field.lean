import CriticalFK.P489Choice
import CriticalFK.P489Brush

/-! P489: the values on the disks of a level. On the pieces of the ready jumps: the closure map after the frame, at the
vertices; elsewhere the point of the trunk. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P489
open S03 S08 S09 S48 P187 F14 R I01

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

/-- The jumps which are used in the disk `n`. -/
abbrev Used (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L) (n j : ℕ) : Prop :=
  j < num T ω L F n ∧ (T.piece ω j).isSome

/-- The values on the pieces. -/
def gv (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (F : ChildFrames L) (n i : ℕ) (P : Piece (L.x n).1) (a : DiskDart P.filling.2) : ℂ :=
  if h : (∃ j, Used T ω L F n j ∧ L.step j n = i) ∧ ∃ _ : (L.pieces n)[i]? = some P, 0 < P.filling.1 then
    ph T ω h.1.choose (F n i P h.2.choose h.2.choose_spec) (origin _ a)
  else pt T ω L n i

variable {F : ChildFrames L} {n : ℕ}

theorem used_inj {j j' : ℕ} (h : Used T ω L F n j) (h' : Used T ω L F n j') (e : L.step j n = L.step j' n) : j = j' :=
  (num_ready F n j h.1 h.2).2.2.2 j' h'.1 h'.2 e

theorem gv_used {j : ℕ} (h : Used T ω L F n j) {P : Piece (L.x n).1} (hP : (L.pieces n)[L.step j n]? = some P)
    (hp : 0 < P.filling.1) (a : DiskDart P.filling.2) :
    gv T ω L F n (L.step j n) P a = ph T ω j (F n _ P hP hp) (origin _ a) := by
  have h1 : (∃ j', Used T ω L F n j' ∧ L.step j' n = L.step j n) ∧ ∃ _ : (L.pieces n)[L.step j n]? = some P, 0 < P.filling.1 :=
    ⟨⟨j, h, rfl⟩, hP, hp⟩
  unfold gv
  rw [dite_eq_left h1]
  have h2 : h1.1.choose = j := used_inj h1.1.choose_spec.1 h h1.1.choose_spec.2
  exact congrArg (fun k => ph T ω k (F n _ P hP hp) (origin _ a)) h2

theorem gv_free {i : ℕ} (h : ∀ j, Used T ω L F n j → L.step j n ≠ i) (P : Piece (L.x n).1) (a : DiskDart P.filling.2) :
    gv T ω L F n i P a = pt T ω L n i := by
  unfold gv
  rw [dite_eq_right]
  rintro ⟨⟨j, h1, h2⟩, -⟩
  exact h j h1 h2

/-- The piece of a used jump. -/
theorem used_pos {j : ℕ} (h : Used T ω L F n j) {P : Piece (L.x n).1} (hP : (L.pieces n)[L.step j n]? = some P) : 0 < P.filling.1 := by
  obtain ⟨P', h1, h2⟩ := (num_ready F n j h.1 h.2).2.1
  rw [hP] at h1
  obtain rfl := Option.some.inj h1
  exact h2

/-- The initial vertex of a slot is a corner of the ring flag. -/
theorem slot_corner {D : Filling} {J : JoinedDisk D.1 D.2} (h : J.Exact) (hp : 0 < D.1) {m : ℕ} {a : DiskDart D.2}
    (ha : boundaryDart D.2 m = some a) :
    ∃ t, ringFlag J (m % D.1) false = some t ∧ origin J a = spot J t (ST1.triangleCorner 0) := by
  have hm : m % D.1 < D.1 + 0 := Nat.mod_lt _ hp
  have ht := P481.tf_spec (isCap h) ⟨m % D.1, hm⟩ false
  refine ⟨_, ringFlag_iff.2 ⟨hm, ht⟩, ?_⟩
  obtain ⟨d, h1, h2⟩ := P490.ring_base h ht
  have h1 : boundaryDart D.2 (m % D.1) = some d := h1
  rw [P160.boundary_mod, ha] at h1
  obtain rfl := Option.some.inj h1
  rw [P490.origin_eq h2, P490.origin_end, P490.flip_origin, (rflag_bit h ht).1]
  rfl

/-- The values on the piece of a used jump. -/
theorem on_jump {j : ℕ} (h : Used T ω L F n j) {P : Piece (L.x n).1} (hP : (L.pieces n)[L.step j n]? = some P)
    (x₀ : ℂ) : OnJump T ω (err T ω L F n) j (gv T ω L F n (L.step j n) P) x₀ := by
  have hp := used_pos h hP
  refine ⟨hp, fun a => ?_, fun m => ?_⟩
  · rw [gv_used h hP hp]; exact ph_image j _ (origin_side (F n _ P hP hp).exact a)
  · obtain ⟨a, ha⟩ := bd_exists P.filling.2 hp m
    rw [sv_some ha, gv_used h hP hp]
    obtain ⟨t, h1, h2⟩ := slot_corner (F n _ P hP hp).exact hp ha
    have h3 := (num_ready F n j h.1 h.2).2.2.1 P hP hp _ _ _ h1 (ST1.triangleCorner 0) (by
      rw [← h2]; exact origin_side (F n _ P hP hp).exact a)
    rw [← h2] at h3
    have e : (T.disk (T.shift j ω)).label (m / P.filling.1) = (T.disk (T.shift j ω)).label ((m % P.filling.1 : ℕ) / P.filling.1) := by
      have h4 : (m : ℝ) / P.filling.1 = (m % P.filling.1 : ℕ) / P.filling.1 + ((m / P.filling.1 : ℕ) : ℤ) := by
        have h5 : (P.filling.1 : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
        have h6 : (P.filling.1 : ℝ) * (m / P.filling.1 : ℕ) + (m % P.filling.1 : ℕ) = m := by exact_mod_cast Nat.div_add_mod m _
        rw [Int.cast_natCast]; field_simp; linarith
      rw [h4]; exact P114.label_int _ _ _ _
    rw [e]; exact h3

theorem gv_vf (i : ℕ) (P : Piece (L.x n).1) (hP : (L.pieces n)[i]? = some P) : VF P.filling.2 (gv T ω L F n i P) := by
  intro a
  by_cases h : ∃ j, Used T ω L F n j ∧ L.step j n = i
  · obtain ⟨j, h, rfl⟩ := h
    have hp := used_pos h hP
    rw [gv_used h hP hp, gv_used h hP hp, origin_vf (F n _ P hP hp).exact a]
  · have h : ∀ j, Used T ω L F n j → L.step j n ≠ i := fun j h1 h2 => h ⟨j, h1, h2⟩
    rw [gv_free h, gv_free h]

/-- The radial retraction to the closed disk. -/
def ret (z : ℂ) : ℂ := if z ∈ Metric.closedBall (0 : ℂ) 1 then z else 0

theorem ret_of {z : ℂ} (h : z ∈ Metric.closedBall (0 : ℂ) 1) : ret z = z := ite_eq_left h
theorem ret_ball (z : ℂ) : ret z ∈ Metric.closedBall (0 : ℂ) 1 := by
  unfold ret; split_ifs with h
  · exact h
  · simp

theorem sv_ball {D : Filling} {g : DiskDart D.2 → ℂ} {x₀ : ℂ} (hg : ∀ a, g a ∈ Metric.closedBall (0 : ℂ) 1)
    (h0 : x₀ ∈ Metric.closedBall (0 : ℂ) 1) (m : ℕ) : sv D.2 g x₀ m ∈ Metric.closedBall (0 : ℂ) 1 := by
  rcases h : boundaryDart D.2 m with _ | a
  · rw [sv_none h]; exact h0
  · rw [sv_some h]; exact hg a

theorem Filled.retr {x : FDisk} {b : SideLengths} {w : List Step} {l : List (Piece x.1)} {c : ℕ → SideLengths}
    {g : ℕ → (P : Piece x.1) → DiskDart P.filling.2 → ℂ} {x₀ : ℕ → ℂ} {f : DiskDart x.1.2 → ℂ} (h : Filled x b w l c g x₀ f)
    (hg : ∀ i P a, g i P a ∈ Metric.closedBall (0 : ℂ) 1) (h0 : ∀ i, x₀ i ∈ Metric.closedBall (0 : ℂ) 1) :
    Filled x b w l c g x₀ (fun a => ret (f a)) where
  vf a := congrArg ret (h.vf a)
  lens := h.lens
  steps := h.steps
  length := h.length
  child := h.child
  emb := h.emb
  disj := h.disj
  piece i P a hP := by rw [h.piece i P a hP]; exact ret_of (hg _ _ _)
  occ := h.occ
  home i o a ha := by
    obtain ⟨s, P, h1, h2, h3, h4, h5⟩ := h.home i o a ha
    refine ⟨s, P, h1, h2, h3, h4, ?_⟩
    rcases h5 with ⟨h5, e, h6⟩ | ⟨o', a', j, h5, h6, h7, h8, h9⟩
    · exact .inl ⟨h5, e, by rw [h6]; exact ret_of (hg _ _ _)⟩
    · exact .inr ⟨o', a', j, h5, h6, h7, h8, by rw [h9]; exact ret_of (sv_ball (hg _ _) (h0 _) _)⟩
  free d hd := by
    refine (h.free d hd).imp_right ?_
    rintro ⟨s, P, t, runs, m, a', v, h1, h2, h3, h4, h5, h6, h7⟩
    have hv : ret v = v := by rw [h6]; exact ret_of (sv_ball (hg _ _) (h0 _) _)
    refine ⟨s, P, t, runs, m, a', v, h1, h2, h3, h4, h5, h6, ?_⟩
    rcases h7 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact .inl ⟨congrArg ret e1, by rw [e2, hv]⟩
    · exact .inr ⟨by rw [e1, hv], congrArg ret e2⟩
  root := h.root

theorem pt_ball (hL : Level T ω L) (n i : ℕ) : pt T ω L n i ∈ Metric.closedBall (0 : ℂ) 1 := trunk_ball hL.2.2.2.1 hL.2.2.2.2.1 _

theorem gv_ball (hL : Level T ω L) (i : ℕ) (P : Piece (L.x n).1) (a : DiskDart P.filling.2) :
    gv T ω L F n i P a ∈ Metric.closedBall (0 : ℂ) 1 := by
  unfold gv
  split_ifs with h
  · exact image_sub hL h.1.choose_spec.1.2 (ph_image _ _ (origin_side (F n i P _ _).exact a))
  · exact pt_ball hL n i

/-- **Values on all disks of the level.** -/
theorem exists_vals (hL : Level T ω L) (F : ChildFrames L) {𝒦 : ℕ → Set (Set ℂ)} (hK : KidsNear T ω L F 𝒦) :
    ∃ V : Vals T ω L, V.e = err T ω L F ∧ V.g = gv T ω L F ∧ ∀ n a, V.f n a ∈ Metric.closedBall (0 : ℂ) 1 := by
  have h1 : ∀ n, ∃ c f, Filled (L.x n) (L.split n) (L.word n) (L.pieces n) c (gv T ω L F n) (pt T ω L n) f :=
    fun n => exists_filled (hL.2.1 n).2.2.1 (gv T ω L F n) (pt T ω L n) gv_vf
  choose c f hf using h1
  refine ⟨{ e := err T ω L F, e0 := err_lim hL hK, c := c, g := gv T ω L F, f := fun n a => ret (f n a)
            fill := fun n => (hf n).retr (gv_ball hL) (pt_ball hL n), dom := ?_, fixed := ?_ }, rfl, rfl, fun n a => ret_ball _⟩
  · intro n i P hP
    by_cases h : ∃ j, Used T ω L F n j ∧ L.step j n = i
    · obtain ⟨j, h, rfl⟩ := h
      obtain ⟨⟨d, h1, h2⟩, -⟩ := num_ready F n j h.1 h.2
      exact .inl ⟨j, d, h1, rfl, h2, on_jump h hP _⟩
    · exact .inr fun a => gv_free (fun j h1 h2 => h ⟨j, h1, h2⟩) P a
  · intro j d hj
    filter_upwards [(num_lim hL hK).eventually_gt_atTop j] with n hn P hP
    exact on_jump ⟨hn, by rw [hj]; rfl⟩ hP _

end CriticalFK.P489
