import CriticalFK.P1700Defs
import CriticalFK.P489Ball
import CriticalFK.P493AreaSplit
import CriticalFK.P660Fill
import CriticalFK.P655Views
import CriticalFK.P910Regular

/-! P1700: almost every fan is a picture which follows the code of its own paths and turns (from `StepDrawn`). -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal CriticalFK.P144
namespace CriticalFK.P1700
open S07 S48 S09

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

section step
variable {ω : Ω} (h : StepGeometry (T.step ω))

theorem point_eq (u : Occurrence (T.path ω)) : point T ω u = occurrenceImage (T.branch ω) u := P489.point_occ u.2

/-- A point of the closed disc which is not on the circle is in the open disc. -/
theorem ball_or {y : ℂ} (hy : y ∈ closedBall (0 : ℂ) 1) (h0 : y ∉ sphere (0 : ℂ) 1) : y ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hy) fun e => h0 (mem_sphere_zero_iff_norm.2 e))

include h

theorem point_same (u w : Occurrence (T.path ω)) : point T ω u = point T ω w ↔ Contact (T.path ω) u w := by
  rw [point_eq, point_eq]; exact h.2.2.1.2.1 u w

theorem point_continuous : Continuous (point T ω : Occurrence (T.path ω) → ℂ) := by
  have h1 : ∀ a, Continuous fun u : {u : Occurrence (T.path ω) // u.1.1 = a} => point T ω u.1 := fun a => by
    have h2 := (h.2.2.1.2.2.2 a).2
    refine (h2.comp_continuous (f := fun u : {u : Occurrence (T.path ω) // u.1.1 = a} => u.1.1.2)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) fun u => ?_).congr fun u => ?_
    · have h3 := u.1.2; rw [u.2] at h3; exact h3
    · change branchPoint (T.branch ω) a _ = branchPoint (T.branch ω) u.1.1.1 _; rw [u.2]
  refine continuous_iff_continuousAt.2 fun u => ?_
  have ho : IsOpen {w : Occurrence (T.path ω) | w.1.1 = u.1.1} :=
    (isOpen_discrete {u.1.1}).preimage (continuous_fst.comp continuous_subtype_val)
  exact (continuousOn_iff_continuous_domRestrict.2 (h1 u.1.1)).continuousAt (ho.mem_nhds rfl)

/-- The skeleton lies in the closed disc. -/
theorem point_inside (hk : ∀ j, RegularDisk (T.disk (T.shift j ω))) (u : Occurrence (T.path ω)) :
    point T ω u ∈ closedBall (0 : ℂ) 1 := by
  have hb : LabelInput (T.branch ω) := h.2.2.1
  obtain ⟨⟨a, r⟩, h0, h1⟩ := u
  change branchPoint (T.branch ω) a r ∈ _
  change 0 ≤ r at h0
  change r ≤ contourEnd (T.path ω) a at h1
  rcases le_or_gt r 1 with h2 | h2
  · rw [P183.point_le_one hb a h0 h2]; exact P489.parent_ball h a _
  rcases h1.eq_or_lt with h3 | h3
  · rw [h3]
    change branchPoint (T.branch ω) a (contourEnd (branchPath (T.branch ω)) a) ∈ _
    rw [P183.point_end hb a]; exact P489.target_ball h
  obtain ⟨t, h4, h5, h6⟩ := P489.exists_time (v := T.path ω) hb.1 h2.le h3
  by_cases hj : IsJump (T.path ω) (t, a)
  · obtain ⟨n, c, hc, rfl, hs⟩ := P489.exists_piece h hj
    obtain ⟨a', -, hJ⟩ := P489.exists_isJ h hc
    have e : a' = a := by
      have := hJ.side.trans hs
      cases a <;> cases a' <;> first | rfl | exact absurd this (by simp [S07.toBool])
    subst e
    obtain ⟨s, hs, rfl⟩ := P489.crd_surj hb hJ ⟨h5, h6⟩
    rw [P489.aperture_point hb hJ hs]
    have hp := hJ.jordan.1
    refine P489.image_ball h hk hc ?_
    split_ifs
    · exact ⟨mul_nonneg hs.1 hp.le, mul_le_of_le_one_left hp.le hs.2⟩
    · exact ⟨mul_nonneg (by linarith [hs.2]) hp.le, mul_le_of_le_one_left hp.le (by linarith [hs.1])⟩
  · have e : contourAfter (T.path ω) a t = contourBefore (T.path ω) a t := by
      unfold contourAfter
      have : ∀ n, durationAt (T.path ω) a t n = 0 := fun n => by
        unfold durationAt
        rw [ite_eq_right]
        intro hn; exact hj (((P142.isJumpEnumeration.2 (T.path ω)).1 (t, a)).2 ⟨n, hn⟩)
      simp [this]
    have e2 : r = stateCoordinate (branchPath (T.branch ω)) a t true := by
      change r = contourAfter (T.path ω) a t; linarith
    rw [e2, P183.point_state hb a true h4 (by simp)]
    have := P489.trunk_ball h hk t
    rwa [completedTrunk_before (T.branch ω) t h4] at this

theorem piece_open {n : ℕ} (hn : (T.piece ω n).isSome) : IsOpen (T.map ω n '' ball 0 1) := by
  have := P493.pieceDomain_open h n
  unfold P493.pieceDomain at this
  rwa [ite_eq_left (show ((T.step ω).piece n).isSome from hn)] at this

theorem step_apart {n m : ℕ} (hn : (T.piece ω n).isSome) (hm : (T.piece ω m).isSome) (hnm : n ≠ m) {y y' : ℂ}
    (hy : y ∈ closedBall (0 : ℂ) 1) (hy' : y' ∈ closedBall (0 : ℂ) 1) (e : T.map ω n y = T.map ω m y') : y ∈ sphere (0 : ℂ) 1 := by
  by_contra h0
  have h1 : T.map ω n y ∈ T.map ω n '' ball 0 1 := ⟨y, ball_or hy h0, rfl⟩
  have h2 : T.map ω m y' ∈ closure (T.map ω m '' ball 0 1) := by
    have h3 := (P485.map_chart h hm).cont
    refine (h3 y' hy').mono ball_subset_closedBall |>.mem_closure_image ?_
    rwa [closure_ball _ one_ne_zero]
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h2 _ (piece_open h hn) (e ▸ h1)
  exact disjoint_left.1 (h.2.2.2.2.2.2.2.2.2.2.1 n m hnm hn hm) hp hp'

end step

/-- What is used of almost every fan. -/
structure Good (Φ : FanSpace T Z) (z : Z) : Prop where
  step : ∀ a, P660.GoodStep T (Φ.node z a)
  kids : ∀ a j, RegularDisk (T.disk (T.shift j (Φ.node z a)))
  onto : P660.Onto Φ z
  ranks : ∀ a, Function.Injective (bySize (Φ.path z a))
  next : ∀ a i, T.disk (Φ.node z (a ++ [i])) = Φ.given z a i
  mesh : ∀ ε > 0, {a | ε ≤ diam (Φ.view z a '' closedBall 0 1)}.Finite

theorem good_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] {Φ : FanSpace T Z} (hM : FanMesh) (h : IsFan Φ) :
    ∀ᵐ z ∂Φ.law, Good Φ z := by
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a, P484.Her T 2 (Φ.node z a) := ae_all_iff.2 fun a =>
    ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((P660.node_law h a).ae_le (P484.ae_her h.1 2))
  filter_upwards [P655.typical_ae h, h1, P660.onto_ae h, hM Ω Z T Φ h, h.2.2.2.2.2.2.2.1] with z a1 a2 a3 a4 a5
  exact ⟨fun a => (a1 a).1, fun a j => ((a2 a).2 j).1.1, a3, fun a => (P910.bySize_spec (show CornerRegular (Φ.path z a) from (a1 a).1.1.2.2.1.1).2.1 (a1 a).2).1, a5, a4⟩

/-- **Almost every fan is a picture of its code.** -/
theorem follows_of (hS : StepDrawn) {Φ : FanSpace T Z} {z : Z} (h : Good Φ z) :
    Follows (fanPicture Φ (Φ.path z) z) (fanCode (Φ.path z) (turnAt Φ z)) := by
  have h1 : ∀ a, StepGeometry (T.step (Φ.node z a)) := fun a => (h.step a).1
  have h2 : ∀ a i, (T.piece (Φ.node z a) (bySize (Φ.path z a) i)).isSome := fun a i => (P484.piece_iff (h1 a) _).2 ((h.step a).2.2 i)
  have h3 := fun a => hS Ω T _ (h1 a) (h.kids a)
  refine ⟨fun a => point_continuous (h1 a), fun a => point_inside (h1 a) (h.kids a), fun a => point_same (h1 a), fun a y hy => ?_,
    fun a i => (P485.map_chart (h1 a) (h2 a i)).cont, fun a i => (P485.map_chart (h1 a) (h2 a i)).closed, fun a i => (h3 a).2.2 _ (h2 a i),
    fun a i t => ?_, fun a i u y hy e => ?_, fun a i j hij y hy y' hy' e => ?_, fun a => ?_, fun ε hε => ?_⟩
  · obtain ⟨t, ht⟩ := P1637.label_onto (h1 a).1 hy
    exact ⟨t, ((h3 a).1 t).symm.trans ht⟩
  · change T.map (Φ.node z a) _ (point T (Φ.node z (a ++ [i])) (occ (Φ.path z (a ++ [i])) _)) = _
    have e1 : (T.disk (Φ.node z (a ++ [i]))).label t = (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))).label (turnAt Φ z (a ++ [i]) + t) := by
      rw [h.next a i]
      unfold FanSpace.given turnAt
      dsimp only
      split_ifs
      · exact P495.rerootDisk_label (h.kids a _) _ _
      · rw [zero_add]
    exact (congrArg _ (((h3 (a ++ [i])).1 t).symm.trans e1)).trans ((h3 a).2.1 _ (h2 a i) _)
  · by_contra h0
    refine (h1 a).2.2.2.2.2.2.2.2.2.2.2.1 _ (h2 a i) u ?_
    exact ⟨y, ball_or hy h0, e.trans (point_eq (ω := Φ.node z a) u)⟩
  · exact step_apart (h1 a) (h2 a i) (h2 a j) (fun e' => hij (h.ranks a e')) hy hy' e
  · refine (h1 a).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (closure_mono ?_)
    refine iUnion₂_subset fun n hn => ?_
    obtain ⟨i, hi⟩ := h.onto a n ((P484.piece_iff (h1 a) n).1 hn)
    refine subset_iUnion_of_subset i ?_
    change _ ⊆ T.map (Φ.node z a) (bySize (Φ.path z a) i) '' _
    rw [hi]
  · simp only [fanPicture_view]; exact h.mesh ε hε

end CriticalFK.P1700
#print axioms CriticalFK.P1700.follows_of
