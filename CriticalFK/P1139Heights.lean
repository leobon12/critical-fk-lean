import CriticalFK.P1139Surround
import CriticalFK.P205Palm

/-! P1139: the two aligned heights. In the lift normalised at a wall, the side mean of a direct child
differs from the datum of the wall by twice the height gap. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1139
open S10 P202 P209 P38 P203 P801

/-- The lift at a wall and the lift in the ball differ by the shift of the wall. -/
theorem lift_shift {J : AuxiliaryField} {W : Wall} (hW : W.Valid) {n : ℕ}
    (hn : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) {t : Side} (ht : pole ∉ W.side t)
    (hL : LiftAtWall J W (liftAtWall J W)) {S : WallSystem} (hB : LiftHeight t ((J, S), W))
    {k : Fld (fieldBall n)} (hk : IsRealLift (localField (fieldBall n) J) k) {κ : ℤ}
    (hkB : BoundaryHeight (sideWindow W t) (W.datum t + (κ : ℝ) * commonPeriod) (restrictField (sideWindow W t) k)) :
    k = shift (restrictField (fieldBall n) (liftAtWall J W)) ((κ : ℝ) * commonPeriod) := by
  have hp : pole ∉ W.loop.trace := fun h => by
    obtain ⟨w, -, hw⟩ := hn h; exact OnePoint.coe_ne_infty w hw
  have h1 : localField (fieldBall n) J =
      reduceField commonPeriod (restrictField (fieldBall n) (liftAtWall J W)) := by
    conv_lhs => rw [← hL.1]
    obtain ⟨φ, hφ⟩ := P205.exists_unit
    exact Lib.N21_2.part_reduce commonPeriod_pos le_top hφ _
  have h2 : reduceField commonPeriod (restrictField (fieldBall n) (liftAtWall J W)) =
      reduceField commonPeriod k := h1.symm.trans hk.symm
  obtain ⟨j, hj⟩ := (P200.D6_1a_of.2.2.2.2.1 _ _ _).1 h2
  have hle := inner_le_ball hW hn ht
  have h3 : restrictField (sideWindow W t) k =
      fieldHeightEquiv (sideWindow W t) ((j : ℝ) * commonPeriod)
        (restrictField (sideWindow W t) (liftAtWall J W)) := by
    rw [hj, Lib.N21_2.restrict_shift hle, P202.restrict_restrict le_top hle]
    rfl
  have h4 := boundaryHeight_eq_of_field_shift (side_boundedDisk hW hp ht) (hB ht) hkB h3
  rw [hj, add_left_cancel h4]

/-- The side mean of a wall in the lift normalised at another wall. -/
theorem side_mean {J : AuxiliaryField} {W V : Wall} {n : ℕ} (hV : V.Valid) (hLW : LiftAtWall J W (liftAtWall J W))
    (hLV : LiftAtWall J V (liftAtWall J V)) {k : Fld (fieldBall n)} {κ ν : ℤ}
    (hW : k = shift (restrictField (fieldBall n) (liftAtWall J W)) ((κ : ℝ) * commonPeriod))
    (hV' : k = shift (restrictField (fieldBall n) (liftAtWall J V)) ((ν : ℝ) * commonPeriod)) (t : Side) :
    realSideMean (liftAtWall J W) V t = V.datum t + (ν : ℝ) * commonPeriod - (κ : ℝ) * commonPeriod := by
  obtain ⟨φ, hφ⟩ := Lib.N21_2Fin.exists_mass_one (V := fieldBall n) (fieldBall_nonempty n)
  have hm : mass (asTest ⊤ φ) = 1 := by rw [Lib.N21_2.mass_asTest le_top, hφ]
  have h1 := (P205.actualLevel_eq hV hLW.1 hLV hm).2
  have h2 := congrArg (fun g : Fld (fieldBall n) => g φ) (hW.symm.trans hV')
  simp only [Lib.N21_2.shift_apply_window, Lib.N2_3R.restrictField_apply le_top, hφ, mul_one] at h2
  unfold realSideMean Wall.datum sideHeight
  rw [h1]; linarith

theorem datum_opp (W : Wall) (t : Side) : W.datum t = W.datum t.opp - 2 * heightGap ∨
    W.datum t = W.datum t.opp + 2 * heightGap := by
  cases t <;> simp only [Wall.datum, sideHeight, Side.sign, Side.opp]
  · left; ring1
  · right; ring1

theorem exists_ball {W : Wall} (hp : pole ∉ W.loop.trace) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → W.loop.trace ⊆ S43.disk ((m : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_far (isClosed_trace W.loop).isOpen_compl hp
  refine ⟨n, fun m hm z hz => ?_⟩
  cases z using OnePoint.rec with
  | infty => exact (hp hz).elim
  | coe w =>
    refine mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
    by_contra h
    have : (n : ℝ) ≤ m := by exact_mod_cast hm
    exact hn (show (n : ℝ) ≤ ‖w‖ by linarith) hz

/-- The facts of one sample of the sphere. -/
structure Sph1 (p : Bool) (x : WallSample) : Prop where
  valid : ValidSystem p x.2
  noPole : ∀ W, Occurs x.2 W → pole ∉ W.loop.trace
  loc : ∀ n, LocalFacts n (localField (fieldBall n) x.1) x.2
  sur : ∀ n : ℕ, ∃ W, Occurs x.2 W ∧ W ∈ around ((n : ℝ) + 1)
  lift : ∀ W, Occurs x.2 W → LiftAtWall x.1 W (liftAtWall x.1 W)
  bdry : ∀ W, Occurs x.2 W → ∀ t, LiftHeight t (x, W)

namespace Sph1
variable {p : Bool} {x : WallSample} (H : Sph1 p x)
include H

theorem parent {W : Wall} {s : Side} (hW : Occurs x.2 W) (hs : pole ∈ W.side s) :
    ∃ P v, DirectChild x.2 W s P ∧ P.side v ⊆ W.side s ∧ pole ∈ P.side v ∧ DirectChild x.2 P v.opp W := by
  obtain ⟨n, hn⟩ := exists_ball (H.noPole W hW)
  obtain ⟨P, hP, t, h1, h2⟩ := H.sur n
  refine exists_parent H.valid H.noPole hW hs hP h2 fun z hz => ?_
  obtain ⟨w, hw, rfl⟩ := hn n le_rfl hz
  have h3 := h1 (Metric.ball_subset_closedBall hw)
  rwa [sw_eq (valid_of H.valid hP), points_sideWindow (valid_of H.valid hP)] at h3

theorem not_both {W : Wall} (hW : Occurs x.2 W) {s : Side} (hs : pole ∈ W.side s) : pole ∉ W.side s.opp :=
  fun h => (sides (valid_of H.valid hW) s).disj.le_bot ⟨hs, h⟩

/-- **The aligned heights** of a wall and a direct child. -/
theorem child_mean {W V : Wall} {s t : Side} (hW : Occurs x.2 W) (hV : DirectChild x.2 W s V)
    (ht : V.side t ⊆ W.side s) :
    realSideMean (liftAtWall x.1 W) V t = W.datum s - 2 * heightGap ∨
      realSideMean (liftAtWall x.1 W) V t = W.datum s + 2 * heightGap := by
  have hWv := valid_of H.valid hW
  have hVv := valid_of H.valid hV.1
  -- two walls below a common ball, with their shifts
  have key : ∀ n : ℕ, W ∈ locW n x.2 → V ∈ locW n x.2 →
      ∃ k : Fld (fieldBall n), ∃ κ : Wall → ℤ,
        (realSideMean (liftAtWall x.1 W) V t = V.datum t + (κ V : ℝ) * commonPeriod - (κ W : ℝ) * commonPeriod) ∧
        ∀ P ∈ locW n x.2, ∀ W ∈ locW n x.2, ∀ t u, pole ∉ P.side t → pole ∉ W.side u →
          DirectChild x.2 P t W → W.datum u.opp + (κ W : ℝ) * commonPeriod = P.datum t + (κ P : ℝ) * commonPeriod := by
    intro n hWn hVn
    obtain ⟨k, hk, κ, h1, h2⟩ := H.loc n
    refine ⟨k, κ, ?_, h2⟩
    have hsh : ∀ X ∈ locW n x.2, k = shift (restrictField (fieldBall n) (liftAtWall x.1 X)) ((κ X : ℝ) * commonPeriod) := by
      intro X hX
      have hXv := valid_of H.valid hX.1
      obtain ⟨v, hv⟩ : ∃ v, pole ∉ X.side v := by
        by_contra h
        push Not at h
        exact H.not_both hX.1 (h .left) (h .right)
      exact lift_shift hXv hX.2 hv (H.lift X hX.1) (H.bdry X hX.1 v) hk (h1 X hX v hv).2
    exact side_mean hVv (H.lift W hW) (H.lift V hV.1) (hsh W hWn) (hsh V hVn) t
  suffices h : ∃ κ ν : ℝ, realSideMean (liftAtWall x.1 W) V t = V.datum t + ν - κ ∧
      V.datum t.opp + ν = W.datum s + κ by
    obtain ⟨κ, ν, h1, h2⟩ := h
    rcases datum_opp V t with h3 | h3
    · left; rw [h1, h3]; linarith
    · right; rw [h1, h3]; linarith
  obtain ⟨a, ha⟩ := exists_ball (H.noPole W hW)
  obtain ⟨b, hb⟩ := exists_ball (H.noPole V hV.1)
  by_cases hs : pole ∈ W.side s
  · by_cases hp : pole ∈ V.side t
    · obtain ⟨k, κ, h1, h2⟩ := key (max a b) ⟨hW, ha _ (le_max_left _ _)⟩ ⟨hV.1, hb _ (le_max_right _ _)⟩
      have h3 := h2 V ⟨hV.1, hb _ (le_max_right _ _)⟩ W ⟨hW, ha _ (le_max_left _ _)⟩ t.opp s.opp
        (H.not_both hV.1 hp) (H.not_both hW hs) (child_is_parent H.valid H.noPole hW hV ht hp)
      rw [opp_opp] at h3
      exact ⟨_, _, h1, h3.symm⟩
    · obtain ⟨P, v, hP1, hP2, hP3, hP4⟩ := H.parent hW hs
      have hPv := H.not_both hP1.1 hP3
      have hPV := sibling H.valid H.noPole hs hP1.1 hP4 hPv hV ht hp
      obtain ⟨d, hd⟩ := exists_ball (H.noPole P hP1.1)
      set n := max (max a b) d with hn
      have hWn : W ∈ locW n x.2 := ⟨hW, ha _ (by omega)⟩
      have hVn : V ∈ locW n x.2 := ⟨hV.1, hb _ (by omega)⟩
      have hPn : P ∈ locW n x.2 := ⟨hP1.1, hd _ (by omega)⟩
      obtain ⟨k, κ, h1, h2⟩ := key n hWn hVn
      have h3 := h2 P hPn W hWn v.opp s.opp hPv (H.not_both hW hs) hP4
      have h4 := h2 P hPn V hVn v.opp t hPv hp hPV
      rw [opp_opp] at h3
      exact ⟨_, _, h1, h4.trans h3.symm⟩
  · obtain ⟨k, κ, h1, h2⟩ := key (max a b) ⟨hW, ha _ (le_max_left _ _)⟩ ⟨hV.1, hb _ (le_max_right _ _)⟩
    exact ⟨_, _, h1, h2 W ⟨hW, ha _ (le_max_left _ _)⟩ V ⟨hV.1, hb _ (le_max_right _ _)⟩ s t hs
      (fun h => hs (ht h)) hV⟩

end Sph1
end CriticalFK.P1139
