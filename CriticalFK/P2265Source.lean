import CriticalFK.P2265Side
import CriticalFK.P1648Outer

/-! P2265, part 6: the interfaces of slices on the rims of the roots, on the rim of the inside of a ring (`blue_rl`, `red_rl`, `inner_rl`) and on the side of the survivor (`outer_side1`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2265
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P2254
open P873 (IsCentral)

section one
variable {S : List (ℕ × ℕ)} {B : List ℕ}

/-- The numbers on the rim on which they were made. -/
def Fresh1 (B : List ℕ) (S : List (ℕ × ℕ)) : Prop :=
  ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ k d k' d', Rel B S k d → Rel B S k' d' → |d' - d| < B.length ∧ ∃ i, d' - d = τ * (k' - k) + i * B.length

theorem fresh_fwd (hB : B.Nodup) {lo hi : ℕ} (hh : hi ≤ B.length) (hS : S = (arc B id lo hi).zipIdx) : Fresh1 B S := by
  refine ⟨1, .inl rfl, fun k d k' d' a b => ?_⟩
  have a := (fwd_rel hB hh hS _ _).1 a
  have b := (fwd_rel hB hh hS _ _).1 b
  exact ⟨by rw [abs_lt]; omega, 0, by omega⟩

theorem fresh_back (hB : B.Nodup) {N u w : ℕ} (hN : B.length = N) (hw : w ≤ N) (hS : S = (arc B (fun r => (N - r) % N) u w).zipIdx) : Fresh1 B S := by
  refine ⟨-1, .inr rfl, fun k d k' d' a b => ?_⟩
  have a := (back_rel hB hN hw hS _ _).1 a
  have b := (back_rel hB hN hw hS _ _).1 b
  rw [hN, abs_lt]
  rcases a with a | a <;> rcases b with b | b
  · exact ⟨by omega, 0, by omega⟩
  · exact ⟨by omega, -1, by omega⟩
  · exact ⟨by omega, 1, by omega⟩
  · exact ⟨by omega, 0, by omega⟩

end one

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}
variable (E : Gen p ω h m)
include E

theorem fresh_rl (A : RimOK p ω h m S n) (hS : ∀ᶠ j in atTop, Fresh1 (rimB (p.finite j ω) n) (S j)) : RL p ω h m S n := by
  obtain ⟨w, hw⟩ := Big.one (P := p.scale)
  refine ⟨A.live, [fun _ => 0], w, hw, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton, forall_eq]; exact .inl ⟨0, .of_forall fun _ => rfl⟩
  · simp only [List.mem_singleton, forall_eq]; exact fun e he => rim_far E A.here he
  · filter_upwards [hS] with j h1 c z hc R
    rw [rimB_eq hc] at h1
    obtain ⟨τ, t, h1⟩ := h1
    rw [R.len] at h1
    obtain ⟨σ, s, T⟩ := turn_root R ⟨τ, t, h1⟩ (w j)
    refine ⟨σ, s, fun X d X' d' a b hX => ?_⟩
    obtain ⟨o, e, rfl, k⟩ := T X d X' d' a b hX
    exact ⟨0, e, ⟨_, List.mem_singleton_self _, rfl⟩, k⟩

section central
variable {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b))
include hi

theorem blue_rl : RL p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) [] := by
  refine fresh_rl E (blue_rim E.env hi).1 ?_
  filter_upwards [central_ev E.env hi, E.env.set.legal.at hi] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv
  obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
  rw [rimB_eq h1]
  refine fresh_fwd (P656.boundary_nodup _ (disk_inj h1 h3)) ?_ (by rw [h2]; exact k3)
  rw [P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact k2

theorem red_rl : RL p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) [0] := by
  refine fresh_rl E (red_rim E.env hi).1 ?_
  filter_upwards [central_ev E.env hi, E.env.set.legal.at hi, palm_blue E.env.set.ready] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv hb
  obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
  rw [rimB_eq h4]
  refine fresh_back (P656.boundary_nodup _ (disk_inj h4 h6)) ?_ ((inner_mono _ k2).trans hb.2.2.le) (by rw [h5]; exact k3)
  rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]
end central

section ring
variable {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
include hi hr

theorem inner_rl (hn' : Named (mosaicRequests h) n') (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e) :
    RL p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) n' := by
  refine fresh_rl E (inner_rim E.env hi hr hn' hb) ?_
  filter_upwards [hb, E.env.set.legal.at hi, trace_pos E.env hn'] with j ⟨z, e, h1⟩ hv ⟨c, h3, h4⟩
  obtain ⟨z', e', s, runs, k1, -, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
  cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
  obtain ⟨-, c0, hc0, hc⟩ := h1
  cases h3.symm.trans hc
  have hd : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
  have hsum := ((step_lengths k1.1 k1.2).2 s runs k3).1
  have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 k3).2.1
  have hle := (inner_mono (facePanel (p.finite j ω).2.1 z e) k5).trans hall.le
  rw [rimB_eq hc]
  refine fresh_back (P656.boundary_nodup _ (disk_inj hc h4)) (N := runs.sum) (by rw [P656.boundary_length, hd, hsum]) ?_ (by rw [hd]; exact k6)
  split_ifs
  · exact hle
  · exact Nat.sub_le _ _

theorem outer_side1 : Side1 p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r.address (.afterJump i) := by
  have A := outer_anch E.env hi hr
  refine ⟨A.live, ?_⟩
  filter_upwards [ring_state E.env hi hr, E.env.set.legal.at hi, A.old] with j ⟨c, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv ho
  have hw := valid_state h1 h2 h5
  obtain ⟨-, f1, f2, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
  obtain ⟨hL, -, q, q1, q2⟩ := slot_place hw k3
  refine ⟨_, h5, (AtS.iff h5).1 ho, ?_⟩
  generalize ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ = lo at *
  generalize ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ = hi' at *
  have rng : ∀ {k d}, Rel e.after.disk.boundary (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) k d → 0 ≤ k ∧ k < runs.length - 1 ∧ d = 1 - (low0 s runs.length lo hi' : ℤ) + k := fun {k d} a => by
    have a := (k5 k d).1 a
    refine ⟨by omega, ?_, by omega⟩
    unfold low0 at a
    split_ifs at a <;> omega
  refine ⟨s, sg s, 1 - (low0 s runs.length lo hi' : ℤ) + act0 s runs.length - sg s * (e.after.frame.sideList s).length, by cases s <;> simp [sg], fun s' k d a => ?_, fun d a => ?_⟩
  · rcases a with ⟨rfl, a⟩ | a
    · exfalso
      have a := rng ((rel_at q1).2 a)
      cases s <;> simp only [act0, SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at f1 q2 a <;> omega
    · obtain ⟨⟨a, a0⟩, a1⟩ := (slot_rel hw k3 s' k d).1 a
      have f3 : ∀ s, 0 ≤ ((e.after.frame.sideList s).length : ℤ) := fun s => by positivity
      cases s <;> cases s' <;> simp only [act0, sg, SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at f1 a a1 ⊢ <;>
        rcases a with a | a | a <;> have a := rng a <;> first | (exfalso; omega) | exact ⟨trivial, a0, by omega⟩
  · have a := rng ((rel_at k3).2 a)
    rw [a.2.2]; ring
end ring

end CriticalFK.P2265
