import CriticalFK.P2115In
import CriticalFK.P1649Slice

/-! P2115: the outer side of a slice of a ring, both sequences at once. The text of `P1649Slice.Env.outer`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} {n : Bool × ℕ → S12.Address} {s : F14.Side} {t : Bool × ℕ → ℕ} {y y' : Bool × ℕ → ℤ}

theorem low_up {x : PalmSample} {n : S12.Address} {l : ℕ} {σ : F14.Side} (h : sideLen x n l σ ≤ sideLen x n (l + 1) σ) : P965.low x n l (l + 1) σ = sideLen x n l σ := by
  refine le_antisymm (low_le le_rfl (Nat.le_succ l) σ) (le_csInf ⟨_, l, le_rfl, Nat.le_succ l, rfl⟩ ?_)
  rintro k ⟨i, h1, h2, rfl⟩
  rcases (by omega : i = l ∨ i = l + 1) with rfl | rfl
  · exact le_rfl
  · exact h

theorem hp_min (hn : D.Rd n) (H : D.HP n s t y) (H' : D.HP n s t y') : D.HP n s t fun z => min (y z) (y' z) := by
  rcases hp_lt hn H H' with e | e
  · exact hp_congr H (e.mono fun j e => min_eq_left e.le)
  · exact hp_congr H' (e.mono fun j e => min_eq_right (not_lt.1 e))

theorem hp_max (hn : D.Rd n) (H : D.HP n s t y) (H' : D.HP n s t y') : D.HP n s t fun z => max (y z) (y' z) := by
  rcases hp_lt hn H H' with e | e
  · exact hp_congr H' (e.mono fun j e => max_eq_right e.le)
  · exact hp_congr H (e.mono fun j e => max_eq_left (not_lt.1 e))

/-- **The outer sides of the slices.** -/
theorem outer {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) : Good D.world (D.lab i true 0) := by
  have C := D.ctx
  have hj := (ring_kinds hR).1
  have H := jmp_of hr hj
  have hn : D.world.Rd (D.name i r.address.length) := H.reader (cal_of hr)
  have ca : D.world.Cut (D.name i r.address.length) (D.tick (.last i)) := H.cuts.2
  have c0 : D.world.Cut (D.name i r.address.length) (D.tick (.first i)) := H.cuts.1
  obtain ⟨σ, R⟩ := ring_ev hr hR
  have G : ∀ᶠ z in D.F, ∃ (N : ℕ) (w : PeelState (ST1.representative (D.Z z).x.2.1.1.1)), (D.Z z).slice i false < (D.Z z).slice i true ∧ (D.Z z).slice i true ≤ N ∧ 3 ≤ N ∧
      mosaicState (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) = some w ∧ w.Valid ∧
      sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ + 2 = sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) σ + N ∧
      w.disk.boundary[P1648.act0 σ N]? = some w.frame.active ∧ P1648.act0 σ N ≤ sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) .right ∧
      D.lab i true 0 z = (w.disk.boundary.drop (max (if σ = .left then (D.Z z).slice i false else N - (D.Z z).slice i true) 1 - 1)).take
        ((if σ = .left then (D.Z z).slice i false else N - (D.Z z).slice i true) + ((D.Z z).slice i true - (D.Z z).slice i false) - 1 -
          (max (if σ = .left then (D.Z z).slice i false else N - (D.Z z).slice i true) 1 - 1)) := D.ev.2 fun b => by
    obtain ⟨u, h1, h2, h3, _, h5, _⟩ := req_at hr b
    filter_upwards [D.ev.1 R b, D.up (valid_at h1), D.up (ends_one h1 (h5.trans hR))] with j ⟨y, e, runs, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ hv q
    unfold Ev at a3
    rw [h2 j] at a1 a2 a3 a5 a6 a7 ⊢
    rw [h2 j] at a14
    obtain ⟨q1, q2, -⟩ := q y e _ runs a3 a8
    have hw := P1647.valid_state a1 a2 a6
    obtain ⟨-, f1, -⟩ := P1647.face_eats a1 a2 a5 a7 a8 (by omega)
    obtain ⟨-, -, k3, k4, -⟩ := P1648.outer_one h1 (h5.trans hR) hv a1 a2 a3 a8 (by omega) hw a4
    obtain ⟨z', e', s', runs', k1, -, k5, -, -, ⟨ρ, hρ, k8⟩, -⟩ := P1648.face_read h1 (h5.trans hR) hv
    obtain rfl : y = z' := Option.some.inj (a3.1.symm.trans k1.1)
    obtain rfl : e = e' := Option.some.inj (a3.2.symm.trans k1.2)
    cases a8.symm.trans k5
    replace q1 : (D.Z (b,j)).slice i false = _ := q1
    replace q2 : (D.Z (b,j)).slice i true = _ := q2
    rw [← q1, ← q2] at k8
    have e1 := P1647.sideLen_eq a6
    have hL : e.after.frame.left.length + e.after.frame.right.length + 2 = e.after.disk.boundary.length := (P1648.slot_place hw k3).1.symm
    refine ⟨runs.length, e.after, a11, a12, a9, a6, hw, a14, k3, by rw [e1 .right]; exact k4, ?_⟩
    refine (congrArg (List.map Prod.fst) k8).trans ?_
    refine Eq.trans ?_ (outer_list hρ ?_)
    · by_cases h0 : σ = .left
      · simp only [h0, ite_true]; rfl
      · simp only [h0, ite_false]; rfl
    · cases σ <;> simp only [SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at f1 ⊢ <;> omega
  obtain ⟨N, G⟩ := G.choice
  have K : ∀ c, D.HP (D.name i r.address.length) σ (D.tick (.last i)) fun z => (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i c :=
    slice_hp hr hR (R.mono fun z ⟨y, e, runs, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ => ⟨y, e, runs, a3, a5, a8, a12, by omega, a14⟩)
  have hA : D.HP (D.name i r.address.length) σ (D.tick (.last i)) fun z => (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) := C.hp_side hn ca σ
  have hB : D.HP (D.name i r.address.length) σ (D.tick (.last i)) fun z => (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.first i) z) σ : ℤ) := by
    refine hp_congr (hp_low hn c0 ca (R.mono fun z ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ => by omega) σ).2 ?_
    filter_upwards [R] with z ⟨y, e, runs, c, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
    rw [a10] at a14 ⊢
    rw [low_up (by omega)]
  by_cases h0 : σ = .left
  · subst h0
    refine Good.side C hn ca .left (A := fun z => ((max ((D.Z z).slice i false) 1 - 1 : ℕ) : ℤ)) (B := fun z => (((D.Z z).slice i true - 1 : ℕ) : ℤ))
      (hp_congr (hp_min hn (hp_add (K false) (-1)) hA) ?_) (hp_congr (hp_add (K true) (-1)) ?_) ?_ ?_
    · exact .of_forall fun j => by dsimp only [world]; omega
    · filter_upwards [G] with j ⟨_, h1, h2, h3, _⟩; dsimp only [world]; omega
    · change ∀ᶠ z in D.F, _
      filter_upwards [G] with j ⟨_, h1, h2, h3, _, _, h4, _⟩; dsimp only [world]; omega
    · change ∀ᶠ z in D.F, _
      filter_upwards [G] with j ⟨w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      rw [h9, ite_eq_left rfl, show (D.Z j).slice i false + ((D.Z j).slice i true - (D.Z j).slice i false) - 1 = (D.Z j).slice i true - 1 by omega]
      exact left_reads h4 h5 h7 (by omega)
  · obtain rfl : σ = .right := side_right h0
    have K : Good D.world fun z => (D.lab i true 0 z).reverse := by
      refine Good.side C hn ca .right (A := fun z => ((D.Z z).slice i false : ℤ)) (B := fun z => Min.min ((D.Z z).slice i true : ℤ) ((N z : ℤ) - 1))
        (hp_congr (hp_add (K false) (-2)) ?_) (hp_congr (hp_max hn (hp_add hB (-1)) (hp_add (K true) (-2))) ?_) ?_ ?_
      · exact .of_forall fun j => by dsimp only [world]; ring
      · filter_upwards [G] with j ⟨_, h1, h2, h3, _, _, h4, _⟩
        clear K; dsimp only [world]; simp only [min_def, max_def]; split_ifs <;> omega
      · change ∀ᶠ z in D.F, _
        filter_upwards [G] with j ⟨_, h1, h2, h3, _, _, h4, _⟩; dsimp only [world]; omega
      · change ∀ᶠ z in D.F, _
        filter_upwards [G] with j ⟨w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        rw [h9, ite_eq_right (by simp)]
        simp only [P1648.act0, reduceCtorEq, ite_false] at h7 h8
        have := right_reads h4 h5 h7 h8 (a := max (N j - (D.Z j).slice i true) 1 - 1) (b := N j - (D.Z j).slice i true + ((D.Z j).slice i true - (D.Z j).slice i false) - 1) (by omega) (by omega)
        convert this using 1 <;> first | rfl | omega
    exact K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)

end CriticalFK.P2115.Duo
