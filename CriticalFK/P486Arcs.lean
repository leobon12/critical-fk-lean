import CriticalFK.P486Carrier
import CriticalFK.P84RingCut

/-! P486: the fans of a cut map. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n : ℕ+} {k : ℕ}

namespace CutOn
variable {s : Bool} {M : Decorated n} {D : Disk k} {R I : Type} {G : RingData R I} (C : CutOn s M D G)
include C

/-- The ring triangle on a boundary dart. -/
def ix (b : BD D) : I := ((C.bd b.1).1 b.2).choose
theorem ix_base (b : BD D) : G.base (C.ix b) = C.emb b.1 := ((C.bd b.1).1 b.2).choose_spec
theorem ix_w (b : BD D) : G.w (C.ix b) = true := (C.base _).2 ⟨_, C.ix_base b⟩
theorem ix_eq {b : BD D} {i : I} (h : G.base i = C.emb b.1) : i = C.ix b := G.inj (h.trans (C.ix_base b).symm)

/-- The flags of the ring. -/
def rf (i : I) (x : Bool) : Flag n := (C.ring (i, x)).choose
theorem rf_spec (i : I) (x : Bool) : C.e (.inl (C.rf i x)) = .inr (i, x) := (C.ring (i, x)).choose_spec
theorem rf_eq {t : Flag n} {i : I} {x : Bool} (h : C.e (.inl t) = .inr (i, x)) : t = C.rf i x :=
  Sum.inl.inj (C.e.injective (h.trans (C.rf_spec i x).symm))
theorem rf_inj {i j : I} {x y : Bool} (h : C.rf i x = C.rf j y) : i = j ∧ x = y := by
  have h1 := C.rf_spec i x
  rw [h, C.rf_spec] at h1
  exact ⟨(congrArg Prod.fst (Sum.inr.inj h1)).symm, (congrArg Prod.snd (Sum.inr.inj h1)).symm⟩

theorem rf_seam (i : I) (x : Bool) : seam M (C.rf i x) = C.rf i (!x) := C.rf_eq (C.ring_tri (C.rf_spec i x)).1
theorem rf_tri (i : I) (x : Bool) : C.e (.inr (triangleOf M (C.rf i x))) = .inl (G.base i) := (C.ring_tri (C.rf_spec i x)).2
theorem rf_one (i : I) : across M.1.val 1 (C.rf i true) = C.rf (G.s i) false := by
  apply C.rf_eq
  have h := C.flip (.inl (C.rf i true))
  rw [C.rf_spec] at h; exact h

theorem rf_fl (b : BD D) (x : Bool) : C.rf (C.ix b) x = C.fl (.inr (b, x)) := by
  apply C.fl_eq
  refine ⟨?_, C.colr _ _ _ (C.rf_spec _ _)⟩
  rw [C.rf_tri, C.ix_base]; rfl

/-- Letters of the ring triangles are the occupations. -/
theorem rf_oc (i : I) (x : Bool) : Oc s M (C.rf i x) ↔ G.w i = true := by
  have h1 : (s ^^ P70.sideColor M (.inr (triangleOf M (C.rf i x)))) = G.w i := by
    have h2 := C.rf_spec i (!G.w i)
    have h3 := C.next (.inl (C.rf i (!G.w i)))
    rw [h2, G.gNext_diff, ← C.rf_tri i x] at h3
    rw [← C.e.injective h3, ← (P84.side_col M).1]
    have h4 := C.flip (.inl (C.rf i (!G.w i)))
    rw [h2] at h4
    cases h5 : G.w i <;> rw [h5] at h4 <;> exact C.colr _ _ _ h4
  rw [base_color] at h1
  unfold Oc ocb; rw [h1]

theorem ix_next (b : BD D) [Finite I] : ∃ m, G.w (G.s^[m+1] (C.ix b)) = true := by
  obtain ⟨N, hN, h⟩ := (Function.minimalPeriod_pos_iff_mem_periodicPts.1
    (Function.minimalPeriod_pos_of_mem_periodicPts (Function.Injective.mem_periodicPts G.s.injective (C.ix b))))
  refine ⟨N - 1, ?_⟩
  rw [show N - 1 + 1 = N by omega, h]
  exact C.ix_w b

variable [Finite I]

def len (b : BD D) : ℕ := Nat.find (C.ix_next b)
theorem len_w (b : BD D) : G.w (G.s^[C.len b + 1] (C.ix b)) = true := Nat.find_spec (C.ix_next b)
theorem len_red (b : BD D) {q : ℕ} (h1 : 1 ≤ q) (h2 : q ≤ C.len b) : G.w (G.s^[q] (C.ix b)) = false := by
  have h := Nat.find_min (C.ix_next b) (m := q - 1) (by change q - 1 < C.len b; omega)
  rw [show q - 1 + 1 = q by omega] at h
  simpa using h

theorem iter_b (b : BD D) {q : ℕ} (h : q ≤ C.len b) : G.b (G.s^[q+1] (C.ix b)) = C.emb (nxD D b).1 := by
  induction q with
  | zero =>
    change G.b (G.s (C.ix b)) = _
    rw [(G.b_true _ (C.ix_w b)).2, C.ix_base, C.emb_p]; rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply', G.b_false _ (C.len_red b (by omega) h), ih (by omega)]

theorem last_ix (b : BD D) : G.s^[C.len b + 1] (C.ix b) = C.ix (nxD D b) := by
  apply C.ix_eq
  rw [← (G.b_true _ (C.len_w b)).1]
  exact C.iter_b b le_rfl

def arc (b : BD D) (j : ℕ) : Flag n :=
  if Even j then C.rf (G.s^[j/2] (C.ix b)) true else C.rf (G.s^[j/2+1] (C.ix b)) false

theorem arc_even (b : BD D) (q : ℕ) : C.arc b (2*q) = C.rf (G.s^[q] (C.ix b)) true := by
  unfold arc; rw [ite_eq_left (even_two_mul q), Nat.mul_div_cancel_left _ two_pos]
theorem arc_odd (b : BD D) (q : ℕ) : C.arc b (2*q+1) = C.rf (G.s^[q+1] (C.ix b)) false := by
  unfold arc; rw [ite_eq_right (by simp), show (2*q+1)/2 = q by omega]

/-- An inner member of an arc is a flag of a red triangle. -/
theorem arc_red (b : BD D) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * C.len b) :
    ∃ q x, 1 ≤ q ∧ q ≤ C.len b ∧ C.arc b j = C.rf (G.s^[q] (C.ix b)) x ∧ j = if x then 2*q else 2*q-1 := by
  rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
  · exact ⟨q, true, by omega, by omega, C.arc_even b q, rfl⟩
  · exact ⟨q+1, false, by omega, by omega, C.arc_odd b q, by simp; omega⟩

/-- The start of a red run is determined. -/
theorem run_inj {b b' : BD D} {q q' : ℕ} (h1 : 1 ≤ q) (h2 : q ≤ C.len b) (h1' : 1 ≤ q') (h2' : q' ≤ C.len b')
    (h : G.s^[q] (C.ix b) = G.s^[q'] (C.ix b')) : b = b' ∧ q = q' := by
  have key : ∀ {b b' : BD D} {q q' : ℕ}, q ≤ q' → 1 ≤ q → q' ≤ C.len b' →
      G.s^[q] (C.ix b) = G.s^[q'] (C.ix b') → b = b' ∧ q = q' := by
    intro b b' q q' hq h1 h2 h
    have h3 : G.s^[q] (C.ix b) = G.s^[q] (G.s^[q' - q] (C.ix b')) := by
      rw [← Function.iterate_add_apply, show q + (q' - q) = q' by omega, h]
    have h4 := (G.s.injective.iterate q) h3
    by_cases h5 : q' - q = 0
    · rw [h5] at h4
      change C.ix b = C.ix b' at h4
      have h6 := C.ix_base b
      rw [h4, C.ix_base] at h6
      exact ⟨(Subtype.ext (C.emb_inj h6)).symm, by omega⟩
    · have h6 := C.len_red b' (q := q' - q) (by omega) (by omega)
      rw [← h4, C.ix_w] at h6; cases h6
  rcases le_total q q' with hq | hq
  · exact key hq h1 h2' h
  · obtain ⟨e1, e2⟩ := key hq h1' h2 h.symm
    exact ⟨e1.symm, e2.symm⟩

/-- Every red triangle is in one of the arcs. -/
theorem run_exists (hw : ∃ i, G.w i = true) {i : I} (hi : G.w i = false) : ∃ b q, 1 ≤ q ∧ q ≤ C.len b ∧ G.s^[q] (C.ix b) = i := by
  obtain ⟨j, hj⟩ := hw
  have h := G.ind_fwd (Q := fun i => ∃ b q, q ≤ C.len b ∧ G.s^[q] (C.ix b) = i) (fun i hi => ?_) (j := j) ?_ i
  · obtain ⟨b, q, h1, h2⟩ := h
    refine ⟨b, q, ?_, h1, h2⟩
    rcases Nat.eq_zero_or_pos q with rfl | h3
    · change C.ix b = i at h2
      rw [← h2, C.ix_w] at hi; cases hi
    · exact h3
  · obtain ⟨b, q, h1, rfl⟩ := hi
    rcases h1.eq_or_lt with rfl | h2
    · exact ⟨nxD D b, 0, Nat.zero_le _, by rw [← C.last_ix, Function.iterate_succ_apply']; rfl⟩
    · exact ⟨b, q+1, h2, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨d, hd⟩ := (C.base j).1 hj
    have hb : Bd D d := (C.bd d).2 ⟨j, hd⟩
    exact ⟨⟨d, hb⟩, 0, Nat.zero_le _, (C.ix_eq hd).symm⟩

/-- **The fan of a cut map.** -/
def fan : Fan (sheet s M) (KD D) (BD D) (nxD D) (stD D) where
  fl := C.fl
  inj := C.fl_inj
  step := C.fl_step
  m := C.len
  arc := C.arc
  first b := by rw [show 0 = 2 * 0 from rfl, C.arc_even]; exact C.rf_fl b true
  last b := by rw [C.arc_odd, C.last_ix]; exact C.rf_fl _ false
  next b j hj := by
    rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · rw [ite_eq_left (even_two_mul q), C.arc_odd, C.arc_even, acr_one, C.rf_one, Function.iterate_succ_apply']
    · have h1 := C.len_red b (q := q+1) (by omega) (by omega)
      rw [ite_eq_right (by simp), show 2*q+1+1 = 2*(q+1) by ring, C.arc_even, C.arc_odd, acr_two,
        ite_eq_right (fun h => by rw [C.rf_oc, h1] at h; cases h), C.rf_seam]; rfl
  new b j q h1 h2 h := by
    obtain ⟨r, x, h3, h4, h5, -⟩ := C.arc_red b h1 h2
    have h6 := (C.fl_spec q).1
    rw [← h, h5, C.rf_tri] at h6
    have h7 := (C.base _).2 ⟨_, Sum.inl.inj h6⟩
    rw [C.len_red b h3 h4] at h7; cases h7
  arc_inj b j b' j' h1 h2 h1' h2' h := by
    obtain ⟨r, x, h3, h4, h5, h6⟩ := C.arc_red b h1 h2
    obtain ⟨r', x', h3', h4', h5', h6'⟩ := C.arc_red b' h1' h2'
    rw [h5, h5'] at h
    obtain ⟨h7, rfl⟩ := C.rf_inj h
    obtain ⟨rfl, rfl⟩ := C.run_inj h3 h4 h3' h4' h7
    exact ⟨rfl, h6.trans h6'.symm⟩

#print axioms fan
end CutOn
end CriticalFK.P486
