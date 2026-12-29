import CriticalFK.P2017Sub

/-! P2017. **The shift**: the slots which a caller with an inherited list may take stand on the rim of its birth at their own places, moved by one reading. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2017
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988
open P1302 (callers childStep readsTarget)
open P1514 (birthStep)

/-- Place v after the source on the rim of n is the slot number v + d of the rim of the birth. -/
def Moved (x : PalmSample) (n : S12.Address) (d : ℤ) : Prop := ∀ R T S : ℕ, rimLen x n = R → sourceAt x n = S → ∀ v t : ℕ, v < R → Rim x n ((S + v) % R) t → Elig x n t →
  ∃ e, mosaicCaller x n = some e ∧ ∃ w : ℕ, (w : ℤ) = v + d ∧ e.originalRim[w]? = some t

section one
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n : S12.Address} {s : ℕ}

theorem moved_fresh (D : Draft c P m x) (hn : n ∈ callers c) (hf : poolBirth x n = n) : Moved x n 0 := by
  rintro R T S hR hS v t hv ⟨d, hd, ht⟩ -
  refine ⟨d, hd, v, by simp, ?_⟩
  obtain ⟨c', k1, k2⟩ := whole_code D
  rw [← callers_congr k1] at hn
  obtain ⟨-, E, u, g2, -⟩ := P1598.birth_data k2.1 hn hd
  rw [hf] at g2
  cases hd.symm.trans g2
  have hl : (freshCaller x.2.1 E u).disk.boundary.length = R := by
    have := rim_length hd; omega
  have hs : (freshCaller x.2.1 E u).sourceIndex = S := by
    have : ((freshCaller x.2.1 E u).sourceIndex : ℤ) = S := by rw [← hS]; simp [sourceAt, hd]
    exact_mod_cast this
  change ((freshCaller x.2.1 E u).disk.boundary.rotate (freshCaller x.2.1 E u).sourceIndex)[v]? = some t
  rw [List.getElem?_rotate (by omega), hl, hs, Nat.add_comm]
  exact ht

/-- From the parent to a child which inherits. -/
theorem moved_child (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) {d : ℤ} (H : Moved x n d)
    {e} {σ : F14.Side} {k : ℕ} (he : (mosaicTrace x n)[birthStep x n s]? = some e) (hst : e.step = .bridge σ k) :
    Moved x (child n s) (d + if σ = .left then (sideLen x n 0 .left : ℤ) - sideLen x n (birthStep x n s) .left + 1
      else (sideLen x n 0 .left : ℤ) + sideLen x n (birthStep x n s) .right - k + 2) := by
  rintro R' - S' hR' hS' p t hp ⟨d1, hd1, ht⟩ hE
  have al := reader_alive D (P1981.kid_reads D hs)
  obtain ⟨R, T, S, F⟩ := start_of al caller_valid
  obtain ⟨h0, e', σ', k', h1, h2, h3⟩ := elig_child D hs hf
  cases he.symm.trans h1
  cases hst.symm.trans h2
  obtain rfl : S' = 0 := by omega
  rw [Nat.zero_add, Nat.mod_eq_of_lt hp] at ht
  obtain ⟨e', h1', -, -, h4⟩ := child_rel al ⟨d1, hd1⟩
  cases he.symm.trans h1'
  obtain ⟨h5, -, h6, h7⟩ := h4 σ k hst
  have hon := ((h7 p t).1 ⟨d1, hd1, ht⟩).2
  have hpk := ((h7 p t).1 ⟨d1, hd1, ht⟩).1
  have hE' := ((h3 t).1 hE).1
  obtain ⟨q, hq⟩ := hE'.rim
  have hbd : Bd x n 0 t := by
    obtain ⟨c0, hc0, hq⟩ := hq
    exact ⟨_, P874.requestState_zero hc0, List.mem_of_getElem? hq⟩
  have z0 : ∃ z, mosaicState x n 0 = some z := state_some al (Nat.zero_le _)
  obtain ⟨g1, g2⟩ := hon.old al (Nat.zero_le _) z0
  have h0' := g2 (g1.1 hbd)
  have hlen := F.len; have cyc := F.cyc; have hT := F.hT; have hS := F.hS
  -- the place in the parent
  obtain ⟨v, hv, hvR, hr⟩ : ∃ v : ℕ, (v : ℤ) = p + (if σ = .left then (sideLen x n 0 .left : ℤ) - sideLen x n (birthStep x n s) .left + 1
      else (sideLen x n 0 .left : ℤ) + sideLen x n (birthStep x n s) .right - k + 2) ∧ v < R ∧ Rim x n ((S + v) % R) t := by
    have md : ∀ a b : ℕ, a = b ∨ a = b + R ∨ b = a + R → a % R = b % R := by
      rintro a b (rfl | rfl | rfl) <;> simp
    cases σ with
    | left =>
      simp only [ite_true] at h0' ⊢
      obtain ⟨b1, b2⟩ := (F.left _ _).1 h0'
      refine ⟨sideLen x n 0 .left - (sideLen x n (birthStep x n s) .left - 1 - p), by omega, by omega, ?_⟩
      rw [md _ (S + (sideLen x n 0 .left - (sideLen x n (birthStep x n s) .left - 1 - p))) (by omega)] at b2; exact b2
    | right =>
      simp only [reduceCtorEq, ite_false] at h0' ⊢
      obtain ⟨b1, b2⟩ := (F.right _ _).1 h0'
      refine ⟨sideLen x n 0 .left + 2 + (sideLen x n (birthStep x n s) .right - k + p), by omega, by omega, ?_⟩
      rw [md _ (S + (sideLen x n 0 .left + 2 + (sideLen x n (birthStep x n s) .right - k + p))) (by omega)] at b2; exact b2
  obtain ⟨d0, hd0, w, hw, h8⟩ := H R T S F.rim_eq F.src_eq v t hvR hr hE'
  refine ⟨d1, hd1, w, by rw [hw, hv]; ring, ?_⟩
  -- one rim of the birth
  obtain ⟨p1, p2, p3⟩ := birth_parent D hs hf
  rw [P1596.child_drop] at p3
  have hn := P1920.reads_mem (P1981.kid_reads D hs)
  obtain ⟨D1, q1, q2, -⟩ := birth_of D hs hd1
  obtain ⟨D2, q3, q4, -⟩ := birth_of D hn hd0
  rw [p3] at q1
  cases q1.symm.trans q3
  rw [← q2, q4]; exact h8
end one

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}

/-- **The shift is a reading.** -/
theorem moved_all (E : Firm c Q M X) : ∀ (k : ℕ) (a : S12.Address), a.length = k → a ∈ callers c → ∃ d : ℕ → ℤ, Seen c Q M X a d ∧ ∀ᶠ j in atTop, Moved (X j) a (d j) := by
  have fr : ∀ a ∈ callers c, poolBirth (X 0) a = a → ∃ d : ℕ → ℤ, Seen c Q M X a d ∧ ∀ᶠ j in atTop, Moved (X j) a (d j) := fun a ha hf =>
    ⟨_, .const a 0, .of_forall fun j => moved_fresh (E.draft j).2 ha (by rw [(E.alike 0 j).birth _ ha]; exact hf)⟩
  intro k
  induction k with
  | zero =>
    intro a h ha
    obtain rfl := List.eq_nil_of_length_eq_zero h
    refine fr _ ha ?_
    by_contra hf
    exact (birth_parent (E.draft 0).2 ha hf).1 rfl
  | succ k ih =>
    intro a h ha
    by_cases hf : poolBirth (X 0) a = a
    · exact fr a ha hf
    obtain ⟨p1, p2, -⟩ := birth_parent (E.draft 0).2 ha hf
    obtain ⟨s, hs⟩ := P1596.child_of p1 p2
    obtain ⟨d, h1, h2⟩ := ih a.dropLast (by rw [List.length_dropLast]; omega) (P1596.drop_mem ha p1 p2)
    rw [hs] at ha hf ⊢
    set n := a.dropLast
    obtain ⟨i, r, σ, K, B⟩ := bridge_at E ha hf
    have hn := P1981.kid_reads (E.draft 0).2 ha
    have cb : IsCut c.key.requests n (.beforeJump i) := .before (K 0).get (K 0).addr (K 0).jump
    have ca : IsCut c.key.requests n (.afterJump i) := .after (K 0).get (K 0).addr (K 0).jump
    have up : ∀ {y}, Seen c Q M X n y → Seen c Q M X (child n s) y := fun h =>
      h.up (B.mono fun j ⟨z, e, k, h1, h2, h3, h4, h5⟩ => ⟨z, e, σ, k, h1, h3⟩)
    have s0 := seen_len (Q := Q) (M := M) (X := X) hn .start .left
    have sB := seen_len (Q := Q) (M := M) (X := X) hn cb σ
    have hf' : ∀ j, poolBirth (X j) (child n s) ≠ child n s := fun j => by rw [(E.alike 0 j).birth _ ha]; exact hf
    have sR : Seen c Q M X (child n s) fun j => rimLen (X j) (child n s) := .rim _
    cases σ with
    | left =>
      refine ⟨_, seen_plus (up h1) (up (P1988.seen_add (s0.sub sB) 1)), ?_⟩
      filter_upwards [h2, B] with j h2 ⟨z, e, k, b1, b2, b3, b4, b5⟩
      have := moved_child (E.draft j).2 ha (hf' j) h2 b2 b3
      rw [ite_eq_left rfl] at this
      have e1 : stp c (Q j) (M j) (X j) n (.beforeJump i) = birthStep (X j) n s := (K j).step
      rw [e1]; exact this
    | right =>
      refine ⟨_, seen_plus (up h1) (P1988.seen_add ((seen_plus (up s0) (up sB)).sub sR) 2), ?_⟩
      filter_upwards [h2, B] with j h2 ⟨z, e, k, b1, b2, b3, b4, b5⟩
      have := moved_child (E.draft j).2 ha (hf' j) h2 b2 b3
      rw [ite_eq_right (by simp)] at this
      have e1 : stp c (Q j) (M j) (X j) n (.beforeJump i) = birthStep (X j) n s := (K j).step
      rw [e1, b5]; exact this

/-- **The shift of a caller with an inherited list.** -/
theorem shift_ex (E : Firm c Q M X) {a : S12.Address} (ha : a ∈ callers c) (hf : poolBirth (X 0) a ≠ a) : ∃ d : ℕ → ℤ, Seen c Q M X a d ∧
    ∀ᶠ j in atTop, ∀ p t, Rim (X j) a p t → Elig (X j) a t → ∃ e, mosaicCaller (X j) a = some e ∧ ∃ w : ℕ, (w : ℤ) = p + d j ∧ e.originalRim[w]? = some t := by
  obtain ⟨d, h1, h2⟩ := moved_all E _ a rfl ha
  refine ⟨d, h1, h2.mono fun j h p t hp hE => ?_⟩
  have h3 := (span_ex E ha hf).1 j
  have h4 := rim_lt hp
  obtain ⟨R, hR⟩ : ∃ R : ℕ, rimLen (X j) a = R := Int.eq_ofNat_of_zero_le (by omega)
  have hpR : p < R := by omega
  exact h R 0 0 hR (by simpa using h3) p t hpR (by rw [Nat.zero_add, Nat.mod_eq_of_lt hpR]; exact hp) hE

end CriticalFK.P2017
