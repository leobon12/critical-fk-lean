import CriticalFK.P1988Slots
import CriticalFK.P1981Fin
import CriticalFK.P1649Loc

/-! P1988: the slots which a caller with an inherited list may still take stand on its rim at the places between finitely many readings: a slot of a
side is an old one if and only if its height is below the least length of the side since the start. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P965 P873 P1893 P1920 P1649
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P1514 (birthStep)
open P865 (Under)

/-- The slot at the place p of the rim may still be taken (or is the active one). -/
def Band (x : PalmSample) (a : S12.Address) (p : ℕ) : Prop := ∃ v, Rim x a p v ∧ Elig x a v

section one
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n : S12.Address} {s : ℕ}

/-- What a caller with an inherited list may take: what its parent may take. -/
theorem elig_child (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) :
    sourceAt x (child n s) = 0 ∧ ∃ e σ k, (mosaicTrace x n)[birthStep x n s]? = some e ∧ e.step = .bridge σ k ∧
      ∀ v, Elig x (child n s) v ↔ Elig x n v ∧ ∃ p, Rim x (child n s) p v := by
  obtain ⟨d, hd⟩ := caller_ex D hs
  obtain ⟨i, r, K⟩ := P1981.kid_ex D hs
  obtain ⟨z, e, ⟨⟨h1, h2⟩, d0, h3, h4⟩, h5⟩ := K.born
  rw [show requestStep x P (mosaicRequests c.key.requests) m n (.beforeJump i) = birthStep x n s from K.step] at h2
  rw [hd] at h4
  have h4 := Option.some.inj h4
  have hfr : d.fresh ≠ true := fun h => hf ((fresh_birth D hs).1 ((freshAt_eq hd).trans h))
  have h6 : d = ⟨e.child, d0.poolKey, d0.originalRim, d0.eligible.filter (· ∈ e.child.boundary), 0, false, false⟩ := by
    rcases P1595.detached_cases (x := x.2.1) d0 e with ⟨b, h⟩ | h
    · exact absurd (by rw [h4, h]; rfl) hfr
    · exact h4.trans h
  have h7 : ∃ σ k, e.step = .bridge σ k := by
    cases he : e.step with
    | bridge σ k => exact ⟨σ, k, rfl⟩
    | face σ runs => exact absurd (by rw [h4]; unfold detachedCaller; rw [he]; rfl) hfr
  obtain ⟨σ, k, h7⟩ := h7
  refine ⟨by simp [sourceAt, hd, h6], e, σ, k, h2, h7, fun v => ?_⟩
  constructor
  · rintro ⟨d', hd', hv⟩
    cases hd.symm.trans hd'
    have hv' := hv
    rw [h6] at hv'
    obtain ⟨g1, g2⟩ := List.mem_filter.1 hv'
    exact ⟨⟨d0, h3, g1⟩, Elig.rim ⟨d, hd, hv⟩⟩
  · rintro ⟨⟨d', hd', hv⟩, p, d1, hd1, hp⟩
    cases h3.symm.trans hd'
    cases hd.symm.trans hd1
    refine ⟨d, hd, ?_⟩
    have hp := List.mem_of_getElem? hp
    rw [h6] at hp ⊢
    exact List.mem_filter.2 ⟨hv, by simpa using hp⟩

theorem elig_fresh (D : Draft c P m x) (hn : n ∈ callers c) (hf : poolBirth x n = n) (p v : ℕ) (h : Rim x n p v) : Elig x n v := by
  obtain ⟨d, hd, hp⟩ := h
  obtain ⟨c', k1, k2⟩ := whole_code D
  rw [← callers_congr k1] at hn
  obtain ⟨-, E, u, g2, -⟩ := P1598.birth_data k2.1 hn hd
  rw [hf] at g2
  cases hd.symm.trans g2
  exact ⟨_, hd, List.mem_of_getElem? hp⟩

/-- **From the child to the parent**, in places. k: length of the rim of the child, b: length of the side. -/
theorem band_child (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) {R T S : ℕ} (F : Start x n R T S)
    {e} {σ : F14.Side} {k : ℕ} (he : (mosaicTrace x n)[birthStep x n s]? = some e) (hst : e.step = .bridge σ k) {p : ℕ} (hp : p < k) :
    ∃ g : ℕ, g + k + 1 ≤ sideLen x n (birthStep x n s) σ + p + 1 + (if σ = .left then k else 0) ∧
      (σ = .left → g + p + 1 = sideLen x n (birthStep x n s) .left) ∧ (σ = .right → g + k = sideLen x n (birthStep x n s) .right + p) ∧
      (Band x (child n s) p ↔ g < P965.low x n 0 (birthStep x n s) σ ∧
        Band x n (if σ = .left then (T + R - 1 - g) % R else (T + 1 + g) % R)) := by
  have H := reader_alive D (P1981.kid_reads D hs)
  obtain ⟨d, hd⟩ := caller_ex D hs
  obtain ⟨-, e', σ', k', h1, h2, h3⟩ := elig_child D hs hf
  cases he.symm.trans h1
  cases hst.symm.trans h2
  obtain ⟨e', h1', -, -, h4⟩ := child_rel H ⟨d, hd⟩
  cases he.symm.trans h1'
  obtain ⟨h5, -, h6, h7⟩ := h4 σ k hst
  have hb := h7 p
  obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : ℕ, (σ = .left → g + p + 1 = sideLen x n (birthStep x n s) .left) ∧
      (σ = .right → g + k = sideLen x n (birthStep x n s) .right + p) ∧
      g = (if σ = .left then sideLen x n (birthStep x n s) σ - 1 - p else sideLen x n (birthStep x n s) σ - k + p) := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> (rintro rfl; simp; omega)
  rw [← hg3] at hb
  refine ⟨g, by cases σ <;> simp_all <;> omega, hg1, hg2, ?_⟩
  have h0 : ∃ z, mosaicState x n 0 = some z := state_some H (Nat.zero_le _)
  have on0 : ∀ v, On x n 0 σ g v → Rim x n (if σ = .left then (T + R - 1 - g) % R else (T + 1 + g) % R) v := by
    intro v h
    cases σ
    · exact ((F.left _ _).1 h).2
    · exact ((F.right _ _).1 h).2
  constructor
  · rintro ⟨v, hv, hE⟩
    obtain ⟨hE, -⟩ := (h3 v).1 hE
    obtain ⟨-, hon⟩ := (hb v).1 hv
    obtain ⟨q, hq⟩ := hE.rim
    have hbd : Bd x n 0 v := by
      obtain ⟨c0, hc0, hq⟩ := hq
      exact ⟨_, P874.requestState_zero hc0, List.mem_of_getElem? hq⟩
    obtain ⟨g1, g2⟩ := hon.old H (Nat.zero_le _) h0
    have hl := g1.1 hbd
    exact ⟨hl, v, on0 v (g2 hl), hE⟩
  · rintro ⟨hl, v, hv, hE⟩
    have hlen : g < sideLen x n 0 σ := lt_of_lt_of_le hl (low_le le_rfl (Nat.zero_le _) σ)
    obtain ⟨v', hv'⟩ := on_exists hlen
    obtain rfl := F.val hv (on0 v' hv')
    have hlt : birthStep x n s < (mosaicTrace x n).length := (List.getElem?_eq_some_iff.1 he).1
    have hon := hv'.new H (Nat.zero_le _) (state_some H hlt.le) hl
    have hr := (hb v).2 ⟨hp, hon⟩
    exact ⟨v, hr, (h3 v).2 ⟨hE, p, hr⟩⟩
end one

/-! ## Readings along a sequence -/

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address} {y y' : ℕ → ℤ}

theorem seen_add (H : Seen c Q M X n y) (d : ℤ) : Seen c Q M X n fun j => y j + d :=
  (H.sub (.const n (-d))).congr (.of_forall fun j => by ring)
theorem seen_plus (H : Seen c Q M X n y) (H' : Seen c Q M X n y') : Seen c Q M X n fun j => y j + y' j :=
  (H.sub ((Seen.const n 0).sub H')).congr (.of_forall fun j => by ring)
theorem seen_len (hn : readsTarget c n) {t : MosaicTime} (ht : IsCut c.key.requests n t) (s : F14.Side) :
    Seen c Q M X n fun j => (sideLen (X j) n (stp c (Q j) (M j) (X j) n t) s : ℤ) :=
  (Seen.low s hn ht ht).congr (.of_forall fun j => by dsimp only; rw [P965.low_self])

variable (E : Firm c Q M X)
include E

theorem seen_settles (hn : n ∈ callers c) (H : Seen c Q M X n y) (k : ℤ) : Settles fun j => y j < k :=
  sharp_settles ((E.tame n hn y H).sharp E.scale) k

theorem firm_start (hn : readsTarget c n) (j : ℕ) : Alive (X j) n ∧ ∃ R T S, Start (X j) n R T S :=
  ⟨reader_alive (E.draft j).2 hn, start_of (reader_alive (E.draft j).2 hn) caller_valid⟩

theorem seen_target (hn : readsTarget c n) : Seen c Q M X n fun j => targetAt (X j) n := by
  have L := seen_len (Q := Q) (M := M) (X := X) hn .start .left
  have Y := seen_add (seen_plus (Seen.source hn) L) 1
  rcases seen_settles E (P1920.reads_mem hn) (Y.sub (.rim n)) 0 with q | q
  · refine Y.congr (q.mono fun j q => ?_)
    obtain ⟨-, R, T, S, F⟩ := firm_start E hn j
    have := F.hT; have := F.cyc
    change sourceAt (X j) n + (sideLen (X j) n 0 .left : ℕ) + 1 - rimLen (X j) n < 0 at q
    change sourceAt (X j) n + (sideLen (X j) n 0 .left : ℕ) + 1 = targetAt (X j) n
    rw [F.src_eq, F.rim_eq] at q; rw [F.src_eq, F.tgt_eq]
    omega
  · refine (Y.sub (.rim n)).congr (q.mono fun j q => ?_)
    obtain ⟨-, R, T, S, F⟩ := firm_start E hn j
    have := F.hT; have := F.cyc
    change ¬ sourceAt (X j) n + (sideLen (X j) n 0 .left : ℕ) + 1 - rimLen (X j) n < 0 at q
    change sourceAt (X j) n + (sideLen (X j) n 0 .left : ℕ) + 1 - rimLen (X j) n = targetAt (X j) n
    rw [F.src_eq, F.rim_eq] at q; rw [F.src_eq, F.tgt_eq, F.rim_eq]
    omega

/-- A child leaves its parent at the jump of one and the same request. -/
theorem kid {s : ℕ} (hs : child n s ∈ callers c) : ∃ i r, ∀ j, P1981.Kid c (Q j) (M j) (X j) n s i r := by
  obtain ⟨h1, h2⟩ := P1981.kid_ne n s
  obtain ⟨i, r, B⟩ := P1986.by_ex (E.draft 0).2 hs h1 h2
  exact ⟨i, r, fun j => P1981.kid_by (E.draft j).2 hs ⟨B.get, B.jump, B.addr,
    ((E.alike 0 j).child _ hs h1 h2 i (List.getElem?_eq_some_iff.1 B.get).1).2 B.step⟩⟩

/-- **The bridge at which a caller with an inherited list leaves its parent.** -/
theorem bridge_at {s : ℕ} (hs : child n s ∈ callers c) (hf : poolBirth (X 0) (child n s) ≠ child n s) :
    ∃ i r σ, (∀ j, P1981.Kid c (Q j) (M j) (X j) n s i r) ∧ ∀ᶠ j in atTop, ∃ z e k,
      BornAt (X j) (Q j) c.key.requests (M j) n (child n s) i z e ∧ (mosaicTrace (X j) n)[birthStep (X j) n s]? = some e ∧ e.step = .bridge σ k ∧
      stp c (Q j) (M j) (X j) n (.afterJump i) = birthStep (X j) n s + 1 ∧ rimLen (X j) (child n s) = k := by
  obtain ⟨i, r, K⟩ := kid E hs
  have hn := P1981.kid_reads (E.draft 0).2 hs
  have all : ∀ j, ∃ z e σ k, BornAt (X j) (Q j) c.key.requests (M j) n (child n s) i z e ∧ (mosaicTrace (X j) n)[birthStep (X j) n s]? = some e ∧
      e.step = .bridge σ k ∧ stp c (Q j) (M j) (X j) n (.afterJump i) = birthStep (X j) n s + 1 ∧ rimLen (X j) (child n s) = k ∧
      ((sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) .left : ℤ) - (sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) .left : ℤ) < 0 ↔
        σ = .left) := by
    intro j
    have D := (E.draft j).2
    have hf' : poolBirth (X j) (child n s) ≠ child n s := by rw [(E.alike 0 j).birth _ hs]; exact hf
    obtain ⟨-, e, σ, k, h1, h2, -⟩ := elig_child D hs hf'
    obtain ⟨z, e', h3, -⟩ := (K j).born
    have h4 := h3.1.2
    rw [show requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) n (.beforeJump i) = birthStep (X j) n s from (K j).step] at h4
    cases h1.symm.trans h4
    have h5 : stp c (Q j) (M j) (X j) n (.afterJump i) = birthStep (X j) n s + 1 := by
      have := P1986.jump_stp D (K j).get (K j).jump
      rw [(K j).addr] at this
      rw [this.2.1, ← this.1, (K j).step]
    have H := reader_alive D hn
    obtain ⟨d, hd⟩ := caller_ex D hs
    obtain ⟨e', h1', -, -, h6⟩ := child_rel H ⟨d, hd⟩
    cases h1.symm.trans h1'
    obtain ⟨h7, h8, h9, -⟩ := h6 σ k h2
    refine ⟨z, e, σ, k, h3, h1, h2, h5, by simp [P965.rimLen, hd, h9 d hd], ?_⟩
    rw [h5, (K j).step]
    cases σ with
    | left => simp only [iff_true]; omega
    | right =>
      obtain ⟨d0, hd0⟩ := caller_ex D (P1920.reads_mem hn)
      obtain ⟨z1, hz1, hv1, -, -, hz1'⟩ := P872.step_data hd0 h1
      obtain ⟨-, -, h10, -⟩ := bridge_frame hv1 h2
      rw [sideLen_eq hz1, sideLen_eq hz1', h10 .left (by decide)]
      simp
  have hy : Seen c Q M X n fun j => (sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) .left : ℤ) -
      (sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) .left : ℤ) :=
    (seen_len hn (.after (K 0).get (K 0).addr (K 0).jump) .left).sub (seen_len hn (.before (K 0).get (K 0).addr (K 0).jump) .left)
  rcases seen_settles E (P1920.reads_mem hn) hy 0 with h | h
  · refine ⟨i, r, .left, K, h.mono fun j h => ?_⟩
    obtain ⟨z, e, σ, k, h1, h2, h3, h4, h5, h6⟩ := all j
    obtain rfl := h6.1 h
    exact ⟨z, e, k, h1, h2, h3, h4, h5⟩
  · refine ⟨i, r, .right, K, h.mono fun j h => ?_⟩
    obtain ⟨z, e, σ, k, h1, h2, h3, h4, h5, h6⟩ := all j
    cases σ with
    | left => exact absurd (h6.2 rfl) h
    | right => exact ⟨z, e, k, h1, h2, h3, h4, h5⟩

end CriticalFK.P1988
