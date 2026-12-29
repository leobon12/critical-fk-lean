import CriticalFK.P1988Places

/-! P2020: the place of a slot on the rim of a caller with an inherited list, counted from the source of the birth, is the slot number plus one marked
reading, modulo the length of the rim of the birth. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2020
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988
open P1302 (callers childStep readsTarget)
open P1514 (birthStep)

section one
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n a : S12.Address} {s : ℕ}

/-- **From the child to the parent**, for one slot (compare `P1988.band_child`). -/
theorem place_child (D : Draft c P m x) (hs : child n s ∈ callers c) (hf : poolBirth x (child n s) ≠ child n s) {R T S : ℕ} (F : Start x n R T S)
    {e} {σ : F14.Side} {k : ℕ} (he : (mosaicTrace x n)[birthStep x n s]? = some e) (hst : e.step = .bridge σ k) {p v : ℕ}
    (hv : Rim x (child n s) p v) (hE : Elig x (child n s) v) :
    ∃ g : ℕ, g < sideLen x n 0 σ ∧ (σ = .left → g + p + 1 = sideLen x n (birthStep x n s) .left) ∧ (σ = .right → g + k = sideLen x n (birthStep x n s) .right + p) ∧
      Elig x n v ∧ Rim x n (if σ = .left then (T + R - 1 - g) % R else (T + 1 + g) % R) v := by
  have H := reader_alive D (P1981.kid_reads D hs)
  obtain ⟨d, hd⟩ := caller_ex D hs
  obtain ⟨-, e', σ', k', h1, h2, h3⟩ := elig_child D hs hf
  cases he.symm.trans h1
  cases hst.symm.trans h2
  obtain ⟨e', h1', -, -, h4⟩ := child_rel H ⟨d, hd⟩
  cases he.symm.trans h1'
  obtain ⟨h5, -, h6, h7⟩ := h4 σ k hst
  have hb := h7 p
  obtain ⟨hp, hon⟩ := (hb v).1 hv
  obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : ℕ, (σ = .left → g + p + 1 = sideLen x n (birthStep x n s) .left) ∧
      (σ = .right → g + k = sideLen x n (birthStep x n s) .right + p) ∧
      g = (if σ = .left then sideLen x n (birthStep x n s) σ - 1 - p else sideLen x n (birthStep x n s) σ - k + p) := by
    refine ⟨_, ?_, ?_, rfl⟩ <;> (rintro rfl; simp; omega)
  rw [← hg3] at hon
  obtain ⟨hE, -⟩ := (h3 v).1 hE
  have h0 : ∃ z, mosaicState x n 0 = some z := state_some H (Nat.zero_le _)
  have hbd : Bd x n 0 v := by
    obtain ⟨q, c0, hc0, hq⟩ := hE.rim
    exact ⟨_, P874.requestState_zero hc0, List.mem_of_getElem? hq⟩
  obtain ⟨g1, g2⟩ := hon.old H (Nat.zero_le _) h0
  have h := g2 (g1.1 hbd)
  have hl := h.len
  refine ⟨g, hl, hg1, hg2, hE, ?_⟩
  cases σ
  · exact ((F.left _ _).1 h).2
  · exact ((F.right _ _).1 h).2

/-- The rim of a birth is its boundary, turned to the source. -/
theorem fresh_rim (D : Draft c P m x) (ha : a ∈ callers c) (hf : poolBirth x a = a) {d} (hd : mosaicCaller x a = some d) :
    d.originalRim = d.disk.boundary.rotate d.sourceIndex := by
  obtain ⟨c', k1, k2⟩ := whole_code D
  rw [← callers_congr k1] at ha
  obtain ⟨-, E, u, g2, -⟩ := P1598.birth_data k2.1 ha hd
  rw [hf] at g2
  cases hd.symm.trans g2
  rfl

theorem orig_nodup (D : Draft c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) : d.originalRim.Nodup := by
  obtain ⟨c', k1, k2⟩ := whole_code D
  rw [← callers_congr k1] at ha
  obtain ⟨g1, E, u, g2, -, g3⟩ := P1598.birth_data k2.1 ha hd
  rw [g3]
  exact List.nodup_rotate.2 (P656.boundary_nodup _ (caller_valid _ g2).1)

/-- At a birth: number plus source. -/
theorem place_fresh (D : Draft c P m x) (ha : a ∈ callers c) (hf : poolBirth x a = a) {d} (hd : mosaicCaller x a = some d) :
    (d.originalRim.length : ℤ) = P965.rimLen x a ∧
    ∀ p v t : ℕ, Rim x a p t → d.originalRim[v]? = some t → P965.rimLen x a ∣ (v : ℤ) + sourceAt x a - p := by
  have hr := fresh_rim D ha hf hd
  have e1 : P965.rimLen x a = d.disk.boundary.length := by simp [P965.rimLen, hd]
  have e2 : sourceAt x a = d.sourceIndex := by simp [sourceAt, hd]
  refine ⟨by rw [e1, hr, List.length_rotate], fun p v t hp hv => ?_⟩
  rw [e1, e2]
  have hl : v < d.disk.boundary.length := by
    have := (List.getElem?_eq_some_iff.1 hv).1; rwa [hr, List.length_rotate] at this
  rw [hr, List.getElem?_rotate hl] at hv
  have hq : p = (v + d.sourceIndex) % d.disk.boundary.length := rim_inj hp ⟨d, hd, hv⟩
  have := Int.emod_emod_of_dvd ((v : ℤ) + d.sourceIndex) (dvd_refl (d.disk.boundary.length : ℤ))
  rw [hq]; push_cast
  exact Int.dvd_self_sub_emod
end one

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address}

/-- The place of the slot number v of the birth on the rim of a is v + z, modulo r, the length of the rim of the birth; it lies in the window of
length r which begins at w (the rim of a may be longer than r). -/
def Shift (X : ℕ → PalmSample) (a : S12.Address) (z r w : ℕ → ℤ) : Prop :=
  Tendsto r atTop atTop ∧ ∀ᶠ j in atTop, ∀ d, mosaicCaller (X j) a = some d → (d.originalRim.length : ℤ) = r j ∧
    ∀ p v t : ℕ, Rim (X j) a p t → Elig (X j) a t → d.originalRim[v]? = some t →
      r j ∣ (v : ℤ) + z j - p ∧ w j ≤ p ∧ (p : ℤ) < w j + r j

variable (E : Firm c Q M X)
include E

theorem shift_fresh (hn : readsTarget c n) (hf : poolBirth (X 0) n = n) : Shift X n (fun j => sourceAt (X j) n) (fun j => P965.rimLen (X j) n) fun _ => 0 := by
  obtain ⟨h1, h2⟩ := E.source n hn hf
  refine ⟨(h1.atTop_add_atTop h2).congr fun j => by ring, .of_forall fun j d hd => ?_⟩
  obtain ⟨h3, h4⟩ := place_fresh (E.draft j).2 (reads_mem hn) (by rw [(E.alike 0 j).birth _ (reads_mem hn)]; exact hf) hd
  exact ⟨h3, fun p v t hp _ hv => ⟨h4 p v t hp hv, by positivity, by simpa using rim_lt hp⟩⟩

theorem shift_child {s : ℕ} (hs : child n s ∈ callers c) (hf : poolBirth (X 0) (child n s) ≠ child n s) {z r w : ℕ → ℤ} (hz : Seen c Q M X n z)
    (hr : Seen c Q M X n r) (hw : Seen c Q M X n w) (H : Shift X n z r w) (hR : (∀ j, r j = P965.rimLen (X j) n) ∨ ∀ j, sourceAt (X j) n = 0) :
    ∃ z' r' w', Seen c Q M X (child n s) z' ∧ Seen c Q M X (child n s) r' ∧ Seen c Q M X (child n s) w' ∧ Shift X (child n s) z' r' w' := by
  obtain ⟨i, _, σ, K, B⟩ := bridge_at E hs hf
  have hn := P1981.kid_reads (E.draft 0).2 hs
  obtain ⟨Hr, HE⟩ := H
  have cb : IsCut c.key.requests n (.beforeJump i) := .before (K 0).get (K 0).addr (K 0).jump
  have ca : IsCut c.key.requests n (.afterJump i) := .after (K 0).get (K 0).addr (K 0).jump
  have up : ∀ {y}, Seen c Q M X n y → Seen c Q M X (child n s) y := fun h =>
    h.up (B.mono fun j ⟨z, e, k, h1, h2, h3, h4, h5⟩ => ⟨z, e, σ, k, h1, h3⟩)
  have sT := seen_target E hn
  have sB := seen_len (Q := Q) (M := M) (X := X) hn cb σ
  have sA := seen_len (Q := Q) (M := M) (X := X) hn ca σ
  have hf' : ∀ j, poolBirth (X j) (child n s) ≠ child n s := fun j => by rw [(E.alike 0 j).birth _ hs]; exact hf
  -- the window of the parent
  obtain ⟨w1, hw1, hR⟩ : ∃ w1, Seen c Q M X n w1 ∧ ((∀ j, r j = P965.rimLen (X j) n ∧ w1 j = if σ = .left then targetAt (X j) n - r j else targetAt (X j) n + 1) ∨
      ∀ j, sourceAt (X j) n = 0 ∧ w1 j = w j) := by
    rcases hR with h | h
    · cases σ with
      | left => exact ⟨_, sT.sub hr, .inl fun j => ⟨h j, rfl⟩⟩
      | right => exact ⟨_, seen_add sT 1, .inl fun j => ⟨h j, rfl⟩⟩
    · exact ⟨w, hw, .inr fun j => ⟨h j, rfl⟩⟩
  have key : ∀ᶠ j in atTop, ∀ d, mosaicCaller (X j) (child n s) = some d → (d.originalRim.length : ℤ) = r j ∧
      ∀ p v t : ℕ, Rim (X j) (child n s) p t → Elig (X j) (child n s) t → d.originalRim[v]? = some t → ∃ g : ℕ,
      (σ = .left → (g : ℤ) + p + 1 = sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) σ ∧ r j ∣ v + z j - (targetAt (X j) n - 1 - g) ∧
        w1 j ≤ targetAt (X j) n - 1 - g ∧ targetAt (X j) n - 1 - g < w1 j + r j) ∧
      (σ = .right → (g : ℤ) = sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) σ + 2 + p ∧ r j ∣ v + z j - (targetAt (X j) n + 1 + g) ∧
        w1 j ≤ targetAt (X j) n + 1 + g ∧ targetAt (X j) n + 1 + g < w1 j + r j) := by
    filter_upwards [B, HE] with j ⟨z0, e, k, b1, b2, b3, b4, b5⟩ HE d hd
    obtain ⟨H, R, T, S, F⟩ := firm_start E hn j
    have D := (E.draft j).2
    obtain ⟨d0, hd0⟩ := caller_ex D (reads_mem hn)
    have hrim : d.originalRim = d0.originalRim := by
      obtain ⟨p1, p2⟩ := P1981.kid_ne n s
      obtain ⟨-, -, p3⟩ := birth_parent D hs (hf' j)
      rw [P1596.child_drop] at p3
      obtain ⟨D1, q1, q2, -⟩ := birth_of D hs hd
      obtain ⟨D2, q3, q4, -⟩ := birth_of D (reads_mem hn) hd0
      rw [p3] at q1
      cases q1.symm.trans q3
      exact q2.symm.trans q4
    obtain ⟨HE1, HE2⟩ := HE d0 hd0
    rw [hrim]
    refine ⟨HE1, fun p v t hp hel hv => ?_⟩
    obtain ⟨g, g0, g1, g2, g3, g4⟩ := place_child D hs (hf' j) F b2 b3 hp hel
    obtain ⟨e', h1', -, -, h6⟩ := child_rel H (caller_ex D hs)
    cases b2.symm.trans h1'
    obtain ⟨h7, h8, -⟩ := h6 σ k b3
    have e1 : stp c (Q j) (M j) (X j) n (.beforeJump i) = birthStep (X j) n s := (K j).step
    obtain ⟨h9, h15, h16⟩ := HE2 _ v t g4 g3 hv
    have h10 := F.hT; have h14 := F.len
    rw [e1, b4, h8]
    -- the place on the rim of the parent, without the reduction
    have red : ∀ w : ℤ, ∀ q : ℕ, ((q % R : ℕ) : ℤ) = w % R → (0 ≤ w ∧ w < R ∨ R = r j) → r j ∣ v + z j - ((q % R : ℕ) : ℤ) → r j ∣ v + z j - w := by
      intro w q e h h'
      rcases h with ⟨a1, a2⟩ | h
      · rwa [e, Int.emod_eq_of_lt a1 a2] at h'
      · rw [e] at h'
        have := (h ▸ Int.dvd_self_sub_emod : r j ∣ w - w % (R : ℤ))
        have := dvd_sub h' this
        rwa [show (v : ℤ) + z j - w % R - (w - w % R) = v + z j - w by ring] at this
    have hq : 0 ≤ targetAt (X j) n := by rw [F.tgt_eq]; positivity
    have side : ((0 ≤ (if σ = .left then (T : ℤ) - 1 - g else T + 1 + g) ∧ (if σ = .left then (T : ℤ) - 1 - g else T + 1 + g) < R) ∨ R = r j) ∧
        w1 j ≤ (if σ = .left then (T : ℤ) - 1 - g else T + 1 + g) ∧ (if σ = .left then (T : ℤ) - 1 - g else T + 1 + g) < w1 j + r j := by
      rcases hR with hR | hR
      · obtain ⟨hR1, hR2⟩ := hR j
        rw [F.rim_eq] at hR1
        rw [F.tgt_eq] at hR2
        refine ⟨.inr hR1.symm, ?_⟩
        cases σ <;> simp only [ite_true, reduceCtorEq, ite_false] at hR2 ⊢ <;> omega
      · obtain ⟨h11, hR2⟩ := hR j
        rw [F.src_eq] at h11
        have h13 := F.cyc
        cases σ with
        | left =>
          simp only [ite_true] at h15 h16 ⊢
          have : (T + R - 1 - g) % R = T - 1 - g := by
            rw [show T + R - 1 - g = (T - 1 - g) + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this] at h15 h16
          omega
        | right =>
          simp only [reduceCtorEq, ite_false] at h15 h16 ⊢
          rw [Nat.mod_eq_of_lt (by omega)] at h15 h16
          omega
    refine ⟨g, fun h => ?_, fun h => ?_⟩
    · subst h
      refine ⟨by exact_mod_cast g1 rfl, ?_⟩
      rw [F.tgt_eq]
      simp only [ite_true] at h9 side
      refine ⟨red _ _ ?_ side.1 h9, side.2⟩
      push_cast [show 1 ≤ T + R by omega, show g ≤ T + R - 1 by omega]
      rw [show (T : ℤ) + R - 1 - g = T - 1 - g + R by ring, Int.add_emod_right]
    · subst h
      refine ⟨by have := g2 rfl; omega, ?_⟩
      rw [F.tgt_eq]
      simp only [reduceCtorEq, ite_false] at h9 side
      exact ⟨red _ _ (by push_cast; rfl) side.1 h9, side.2⟩
  cases σ with
  | left =>
    refine ⟨fun j => z j - targetAt (X j) n + sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) .left, r,
      fun j => w1 j - targetAt (X j) n + sideLen (X j) n (stp c (Q j) (M j) (X j) n (.beforeJump i)) .left,
      up (seen_plus (hz.sub sT) sB), up hr, up (seen_plus (hw1.sub sT) sB), Hr, key.mono fun j key d hd => ⟨(key d hd).1, fun p v t h1 h2 h3 => ?_⟩⟩
    obtain ⟨g, g1, -⟩ := (key d hd).2 p v t h1 h2 h3
    obtain ⟨g1, g2, g3, g4⟩ := g1 rfl
    dsimp only
    refine ⟨?_, by omega, by omega⟩
    convert g2 using 1; omega
  | right =>
    refine ⟨fun j => z j - targetAt (X j) n - sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) .right + (-3), r,
      fun j => w1 j - targetAt (X j) n - sideLen (X j) n (stp c (Q j) (M j) (X j) n (.afterJump i)) .right + (-3),
      up (seen_add ((hz.sub sT).sub sA) _), up hr, up (seen_add ((hw1.sub sT).sub sA) _), Hr, key.mono fun j key d hd => ⟨(key d hd).1, fun p v t h1 h2 h3 => ?_⟩⟩
    obtain ⟨g, -, g1⟩ := (key d hd).2 p v t h1 h2 h3
    obtain ⟨g1, g2, g3, g4⟩ := g1 rfl
    dsimp only
    refine ⟨?_, by omega, by omega⟩
    convert g2 using 1; omega

/-- **The place of a slot of the birth.** -/
theorem shift_ex : ∀ (k : ℕ) (a : S12.Address), a.length = k → a ∈ callers c → poolBirth (X 0) a ≠ a →
    ∃ z r w, Seen c Q M X a z ∧ Seen c Q M X a r ∧ Seen c Q M X a w ∧ Shift X a z r w := by
  intro k
  induction k with
  | zero =>
    intro a h ha hf
    exact absurd (List.eq_nil_of_length_eq_zero h) (birth_parent (E.draft 0).2 ha hf).1
  | succ k ih =>
    intro a h ha hf
    obtain ⟨p1, p2, -⟩ := birth_parent (E.draft 0).2 ha hf
    obtain ⟨s, hs⟩ := P1596.child_of p1 p2
    have hb := P1596.drop_mem ha p1 p2
    have hr := parent_reads (E.draft 0).2 ha p1 p2
    have hl : a.dropLast.length = k := by rw [List.length_dropLast]; omega
    rw [hs] at ha hf ⊢
    by_cases hg : poolBirth (X 0) a.dropLast = a.dropLast
    · exact shift_child E ha hf (.source hr) (.rim _) (.const _ 0) (shift_fresh E hr hg) (.inl fun _ => rfl)
    · obtain ⟨z, r, w, h1, h2, h3, h4⟩ := ih _ hl hb hg
      exact shift_child E ha hf h1 h2 h3 h4 (.inr ((span_ex E hb hg).1))

end CriticalFK.P2020
