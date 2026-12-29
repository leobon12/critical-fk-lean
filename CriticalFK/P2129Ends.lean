import CriticalFK.P2129Open

/-! P2129: neighbours inside one piece. Over the side 1 a sweep and a terminal are closed; a slice of a ring is an interval of the cyclic word, so it is closed except at the
flags of its first and its last triangle (`Ringed.ends`). Two triangles of one ring with a common base do not exist if the base is the root of the ring (`root_once`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P1856 P2051 P872 P873 P2045 P2138
open P865 (Adm request_eq isRing)

section panel
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {φ : Fin r.length → Bool → ST1.Flag n}

/-- **The ends of a slice.** -/
theorem Ringed.ends (R : Ringed r φ) (lo hi : ℕ) : ∃ F : Finset (ST1.Flag n), F.card ≤ 4 ∧ ∀ t, Side (r.sides lo hi) t → t ∉ F → Side (r.sides lo hi) (ST1.across M.1.val 1 t) := by
  set I := Finset.univ.filter fun j : Fin r.length => lo ≤ r.baseIndex j ∧ r.baseIndex j < hi with hI
  by_cases h0 : I.Nonempty
  swap
  · refine ⟨∅, by simp, fun t ht => ?_⟩
    obtain ⟨j, b, -, h⟩ := R.side_iff.1 ht
    exact absurd ⟨j, by simpa [hI] using h⟩ h0
  refine ⟨{φ (I.min' h0) true, φ (I.min' h0) false, φ (I.max' h0) true, φ (I.max' h0) false}, Finset.card_le_four, fun t ht hn => ?_⟩
  obtain ⟨j, b, rfl, h⟩ := R.side_iff.1 ht
  have hj : j ∈ I := by simpa [hI] using h
  have h1 := I.min'_le j hj
  have h2 := I.le_max' j hj
  have h3 : j ≠ I.min' h0 := by intro e; rw [← e] at hn; cases b <;> simp at hn
  have h4 : j ≠ I.max' h0 := by intro e; rw [← e] at hn; cases b <;> simp at hn
  have a1 : lo ≤ r.baseIndex (I.min' h0) ∧ r.baseIndex (I.min' h0) < hi := by simpa [hI] using I.min'_mem h0
  have a2 : lo ≤ r.baseIndex (I.max' h0) ∧ r.baseIndex (I.max' h0) < hi := by simpa [hI] using I.max'_mem h0
  have h1 : I.min' h0 < j := lt_of_le_of_ne h1 h3.symm
  have h2 : j < I.max' h0 := lt_of_le_of_ne h2 h4
  have mid : ∀ l, I.min' h0 ≤ l → l ≤ I.max' h0 → lo ≤ r.baseIndex l ∧ r.baseIndex l < hi := fun l g1 g2 => by
    rcases R.mono with hm | hm
    · exact ⟨a1.1.trans (hm _ _ g1), (hm _ _ g2).trans_lt a2.2⟩
    · exact ⟨a2.1.trans (hm _ _ g2), (hm _ _ g1).trans_lt a1.2⟩
  refine R.side_iff.2 ?_
  have h1' := Fin.lt_def.1 h1
  have h2' := Fin.lt_def.1 h2
  have b2 := (I.max' h0).isLt
  cases b
  · refine ⟨cyclicPrev j, true, R.prev j, mid _ (Fin.le_def.2 ?_) (Fin.le_def.2 ?_)⟩
    all_goals
      have : (cyclicPrev j).val = j.val - 1 := by
        change (j.val + r.length - 1) % r.length = _
        rw [show j.val + r.length - 1 = (j.val - 1) + r.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · refine ⟨cyclicNext j, false, R.next j, mid _ (Fin.le_def.2 ?_) (Fin.le_def.2 ?_)⟩
    all_goals
      have : (cyclicNext j).val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      omega
end panel

/-- At most one base of a ring is neither on the rim of the child nor on the rim of the survivor. -/
theorem root_once {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side} {runs : List ℕ}
    (h : IsPeelEvent x z e) (hs : e.step = .face s runs) : ∃ ρ, ∀ j v, (facePanel x z e).label j = some v → v ∉ e.child.boundary → v ∉ e.after.disk.boundary → v = ρ := by
  have hF := P1343.event_face h hs
  obtain ⟨ρ, hρ, H⟩ := P1646.face_ring h.1.1 hs hF (P874.valid_pos h.1)
  obtain ⟨R, T, hR, hT, -, -, -, h1, h2⟩ := H.ex
  refine ⟨ρ, fun j v hv hc ha => ?_⟩
  cases ho : (facePanel x z e).outerBase j
  · exact absurd ((P1343.label_sits h hs hv).2.1 ho) hc
  · rw [h1 j ho] at hv
    have hv := Option.some.inj hv
    split_ifs at hv with h0
    · exact hv.symm
    · exfalso
      have h3 := hR.lt j ho
      have h4 : R j - 1 < e.after.disk.boundary.length := by
        rw [P656.boundary_length]
        have := hF.2.2.1; have := P874.valid_pos h.1
        omega
      rw [List.getElem?_eq_getElem h4] at hv
      exact ha (hv ▸ List.getElem_mem _)

section scene
variable {S : Scene}

/-- Over the side 1 a piece is closed, with four exceptions. -/
theorem Num.ends (hF : S.Fit) {k i r} (H : Num S k i r) : ∃ F : Finset (Fl S), F.card ≤ 4 ∧ ∀ t, Side (P1856.rawSides (pc S i r)) t → t ∉ F →
    Side (P1856.rawSides (pc S i r)) (ST1.across S.map.1.val 1 t) := by
  rcases sweep_or r with hr | ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, ε, b, c, rfl⟩
  · refine ⟨∅, by simp, fun t ht _ => H.cons_side hF hr ?_⟩
    have h1 := H.side_cons hF (by rcases hr with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩ <;> simp) ht
    exact cons_flip.2 h1
  · refine ⟨∅, by simp, fun t ht _ => ?_⟩
    obtain ⟨u, h, -⟩ := ht; simp [P1856.rawSides, MosaicPiece.sides, request_eq] at h
  · refine ⟨∅, by simp, fun t ht _ => ?_⟩
    rcases H.real hF ht (by simp) with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h
  · obtain ⟨φ, R⟩ := central_ringed S.real.sample
    have hp : (pc S i (.central a b)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
    simp only [side_perm (raw_perm (p := pc S i (.central a b)) (request_eq _ _))]
    rw [hp]; exact R.ends _ _
  all_goals
    obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF rfl
    simp only [P1856.rawSides, MosaicPiece.sides, request_eq]
    rw [L.panel]; exact L.ringed.ends _ _

/-- **A contact over a base without an open label stays in the piece.** -/
theorem base_meet (hF : S.Fit) {a c : Spot} {t : Fl S} (ha : S.flag a = some t) (hc : S.flag c = some (opp S t)) (h1 : ¬ Op S t) (h2 : ¬ Op S (opp S t)) : c.1 = a.1 := by
  by_contra hne
  obtain ⟨i, r, H, g1⟩ := num_of_flag ha
  obtain ⟨i', r', H', g1'⟩ := num_of_flag hc
  have b1 := (H.used_or_open hF g1).resolve_right fun ⟨y, p, h⟩ => h1 (open_of ha h)
  have b2 := (H'.used_or_open hF g1').resolve_right fun ⟨y, p, h⟩ => h2 (open_of hc h)
  have b3 : bs S.map (opp S t) ∈ Cs S i r := by rw [opp_bs]; exact cons_flip.2 b1
  obtain ⟨r1, r2, hn, hf⟩ := cons_meet hF H H' (Ne.symm hne) g1 g1' b3 b2
  obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF r1
  obtain ⟨z', e', s', runs', φ', L'⟩ := H'.sliced hF r2
  have k1 := L'.state
  have k2 := L'.trace
  rw [← hn, ← hf] at k1 k2
  cases L.state.symm.trans k1
  cases L.trace.symm.trans k2
  obtain ⟨j, b, e1, -⟩ := (L.side t).1 g1
  obtain ⟨j', b', e2, -⟩ := (L'.side _).1 g1'
  obtain ⟨ρ, hρ⟩ := root_once L.valid L.face
  have off : ∀ u, bs S.map u ∈ Cs S i r → sideNumber (bs S.map u) ∉ e.child.boundary ∧ sideNumber (bs S.map u) ∉ e.after.disk.boundary := fun u hu => by
    obtain ⟨e'', h3, h4, h5⟩ := (ring_cons r1).1 hu
    cases L.trace.symm.trans h3
    obtain ⟨-, h6⟩ := (at_iff L.trace).1 h4
    constructor
    · intro h
      obtain ⟨d, -, h7⟩ := P1312.mem_boundary.1 h
      exact h5 ⟨d, P656.sideNumber_injective h7⟩
    · intro h
      obtain ⟨d, -, h7⟩ := P1312.mem_boundary.1 h
      exact h6 ⟨d, P656.sideNumber_injective h7⟩
  have e3 := hρ j _ (e1 ▸ L.ringed.label j b) (off t b1).1 (off t b1).2
  have e4 := hρ j' _ (e2 ▸ L'.ringed.label j' b') (off _ b3).1 (off _ b3).2
  have e5 : bs S.map (opp S t) = bs S.map t := P656.sideNumber_injective (e4.trans e3.symm)
  rw [opp_bs] at e5
  exact P70.tutteFlip_ne S.map _ e5

theorem other_seam (t : Fl S) {i : Fin 3} (h1 : i ≠ 1) (h2 : i ≠ side S t) : ST1.across S.map.1.val i t = seam S.map t := by
  unfold seam
  congr 1
  unfold P2051.side at h2
  split_ifs at h2 ⊢ <;> revert h1 h2 <;> fin_cases i <;> simp
end scene
end CriticalFK.P2129
