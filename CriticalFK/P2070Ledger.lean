import CriticalFK.P2070Births

/-! P2070: the ledger of two codes, second part: the sides (`before2`, `after2`), after `P1803Side`; and `LedgerStep` (`ledgerStep`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P872 P873
open P865 (Adm adm_of firstAt rings isRing isBridge outerAt cutAt firstAt_eq mem_rings)
open P1514 (lastAt lastAt_eq)
open P1683 (Moves jump_data)
open P866 (moves sideLen piece firstStep lastStep jumpEvent Steady)
open P1803 (len1 piece_eq moves_cases moves_of Rep prior telescope ends jump_side bridge_of)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i j : ℕ} {a a' : S12.Address} {r r' : MosaicRequest}

theorem moves_mate (K : Kin c c') (hM : Mate c c' a a') (h : Moves (P865.reqs c) a j r) : ∃ r', Moves (P865.reqs c') a' j r' ∧ P1995.SameRequest r r' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨r', k1, k2, -⟩ := form_get K.form h1
  exact ⟨r', ⟨k1, (mate_inj K.form (mate_address K.form h1 k1) hM).1 h2, by rw [SR.sweep k2, SR.jump k2]; exact h3⟩, k2⟩

theorem moves_iff (K : Kin c c') (hM : Mate c c' a a') (j : ℕ) : (∃ r, Moves (P865.reqs c) a j r) ↔ ∃ r, Moves (P865.reqs c') a' j r :=
  ⟨fun ⟨_, h⟩ => let ⟨r', h', _⟩ := moves_mate K hM h; ⟨r', h'⟩, fun ⟨_, h⟩ => let ⟨r', h', _⟩ := moves_mate K.symm (mate_symm K.form hM) h; ⟨r', h'⟩⟩

theorem prior_two (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hi : (P865.reqs c)[i]? = some r) (hi' : (P865.reqs c')[i]? = some r') (hr : moves r = true) :
    prior c x P m r.address i = prior c' x' P' m' r'.address i := by
  have W := K.walk _ _ _ _ _ _ hx hx'
  have hM := mate_address K.form hi hi'
  unfold prior
  rw [show (P865.reqs c').length = (P865.reqs c).length from K.form.length]
  refine Finset.filter_congr fun j _ => ?_
  refine and_congr_left' ?_ |>.trans (and_congr_right ?_)
  · refine (and_congr_right fun ⟨rj, hj⟩ => forall_congr' fun k => imp_congr_right fun _ => ?_).trans (and_congr_left' (moves_iff K hM j))
    constructor
    · intro h hk he
      obtain ⟨rk, hk⟩ := (moves_iff K hM k).2 hk
      exact h ⟨rk, hk⟩ ((order_two W hj.1 hk.1 (moves_of hj.2.2) (moves_of hk.2.2) (hj.2.1.trans hk.2.1.symm)).2.2 he)
    · rintro h ⟨rk, hk⟩ he
      exact h ((moves_iff K hM k).1 ⟨rk, hk⟩) ((order_two W hj.1 hk.1 (moves_of hj.2.2) (moves_of hk.2.2) (hj.2.1.trans hk.2.1.symm)).2.1 he)
  · rintro ⟨h, -⟩
    obtain ⟨rj, hj⟩ := (moves_iff K hM j).2 h
    exact (order_two W hi hj.1 hr (moves_of hj.2.2) hj.2.1.symm).1

/-- **One operation**: `P1803.change` for two codes. -/
theorem change2 (K : Kin c c') (hj : Moves (P865.reqs c) a j r) (hj' : Moves (P865.reqs c') a' j r') (hM : Mate c c' a a') (s : F14.Side) :
    TwinOn c c' (fun x P m => len1 x a s (lastAt x P m (P865.reqs c) j) - len1 x a s (firstAt x P m (P865.reqs c) j))
      fun x P m => len1 x a' s (lastAt x P m (P865.reqs c') j) - len1 x a' s (firstAt x P m (P865.reqs c') j) := by
  obtain ⟨hi, ha, hk⟩ := hj
  obtain ⟨hi', ha', -⟩ := hj'
  have hsr := (K.form.form j _ _ hi hi').1
  rcases hk with hk | hk
  · obtain ⟨h1, h2⟩ := tw_sides K.form hi hi' hk
    cases r <;> simp [MosaicRequest.isSweep] at hk
    cases r' <;> first | exact hsr.elim | skip
    rename_i b t u b' t' u'
    obtain rfl : b = a := ha
    obtain rfl : b' = a' := ha'
    have key : ∀ {c : FiniteChartCode} {b : S12.Address} {t u : MosaicTime}, (P865.reqs c)[j]? = some (.sweep b t u) → ∀ x P m, s = .left ∧ len1 x b s (lastAt x P m (P865.reqs c) j) - len1 x b s (firstAt x P m (P865.reqs c) j) =
          (readMosaicPiece x P (P865.reqs c) m j (.sweep b t u)).sideChange.1 ∨
        s = .right ∧ len1 x b s (lastAt x P m (P865.reqs c) j) - len1 x b s (firstAt x P m (P865.reqs c) j) =
          (readMosaicPiece x P (P865.reqs c) m j (.sweep b t u)).sideChange.2 := by
      intro c b t u hi x P m
      rw [firstAt_eq hi, lastAt_eq hi]
      simp only [len1, sideLen, MosaicPiece.sideChange, readMosaicPiece, MosaicRequest.address]
      cases mosaicState x b (requestStep x P (P865.reqs c) m b u) <;> cases mosaicState x b (requestStep x P (P865.reqs c) m b t) <;>
        cases s <;> simp [S08.SlotFrame.sideList, S08.SlotFrame.lengths]
    cases s
    · exact h1.congr (fun x P m _ => by simpa using key hi x P m) fun x P m _ => by simpa using key hi' x P m
    · exact h2.congr (fun x P m _ => by simpa using key hi x P m) fun x P m _ => by simpa using key hi' x P m
  have hk' : r'.isJump = true := by rw [SR.jump hsr]; exact hk
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  -- the change at one realization
  have one : ∀ {c : FiniteChartCode} {a : S12.Address} {r : MosaicRequest}, (P865.reqs c)[j]? = some r → r.address = a → r.isJump = true → ∀ x P m, c.Realized x P m → ∃ e : PeelEvent (ST1.representative x.2.1.1.1), jumpEvent c x P m j = some e ∧
      (mosaicTrace x a)[firstAt x P m (P865.reqs c) j]? = some e ∧ (readMosaicPiece x P (P865.reqs c) m j r).events = [e] ∧
      len1 x a s (lastAt x P m (P865.reqs c) j) - len1 x a s (firstAt x P m (P865.reqs c) j) =
        if e.step.side = s then e.step.increment else 0 := by
    intro c a r hi ha hk x P m hR
    obtain ⟨d, z, e, hd, -, he, -, hev, hl⟩ := jump_data (adm_of hR.1) hi ha hk
    exact ⟨e, by rw [jumpEvent, piece_eq hi, Option.bind_some, hev]; rfl, he, hev, by rw [hl, jump_side hd he]⟩
  obtain ⟨e0, h1, -⟩ := one hi ha hk x0 P0 m0 h0
  have side : ∀ {x P m}, c.Realized x P m → ∀ {e : PeelEvent (ST1.representative x.2.1.1.1)}, jumpEvent c x P m j = some e → e.step.side = e0.step.side := by
    intro x P m hR e he
    have := (K.steady.1 x P m x0 P0 m0 hR h0).side j r hi hk
    rw [he, h1] at this
    exact Option.some.inj this
  have side' : ∀ {x P m}, c'.Realized x P m → ∀ {e : PeelEvent (ST1.representative x.2.1.1.1)}, jumpEvent c' x P m j = some e → e.step.side = e0.step.side := by
    intro x P m hR e he
    have := (K.walk _ _ _ _ _ _ h0 hR).side j r hi hk
    rw [he, h1] at this
    exact (Option.some.inj this).symm
  by_cases hs0 : e0.step.side = s
  swap
  · refine (TwinOn.const 0).congr (fun x P m hR => ?_) fun x P m hR => ?_
    · obtain ⟨e, h2, -, -, h3⟩ := one hi ha hk x P m hR
      rw [h3, ite_eq_right (by rw [side hR h2]; exact hs0)]
    · obtain ⟨e, h2, -, -, h3⟩ := one hi' ha' hk' x P m hR
      rw [h3, ite_eq_right (by rw [side' hR h2]; exact hs0)]
  by_cases hb : isRing r = true
  · have hb' : isRing r' = true := ring_same hsr hb
    -- the change by a ring
    have ring : ∀ {c : FiniteChartCode} {a : S12.Address} {r : MosaicRequest}, (P865.reqs c)[j]? = some r → r.address = a → r.isJump = true → isRing r = true → ∀ x P m, c.Realized x P m →
        (∀ e : PeelEvent (ST1.representative x.2.1.1.1), jumpEvent c x P m j = some e → e.step.side = s) →
        len1 x a s (lastAt x P m (P865.reqs c) j) - len1 x a s (firstAt x P m (P865.reqs c) j) =
          ∑ k ∈ (rings (P865.reqs c) a).filter (fun k => firstAt x P m (P865.reqs c) k = firstAt x P m (P865.reqs c) j), outerAt x P m (P865.reqs c) k + -2 := by
      intro c a r hi ha hk hb x P m hR hsd
      have A : Adm x P (P865.reqs c) m := adm_of hR.1
      obtain ⟨e, h3, h4, -, h5⟩ := one hi ha hk x P m hR
      obtain ⟨side', runs, hsr⟩ : ∃ side' runs, e.step = .face side' runs := by
        rcases P865.jump_kind A hi hk ha h4 with ⟨-, -, h⟩ | ⟨h, -⟩
        · rw [h] at hb; cases hb
        · exact h
      rw [h5, ite_eq_left (hsd e h3), (P865.ring_lengths A (mem_rings.2 ⟨r, hi, hb, ha⟩) h4 hsr).1, hsr]
      simp only [F14.Step.increment]; ring
    have h2 : j ∈ rings (P865.reqs c) a := mem_rings.2 ⟨r, hi, hb, ha⟩
    refine ((TwinOn.sum ((rings (P865.reqs c) a).filter fun k => firstAt x0 P0 m0 (P865.reqs c) k = firstAt x0 P0 m0 (P865.reqs c) j)
      (fun k x P m => outerAt x P m (P865.reqs c) k) (fun k x P m => outerAt x P m (P865.reqs c') k) fun k hk => ?_).add (TwinOn.const (-2))).congr (fun x P m hR => ?_) fun x P m hR => ?_
    · obtain ⟨rk, h3, h4⟩ := P1683.slice_chunk (Finset.mem_filter.1 hk).1
      obtain ⟨rk', h5, -⟩ := form_get K.form h3
      exact tw_outer K.form h3 h5 h4
    · rw [ring hi ha hk hb x P m hR fun e he => (side hR he).trans hs0]
      congr 1
      exact Finset.sum_congr (Finset.filter_congr fun k hk => P1804.same_first (K.steady.1 _ _ _ _ _ _ hR h0) h2 hk) fun _ _ => rfl
    · rw [ring hi' ha' hk' hb' x P m hR fun e he => (side' hR he).trans hs0, rings_eq K hM]
      congr 1
      exact Finset.sum_congr (Finset.filter_congr fun k hk => (first_two (K.walk _ _ _ _ _ _ h0 hR) h2 hk).symm) fun _ _ => rfl
  · obtain ⟨b, ε, rfl⟩ : ∃ b ε, r = .bridge b ε := bridge_of hk hb
    cases r' <;> first | exact hsr.elim | skip
    have br : ∀ {c : FiniteChartCode} {a b : S12.Address} {ε}, (P865.reqs c)[j]? = some (.bridge b ε) → b = a → ∀ x P m, c.Realized x P m →
        (∀ e : PeelEvent (ST1.representative x.2.1.1.1), jumpEvent c x P m j = some e → e.step.side = s) →
        len1 x a s (lastAt x P m (P865.reqs c) j) - len1 x a s (firstAt x P m (P865.reqs c) j) = -cutAt x P m c.key.requests j + -2 := by
      intro c a b ε hi ha x P m hR hsd
      have A : Adm x P (P865.reqs c) m := adm_of hR.1
      obtain ⟨e, h3, h4, hev, h5⟩ := one hi ha rfl x P m hR
      obtain ⟨s', k, hsr⟩ : ∃ s' k, e.step = .bridge s' k := by
        rcases P865.jump_kind A hi rfl ha h4 with ⟨h, -⟩ | ⟨-, h, -⟩
        · exact h
        · cases h
      rw [h5, ite_eq_left (hsd e h3), P865.cutAt_eq hi hev hsr, hsr]
      simp only [F14.Step.increment]; ring
    exact ((tw_bridge K.form hi hi').neg.add (TwinOn.const (-2))).congr (fun x P m hR => br hi ha x P m hR fun e he => (side hR he).trans hs0)
      fun x P m hR => br hi' ha' x P m hR fun e he => (side' hR he).trans hs0

/-- Clause `before` of `Ledger2`. -/
theorem before2 (K : Kin c c') (s : F14.Side) (hi : (P865.reqs c)[i]? = some r) (hi' : (P865.reqs c')[i]? = some r') (hr : moves r = true) :
    TwinOn c c' (fun x P m => sideLen ((piece c x P m i).bind (·.before)) s - sideLen (mosaicState x r.address 0) s)
      fun x P m => sideLen ((piece c' x P m i).bind (·.before)) s - sideLen (mosaicState x r'.address 0) s := by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  have hM := mate_address K.form hi hi'
  have hr' : moves r' = true := by rw [SR.moves (K.form.form i _ _ hi hi').1]; exact hr
  refine (TwinOn.sum (prior c x0 P0 m0 r.address i) (fun j x P m => len1 x r.address s (lastAt x P m (P865.reqs c) j) - len1 x r.address s (firstAt x P m (P865.reqs c) j))
    (fun j x P m => len1 x r'.address s (lastAt x P m (P865.reqs c') j) - len1 x r'.address s (firstAt x P m (P865.reqs c') j)) fun j hj => ?_).congr (fun x P m hR => ?_) fun x P m hR => ?_
  · obtain ⟨rj, h1⟩ := (Finset.mem_filter.1 hj).2.1.1
    obtain ⟨rj', h2, -⟩ := moves_mate K hM h1
    exact change2 K h1 h2 hM s
  · rw [(ends (adm_of hR.1) hi hr).1, P1803.prior_eq (K.steady.1 x0 P0 m0 x P m h0 hR) hi hr]
    exact telescope K.steady.2 hR hi hr s
  · rw [(ends (adm_of hR.1) hi' hr').1, prior_two K h0 hR hi hi' hr]
    exact telescope K.steady'.2 hR hi' hr' s

/-- Clause `after` of `Ledger2`. -/
theorem after2 (K : Kin c c') (s : F14.Side) (hi : (P865.reqs c)[i]? = some r) (hi' : (P865.reqs c')[i]? = some r') (hr : moves r = true) :
    TwinOn c c' (fun x P m => sideLen ((piece c x P m i).bind (·.after)) s - sideLen (mosaicState x r.address 0) s)
      fun x P m => sideLen ((piece c' x P m i).bind (·.after)) s - sideLen (mosaicState x r'.address 0) s := by
  have hM := mate_address K.form hi hi'
  have hsr := (K.form.form i _ _ hi hi').1
  have hr' : moves r' = true := by rw [SR.moves hsr]; exact hr
  have key : TwinOn c c' (fun x P m => len1 x r.address s (lastAt x P m (P865.reqs c) i) - len1 x r.address s (firstAt x P m (P865.reqs c) i))
      fun x P m => len1 x r'.address s (lastAt x P m (P865.reqs c') i) - len1 x r'.address s (firstAt x P m (P865.reqs c') i) := by
    rcases moves_cases hr with h | h | ⟨a, t, rfl⟩
    · exact change2 K ⟨hi, rfl, .inl h⟩ ⟨hi', rfl, .inl (by rw [SR.sweep hsr]; exact h)⟩ hM s
    · exact change2 K ⟨hi, rfl, .inr h⟩ ⟨hi', rfl, .inr (by rw [SR.jump hsr]; exact h)⟩ hM s
    · cases r' <;> first | exact hsr.elim | skip
      refine (TwinOn.const 0).congr (fun x P m _ => ?_) fun x P m _ => ?_
      · rw [firstAt_eq hi, lastAt_eq hi]; exact sub_self _
      · rw [firstAt_eq hi', lastAt_eq hi']; exact sub_self _
  refine (key.add (before2 K s hi hi' hr)).congr (fun x P m hR => ?_) fun x P m hR => ?_
  · obtain ⟨h1, h2⟩ := ends (adm_of hR.1) hi hr
    rw [h1, h2, len1, len1]; ring
  · obtain ⟨h1, h2⟩ := ends (adm_of hR.1) hi' hr'
    rw [h1, h2, len1, len1]; ring

/-- **One ledger for both codes.** -/
theorem ledgerStep : LedgerStep := fun _ _ K =>
  ⟨fun _ _ h => perimeter2 K h, fun _ _ h h' => source2 K h h', fun _ _ _ s h h' hr => before2 K s h h' hr, fun _ _ _ s h h' hr => after2 K s h h' hr, fun _ _ h => terminal2 K h⟩

end CriticalFK.P2070
#print axioms CriticalFK.P2070.ledgerStep
