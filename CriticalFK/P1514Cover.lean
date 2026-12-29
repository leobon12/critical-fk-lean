import CriticalFK.P1514Who

/-! P1514: a stage with the order of an admissible stage is covered by its pieces. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

variable {x y : PalmSample} {P P' : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem slice_at_cut {n l a b} (h : SliceAt x P m q n l a b) : Cut m q a ∧ Cut m q b := by
  obtain ⟨i, r, hi, -, -, -, hc⟩ := h
  have := cuts_cut (m := m) hi
  rwa [hc] at this

/-- The ring at the birth of a named child: its slices leave no base out in the second stage. -/
theorem ring_transfer (A : Adm x P q m) (Sx : Sit x P q m) (B : Births x q) (Sy : Sit y P' q m) (E : Same x P y P' q m)
    {n} (hn : Named q n) {s} (ho : Occurs q (child n s))
    (h1 : ¬ ∃ i r, Covers x P m q i r n (birthStep x n s))
    (h2 : ¬ ∃ a s i r, Occurs q (child a s) ∧ Under (child a s) n ∧ Covers x P m q i r a (birthStep x a s))
    {e z side runs} (he : (mosaicTrace y n)[birthStep y n s]? = some e)
    (hz : mosaicState y n (birthStep y n s) = some z) (hs : e.step = .face side runs)
    {o : ℕ} (hor : o < runs.length) : ∃ i r, q[i]? = some r ∧
      (facePanel y.2.1 z e).slice o (o + 1) ⊆ (readMosaicPiece y P' q m i r).cell := by
  obtain ⟨d, hd⟩ := Sy.caller (named_of_occurs ho)
  obtain ⟨d', hd'⟩ := Sx.caller (named_of_occurs ho)
  obtain ⟨e1, -, -, he1, -, -, -, hk⟩ := birth_data hd
  obtain ⟨e2, c2, hc2, he2, -, -, -, hk'⟩ := birth_data hd'
  obtain rfl := Option.some.inj (he.symm.trans he1)
  obtain ⟨side', runs', hs'⟩ := hk'.2 (hk.1 ⟨side, runs, hs⟩)
  have hcov := fun o' (h : o' < runs'.length) => ring_covered A Sx B hn he2 hs' h1 h2 h
  have move : ∀ {a b}, SliceAt x P m q n (birthStep x n s) a b → SliceAt y P' m q n (birthStep y n s) a b := by
    rintro a b ⟨i, r, hi, ha, hr, hf, hcut⟩
    exact ⟨i, r, hi, ha, hr, (E.eq hn (u := .first i) (w := .birth s) ⟨r, hi, ha, .inr (.inl (ring_jump hr).1)⟩ ho).1 hf, hcut⟩
  have sp : ∀ {a b}, SliceAt x P m q n (birthStep x n s) a b → Spread m q runs'.length ∧ Spread m q runs.length := by
    intro a b h
    obtain ⟨i, r, hi, ha, hr, hf, -⟩ := move h
    obtain ⟨i', r', hi', ha', hr', hf', -⟩ := h
    subst ha
    exact ⟨Sx.ring i' r' hi' hr' e2 side' runs' (by rw [ha', hf']; exact he2) hs',
      Sy.ring i r hi hr e side runs (by rw [hf]; exact he) hs⟩
  obtain ⟨a0, b0, h0, -⟩ := hcov 0 (runs_pos hc2 he2 hs')
  obtain ⟨a, b, hab, k1, k2⟩ := transfer_letter (sp h0).1 (sp h0).2 hor (Q := SliceAt x P m q n (birthStep x n s))
    (fun _ _ h => slice_at_cut h) hcov
  obtain ⟨i, r, hi, ha, hr, hf, hcut⟩ := move hab
  have hv := Sy.valid i r hi
  rw [firstAt_eq hi] at hf
  subst ha
  rw [← hf] at he hz
  obtain ⟨-, -, k, -⟩ := ring_at hr hv he hz hs
  obtain ⟨g1, g2⟩ := ring_outer hr hv he hs
  rw [hcut] at g1 g2
  exact ⟨i, r, hi, (slice_mono _ (g1.trans_le k1) (Nat.succ_le_of_lt (k2.trans_eq g2.symm))).trans k⟩

/-- A swallowed step is a step. -/
theorem covers_st {n c} (hc : mosaicCaller y n = some c) {i r T} (hv : (readMosaicPiece y P' q m i r).Valid P' q m)
    (h : Covers y P' m q i r n T) {t} (ht : (.inl t) ∈ St y n T)
    (hT : (.inl t) ∈ At y n T ∨ (mosaicTrace y n).length ≤ T) :
    P874.flagRange y t ⊆ (readMosaicPiece y P' q m i r).cell := by
  rcases hT with hT | hT
  · exact (swallow hc hv h).2 t hT
  · obtain ⟨h0, h⟩ := h
    rw [firstAt_eq h0, lastAt_eq h0] at h
    rcases h with ⟨⟨u, v, rfl⟩, h1, h2⟩ | ⟨⟨u, rfl⟩, h1⟩
    · exfalso
      have h3 : (((mosaicTrace y n).drop (readMosaicPiece y P' q m i (.sweep n u v)).first).take
        ((readMosaicPiece y P' q m i (.sweep n u v)).last - (readMosaicPiece y P' q m i (.sweep n u v)).first)).length =
        (readMosaicPiece y P' q m i (.sweep n u v)).last - (readMosaicPiece y P' q m i (.sweep n u v)).first := hv.2.2.2.2.2.2
      rw [List.length_take, List.length_drop] at h3
      omega
    · exact (swallow_st hc hv h1).2 t ht

/-- The last step at which a dart is still there. -/
theorem last_step {n c} (hc : mosaicCaller y n = some c) {d} (hd : d ∈ nameDarts y n) :
    ∃ T, d ∈ St y n T ∧ (d ∈ At y n T ∨ (mosaicTrace y n).length ≤ T) := by
  have h0 : d ∈ St y n 0 := by
    refine ⟨_, P874.requestState_zero hc, ?_⟩
    rw [nameDarts_eq hc] at hd
    exact hd
  let T := Nat.findGreatest (fun l => d ∈ St y n l) (mosaicTrace y n).length
  have hT : d ∈ St y n T := Nat.findGreatest_spec (P := fun l => d ∈ St y n l) (Nat.zero_le _) h0
  refine ⟨T, hT, ?_⟩
  by_cases hl : (mosaicTrace y n).length ≤ T
  · exact .inr hl
  · left
    have he := List.getElem?_eq_getElem (not_le.1 hl)
    obtain ⟨z, hz, -, -, -, hs⟩ := step_data hc he
    obtain ⟨z', hz', hd'⟩ := hT
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    refine ⟨z, _, hz, he, hd', fun h => ?_⟩
    have := Nat.le_findGreatest (P := fun l => d ∈ St y n l) (Nat.succ_le_of_lt (not_le.1 hl)) ⟨_, hs, h⟩
    exact absurd this (Nat.not_succ_le_self _)

/-- The last listed step up to `T`. -/
theorem last_label (n : S12.Address) (T : ℕ) : ∃ u, IsLab q n u ∧ val y P' m q n u ≤ T ∧
    ∀ w, IsLab q n w → val y P' m q n u < val y P' m q n w → T < val y P' m q n w := by
  let R : ℕ → Prop := fun v => ∃ u, IsLab q n u ∧ val y P' m q n u = v
  obtain ⟨u, hu, hv⟩ : R (Nat.findGreatest R T) := Nat.findGreatest_spec (Nat.zero_le _) ⟨.zero, trivial, rfl⟩
  refine ⟨u, hu, hv ▸ Nat.findGreatest_le T, fun w hw h => ?_⟩
  by_contra hn
  have := Nat.le_findGreatest (P := R) (not_lt.1 hn) ⟨w, hw, rfl⟩
  omega

theorem named_length {n} (h : Named q n) : n.length < (q.map fun r => r.address.length).sum + 2 := by
  rcases h with rfl | rfl | ⟨r, hr, -, hu⟩
  · simp
  · simp
  · have h1 := hu.length.1
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : MosaicRequest => r.address.length) hr)
    omega

/-- **All triangles of a named caller are covered in the second stage.** -/
theorem cover_name (A : Adm x P q m) (Sx : Sit x P q m) (B : Births x q) (Sy : Sit y P' q m) (E : Same x P y P' q m) :
    ∀ (k : ℕ) (n : S12.Address), Named q n → (q.map fun r => r.address.length).sum + 2 ≤ n.length + k →
      ∀ t, (.inl t) ∈ nameDarts y n → ∃ i r, q[i]? = some r ∧ P874.flagRange y t ⊆ (readMosaicPiece y P' q m i r).cell := by
  intro k
  induction k with
  | zero => intro n hn hk; have := named_length hn; omega
  | succ k ih =>
    intro n hn hk t ht
    obtain ⟨c, hc⟩ := Sy.caller hn
    by_cases h2 : ∃ a s i r, Occurs q (child a s) ∧ Under (child a s) n ∧ Covers x P m q i r a (birthStep x a s)
    · obtain ⟨a, s, i, r, ho, hu, hcv⟩ := h2
      have hcv' := Covers.same E (named_parent ho) (u := .birth s) ho hcv
      obtain ⟨e, c', hc', -, k1, k2⟩ := below_birth hu hc
      exact ⟨i, r, hcv.1, (swallow hc' (Sy.valid i r hcv.1) hcv').2 t (k2 (k1 ht))⟩
    obtain ⟨T, hT, hT'⟩ := last_step hc ht
    obtain ⟨u, hu, hu1, hu2⟩ := last_label (y := y) (P' := P') (m := m) (q := q) n T
    by_cases h1 : ∃ i r, Covers x P m q i r n (val x P m q n u)
    · obtain ⟨i, r, h1⟩ := h1
      exact ⟨i, r, h1.1, covers_st hc (Sy.valid i r h1.1) ((Covers.next hu1 hu2).2 (Covers.same E hn hu h1)) hT hT'⟩
    obtain ⟨l, e, t', a1, a2, a3, a4, a5⟩ := Sx.flag n hn u hu
    obtain ⟨c0, hc0⟩ := Sx.caller hn
    rcases who A Sx B hn (child_at hc0 a2 a3) with ⟨i, r, h⟩ | ⟨s, ho, hb, -⟩ | h | ⟨i, r, -, -, -, -, -, h⟩
    · exact (h1 ⟨i, r, (Covers.next a1 a4).1 h⟩).elim
    · have hb' := a5 s ho hb
      have hy : birthStep y n s = val y P' m q n u := (E.eq hn (u := .birth s) ho hu).1 hb'
      have hT2 : birthStep y n s = T := by
        refine le_antisymm (hy.trans_le hu1) ?_
        have := hu2 (.after s) ho (by rw [← hy]; exact Nat.lt_succ_self _)
        exact Nat.le_of_lt_succ this
      obtain ⟨d, hd⟩ := Sy.caller (named_of_occurs ho)
      obtain ⟨e', -, -, he', -, hn', -, -⟩ := birth_data hd
      obtain ⟨z, hz, -⟩ := step_data hc he'
      have hAt : (.inl t) ∈ At y n (birthStep y n s) := by
        rcases hT' with h | h
        · rw [hT2]; exact h
        · have := (List.getElem?_eq_some_iff.mp he').1
          omega
      rcases at_cases hc he' hz hAt with h | ⟨side, runs, hs, o, hor, h⟩
      · exact ih (child n s) (named_of_occurs ho) (by rw [child_length]; omega) t (hn' ▸ h)
      · obtain ⟨i, r, hi, h3⟩ := ring_transfer A Sx B Sy E hn ho (by
          have : birthStep x n s = val x P m q n u := hb'
          rw [this]; exact h1) h2 he' hz hs hor
        exact ⟨i, r, hi, h.trans h3⟩
    · exact (h2 h).elim
    · exact (h e a2 a3).elim

theorem blue_pos (h : Spread m q (palmBlue x)) : 0 < palmBlue x := by
  have := h 0 1 (.inl rfl) (.inr (.inl rfl)) le_rfl one_pos
  simpa using this

/-- **The pieces of the second stage cover the sphere.** -/
theorem cover_all (A : Adm x P q m) (Sx : Sit x P q m) (B : Births x q) (Sy : Sit y P' q m) (E : Same x P y P' q m)
    (t : ST1.Flag (ST4.size y.1)) : ∃ i r, q[i]? = some r ∧ P874.flagRange y t ⊆ (readMosaicPiece y P' q m i r).cell := by
  obtain ⟨c, hc⟩ := Sy.caller (n := []) (.inl rfl)
  obtain ⟨pair, hp⟩ := cut_of hc
  obtain ⟨-, -, hcen⟩ := P874.central_cover y (blue_pos Sy.blue) hp
  have hname := fun n hn => cover_name A Sx B Sy E _ n hn (Nat.le_add_left _ _) t
  rcases hcen t with h | h | h
  · exact hname [] (.inl rfl) ((root_darts hp).1 ▸ h)
  · exact hname [0] (.inr (.inl rfl)) ((root_darts hp).2 ▸ h)
  · obtain ⟨o, -, ho, hsub⟩ := slice_one (centralPanel y) (h ⟨P874.centre, rfl⟩)
    obtain ⟨c', hc'⟩ := Sx.caller (n := []) (.inl rfl)
    obtain ⟨pair', hp'⟩ := cut_of hc'
    obtain ⟨a, b, ⟨i, t1, u1, hi, hcut⟩, k1, k2⟩ := transfer_letter (Q := fun a b => ∃ (i : ℕ) (t u : MosaicTime), q[i]? = some (MosaicRequest.central t u) ∧
        cuts m (MosaicRequest.central t u) = (a, b)) Sx.blue Sy.blue ho (by
      rintro a b ⟨i, t1, u1, hi, hcut⟩
      have := cuts_cut (m := m) hi
      rwa [hcut] at this) (by
      intro o' ho'
      obtain ⟨i, rfl⟩ := (central_panel hp').2.2.1 o' ho'
      obtain ⟨j, hj, hs⟩ := central_full A hp' i
      obtain ⟨t1, u1, hj⟩ := mem_centrals.mp hj
      rw [span_eq hj] at hs
      exact ⟨_, _, ⟨j, t1, u1, hj, rfl⟩, (Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2⟩)
    refine ⟨i, _, hi, hsub.trans ?_⟩
    obtain ⟨g1, g2⟩ := central_outer (x := y) (P := P') (q := q) (m := m) i t1 u1
    rw [hcut] at g1 g2
    change _ ⊆ (centralPanel y).slice (readMosaicPiece y P' q m i (.central t1 u1)).outerStart
      (readMosaicPiece y P' q m i (.central t1 u1)).outerStop
    exact slice_mono _ (g1.trans_le k1) (Nat.succ_le_of_lt (k2.trans_eq g2.symm))

end CriticalFK.P1514
