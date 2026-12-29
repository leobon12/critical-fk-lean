import CriticalFK.P872Owner

/-! P872: piece 4, `StepChart` gives `ChartAt`. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01 S03 P873

variable {x : PalmSample} {n : S12.Address}

/-- **Piece 4.** -/
theorem chart_of_steps {P : ℝ} {u : Seeds} {b : Block} {K : Finset ℕ} {pos : ℕ → ℕ} {T : ℕ}
    (h : StepChart x P u n b K pos T) : ChartAt x P u n b K := by
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x n = some c := by
    cases hc : mosaicCaller x n with
    | none => have := h.alive; simp [mosaicTrace, hc] at this
    | some c => exact ⟨c, rfl⟩
  have hev : ∀ l ≤ T, ∃ e, (mosaicTrace x n)[l]? = some e := fun l hl =>
    ⟨_, List.getElem?_eq_getElem (hl.trans_lt h.alive)⟩
  -- three kinds of requests
  have hkind : ∀ (i : ℕ) (r : MosaicRequest), b.q[i]? = some r → r.address = n ∧
      ((∃ t v, r = .sweep n t v) ∨ r.isJump = true ∨ ∃ t, r = .terminal n t) := by
    intro i r hr
    have hm := List.mem_of_getElem? hr
    obtain ⟨ha, hce⟩ := h.named.2 r hm
    refine ⟨ha, ?_⟩
    cases r with
    | fresh a => exact (h.named.1.2.2 _ hm a rfl).elim
    | sweep a t v => obtain rfl : a = n := ha; exact Or.inl ⟨t, v, rfl⟩
    | central t v => exact (hce ⟨t, v, rfl⟩).elim
    | terminal a t => obtain rfl : a = n := ha; exact Or.inr (Or.inr ⟨t, rfl⟩)
    | _ => exact Or.inr (Or.inl rfl)
  obtain ⟨i0, t0, hi0, hT⟩ := h.stop
  have hterm : ∀ (i : ℕ) (t : MosaicTime), b.q[i]? = some (.terminal n t) → i = i0 ∧ t = t0 := by
    intro i t hi
    have : i = i0 := by
      by_contra hne
      have := h.separate i _ i0 _ hi hi0 hne
      simp only [Block.piece, MosaicPiece.Separate, read_request] at this
      exact this rfl
    subst this
    rw [hi] at hi0
    simpa using hi0
  -- all other pieces end before `T`
  have hlast : ∀ (i : ℕ) (r : MosaicRequest), b.q[i]? = some r → (∀ t, r ≠ .terminal n t) →
      (b.piece x P u i r).last ≤ T := by
    intro i r hr hnt
    have hne : i0 ≠ i := by
      rintro rfl
      rw [hi0] at hr
      exact hnt t0 (Option.some.inj hr).symm
    have hs := h.separate i0 _ i r hi0 hr hne
    rw [← hT]
    obtain ⟨ha, hk⟩ := hkind i r hr
    have hrq : (b.piece x P u i r).request = r := read_request ..
    have hrq0 : (b.piece x P u i0 (.terminal n t0)).request = .terminal n t0 := read_request ..
    unfold MosaicPiece.Separate at hs
    rw [hrq, hrq0] at hs
    cases r with
    | terminal a t => obtain rfl : a = n := ha; exact (hnt t rfl).elim
    | fresh a => rcases hk with ⟨_, _, hk⟩ | hk | ⟨_, hk⟩ <;> cases hk
    | central t v => rcases hk with ⟨_, _, hk⟩ | hk | ⟨_, hk⟩ <;> cases hk
    | _ => exact hs ha
  have hown : ∀ (i : ℕ) (r : MosaicRequest), b.q[i]? = some r → (∀ t, r ≠ .terminal n t) →
      stuff (b.piece x P u i r) ⊆
        Between x n (b.piece x P u i r).first (b.piece x P u i r).last := by
    intro i r hr hnt
    obtain ⟨ha, ⟨t, v, rfl⟩ | hj | ⟨t, rfl⟩⟩ := hkind i r hr
    · exact sweep_own hc P b.q (u, b.l) i t v
    · obtain ⟨e, z, he, -, hl, -⟩ := jump_read hc hj ha (h.valid i r hr)
      intro d hd
      refine ⟨_, le_rfl, ?_, (jump_own hc hj ha (h.valid i r hr) he hd).1⟩
      change (b.piece x P u i r).first < (b.piece x P u i r).last
      rw [show (b.piece x P u i r).last = _ from hl]
      exact Nat.lt_succ_self _
    · exact (hnt t rfl).elim
  have hstop : ∀ (i : ℕ) (t : MosaicTime), b.q[i]? = some (.terminal n t) →
      stuff (b.piece x P u i (.terminal n t)) ⊆ St x n T := by
    intro i t hi
    obtain ⟨rfl, rfl⟩ := hterm i t hi
    rw [← hT]
    exact stop_own hc P b.q (u, b.l) i t
  have hbst : ∀ lo hi, hi ≤ T → Disjoint (Between x n lo hi) (St x n T) := by
    intro lo hi hh
    refine Set.disjoint_left.mpr ?_
    rintro d ⟨l, -, h2, hd⟩ hd'
    exact Set.disjoint_left.mp (at_st hc (show l < T by omega)) hd hd'
  -- two pieces which are no terminals
  have hsep : ∀ (i : ℕ) (r : MosaicRequest) (j : ℕ) (s : MosaicRequest), b.q[i]? = some r → b.q[j]? = some s → i ≠ j →
      (∀ t, r ≠ .terminal n t) → (∀ t, s ≠ .terminal n t) →
      (b.piece x P u i r).last ≤ (b.piece x P u j s).first ∨
      (b.piece x P u j s).last ≤ (b.piece x P u i r).first ∨
      (r.isJump = true ∧ s.isJump = true ∧ (b.piece x P u i r).first = (b.piece x P u j s).first ∧
        ((b.piece x P u i r).outerStop ≤ (b.piece x P u j s).outerStart ∨
          (b.piece x P u j s).outerStop ≤ (b.piece x P u i r).outerStart)) := by
    intro i r j s hr hs hij hnr hns
    have hsp := h.separate i r j s hr hs hij
    obtain ⟨ha, hk⟩ := hkind i r hr
    obtain ⟨ha', hk'⟩ := hkind j s hs
    have e1 : (b.piece x P u i r).request = r := read_request ..
    have e2 : (b.piece x P u j s).request = s := read_request ..
    unfold MosaicPiece.Separate at hsp
    rw [e1, e2] at hsp
    cases r with
    | terminal a t => obtain rfl : a = n := ha; exact (hnr t rfl).elim
    | fresh a => rcases hk with ⟨_, _, hk⟩ | hk | ⟨_, hk⟩ <;> cases hk
    | central t v => rcases hk with ⟨_, _, hk⟩ | hk | ⟨_, hk⟩ <;> cases hk
    | _ =>
      cases s with
      | terminal a t => obtain rfl : a = n := ha'; exact (hns t rfl).elim
      | fresh a => rcases hk' with ⟨_, _, hk'⟩ | hk' | ⟨_, hk'⟩ <;> cases hk'
      | central t v => rcases hk' with ⟨_, _, hk'⟩ | hk' | ⟨_, hk'⟩ <;> cases hk'
      | _ => exact hsp (ha.trans ha'.symm)
  -- two parts of one ring
  have hring : ∀ (i : ℕ) (r : MosaicRequest) (j : ℕ) (s : MosaicRequest), b.q[i]? = some r → b.q[j]? = some s → i ≠ j → r.isJump = true →
      s.isJump = true → (b.piece x P u i r).first = (b.piece x P u j s).first →
      ((b.piece x P u i r).outerStop ≤ (b.piece x P u j s).outerStart ∨
        (b.piece x P u j s).outerStop ≤ (b.piece x P u i r).outerStart) →
      Disjoint (stuff (b.piece x P u i r)) (stuff (b.piece x P u j s)) := by
    intro i r j s hr hs hij hjr hjs hf ho
    obtain ⟨e, z, he, hz, -, h0, hcell⟩ := jump_read hc hjr (hkind i r hr).1 (h.valid i r hr)
    obtain ⟨e', z', he', hz', -, h0', hcell'⟩ := jump_read hc hjs (hkind j s hs).1 (h.valid j s hs)
    change (mosaicTrace x n)[(b.piece x P u i r).first]? = _ at he
    change (mosaicTrace x n)[(b.piece x P u j s).first]? = _ at he'
    change mosaicState x n (b.piece x P u i r).first = _ at hz
    change mosaicState x n (b.piece x P u j s).first = _ at hz'
    rw [hf] at he hz
    cases he.symm.trans he'
    cases hz.symm.trans hz'
    obtain ⟨z1, hz1, hv1, hx1, -, -⟩ := step_data hc he
    cases hz.symm.trans hz1
    have hcov := event_cover hx1 hv1
    refine Set.disjoint_left.mpr fun d hd hd' => ?_
    -- a bridge has no whole flag
    have flat : ∀ (k : ℕ) (w : MosaicRequest) (t), (∃ s j, e.step = .bridge s j) →
        ((∃ s j, e.step = .bridge s j) ∧ (b.piece x P u k w).cell = activeEdgeTrace z ∨
          ∃ s runs, e.step = .face s runs ∧
            ((b.piece x P u k w).cell = (facePanel x.2.1 z e).slice (b.piece x P u k w).outerStart
                (b.piece x P u k w).outerStop ∨
              (b.piece x P u k w).outerStart = 0 ∧ (b.piece x P u k w).outerStop = runs.length ∧
                (b.piece x P u k w).cell =
                  (facePanel x.2.1 z e).slice 0 (facePanel x.2.1 z e).outer)) →
        ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∉
          (b.piece x P u k w).cell := by
      rintro k w t ⟨s1, j1, h1⟩ (⟨-, h⟩ | ⟨s2, runs, h2, -⟩) hy
      · rw [h] at hy; exact P874.edge_centre hy
      · rw [h1] at h2; cases h2
    rcases stuff_cases hd with hd | ⟨t, rfl, ht⟩
    · obtain ⟨⟨ε, rfl⟩, hb, -⟩ := h0 d hd
      rcases stuff_cases hd' with hd' | ⟨t', rfl, ht'⟩
      · obtain ⟨⟨ε', rfl⟩, -⟩ := h0' d hd'
        exact hij (h.once i j ε ε' hr hs hf)
      · exact flat j s t' hb hcell' ht'
    rcases stuff_cases hd' with hd' | ⟨t', htt, ht'⟩
    · exact flat i r t (h0' _ hd').2.1 hcell ht
    cases Sum.inl.inj htt
    have norm : ∀ (k : ℕ) (w : MosaicRequest), ((∃ s j, e.step = .bridge s j) ∧
          (b.piece x P u k w).cell = activeEdgeTrace z ∨
        ∃ s runs, e.step = .face s runs ∧
          ((b.piece x P u k w).cell = (facePanel x.2.1 z e).slice (b.piece x P u k w).outerStart
              (b.piece x P u k w).outerStop ∨
            (b.piece x P u k w).outerStart = 0 ∧ (b.piece x P u k w).outerStop = runs.length ∧
              (b.piece x P u k w).cell =
                (facePanel x.2.1 z e).slice 0 (facePanel x.2.1 z e).outer)) →
        ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈
          (b.piece x P u k w).cell →
        ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈
          (facePanel x.2.1 z e).slice (b.piece x P u k w).outerStart
            (b.piece x P u k w).outerStop := by
      intro k w hw hy
      rcases hw with ⟨-, hw⟩ | ⟨s, runs, hs, hw | ⟨h1, h2, hw⟩⟩
      · rw [hw] at hy; exact (P874.edge_centre hy).elim
      · rwa [hw] at hy
      · rw [hs] at hcov
        rw [hw, hcov.1] at hy
        rwa [h1, h2]
    obtain ⟨o, o1, o2, o3, o4⟩ := slice_letter hx1 hv1.1.1 (norm i r hcell ht) (norm j s hcell' ht')
    omega
  have hapart : ∀ (i : ℕ) (r : MosaicRequest) (j : ℕ) (s : MosaicRequest), b.q[i]? = some r → b.q[j]? = some s → i ≠ j →
      Disjoint (stuff (b.piece x P u i r)) (stuff (b.piece x P u j s)) := by
    intro i r j s hr hs hij
    by_cases hnr : ∃ t, r = .terminal n t
    · obtain ⟨t, rfl⟩ := hnr
      by_cases hns : ∃ t, s = .terminal n t
      · obtain ⟨t', rfl⟩ := hns
        exact (hij ((hterm i t hr).1.trans (hterm j t' hs).1.symm)).elim
      · push Not at hns
        exact ((hbst _ _ (hlast j s hs hns)).mono (hown j s hs hns) (hstop i t hr)).symm
    · push Not at hnr
      by_cases hns : ∃ t, s = .terminal n t
      · obtain ⟨t', rfl⟩ := hns
        exact (hbst _ _ (hlast i r hr hnr)).mono (hown i r hr hnr) (hstop j t' hs)
      · push Not at hns
        rcases hsep i r j s hr hs hij hnr hns with h1 | h1 | ⟨h1, h2, h3, h4⟩
        · exact (between_disj hc (Or.inl h1)).mono (hown i r hr hnr) (hown j s hs hns)
        · exact (between_disj hc (Or.inr h1)).mono (hown i r hr hnr) (hown j s hs hns)
        · exact hring i r j s hr hs hij h1 h2 h3 h4
  have hinside : ∀ (i : ℕ) (r : MosaicRequest), b.q[i]? = some r → stuff (b.piece x P u i r) ⊆ nameDarts x n := by
    intro i r hr
    by_cases hnr : ∃ t, r = .terminal n t
    · obtain ⟨t, rfl⟩ := hnr
      exact (hstop i t hr).trans (st_sub hc T)
    · push Not at hnr
      refine (hown i r hr hnr).trans ?_
      rintro d ⟨l, -, -, hd⟩
      exact st_sub hc l (at_sub l hd)
  -- the children
  have hkid : ∀ s ∈ K, ∃ e, pos s < T ∧ (mosaicTrace x n)[pos s]? = some e ∧
      0 < e.child.filling.1 ∧ mosaicCaller x (child n s) = some (detachedCaller x.2.1 c e) ∧
      nameDarts x (child n s) = range e.child.dart ∧ nameCell x (child n s) = e.child.cell := by
    intro s hs
    obtain ⟨h1, c', e, hc', he, hf, hm, -⟩ := h.kid s hs
    cases hc.symm.trans hc'
    refine ⟨e, h1, he, hf, hm, ?_, ?_⟩
    · rw [nameDarts, hm, Option.map_some, Option.getD_some, P505.detachedCaller_disk]
    · rw [nameCell, hm, Option.map_some, Option.getD_some, P505.detachedCaller_disk]
  obtain ⟨eT, heT⟩ := hev T le_rfl
  obtain ⟨zT, hzT, hvT, -, -, -⟩ := step_data hc heT
  obtain ⟨e0, he0⟩ := hev 0 (Nat.zero_le _)
  obtain ⟨z0, hz0, hv0, -, -, -⟩ := step_data hc he0
  have hz0' := hz0
  rw [P874.requestState_zero hc] at hz0'
  cases hz0'
  refine ⟨⟨c, hc, P874.valid_pos hv0.1⟩, ⟨h.valid, h.separate, hapart, ?_⟩, hinside, ?_, ?_, ?_⟩
  · intro i a t hi
    obtain rfl : a = n := (hkind i _ hi).1
    obtain ⟨rfl, rfl⟩ := hterm i t hi
    refine ⟨zT, ?_, P874.valid_pos hvT.1⟩
    change mosaicState x a (b.piece x P u i (.terminal a t)).first = _
    rw [hT, hzT]
  · -- the cover
    have key : ∀ l ≤ T, ∀ z, mosaicState x n l = some z →
        nameCell x n ⊆ (b.region x P u ∪ ⋃ s ∈ K, nameCell x (child n s)) ∪ z.disk.cell := by
      intro l
      induction l with
      | zero =>
        intro _ z hz
        cases hz0.symm.trans hz
        intro y hy
        right
        change y ∈ c.disk.cell
        simpa [nameCell, hc] using hy
      | succ l ih =>
        intro hl w hw
        obtain ⟨e, he⟩ := hev l (by omega)
        obtain ⟨z, hz, hv, hx, -, hw'⟩ := step_data hc he
        cases hw.symm.trans hw'
        refine (ih (by omega) z hz).trans ?_
        have hcov := event_cover hx hv
        have hthis : z.disk.cell ⊆ e.child.cell ∪ exposedOperation x.2.1 z e ∪ e.after.disk.cell := by
          unfold exposedOperation
          cases hs : e.step with
          | bridge s j => rw [hs] at hcov; exact hcov
          | face s runs =>
            rw [hs] at hcov
            refine hcov.2.trans ?_
            rw [hcov.1]
            exact union_subset_union_left _ (union_subset_union_right _ subset_union_left)
        rintro y (hy | hy)
        · exact Or.inl hy
        rcases h.full l (by omega) e he with ⟨i, t, v, hi, h1, h2⟩ | ⟨⟨s, hs, hsl⟩, hrun⟩
        · rcases hthis hy with hy | hy
          · exact Or.inl (Or.inl ⟨i, _, hi, sweep_covers hc P b.q (u, b.l) i t v h1 h2 he hz hy⟩)
          · exact Or.inr hy
        · obtain ⟨e', -, he', -, -, -, hcell⟩ := hkid s hs
          rw [hsl] at he'
          cases he.symm.trans he'
          have hch : e.child.cell ⊆ ⋃ s ∈ K, nameCell x (child n s) := fun y hy =>
            mem_iUnion₂.mpr ⟨s, hs, hcell ▸ hy⟩
          cases hst : e.step with
          | bridge sd j =>
            rw [hst] at hcov
            rcases hcov hy with (hy | hy) | hy
            · exact Or.inl (Or.inr (hch hy))
            · obtain ⟨-, -, -, -, -, -, -, i, r, hi, hj, hf⟩ := h.kid s hs
              obtain ⟨e2, z2, he2, hz2, -, -, hcl⟩ :=
                jump_read hc hj (hkind i r hi).1 (h.valid i r hi)
              change (mosaicTrace x n)[(b.piece x P u i r).first]? = _ at he2
              change mosaicState x n (b.piece x P u i r).first = _ at hz2
              rw [hf, hsl] at he2 hz2
              cases he.symm.trans he2
              cases hz.symm.trans hz2
              rcases hcl with ⟨-, hcl⟩ | ⟨s', runs, hs', -⟩
              · refine Or.inl (Or.inl ⟨i, r, hi, ?_⟩)
                change y ∈ (readMosaicPiece x P b.q (u, b.l) i r).cell
                rw [hcl]; exact hy
              · rw [hst] at hs'; cases hs'
            · exact Or.inr hy
          | face sd runs =>
            rw [hst] at hcov
            rcases hcov.2 hy with (hy | hy) | hy
            · exact Or.inl (Or.inr (hch hy))
            · obtain ⟨t1, ⟨k, -, a2, w1, hu, htu⟩, hq⟩ := mem_iUnion₂.mp hy
              obtain ⟨i, r, hi, hj, hf, o1, o2⟩ := hrun sd runs hst _ a2
              obtain ⟨e2, z2, he2, hz2, -, -, hcl⟩ :=
                jump_read hc hj (hkind i r hi).1 (h.valid i r hi)
              change (mosaicTrace x n)[(b.piece x P u i r).first]? = _ at he2
              change mosaicState x n (b.piece x P u i r).first = _ at hz2
              rw [hf] at he2 hz2
              cases he.symm.trans he2
              cases hz.symm.trans hz2
              refine Or.inl (Or.inl ⟨i, r, hi, ?_⟩)
              change y ∈ (readMosaicPiece x P b.q (u, b.l) i r).cell
              rcases hcl with ⟨⟨s', j, hs'⟩, -⟩ | ⟨s', runs', hs', hcl | ⟨-, -, hcl⟩⟩
              · rw [hst] at hs'; cases hs'
              · rw [hcl]
                exact mem_iUnion₂.mpr ⟨t1, ⟨k, o1, o2, w1, hu, htu⟩, hq⟩
              · rw [hcl, hcov.1]
                exact hy
            · exact Or.inr hy
    refine (key T le_rfl zT hzT).trans (union_subset subset_rfl fun y hy => Or.inl ?_)
    refine ⟨i0, _, hi0, ?_⟩
    change y ∈ ((mosaicState x n (b.piece x P u i0 (.terminal n t0)).first).map (·.disk.cell)).getD ∅
    rw [hT, hzT]
    exact hy
  · intro s hs
    obtain ⟨e, h1, he, hf, hm, hd, -⟩ := hkid s hs
    refine ⟨⟨_, hm, by rw [P505.detachedCaller_disk]; exact hf⟩, ?_, ?_, fun i r hr => ?_⟩
    · rw [hd]
      exact (child_at hc he).trans ((at_sub _).trans (st_sub hc _))
    · rw [hd]; exact child_misses hc he
    · rw [hd]
      by_cases hnr : ∃ t, r = .terminal n t
      · obtain ⟨t, rfl⟩ := hnr
        exact ((at_st hc h1).mono (child_at hc he) (hstop i t hr)).symm
      · push Not at hnr
        obtain ⟨-, -, -, -, -, -, -, j, w, hj, hw, hfw⟩ := h.kid s hs
        have hfar : (pos s < (b.piece x P u i r).first ∨ (b.piece x P u i r).last ≤ pos s) →
            Disjoint (stuff (b.piece x P u i r)) (range e.child.dart) := by
          intro hh
          refine Set.disjoint_left.mpr fun d hd1 hd2 => ?_
          obtain ⟨l, l1, l2, hl⟩ := hown i r hr hnr hd1
          exact Set.disjoint_left.mp (at_disj hc (show l ≠ pos s by omega)) hl (child_at hc he hd2)
        have hsame : r.isJump = true → (b.piece x P u i r).first = pos s →
            Disjoint (stuff (b.piece x P u i r)) (range e.child.dart) := by
          intro hjr hh
          have he' : (mosaicTrace x n)[(readMosaicPiece x P b.q (u, b.l) i r).first]? = some e := by
            change (mosaicTrace x n)[(b.piece x P u i r).first]? = _
            rw [hh]; exact he
          exact Set.disjoint_left.mpr fun d hd1 hd2 =>
            (jump_own hc hjr (hkind i r hr).1 (h.valid i r hr) he' hd1).2 hd2
        by_cases hij : i = j
        · subst hij
          cases hr.symm.trans hj
          exact hsame hw hfw
        · have hwl : (b.piece x P u j w).last = (b.piece x P u j w).first + 1 := by
            obtain ⟨_, _, -, -, hl, -⟩ := jump_read hc hw (hkind j w hj).1 (h.valid j w hj)
            exact hl
          rcases hsep i r j w hr hj hij hnr (by rintro t rfl; cases hw) with a | a | ⟨a1, -, a3, -⟩
          · exact hfar (Or.inr (by omega))
          · exact hfar (Or.inl (by omega))
          · exact hsame a1 (a3.trans hfw)
  · intro s hs s' hs' hne
    obtain ⟨e, -, he, -, -, hd, -⟩ := hkid s hs
    obtain ⟨e', -, he', -, -, hd', -⟩ := hkid s' hs'
    rw [hd, hd']
    exact (at_disj hc fun hh => hne (h.inj hs hs' hh)).mono (child_at hc he) (child_at hc he')

/-- Piece 4 of the first outline as a closed proposition (`P873.Gap4` refers to this name). -/
def Gap4 : Prop :=
  ∀ (x : PalmSample) (P : ℝ) (u : Seeds) (n : S12.Address) (b : Block) (K : Finset ℕ)
    (pos : ℕ → ℕ) (T : ℕ), 0 < palmBlue x → StepChart x P u n b K pos T → ChartAt x P u n b K

theorem Gap4_of : Gap4 := fun _ _ _ _ _ _ _ _ _ h => chart_of_steps h

end CriticalFK.P872
