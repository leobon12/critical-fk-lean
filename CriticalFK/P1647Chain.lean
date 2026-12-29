import CriticalFK.P1647Settle

/-! P1647: the labels created by a sweep, seen from every caller on which a piece works: anchored at arcs, or no common label. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514
open P873 (IsCentral)

section finite
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {n n' : S12.Address}

/-- The labels on the side `s0` which are new at the time `u`, compared with the time `t`. -/
def newLabels (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t u : MosaicTime) (s0 : F14.Side) : List (ℕ × ℕ) :=
  match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
  | some z, some w => (sideLabels w.frame s0).filter fun a => a.1 ∉ z.disk.boundary
  | _, _ => []

theorem newLabels_eq {h : ℕ} {t u : MosaicTime} {s0 : F14.Side} {z w} (hz : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z)
    (hw : mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w) :
    newLabels x P h m n t u s0 = (sideLabels w.frame s0).filter fun a => a.1 ∉ z.disk.boundary := by
  unfold newLabels; rw [hz, hw]

/-- Old labels stay on the boundary along a line of children. -/
theorem old_under {E : List ℕ} {b a : S12.Address} (hu : Under b a) {c d : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x b = some c)
    (hd : mosaicCaller x a = some d) (h : OldBoundary E c.disk) : OldBoundary E d.disk := by
  induction hu generalizing d with
  | refl => cases hc.symm.trans hd; exact h
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    obtain ⟨c', e, h1, h2, rfl⟩ := birth_full hd
    obtain ⟨z, hz, hpe, -⟩ := step_data h1 h2
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    rw [P505.detachedCaller_disk]
    exact oldBoundary_sub (old_state h1 (Nat.zero_le _) (P874.requestState_zero h1) hz (ih h1)) hf he

theorem mem_name {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x n = some c) {l : ℕ} {w} (hw : mosaicState x n l = some w)
    {v : ℕ} (hv : v ∈ w.disk.boundary) : ∃ d ∈ P873.nameDarts x n, sideNumber d = v := by
  obtain ⟨d, hd, h⟩ := slot_of hv
  exact ⟨d, st_sub hc l ⟨w, hw, hd⟩, h⟩

/-- A slot at the time `l'` of a caller above `n`, or earlier at `n` itself, which is still in the disk of `n` at the time `r`, was on the boundary at the time `l`. -/
theorem none_above (S : Sit x P q m) (hn' : Named q n') {l' l r v : ℕ} {c z w y} (hc : mosaicCaller x n = some c) (hz : mosaicState x n l = some z)
    (hw : mosaicState x n r = some w) (hlr : l ≤ r) (hy : mosaicState x n' l' = some y) (h : (n' = n ∧ l' ≤ l) ∨ ∃ s, Under (P873.child n' s) n)
    (h1 : v ∈ w.disk.boundary) (h2 : v ∈ y.disk.boundary) : v ∈ z.disk.boundary := by
  have h0 : 0 < (mosaicTrace x n').length := by
    obtain ⟨l, e, t, -, he, -⟩ := S.flag n' hn' .zero trivial
    exact List.length_pos_of_mem (List.mem_of_getElem? he)
  have inj : ∀ {l'' y'} {c' : FanCaller (ST1.representative x.2.1.1.1)}, mosaicCaller x n' = some c' → mosaicState x n' l'' = some y' →
      OldBoundary y'.disk.boundary y'.disk := fun hc' hy' => by
    exact oldBoundary_of_subset (valid_state hc' h0 hy').1 fun t ht => ht
  obtain ⟨d, hd, hdv⟩ := slot_of h1
  have hdz := (state_anti hc hlr hz hw).2 hd
  rcases h with ⟨rfl, h3⟩ | ⟨s, hu⟩
  · exact old_mem (old_state hc h3 hy hz (inj hc hy)) h2 ⟨d, hdz, hdv⟩
  · obtain ⟨c', hc'⟩ := S.caller hn'
    obtain ⟨e, c'', hc'', he, k1, k2⟩ := below_birth hu hc
    have hdn := k1 (st_sub hc _ ⟨z, hz, hdz⟩)
    rcases lt_or_ge (birthStep x n' s) l' with h3 | h3
    · obtain ⟨d', hd', hdv'⟩ := slot_of h2
      obtain rfl := P656.sideNumber_injective (hdv.trans hdv'.symm)
      exact (Set.disjoint_left.mp (at_st hc' h3) (k2 hdn) ⟨y, hy, hd'⟩).elim
    · obtain ⟨d0, hd0, -⟩ := under_some hu hc
      obtain ⟨c1, e1, h4, h5, rfl⟩ := birth_full hd0
      obtain ⟨z1, hz1, hpe, -⟩ := step_data h4 h5
      obtain ⟨f, hf, hfe⟩ := (P659.event_sub hpe).1
      have h6 := oldBoundary_sub (old_state h4 h3 hy hz1 (inj h4 hy)) hf hfe
      have h7 := old_under hu hd0 hc (by rw [P505.detachedCaller_disk]; exact h6)
      exact old_mem (old_state hc (Nat.zero_le _) (P874.requestState_zero hc) hz h7) h2 ⟨d, hdz, hdv⟩
end finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- What is used of a sample and a choice of marks. -/
structure Env (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  set : Setting p ω h m
  adm : eventuallyAdmissible p ω h m
  tops : ∀ n t u s, IsCut h n t → IsCut h n u → Fixed fun j => OldTop (p.finite j ω) (p.scale j) h m n t u s

theorem trace_pos (E : Env p ω h m) (hn : Named (mosaicRequests h) n) : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧
    0 < (mosaicTrace (p.finite j ω) n).length := by
  filter_upwards [sit_ev (typ_of E.set)] with j S
  obtain ⟨c, hc⟩ := S.caller hn
  obtain ⟨l, e, t, -, he, -⟩ := S.flag n hn .zero trivial
  exact ⟨c, hc, List.length_pos_of_mem (List.mem_of_getElem? he)⟩

/-- **From an anchor to the rim of a named child** which is born later. -/
theorem Anch.kid (E : Env p ω h m) {S : ℕ → List (ℕ × ℕ)} {t : MosaicTime} (A : Anch p ω h m S n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s) :
    RimOK p ω h m S (P873.child n s) := by
  have T := typ_of E.set
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T E.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ OfKind true s) := by
    filter_upwards [hb, trace_pos E (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨z, e, ⟨⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩, h5⟩
  have hl : Live p ω h m n (.beforeJump i) := by
    filter_upwards [born] with j ⟨z, e, ⟨⟨h1, h2⟩, c, h3, _⟩, _⟩
    exact ⟨c, z, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  have hc : IsCut h n (.beforeJump i) := .before hi ha hjmp
  have B := A.move E.set hc hl (fun s => E.tops n _ _ s A.cut hc) (ho.imp (fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
    fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
  refine B.child E.set hi ha hjmp (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- A line of children from a rim. -/
theorem RimOK.down (E : Env p ω h m) {S : ℕ → List (ℕ × ℕ)} {b : S12.Address} (hu : Under b n') (A : RimOK p ω h m S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : RimOK p ω h m S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hoc : Occurs (mosaicRequests h) (P873.child v s) := (occurs_of hj h0).up hr
    refine ((ih (.head ⟨s, rfl⟩ hr)).anch E.set).kid E hj h0 hf hr ?_
    rcases order (typ_of E.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
    · exact .inl k
    · exact .inr k
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

section source
variable (E : Env p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
include E hi

/-- The states at the two ends of the sweep. -/
theorem sweep_states : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧
    stp p ω h m n t j < stp p ω h m n u j := by
  have hn := named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h))
  filter_upwards [trace_pos E hn, E.set.legal.at hi] with j ⟨c, h1, h2⟩ hv
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv.2.2.1
  exact ⟨c, z, w, h1, h2, hz, hw, hv.2.2.2.2.2.1⟩

/-- **The labels created by the sweep are anchored at its end.** -/
theorem sweep_anch : Anch p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) n u := by
  have C := cls E.set n
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have G := sweep_states E hi
  refine ⟨cu, G.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨c, w, h1, h2, h4⟩, ?_, fun s => ⟨-1, .inr rfl, ?_⟩, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
  · filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    exact ⟨w, h4, (sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).1⟩
  · by_cases hs : s = s0
    · subst hs
      refine .one (Seen.low (s := s) ct cu) (seen_len cu s) (seen_len cu s) ?_
      filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
      rw [AtS.iff h4, (sweep_side h1 h2 h5.le h3 h4 s (newLabels_eq h3 h4)).2.1]
      simp only [true_and]; rfl
    · refine .none ?_
      filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
      rw [AtS.iff h4, (sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).2.1]
      exact fun h => hs h.1
  · obtain ⟨a, ha⟩ := E.tops n t u .left ct cu
    obtain ⟨b, hb⟩ := E.tops n t u .right ct cu
    have key : ∀ᶠ j in atTop, ∃ w, mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧
        ∀ d, Has (newLabels (p.finite j ω) (p.scale j) h m n t u s0) w.frame.active d ↔ d = 0 ∧ ¬ (a ∨ b) := by
      filter_upwards [G, ha, hb] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ ha hb
      refine ⟨w, h4, fun d => ?_⟩
      rw [(sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).2.2.1, ← ha, ← hb]
      refine and_congr_right fun _ => not_congr ⟨fun hm => ?_, ?_⟩
      · obtain ⟨s, hs⟩ := top_old h1 h2 h5 h3 h4 hm
        cases s with
        | left => exact .inl ⟨z, w, h3, h4, hs⟩
        | right => exact .inr ⟨z, w, h3, h4, hs⟩
      · have : ∀ s, OldTop (p.finite j ω) (p.scale j) h m n t u s → w.frame.active ∈ z.disk.boundary := by
          rintro s ⟨z', w', k1, k2, k3⟩
          cases h3.symm.trans k1; cases h4.symm.trans k2
          exact (mem_boundary (valid_state h1 h2 h3)).2 (.inr (.inr ⟨s, _, k3⟩))
        rintro (h | h) <;> exact this _ h
    by_cases h0 : a ∨ b
    · refine .none ?_
      filter_upwards [key] with j ⟨w, h4, h5⟩ d b' h6
      rw [AtS.iff h4, h5] at h6
      exact h6.1.2 h0
    · refine .one (C.const 0) (C.const 1) hy ?_
      filter_upwards [key] with j ⟨w, h4, h5⟩ d b'
      rw [AtS.iff h4, h5]
      constructor
      · rintro ⟨⟨rfl, -⟩, rfl⟩; exact ⟨le_rfl, one_pos, by ring⟩
      · rintro ⟨h6, h7, h8⟩
        obtain rfl : d = 0 := by omega
        exact ⟨⟨rfl, h0⟩, by rw [h8]; ring⟩
  · refine .none ?_
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ d b
    rw [AtS.iff h4]
    exact fun h => (sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)).2.2.2 d h.1

/-- No label of the sweep is on the boundary of `n'` at the time `t'`. -/
def Apart (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n' : S12.Address) (t' : MosaicTime) : Prop :=
  ∀ᶠ j in atTop, ∀ y, mosaicState (p.finite j ω) n' (stp p ω h m n' t' j) = some y → ∀ v ∈ Lb (S j), v ∉ y.disk.boundary

/-- **What a working piece sees of the labels of the sweep**: nothing, or arcs on the rim of its caller (then it is a later caller), or
arcs at its first state. -/
theorem seen_by {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (h0 : ¬ IsCentral r') (hf : ∀ a, r' ≠ .fresh a) {t' : MosaicTime}
    (hw : Works (mosaicRequests h) r'.address i' r')
    (ht' : ∀ᶠ j in atTop, stp p ω h m r'.address t' j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first)
    (hc' : IsCut h r'.address t') (hl' : Live p ω h m r'.address t') :
    Apart p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address t' ∨
      (Anch p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address t' ∧
        ((∀ᶠ j in atTop, 0 < stp p ω h m r'.address t' j) ∨ RimOK p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address)) := by
  have T := typ_of E.set
  have hnc : ¬ IsCentral (.sweep n t u) := by rintro ⟨_, _, h⟩; cases h
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi hnc)
  have hn' : Named (mosaicRequests h) r'.address := named_of_occurs (occurs_of hi' h0)
  have G := sweep_states E hi
  have w0 : Works (mosaicRequests h) n i0 (.sweep n t u) := ⟨hi, rfl, .inl rfl⟩
  have lab : ∀ j, vl p ω h m n (.last i0) j = stp p ω h m n u j := fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl
  have mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧
      mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j ∧
      ∀ v ∈ Lb (newLabels (p.finite j ω) (p.scale j) h m n t u s0), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    refine ⟨c, z, w, h1, h3, h4, h5, fun v hv => ?_⟩
    rw [newLabels_eq h3 h4] at hv
    obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
    refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
    rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
    · exact .inl h9
    · exact .inr (.inr ⟨s0, k, h9⟩)
  by_cases e1 : r'.address = n
  · rcases order T hn (u := .last i0) (w := .first i') ⟨_, w0⟩ ⟨r', e1 ▸ hw⟩ with k | k | k
    rotate_right
    · refine .inl ?_
      filter_upwards [mem, k, ht', sit_ev T, E.adm] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 S hA y hy v hv hm
      refine (h5 v hv).2 (none_above S hn' h1 h2 h3 h4.le hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [lab, vl, P1514.val, firstAt_eq hi'] at h6
      by_cases hii : i' = i0
      · subst hii
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        exact le_rfl
      · have hs := (adm_of hA).separate i0 _ i' r' hi hi' (Ne.symm hii)
        have hle : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first ≤
            (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').last := by
          have hv := S.valid i' r' hi'
          rcases hw.2.2 with k | k | ⟨t1, k⟩
          · cases r' <;> simp [MosaicRequest.isSweep] at k
            exact hv.2.2.2.2.2.1.le
          · rw [(jump_first k hi' hv).2]; omega
          · cases r' <;> first | (cases k; done) | exact le_rfl
        have h8 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).first = stp p ω h m n t j := rfl
        have h9 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).last = stp p ω h m n u j := rfl
        unfold MosaicPiece.Separate at hs
        rw [request_eq, request_eq] at hs
        cases r' with
        | central a b => exact (h0 ⟨a, b, rfl⟩).elim
        | fresh a => exact (hf a rfl).elim
        | terminal a b => have := hs e1.symm; omega
        | sweep a b c => rcases hs e1.symm with k | k | ⟨k, -⟩; · omega
                         · omega
                         · cases k
        | bridge a b => rcases hs e1.symm with k | k | ⟨k, -⟩; · omega
                        · omega
                        · cases k
        | face a b => rcases hs e1.symm with k | k | ⟨k, -⟩; · omega
                      · omega
                      · cases k
        | chunk a b c d => rcases hs e1.symm with k | k | ⟨k, -⟩; · omega
                           · omega
                           · cases k
    all_goals
      refine .inr ?_
      have ev : ∀ᶠ j in atTop, vl p ω h m n (.first i') j = stp p ω h m r'.address t' j := ht'.mono fun j hj => by
        rw [vl, P1514.val, firstAt_eq hi', hj]
      rw [e1] at ev hc' hl' ⊢
      refine ⟨(sweep_anch E hi s0).move E.set hc' hl' (fun s => E.tops n _ _ s (.sweep_last (List.mem_of_getElem? hi)) hc') ?_, .inl ?_⟩
      · first
        | exact .inl (by filter_upwards [k, ev] with j a b; rwa [lab, b] at a)
        | exact .inr (by filter_upwards [k, ev] with j a b; rwa [lab, b] at a)
      · filter_upwards [k, ev, G] with j a b ⟨_, _, _, _, _, _, _, c⟩
        rw [lab, b] at a; omega
  by_cases e2 : ∃ s, Under (P873.child n s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hi' h0).up hu
    have R : RimOK p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) (P873.child n s) := by
      rcases order T hn (u := .last i0) (w := .birth s) ⟨_, w0⟩ hoc with k | k | k
      · exact (sweep_anch E hi s0).kid E hi' h0 hf hu (.inl (k.mono fun j hj => by rwa [lab] at hj))
      · exact (sweep_anch E hi s0).kid E hi' h0 hf hu (.inr (k.mono fun j hj => by rwa [lab] at hj))
      · refine .none ?_
        filter_upwards [mem, k, trace_pos E (named_of_occurs hoc)] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩
        refine ⟨c', h7, h8, fun d hd hm => ?_⟩
        obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
        rw [← nameDarts_eq h7, k1] at hd
        obtain ⟨d', hd', h9⟩ := slot_of (h5 _ hm).1
        obtain rfl := P656.sideNumber_injective h9
        rw [lab] at h6
        exact Set.disjoint_left.mp (at_st h1 h6) (k2 hd) ⟨w, h3, hd'⟩
    have R' := R.down E hu hi' h0 hf .refl
    refine .inr ⟨(R'.anch E.set).move E.set hc' hl' (fun s => E.tops _ _ _ s .start hc') ?_, .inr R'⟩
    rcases order T hn' (u := .zero) (w := .first i') trivial ⟨r', hw⟩ with k | k | k
    · exact .inl (by filter_upwards [k, ht'] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq hi'] at a)
    · exact .inr (by filter_upwards [k, ht'] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq hi'] at a)
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim
  · refine .inl ?_
    filter_upwards [mem, sit_ev T, E.adm, trace_pos E hn'] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn hn' with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above S hn' h1 h2 h3 h4.le hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'
end source

end CriticalFK.P1647
