import CriticalFK.P1404Core

/-! P1404: what the exploration of a chart reads lies outside of the retained disks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- An admissible chart without a dead sweep. -/
structure Alive (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop extends Adm x P q m where
  live : ∀ i r, q[i]? = some r → r.isSweep = true →
    ∃ e ∈ (readMosaicPiece x P q m i r).events, 0 < e.child.filling.1

/-- The retained disk `D` of the request `i`: the survivor of a terminal or the child of one step of a sweep. -/
def Kept (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ)
    (D : EmbeddedDisk (ST1.representative x.2.1.1.1)) : Prop :=
  P1118.Fit D ∧ ∃ r, q[i]? = some r ∧
    ((∃ a t z, r = .terminal a t ∧ mosaicState x a (readMosaicPiece x P q m i r).first = some z ∧ range D.dart = range z.disk.dart) ∨
     ∃ a t u l e, r = .sweep a t u ∧ (readMosaicPiece x P q m i r).first ≤ l ∧ l < (readMosaicPiece x P q m i r).last ∧
      (mosaicTrace x a)[l]? = some e ∧ D = e.child)

/-- The step `l` of the caller `a` is needed by the request `i`: it lies before the end of a piece of `a`, or it bears a
child with the request `i`. -/
def Needs (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (l i : ℕ) (r : MosaicRequest) : Prop :=
  q[i]? = some r ∧ Plain r ∧ ((r.address = a ∧ l < (readMosaicPiece x P q m i r).last) ∨
    ∃ s, Under (child a s) r.address ∧ ∃ e, (mosaicTrace x a)[l]? = some e ∧ nameDarts x (child a s) = range e.child.dart)

theorem clash (A : Alive x P q m) {i i' r} (hi : q[i]? = some r) (hr : Plain r) (hne : i ≠ i')
    {D} (hD : Kept x P q m i' D) (hS : St x r.address (readMosaicPiece x P q m i r).first ⊆ range D.dart) : False := by
  obtain ⟨d, hd, hd'⟩ := core A.toAdm hi hr (A.live i r hi)
  have hdD := hS hd'
  obtain ⟨hf, r', hi', h⟩ := hD
  have ho : range D.dart ⊆ (readMosaicPiece x P q m i' r').ownedDarts ∧ D.cell ⊆ (readMosaicPiece x P q m i' r').cell ∨
      range D.dart ⊆ (readMosaicPiece x P q m i' r').ownedDarts ∧ ∃ z : PeelState _, Exact z.disk ∧
        range D.dart = range z.disk.dart ∧ z.disk.cell ⊆ (readMosaicPiece x P q m i' r').cell := by
    rcases h with ⟨a, t, z, rfl, hz, hz'⟩ | ⟨a, t, u, l, e, rfl, h1, h2, he, rfl⟩
    · obtain ⟨c, hc⟩ := caller_of (A.valid i' _ hi') (by rintro ⟨_, _, h⟩; cases h)
      have ha : (readMosaicPiece x P q m i' (.terminal a t)).after = some z := hz
      refine Or.inr ⟨?_, z, (state_anti hc (Nat.zero_le _) (P874.requestState_zero hc) hz).1, hz', ?_⟩
      · unfold MosaicPiece.ownedDarts; rw [request_eq]; simp only [ha]; exact hz'.le
      · unfold MosaicPiece.cell; rw [request_eq]; simp only [ha]; exact subset_rfl
    · obtain ⟨c, hc⟩ := caller_of (A.valid i' _ hi') (by rintro ⟨_, _, h⟩; cases h)
      obtain ⟨z, hz, -⟩ := step_data hc he
      refine Or.inl ⟨?_, subset_union_left.trans (sweep_covers hc P q m i' t u h1 h2 he hz)⟩
      intro d hd
      unfold MosaicPiece.ownedDarts
      rw [request_eq]
      refine ⟨e, ?_, hd⟩
      refine List.mem_of_getElem? (i := l - (readMosaicPiece x P q m i' (.sweep a t u)).first) ?_
      change (((mosaicTrace x a).drop (readMosaicPiece x P q m i' (.sweep a t u)).first).take
        ((readMosaicPiece x P q m i' (.sweep a t u)).last - (readMosaicPiece x P q m i' (.sweep a t u)).first))[_]? = _
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1]
      exact he
  have hap := A.apart i r i' r' hi hi' hne
  rcases hd with hd | ⟨t, ht, rfl⟩
  · rcases ho with ho | ho <;> exact disjoint_left.mp hap.1 hd (ho.1 hdD)
  · refine hap.2 t ⟨ht, ?_⟩
    rcases ho with ho | ⟨-, z, hx, hz, ho⟩
    · exact (hf.exact.good.range_subset hdD).trans ho.2
    · have h2 : Sum.inl t ∈ range z.disk.dart := hz ▸ hdD
      exact (hx.good.range_subset h2).trans ho

theorem under_ne {a b : S12.Address} {s : ℕ} (h : Under (child a s) b) : a ≠ b := by
  rintro rfl
  have := h.length.1
  rw [child_length] at this
  omega

theorem split_under {a b : S12.Address} (h : Under a b) : a = b ∨ ∃ s, Under (child a s) b := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
  · exact .inl h
  · exact .inr ⟨s, hw⟩

/-- The darts of a retained disk lie in its caller. -/
theorem Kept.sub (A : Alive x P q m) {i D} (hD : Kept x P q m i D) : ∃ r, q[i]? = some r ∧ Plain r ∧
    range D.dart ⊆ nameDarts x r.address := by
  obtain ⟨-, r, hi, h⟩ := hD
  have hp : Plain r := by
    rcases h with ⟨a, t, z, rfl, -⟩ | ⟨a, t, u, l, e, rfl, -⟩ <;>
      exact ⟨(by rintro ⟨_, _, h⟩; cases h), (fun _ h => by cases h)⟩
  obtain ⟨c, hc⟩ := caller_of (A.valid i _ hi) hp.1
  refine ⟨r, hi, hp, ?_⟩
  rcases h with ⟨a, t, z, rfl, hz, hz'⟩ | ⟨a, t, u, l, e, rfl, h1, h2, he, rfl⟩
  · exact fun d hd => st_sub hc _ ⟨z, hz, hz' ▸ hd⟩
  · exact (child_at hc he).trans ((at_sub l).trans (st_sub hc l))

/-- A retained disk which meets a caller strictly below its own caller contains it. -/
theorem engulf {i D r} (hD : Kept x P q m i D) (hi : q[i]? = some r) {a : S12.Address} {s : ℕ}
    (hu : Under (child r.address s) a) {c} (hc : mosaicCaller x a = some c) {d} (hd : d ∈ range D.dart)
    (hd' : d ∈ nameDarts x a) : nameDarts x a ⊆ range D.dart := by
  obtain ⟨c', hc', hsub⟩ := under_some hu hc
  obtain ⟨l, e, he, -, hn, hat⟩ := child_darts hc'
  rw [hn] at hsub
  obtain ⟨-, r', hi', h⟩ := hD
  obtain rfl := Option.some.inj (hi.symm.trans hi')
  obtain ⟨c0, hc0⟩ := P1118.caller_of_trace he
  rcases h with ⟨b, t, z, rfl, hz, hz'⟩ | ⟨b, t, u, l', e', rfl, h1, h2, he', rfl⟩
  · have hT : (readMosaicPiece x P q m i (.terminal b t)).first ≤ l := by
      by_contra h
      exact disjoint_left.mp (at_st hc0 (not_le.mp h)) (hat (hsub hd')) ⟨z, hz, hz' ▸ hd⟩
    rw [hz']
    intro w hw
    obtain ⟨y, hy, hwy⟩ := state_sub hc0 hT (by rw [show mosaicState x (MosaicRequest.terminal b t).address _ = _ from hz]; rfl)
      (at_sub l (hat (hsub hw)))
    rwa [Option.some.inj (hz.symm.trans hy)]
  · have hl : l' = l := by
      by_contra h
      exact disjoint_left.mp (at_disj hc0 h) (child_at hc0 he' hd) (hat (hsub hd'))
    subst hl
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact hsub

theorem Needs.occurs {a l i r} (h : Needs x P q m a l i r) : Under a r.address ∧ Occurs q a := by
  have hu : Under a r.address := by
    rcases h.2.2 with ⟨h, -⟩ | ⟨s, h, -⟩
    · exact h ▸ .refl
    · exact Relation.ReflTransGen.head ⟨s, rfl⟩ h
  exact ⟨hu, r, List.mem_of_getElem? h.1, h.2.1.1, hu⟩

/-- The caller of a needed step contains what the request takes. -/
theorem Needs.core_sub (A : Alive x P q m) {a l i r} (h : Needs x P q m a l i r) :
    ∃ c, mosaicCaller x a = some c ∧ St x r.address (readMosaicPiece x P q m i r).first ⊆ nameDarts x a := by
  obtain ⟨c', hc'⟩ := caller_of (A.valid i r h.1) h.2.1.1
  obtain ⟨c, hc, hsub⟩ := under_some h.occurs.1 hc'
  exact ⟨c, hc, (st_sub hc' _).trans hsub⟩

/-- Nothing after the stop of a caller is needed. -/
theorem stop_clash (A : Alive x P q m) {a l' i r} (hN : Needs x P q m a l' i r) {i' D} (hD : Kept x P q m i' D)
    {t z} (hi' : q[i']? = some (.terminal a t)) (hz : mosaicState x a (readMosaicPiece x P q m i' (.terminal a t)).first = some z)
    (hz' : range D.dart = range z.disk.dart) (hT : (readMosaicPiece x P q m i' (.terminal a t)).first ≤ l') : False := by
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  have hlast : (readMosaicPiece x P q m i' (.terminal a t)).last = (readMosaicPiece x P q m i' (.terminal a t)).first := rfl
  obtain ⟨g1, g2, ⟨g3, g4⟩ | ⟨s, g3, e2, g4, g5⟩⟩ := hN
  · have hne : i ≠ i' := by
      rintro rfl
      obtain rfl := Option.some.inj (g1.symm.trans hi')
      omega
    have hs := A.separate i r i' _ g1 hi' hne
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    cases r with
    | fresh a => exact absurd rfl (g2.2 a)
    | central u v => exact absurd ⟨u, v, rfl⟩ g2.1
    | terminal a t => exact hs g3
    | _ => have := hs g3; omega
  · have hne : i ≠ i' := by
      rintro rfl
      obtain rfl := Option.some.inj (g1.symm.trans hi')
      exact under_ne g3 rfl
    obtain ⟨c2, hc2⟩ := caller_of (A.valid i r g1) g2.1
    refine clash A g1 g2 hne hD ((st_sub hc2 _).trans ((under_some g3 hc2).choose_spec.2.trans ?_))
    rw [g5]
    refine (child_at hc g4).trans ((at_sub l').trans fun w hw => ?_)
    obtain ⟨y, hy, hwy⟩ := state_sub hc hT (by rw [hz]; rfl) hw
    rw [hz']
    rwa [Option.some.inj (hz.symm.trans hy)]

/-- A retained disk of a caller above a needed one has no dart in common with it. -/
theorem above_clash (A : Alive x P q m) {a l' i r} (hN : Needs x P q m a l' i r) {i' D r'} (hD : Kept x P q m i' D)
    (hi' : q[i']? = some r') {s : ℕ} (hs : Under (child r'.address s) a) : Disjoint (range D.dart) (nameDarts x a) := by
  refine disjoint_left.2 fun d h1 h2 => ?_
  obtain ⟨c, hc, hcore⟩ := hN.core_sub A
  refine clash A hN.1 hN.2.1 ?_ hD (hcore.trans (engulf hD hi' hs hc h1 h2))
  rintro rfl
  obtain rfl := Option.some.inj (hN.1.symm.trans hi')
  have h1 := hN.occurs.1.length.1
  have h2 := hs.length.1
  rw [child_length] at h2
  omega

end CriticalFK.P1404
