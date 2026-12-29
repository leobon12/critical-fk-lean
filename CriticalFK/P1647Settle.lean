import CriticalFK.P1647Anchor
import CriticalFK.P1514Late

/-! P1647: the order of the listed steps settles, and a named child above a piece which works is cut off at a designated jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1374 P1160 P1153
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

theorem typ_of (Z : Setting p ω h m) : Typ p ω m h := ⟨Z.ready.base, Z.ready.conv.good, Z.ready.quiet, Z.legal⟩

/-- Number of a listed step at the sample `j`. -/
abbrev vl (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (u : Lab) (j : ℕ) : ℕ :=
  P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u

theorem order (T : Typ p ω m h) (hn : Named (mosaicRequests h) n) {u w : Lab} (hu : IsLab (mosaicRequests h) n u) (hw : IsLab (mosaicRequests h) n w) :
    (∀ᶠ j in atTop, vl p ω h m n u j < vl p ω h m n w j) ∨ (∀ᶠ j in atTop, vl p ω h m n u j = vl p ω h m n w j) ∨
      ∀ᶠ j in atTop, vl p ω h m n w j < vl p ω h m n u j := by
  obtain ⟨a, v, hv, hf⟩ := node_of T hn
  obtain ⟨f, s, E⟩ := lab_ends T hv hf hu
  obtain ⟨f', s', E'⟩ := lab_ends T hv hf hw
  rcases end_order T.base hv E.isEnd E'.isEnd with h1 | h1
  · rcases end_order T.base hv E'.isEnd E.isEnd with h2 | h2
    · refine .inr (.inl ?_)
      filter_upwards [h1, h2, E.eq, E'.eq] with j a b c d
      rw [vl, vl, c, d]; omega
    · refine .inl ?_
      filter_upwards [h2, E.eq, E'.eq] with j b c d
      rwa [vl, vl, c, d]
  · refine .inr (.inr ?_)
    filter_upwards [h1, E.eq, E'.eq] with j b c d
    rwa [vl, vl, c, d]

/-- Two ends with the same numbers infinitely often have the same time. -/
theorem same_time (g : Base p ω) {a v} (hv : (p.limit ω).tree a = .inr v) {f f' : ℕ → ℕ} {s s' : ℝ≥0} (h1 : P1374.End p ω a v f s)
    (h2 : P1374.End p ω a v f' s') (h : ∀ᶠ j in atTop, f j = f' j) : s = s' := by
  rcases lt_trichotomy s s' with h3 | h3 | h3
  · obtain ⟨j, h4, h5⟩ := (h.and (lt_end g hv h1 h2 h3)).exists; omega
  · exact h3
  · obtain ⟨j, h4, h5⟩ := (h.and (lt_end g hv h2 h1 h3)).exists; omega

/-- No large jump comes one step after a large jump. -/
theorem jump_ne (T : Typ p ω m h) {s : ℕ} (hs : Occurs (mosaicRequests h) (P873.child n s)) {u : Lab} (hu : IsLab (mosaicRequests h) n u)
    (hj : (∃ i r, u = .first i ∧ (mosaicRequests h)[i]? = some r ∧ r.isJump = true) ∨ ∃ s', u = .birth s') :
    ¬ ∀ᶠ j in atTop, vl p ω h m n u j = vl p ω h m n (.after s) j := by
  intro h
  obtain ⟨a, v, hv, hf⟩ := node_of T (named_parent hs)
  obtain ⟨f, s', E⟩ := lab_ends T hv hf hu
  obtain ⟨I, τ, E1, E2⟩ := birth_ends T hv hf hs
  obtain ⟨-, k1⟩ := E.jump hj
  obtain ⟨-, k2⟩ := E1.jump (.inr ⟨s, rfl⟩)
  have h1 : ∀ᶠ j in atTop, f j = I j + 1 := by
    filter_upwards [h, E.eq, E2.eq] with j a b c
    rw [← b, ← c]; exact a
  obtain rfl := same_time T.base hv E.isEnd E2.isEnd h1
  obtain ⟨j, h2, h3⟩ := (h1.and (k1.same T.base hv k2)).exists
  omega

section finite
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests}

/-- No sweep and no terminal takes a step at which a disk with a working piece is cut off. -/
theorem no_cover (A : Adm x P q m) (S : Sit x P q m) {a : S12.Address} {b i : ℕ} {r} (h : Covers x P m q i r a (birthStep x a b)) {j : ℕ} {s : MosaicRequest}
    (hj : q[j]? = some s) (hs : ¬ IsCentral s) (hf : ∀ a, s ≠ .fresh a) (hu : Under (P873.child a b) s.address) : False := by
  obtain ⟨c, hc⟩ := S.caller (named_of_occurs (occurs_of hj hs))
  obtain ⟨e, d, hd, he, k1, k2⟩ := below_birth hu hc
  have hij : i ≠ j := by
    rintro rfl
    obtain rfl := Option.some.inj (h.1.symm.trans hj)
    have h1 := hu.length.1
    rw [P873.child_length, h.address] at h1; omega
  obtain ⟨a1, a2⟩ := A.apart i r j s h.1 hj hij
  have hsw := swallow hd (S.valid i r h.1) h
  rcases witness S hj hs hf with ⟨d', h1, h2⟩ | ⟨t, h1, h2⟩
  · exact Set.disjoint_left.mp a1 (hsw.1 e he (k1 h2)) h1
  · exact a2 t ⟨hsw.2 t (k2 (k1 h2)), h1⟩

/-- What begins right after the birth of a child. -/
theorem after_birth (A : Adm x P q m) (S : Sit x P q m) {s j : ℕ} {r0 : MosaicRequest} (hj : q[j]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a)
    (hu : Under (P873.child n s) r0.address) : ∃ u, IsLab q n u ∧ P1514.val x P m q n u = P1514.val x P m q n (.after s) ∧
      (((∃ i r, u = .first i ∧ q[i]? = some r ∧ r.isJump = true) ∨ ∃ s', u = .birth s') ∨
        ∃ i r, u = .first i ∧ q[i]? = some r ∧ r.address = n ∧ ((∃ t v, r = .sweep n t v) ∨ ∃ t, r = .terminal n t)) := by
  have ho : Occurs q (P873.child n s) := (occurs_of hj h0).up hu
  have hn := named_parent ho
  obtain ⟨c, hc⟩ := S.caller hn
  obtain ⟨l, e, t, h1, he, ht, h2, h3⟩ := S.flag n hn (.after s) ho
  rcases who A S (births_of S A.unique) hn (child_at hc he ht) with ⟨i, r, h⟩ | ⟨s', hs', hb, -⟩ | ⟨a, s', i, r, hs', hu', h⟩ | ⟨i, r, hi, ha, hjmp, hl, -⟩
  · have h' := (Covers.next h1 h2).1 h
    have hw := h.works
    refine ⟨.first i, ⟨r, hw⟩, ?_, .inr ⟨i, r, rfl, h.1, h.address, ?_⟩⟩
    · by_contra hne
      have h4 : firstAt x P m q i ≤ birthStep x n s + 1 := by rcases h'.2 with ⟨-, k, -⟩ | ⟨-, k⟩ <;> exact k
      have h5 : firstAt x P m q i ≤ birthStep x n s := by
        have : firstAt x P m q i ≠ birthStep x n s + 1 := hne
        omega
      refine no_cover A S (a := n) (b := s) (i := i) (r := r) ⟨h.1, ?_⟩ hj h0 hf hu
      rcases h'.2 with ⟨k, -, k2⟩ | ⟨k, -⟩
      · refine .inl ⟨k, h5, ?_⟩
        have : birthStep x n s + 1 < lastAt x P m q i := k2
        omega
      · exact .inr ⟨k, h5⟩
    · rcases h.2 with ⟨k, -⟩ | ⟨k, -⟩
      · exact .inl k
      · exact .inr k
  · exact ⟨.birth s', hs', h3 s' hs' hb, .inl (.inr ⟨s', rfl⟩)⟩
  · exact (no_cover A S h hj h0 hf (hu'.trans (.head ⟨s, rfl⟩ hu))).elim
  · refine ⟨.first i, ⟨r, hi, ha, .inr (.inl hjmp)⟩, ?_, .inl (.inl ⟨i, r, rfl, hi, hjmp⟩)⟩
    have h4 : P1514.val x P m q n (.first i) = l := hl
    by_contra hne
    have := h2 (.first i) ⟨r, hi, ha, .inr (.inl hjmp)⟩ (by omega)
    omega

theorem birth_full {s : ℕ} {d} (h : mosaicCaller x (P873.child n s) = some d) : ∃ c e, mosaicCaller x n = some c ∧
    (mosaicTrace x n)[birthStep x n s]? = some e ∧ d = detachedCaller x.2.1 c e := by
  rw [P873.mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have ht : callerTrace x.2.1 c = mosaicTrace x n := by rw [mosaicTrace, hc]; rfl
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, κ, r⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  rw [ht] at h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hj' : (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some j := hj
  exact ⟨c, e, hc, by simpa [birthStep, h0, hj'] using he, rfl⟩
end finite

/-- **A named child above a working piece is cut off at a designated jump.** -/
theorem birth_request (T : Typ p ω m h) (hA : eventuallyAdmissible p ω h m) {s j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0)
    (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address) :
    ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧
      ∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i = some (birthStep (p.finite j ω) n s) := by
  have ho : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  have hn := named_parent ho
  have fin : ∀ᶠ j in atTop, ∀ u ∈ {u | IsLab (mosaicRequests h) n u}, vl p ω h m n u j = vl p ω h m n (.after s) j →
      ∀ᶠ j in atTop, vl p ω h m n u j = vl p ω h m n (.after s) j := by
    refine (lab_finite _ n).eventually_all.2 fun u hu => ?_
    rcases order T hn hu (w := .after s) ho with k | k | k
    · exact k.mono fun j a b => by omega
    · exact .of_forall fun _ _ => k
    · exact k.mono fun j a b => by omega
  obtain ⟨j, k1, k2, k3⟩ := (fin.and ((sit_ev T).and hA)).exists
  obtain ⟨u, k4, k5, k6⟩ := after_birth (adm_of k3) k2 hj h0 hf hu
  have k7 := k1 u k4 k5
  rcases k6 with k6 | ⟨i, r, rfl, hi, ha, hk⟩
  · exact (jump_ne T ho k4 k6 k7).elim
  have hv := T.legal.at hi
  obtain ⟨t, h1, h2⟩ : ∃ t, (∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) ∧
      ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s + 1 := by
    rcases hk with ⟨t, v, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨t, hv.mono fun j hj => hj.2.2.2.1, k7.mono fun j hj => ?_⟩
      rw [vl, P1514.val, firstAt_eq hi] at hj; exact hj
    · refine ⟨t, hv.mono fun j hj => hj.2.2.2.1, k7.mono fun j hj => ?_⟩
      rw [vl, P1514.val, firstAt_eq hi] at hj; exact hj
  cases t with
  | start => obtain ⟨j, hj⟩ := h2.exists; simp [requestStep] at hj
  | stop => obtain ⟨j, hj⟩ := h1.exists; exact (hj.2.1 rfl).elim
  | mark lo hi k =>
    exfalso
    obtain ⟨j, ⟨a1, a2, -⟩, -⟩ := h1.exists
    obtain ⟨a, v, hv, hf⟩ := node_of T hn
    obtain ⟨I, τ, E1, E2⟩ := birth_ends T hv hf ho
    have g0 := (T.quiet lo hi k a2 a v hv).1
    have e : ∀ j, stp p ω h m n (.mark lo hi k) j = ⌊F05.peelingTime (p.scale j) * ((mosaicTime m (.mark lo hi k)).toNNReal : ℝ)⌋₊ := fun j => by
      have h0 : 0 ≤ mosaicTime m (.mark lo hi k) := a1.trans (by obtain ⟨j, ⟨-, -, b, -⟩, -⟩ := h1.exists; exact b.le)
      rw [Real.coe_toNNReal _ h0]; rfl
    have hE : P1374.End p ω a v (stp p ω h m n (.mark lo hi k)) (mosaicTime m (.mark lo hi k)).toNNReal := .inl ⟨g0, e⟩
    have := same_time T.base hv hE E2.isEnd (by
      filter_upwards [h2, E2.eq] with j b c
      rw [b, ← c]; rfl)
    exact (E1.jump (.inr ⟨s, rfl⟩)).1 (this ▸ g0)
  | beforeJump i' =>
    exfalso
    have hd : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i').isSome := h1.mono fun j hj => hj.2.2 i' (.inl rfl)
    obtain ⟨r', hr', ha', hj'⟩ := designated_request hd.exists.choose_spec
    refine jump_ne T ho (u := .first i') ⟨r', hr', ha', .inr (.inl hj')⟩ (.inl ⟨i', r', rfl, hr', hj'⟩) ?_
    filter_upwards [h2, T.legal.at hr'] with j b c
    have d := (jump_first hj' hr' c).1
    rw [ha'] at d
    rw [vl, P1514.val, firstAt_eq hr']
    have b' : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first = birthStep (p.finite j ω) n s + 1 := by
      simpa [stp, requestStep, d] using b
    exact b'
  | afterJump i' =>
    have hd : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i').isSome := h1.mono fun j hj => hj.2.2 i' (.inr rfl)
    obtain ⟨r', hr', ha', hj'⟩ := designated_request hd.exists.choose_spec
    refine ⟨i', r', hr', ha', hj', ?_⟩
    filter_upwards [h2, hd] with j b c
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 c
    have b' : k + 1 = birthStep (p.finite j ω) n s + 1 := by simpa [stp, requestStep, hk] using b
    rw [hk, Nat.succ.inj b']

end CriticalFK.P1647
