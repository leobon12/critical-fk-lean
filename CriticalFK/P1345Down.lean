import CriticalFK.P1345Start

/-! P1345: from a caller to the rim of a child, and down a line of children. The values do not change. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P961 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P872 (step_data)
open P865 (Under Occurs)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)} {B : ℤ}

/-- A label of the rim of a bridge child is older there exactly if it was eligible at the parent. -/
theorem older_child {x : PalmSample} {d : FanCaller (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)}
    {s : F14.Side} {k : ℕ} (hs : e.step = .bridge s k) {v : ℕ} (hv : v ∈ e.child.boundary) :
    Older (detachedCaller x.2.1 d e) v ↔ v ∈ d.eligible := by
  unfold detachedCaller Older
  rw [hs]
  dsimp only
  split_ifs with h
  · refine iff_of_false (fun h1 => by cases h1.1) fun h1 => ?_
    have : v ∈ d.eligible.filter (· ∈ e.child.boundary) := List.mem_filter.2 ⟨h1, by simpa using hv⟩
    rw [h] at this; exact List.not_mem_nil this
  · simp [hv]

/-- **From a caller to the rim of a child.** -/
theorem AnchC.child (H : Ctx p c z δ y) {i : ℕ} {r : MosaicRequest} (hr : (reqs c)[i]? = some r) (hj : r.isJump = true)
    (A : AnchC p c z δ y B S r.address (.beforeJump i))
    (hb : ∀ᶠ j in atTop, ∃ w e, BornAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address n' i w e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j z.1) n').length)
    (hk : (∀ᶠ j in atTop, ∀ w e, jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address i w e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ w e, jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address i w e → ∃ s k, e.step = .bridge s k) :
    RimC p c z δ y B S n' := by
  have Z := H.env.set
  have both : ∀ᶠ j in atTop, ∃ d w e, mosaicCaller (p.finite j z.1) r.address = some d ∧
      jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address i w e ∧
      IsPeelEvent (p.finite j z.1).2.1 w e ∧ mosaicCaller (p.finite j z.1) n' = some (detachedCaller (p.finite j z.1).2.1 d e) ∧
      0 < (mosaicTrace (p.finite j z.1) n').length ∧ OldBoundary (Lb (S j)) w.disk ∧ OldBoundary (Lb (S j)) e.child := by
    filter_upwards [hb, hl, A.old] with j ⟨w, e, h1, d, h2, h3⟩ h4 h5
    obtain ⟨w', hw', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hw'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨d, w, e, h2, h1, hpe, h3, h4, h6, oldBoundary_sub h6 hf he⟩
  have dd : ∀ {x : PalmSample} (d : FanCaller (ST1.representative x.2.1.1.1)) e, (detachedCaller x.2.1 d e).disk = e.child :=
    fun d e => P505.detachedCaller_disk _ _ _
  have hd := born_designated Z.ready hb
  rcases hk with hk | hk
  · refine .none ?_
    filter_upwards [both, hk] with j ⟨d, w, e, h1, h2, h3, h4, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 w e h2
    refine ⟨_, h4, h6, fun a ha hm => ?_⟩
    rw [dd] at ha
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨a, ha, rfl⟩) hm
  · obtain ⟨s, hs⟩ := bridge_side Z hr rfl hj (by
      filter_upwards [both, hk] with j ⟨d, w, e, h1, h2, _⟩ h9
      obtain ⟨s, k, h3⟩ := h9 w e h2
      exact ⟨d, w, e, s, k, h1, h2, h3⟩) hd
    have C := cls Z n'
    have hn' : Here p z.1 n' := both.mono fun j ⟨d, _, _, _, _, _, h, _⟩ => ⟨_, h⟩
    have up : ∀ f, KK p z.1 c.key.requests z.2 r.address f → KK p z.1 c.key.requests z.2 n' f := fun f hf => .up hr rfl hj hf (by
      filter_upwards [hb, hk] with j ⟨w, e, h1⟩ h9
      obtain ⟨s, k, h3⟩ := h9 w e h1.1
      exact ⟨w, e, s, k, h1, h3⟩)
    have rk : ∀ᶠ j in atTop, ∀ w e, jumpAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address i w e →
        ∃ k : ℕ, e.step = .bridge s k ∧ rimLen (p.finite j z.1) n' = k := by
      filter_upwards [both, hs] with j ⟨d, w, e, h1, h2, h3, h4, h6, h7, h8⟩ h9 w' e' h2'
      cases h2.1.symm.trans h2'.1; cases h2.2.symm.trans h2'.2
      obtain ⟨q, hq⟩ := h9 w e h2
      exact ⟨q, hq, by rw [rimLen_eq h4, dd, (step_lengths h2.1 h2.2).1 s q hq]⟩
    have kH := up _ (seen_len (p := p) (ω := z.1) (m := z.2) (.before hr rfl hj) s)
    have kN : KK p z.1 c.key.requests z.2 n' fun j => rimLen (p.finite j z.1) n' := seen_rim Z hn'
    have vH := before_val H hr hj s
    have vN : VOn p c z δ y (fun j => rimLen (p.finite j z.1) n') 2 := by
      refine (bridge_val H hr hj (k := fun j => (rimLen (p.finite j z.1) n').toNat) ?_).congr ?_
      · filter_upwards [both, rk] with j ⟨d, w, e, h1, h2, _⟩ h3
        obtain ⟨k, h4, h5⟩ := h3 w e h2
        exact ⟨w, e, s, h2, by rw [h4, h5, Int.toNat_natCast]⟩
      · filter_upwards [both, rk] with j ⟨d, w, e, h1, h2, _⟩ h3
        obtain ⟨k, h4, h5⟩ := h3 w e h2
        rw [h5, Int.toNat_natCast]
    let u : ℕ → ℤ := fun j => start (sideLen (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.beforeJump i) j) s) (rimLen (p.finite j z.1) n') s
    have ku : KK p z.1 c.key.requests z.2 n' u := by
      cases s with
      | left => exact C.addc kH (-1)
      | right => exact C.sub kH kN
    have vu : VOn p c z δ y u (match s with | .left => 0 | .right => -2) := by
      cases s with
      | left => exact (vH.add (.const (-1))).congr (.of_forall fun j => rfl)
      | right => exact (vH.sub vN).congr (.of_forall fun j => rfl)
    obtain ⟨ρ, hρ, L, hL, hc⟩ := A.cov
    refine ⟨both.mono fun j ⟨d, w, e, h1, h2, h3, h4, h6, h7, h8⟩ => ⟨_, h4, h6, by rw [dd]; exact h8⟩,
      ρ, hρ, fun b => (L b s).map fun a => (fun j => a.1 j + a.2 * u j, a.2 * dir s), ?_, ?_⟩
    · intro b a ha
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨h0, h1, h2, v, h3, h4⟩ := hL b s a ha'
      refine ⟨by dsimp only; rw [h0]; cases s <;> simp [dir], h1.mul (dir_sg s), C.add (up _ h2) (C.sgn ku h1), _, ?_, h4.add (vu.sgn h1)⟩
      convert h3 using 2
      cases s <;> simp only [tw] <;> ring
    · filter_upwards [both, rk, hc] with j ⟨d, w, e, h1, h2, h3, h4, h6, h7, h8⟩ h9 h10 d' h11 q v a hq ha
      cases h4.symm.trans h11
      rw [dd] at hq
      obtain ⟨k, hk, hN⟩ := h9 w e h2
      have h12 := (child_rel h3 hk (S j) q a).1 ⟨q, v, a, rfl, rfl, hq, ha⟩
      obtain ⟨⟨⟨q', v', a', h13, h14, h15, h16⟩, -⟩, -⟩ := h12
      obtain rfl : a' = a := by exact_mod_cast h14
      -- the label on the side is the same one
      obtain rfl : v' = v := by
        have h17 := (child_rel h3 hk [(v', 0)] q 0).2 ⟨⟨⟨q', v', 0, h13, rfl, h15, List.mem_singleton_self _⟩, by omega⟩, by
          have := (List.getElem?_eq_some_iff.1 hq).1
          have h18 := (step_lengths h2.1 h2.2).1 s k hk
          rw [P656.boundary_length] at this; omega⟩
        obtain ⟨q2, v2, a2, h18, h19, h20, h21⟩ := h17
        obtain rfl : q2 = q := by exact_mod_cast h18
        have := List.mem_singleton.1 h21
        cases this
        exact Option.some.inj (h20.symm.trans hq)
      obtain ⟨b, hb, he⟩ := (h10 d w h1 h2.1 v' a' h16).1 s q' h15
      have hm : v' ∈ e.child.boundary := List.mem_of_getElem? hq
      refine ⟨_, List.mem_map.2 ⟨b, ?_, rfl⟩, ?_⟩
      · rw [decide_eq_decide.2 (older_child hk hm)]; exact hb
      · dsimp only
        rw [he, h13]
        simp only [u]
        rw [hN, sideLen_eq h2.1]
        ring

/-- **To the rim of a named child** which is born later. -/
theorem AnchC.kid (H : Ctx p c z δ y) {t : MosaicTime} (A : AnchC p c z δ y B S n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests c.key.requests)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p z.1 c.key.requests z.2 n t j < birthStep (p.finite j z.1) n s) ∨
      ∀ᶠ j in atTop, stp p z.1 c.key.requests z.2 n t j = birthStep (p.finite j z.1) n s) : RimC p c z δ y B S (P873.child n s) := by
  have T := typ_of H.env.set
  have hoc : Occurs (mosaicRequests c.key.requests) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T H.env.adm hj h0 hf hu
  subst ha
  have hb : ∀ᶠ j in atTop, stp p z.1 c.key.requests z.2 r.address (.beforeJump i) j = birthStep (p.finite j z.1) r.address s :=
    hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ w e, BornAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address (P873.child r.address s) i w e ∧
      ((∃ a b, e.step = .face a b) ↔ OfKind true s) := by
    filter_upwards [hb, trace_pos H.env (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨d', e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨w, hw, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨w, e, ⟨⟨by rw [← h1] at hw; exact hw, by rw [← h1] at h3; exact h3⟩, d', h2, hd⟩, h5⟩
  have hl : Live p z.1 c.key.requests z.2 r.address (.beforeJump i) := by
    filter_upwards [born] with j ⟨w, e, ⟨⟨h1, h2⟩, d, h3, _⟩, _⟩
    exact ⟨d, w, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  have hc : IsCut c.key.requests r.address (.beforeJump i) := .before hi rfl hjmp
  have A' := A.move hc hl (ho.imp (fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
    fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
  refine A'.child H hi hjmp (born.mono fun j ⟨w, e, h1, _⟩ => ⟨w, e, h1⟩) ((trace_pos H.env (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : OfKind true s
  · refine .inl (born.mono fun j ⟨w, e, h1, h2⟩ w' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨w, e, h1, h2⟩ w' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- A caller with a named child on which a piece works is active. -/
theorem parent_active (H : Ctx p c z δ y) {s j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests c.key.requests)[j0]? = some r0)
    (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address) : Active c n := by
  obtain ⟨i, r, hi, ha, hjmp, -⟩ := birth_request (typ_of H.env.set) H.env.adm hj h0 hf hu
  exact ⟨r, List.mem_of_getElem? hi, ha, jump_explores hjmp⟩

/-- **Down a line of children.** -/
theorem RimC.down (H : Ctx p c z δ y) {b : S12.Address} (hu : Under b n') (A : RimC p c z δ y B S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests c.key.requests)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) :
    RimC p c z δ y B S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hoc : Occurs (mosaicRequests c.key.requests) (P873.child v s) := (occurs_of hj h0).up hr
    refine ((ih (.head ⟨s, rfl⟩ hr)).anch H (parent_active H hj h0 hf hr)).kid H hj h0 hf hr ?_
    rcases order (typ_of H.env.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
    · exact .inl k
    · exact .inr k
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

end CriticalFK.P1345
