import CriticalFK.P2264Rim

/-! P2269, part 1: labels on the rim of a caller are arcs whose ends were fixed before the caller began (`Rimo`), for every caller below an anchor. This is `P1647Anchor.child` and `P1647Chain.kid`, `down` with the
places `P2264.Old` in place of all readings; it is `P2264.RimC` without its last field. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2269
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2264
open P873 (IsCentral)
open P1648 (rimB rimB_eq)
open P1680 (Parent)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- The labels of S on the rim of `n` are arcs with old ends. -/
structure Rimo (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  ok : RimOK p ω h m S n
  rim : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 (Old p ω h m n) τ fun j k d => Rel (rimB (p.finite j ω) n) (S j) k d

theorem _root_.CriticalFK.P2264.RimC.rimo (A : RimC p ω h m S n) : Rimo p ω h m S n := ⟨A.ok, A.rim⟩

theorem Rimo.none (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j)) : Rimo p ω h m S n := by
  refine ⟨.none hl, 1, .inl rfl, .none ?_⟩
  filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ k d ⟨q, v, e, _, _, h5, h6⟩
  rw [rimB_eq h1] at h5
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)

/-- **From a caller to the rim of a child.** -/
theorem child_old (Z : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (A : Anch p ω h m S n (.beforeJump i)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) : Rimo p ω h m S n' := by
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧
      0 < (mosaicTrace (p.finite j ω) n').length ∧ OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child := by
    filter_upwards [hb, hl, A.old] with j ⟨z, e, h1, c, h2, h3⟩ h4 h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h4, h6, oldBoundary_sub h6 hf he⟩
  have Z' := Z.gen.env.set
  have R := A.child Z' hr ha hj hb hl hk
  have hd := born_designated Z'.ready hb
  rcases hk with hk | hk
  · refine .none (n := n') ?_
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
  · obtain ⟨s, hs⟩ := bridge_side Z' hr ha hj (by
      filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, _⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h2
      exact ⟨c, z, e, s, k, h1, h2, h3⟩) hd
    have C := old_cls Z n'
    have hn' : Here p ω n' := both.mono fun j ⟨_, _, _, c', _, _, _, h, _⟩ => ⟨c', h⟩
    have H : Parent p ω h m n n' := ⟨i, r, hr, ha, hj, by
      filter_upwards [hb, hk] with j ⟨z, e, h1⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h1.1
      exact ⟨z, e, s, k, h1, h3⟩⟩
    have up : ∀ y, KK p ω h m n y → Old p ω h m n' y := fun y hy => old_up Z H hy
    refine ⟨R, ?_⟩
    obtain ⟨τ, hτ, a⟩ := A.side s
    have hH := up _ (seen_len (p := p) (ω := ω) (m := m) (.before hr ha hj) s)
    have hN : Old p ω h m n' fun j => rimLen (p.finite j ω) n' := old_rim Z hn'
    have hu : Old p ω h m n' fun j => start (sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s) (rimLen (p.finite j ω) n') s := by
      cases s with
      | left => exact C.addc hH (-1)
      | right => exact C.sub hH hN
    have hρ : dir s = 1 ∨ dir s = -1 := by cases s <;> simp [dir]
    refine ⟨τ * dir s, by rcases hτ with rfl | rfl <;> rcases hρ with h | h <;> simp [h],
      (((a.mono up).move C hρ hτ hu).ge C (C.const 0)).lt C hN |>.congr ?_⟩
    filter_upwards [both, hs] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 k d
    obtain ⟨q, hq⟩ := h9 z e h2
    have h10 : rimLen (p.finite j ω) n' = q := by rw [rimLen_eq h4, h5, (step_lengths h2.1 h2.2).1 s q hq]
    rw [AtS.iff h2.1, h10, sideLen_eq h2.1, ← child_rel h3 hq, rimB_eq h4, h5]

/-- **From an anchor to the rim of a named child** which is born later. -/
theorem kid_old (E : Sure p ω h m) {S : ℕ → List (ℕ × ℕ)} {t : MosaicTime} (A : Anch p ω h m S n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s) :
    Rimo p ω h m S (P873.child n s) := by
  have T := typ_of E.gen.env.set
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T E.gen.env.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ P865.OfKind true s) := by
    filter_upwards [hb, trace_pos E.gen.env (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨z, e, ⟨⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩, h5⟩
  have hl : Live p ω h m n (.beforeJump i) := by
    filter_upwards [born] with j ⟨z, e, ⟨⟨h1, h2⟩, c, h3, _⟩, _⟩
    exact ⟨c, z, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  have hc : IsCut h n (.beforeJump i) := .before hi ha hjmp
  have B := A.move E.gen.env.set hc hl (fun s => E.gen.env.tops n _ _ s A.cut hc) (ho.imp (fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
    fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
  refine child_old E hi ha hjmp B (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E.gen.env (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : P865.OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- A line of children from a rim. -/
theorem Rimo.down (E : Sure p ω h m) {S : ℕ → List (ℕ × ℕ)} {b : S12.Address} (hu : Under b n') (A : Rimo p ω h m S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : Rimo p ω h m S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hoc : Occurs (mosaicRequests h) (P873.child v s) := (occurs_of hj h0).up hr
    refine kid_old E ((ih (.head ⟨s, rfl⟩ hr)).ok.anch E.gen.env.set) hj h0 hf hr ?_
    rcases order (typ_of E.gen.env.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
    · exact .inl k
    · exact .inr k
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

/-! ### Where a bridge lands -/

/-- Finitely many settled numbers, one of which is always bounded: one is constant. -/
theorem one_fixed {ι : Type} (F : Finset ι) {Y : ι → ℕ → ℤ} (hY : ∀ i ∈ F, Sharp (Y i)) (c : ℤ) (h : ∀ᶠ j in atTop, ∃ i ∈ F, |Y i j| ≤ c) : ∃ i ∈ F, Fixed (Y i) := by
  by_contra hc
  push Not at hc
  have h1 : ∀ᶠ j in atTop, ∀ i ∈ F, c < |Y i j| := (Finset.eventually_all F).2 fun i hi => by
    rcases hY i hi with h2 | h2 | h2
    · exact (hc i hi h2).elim
    · exact (h2.eventually_gt_atTop c).mono fun j hj => hj.trans_le (le_abs_self _)
    · exact (h2.eventually_lt_atBot (-c)).mono fun j hj => (lt_neg_of_lt_neg hj).trans_le (neg_le_abs _)
  obtain ⟨j, ⟨i, hi, h2⟩, h3⟩ := (h.and h1).exists
  exact absurd (h3 i hi) (not_lt.2 h2)

/-- **A bridge does not land near an end of a label arc** which was on the rim when its caller began. -/
theorem rim_land (Z : Sure p ω h m) (A : Rimo p ω h m S n) {i : ℕ} (ha : IsCut h n (.afterJump i)) {s : F14.Side} {c0 : ℤ}
    (hr : ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧
      Rel (z.frame.sideList s) (S j) (P2254.lw p ω h m n s (.afterJump i) (.afterJump i) j + 1) c0) : False := by
  have C := cls Z.gen.env.set n
  have hn := A.ok.here
  obtain ⟨τ, hτ, L, h1, h2⟩ := A.rim
  set a := P2254.lw p ω h m n s (.afterJump i) (.afterJump i) with haa
  have W : P2254.Wn p ω h m n (.afterJump i) (.afterJump i) := .one ha
  have ka : KK p ω h m n a := .low ha ha
  have kT : KK p ω h m n fun j => targetAt (p.finite j ω) n := seen_target Z.gen.env.set hn
  have kN : KK p ω h m n fun j => rimLen (p.finite j ω) n := seen_rim Z.gen.env.set hn
  let X : ℤ → ℕ → ℤ := fun ε j => pos (targetAt (p.finite j ω) n) s (a j + 1) + ε * rimLen (p.finite j ω) n
  have kX : ∀ ε, KK p ω h m n (X ε) := fun ε => by
    refine C.add ?_ (kN.zsmul ε)
    cases s with
    | left => exact C.sub (C.sub kT (C.const 1)) (C.addc ka 1)
    | right => exact C.add (C.addc kT 1) (C.addc ka 1)
  let Q : Tri → ℕ → ℤ := fun q j => if τ = 1 then q.1 j else q.2.1 j - 1
  have oQ : ∀ q ∈ L, Old p ω h m n (Q q) := fun q hq => by
    by_cases h0 : τ = 1
    · simpa only [Q, h0, ite_true] using (h1 q hq).1
    · simp only [Q, h0, ite_false]
      exact (old_cls Z n).addc (h1 q hq).2.1 (-1)
  have ex : ∀ᶠ j in atTop, a j + 1 < P2254.lw p ω h m n s .start .start j ∧ ∃ i ∈ L.toFinset ×ˢ ({0, 1, -1} : Finset ℤ), |X i.2 j - Q i.1 j| ≤ c0 := by
    filter_upwards [hr, h2, A.ok.live] with j ⟨w, h3, h4⟩ h5 ⟨c, h6, h7, h8⟩
    obtain ⟨z, R, hz⟩ := rim_of h6 h7
    have h9 := ((side_later h6 h7 (Nat.zero_le _) R.state h3 (by rw [hz]; exact h8) s _ _).1 h4).1
    obtain ⟨⟨h10, -⟩, h11⟩ := (R.start_side s _ _).1 h9
    refine ⟨by simpa only [P2254.lw, P1680.start_side] using h11, ?_⟩
    have h12 : ∃ ε ∈ ({0, 1, -1} : Finset ℤ), Rel (rimB (p.finite j ω) n) (S j) (X ε j) c0 := by
      rw [rimB_eq h6]
      rcases h10 with h | h | h
      · exact ⟨0, by simp, by simpa [X] using h⟩
      · exact ⟨1, by simp, by simpa [X] using h⟩
      · exact ⟨-1, by simp, by simpa [X, sub_eq_add_neg] using h⟩
    obtain ⟨ε, he, h13⟩ := h12
    obtain ⟨q, hq, h14, h15, h16⟩ := (h5 _ _).1 h13
    refine ⟨(q, ε), by simp only [Finset.mem_product, List.mem_toFinset]; exact ⟨hq, he⟩, ?_⟩
    have nn : ∀ k, q.1 j ≤ k → k < q.2.1 j → 0 ≤ q.2.2 j + τ * k := fun k h17 h18 => by
      obtain ⟨_, _, e, -, h19, -⟩ := (h5 k _).2 ⟨q, hq, h17, h18, rfl⟩
      omega
    have n1 := nn (q.1 j) le_rfl (by omega)
    have n2 := nn (q.2.1 j - 1) (by omega) (by omega)
    dsimp only [Q]
    rcases hτ with rfl | rfl
    · rw [ite_eq_left rfl, abs_le]; constructor <;> omega
    · rw [ite_eq_right (by decide), abs_le]; constructor <;> omega
  obtain ⟨⟨q, ε⟩, hq, h3⟩ := one_fixed (L.toFinset ×ˢ ({0, 1, -1} : Finset ℤ)) (Y := fun i j => X i.2 j - Q i.1 j) (fun i hi => by
    simp only [Finset.mem_product, List.mem_toFinset] at hi
    exact C.sharp (C.sub (kX i.2) (oQ i.1 hi.1).1)) c0 (ex.mono fun j h => h.2)
  simp only [Finset.mem_product, List.mem_toFinset] at hq
  obtain ⟨c1, h3⟩ := h3
  have key : ∀ᶠ j in atTop, a j = P2254.lw p ω h m n s .start .start j := by
    cases s with
    | right =>
      exact low_far Z hn ((oQ q hq.1).shift Z hn (-ε) (-2)) W 1 ⟨c1, by
        filter_upwards [h3] with j hj
        dsimp only [X, pos] at hj
        rw [← hj, haa]; ring⟩
    | left =>
      exact low_far Z hn ((oQ q hq.1).neg.shift Z hn ε (-2)) W (-1) ⟨-c1, by
        filter_upwards [h3] with j hj
        dsimp only [X, pos] at hj
        rw [← hj, haa]; ring⟩
  obtain ⟨j, h4, h5, -⟩ := (key.and ex).exists
  omega

end CriticalFK.P2269
#print axioms CriticalFK.P2269.rim_land
