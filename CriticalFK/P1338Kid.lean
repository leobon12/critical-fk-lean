import CriticalFK.P1338Old

/-! P1338: from the sides of a caller to the rim of a child, and down a line of children. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P799 P961 P965 P1153 P1374 P1645 P1647 P872 P1680 P865 P1514
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem far_top {z w : Sq} (hz : ∀ N : ℤ, ∀ᶠ j in atTop, w j + N ≤ z j) : Tendsto (fun j => z j - w j) atTop atTop :=
  tendsto_atTop.2 fun N => (hz N).mono fun j hj => by omega

/-- Height in the parent of the place `k` on the rim of a bridge child. -/
def look (s : F14.Side) (H K k : ℤ) : ℤ := match s with
  | .left => H - 1 - k
  | .right => K + 2 + k

/-- **The rim of a bridge child**: a run of a side of the parent, read in one direction. Here `H`, `K` are the lengths of this side before and after. -/
theorem kid_runs {E : Set Sq} (F : Fam E) {H K N : Sq} (hH : H ∈ E) (hK : K ∈ E) (hN : ∀ᶠ j in atTop, N j = H j - K j - 2 ∧ 0 ≤ N j) {R : ℕ → ℤ → Prop} (hR : Runs E R)
    (s : F14.Side) : ∃ U : Set Sq, (∀ x ∈ U, (x = fun _ => 0) ∨ x = N ∨ ∃ y ∈ E, x = fun j => match s with | .left => H j - y j | .right => y j - K j - 2) ∧
      (∀ x ∈ U, ∀ᶠ j in atTop, 0 ≤ x j ∧ x j ≤ N j) ∧ Fam U ∧ (fun _ => 0) ∈ U ∧ N ∈ U ∧
      Runs U fun j k => (0 ≤ k ∧ k < N j) ∧ R j (look s (H j) (K j) k) := by
  let g : Sq → Sq := fun y j => match s with | .left => H j - y j | .right => y j - K j - 2
  let V : Set Sq := {x | ∃ y ∈ E, (∀ M : ℤ, ∀ᶠ j in atTop, K j + M ≤ y j) ∧ (∀ M : ℤ, ∀ᶠ j in atTop, y j + M ≤ H j) ∧ x = g y}
  let U : Set Sq := {x | (x = fun _ => 0) ∨ x = N ∨ x ∈ V}
  have top : ∀ M : ℤ, ∀ᶠ j in atTop, M ≤ N j := by
    rcases (F _ hH _ hK).cases with h | h | h
    · obtain ⟨j, a, b⟩ := (h.and hN).exists; omega
    · intro M; filter_upwards [h (M + 2), hN] with j a b; omega
    · obtain ⟨j, a, b⟩ := ((h 0).and hN).exists; omega
  have vl : ∀ x ∈ V, ∀ M : ℤ, ∀ᶠ j in atTop, M ≤ x j ∧ x j + M ≤ N j := by
    rintro x ⟨y, hy, h1, h2, rfl⟩ M
    filter_upwards [h1 (M + 2), h2 (M + 2), hN] with j a b c
    cases s <;> simp only [g] <;> omega
  have bd : ∀ x ∈ U, ∀ᶠ j in atTop, 0 ≤ x j ∧ x j ≤ N j := by
    rintro x (rfl | rfl | hx)
    · exact hN.mono fun j hj => ⟨le_rfl, hj.2⟩
    · exact hN.mono fun j hj => ⟨hj.2, le_rfl⟩
    · exact (vl x hx 0).mono fun j hj => ⟨hj.1, by omega⟩
  have FU : Fam U := by
    have a1 : Sp (fun _ => 0) N := .inr (.inr (far_top fun M => (top M).mono fun j hj => by omega))
    have a2 : ∀ x ∈ V, Sp (fun _ => 0) x := fun x hx => .inr (.inr (far_top fun M => (vl x hx M).mono fun j hj => by omega))
    have a3 : ∀ x ∈ V, Sp x N := fun x hx => .inr (.inr (far_top fun M => (vl x hx M).mono fun j hj => by omega))
    rintro x (rfl | rfl | hx) y (rfl | rfl | hy)
    · exact .refl _
    · exact a1
    · exact a2 y hy
    · exact a1.symm
    · exact .refl _
    · exact (a3 y hy).symm
    · exact (a2 x hx).symm
    · exact a3 x hx
    · obtain ⟨x', hx', -, -, rfl⟩ := hx
      obtain ⟨y', hy', -, -, rfl⟩ := hy
      cases s with
      | left => exact (F _ hy' _ hx').of_sub (.of_forall fun j => by simp only [g]; ring)
      | right => exact (F _ hx' _ hy').of_sub (.of_forall fun j => by simp only [g]; ring)
  have u0 : (fun _ => 0) ∈ U := .inl rfl
  have uN : N ∈ U := .inr (.inl rfl)
  refine ⟨U, ?_, bd, FU, u0, uN, ?_⟩
  · rintro x (rfl | rfl | ⟨y, hy, -, -, rfl⟩)
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr ⟨y, hy, rfl⟩)]
  have conv : ∀ y ∈ E, ∃ x ∈ U, ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → k < N j → (x j ≤ k ↔ g y j ≤ k) := by
    intro y hy
    have low : (∀ᶠ j in atTop, g y j ≤ 0) → ∃ x ∈ U, ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → k < N j → (x j ≤ k ↔ g y j ≤ k) := fun h1 =>
      ⟨_, u0, h1.mono fun j hj k h2 h3 => iff_of_true h2 (by omega)⟩
    have high : (∀ᶠ j in atTop, N j ≤ g y j) → ∃ x ∈ U, ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → k < N j → (x j ≤ k ↔ g y j ≤ k) := fun h1 =>
      ⟨_, uN, h1.mono fun j hj k h2 h3 => iff_of_false (by omega) (by omega)⟩
    have onH : (∀ᶠ j in atTop, H j ≤ y j) → ∃ x ∈ U, ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → k < N j → (x j ≤ k ↔ g y j ≤ k) := fun h1 => by
      cases s with
      | left => exact low (h1.mono fun j hj => by simp only [g]; omega)
      | right => exact high (by filter_upwards [h1, hN] with j a b; simp only [g]; omega)
    have onK : (∀ᶠ j in atTop, y j ≤ K j) → ∃ x ∈ U, ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → k < N j → (x j ≤ k ↔ g y j ≤ k) := fun h1 => by
      cases s with
      | left => exact high (by filter_upwards [h1, hN] with j a b; simp only [g]; omega)
      | right => exact low (h1.mono fun j hj => by simp only [g]; omega)
    rcases (F _ hy _ hH).cases with h1 | h1 | h1
    · exact onH (h1.mono fun j hj => hj.ge)
    · exact onH ((h1 0).mono fun j hj => by omega)
    rcases (F _ hy _ hK).cases with h2 | h2 | h2
    · exact onK (h2.mono fun j hj => hj.le)
    · exact ⟨_, .inr (.inr ⟨y, hy, h2, h1, rfl⟩), .of_forall fun j k _ _ => Iff.rfl⟩
    · exact onK ((h2 0).mono fun j hj => by omega)
  refine hR.bind fun a ha b hb => ?_
  obtain ⟨x, hx, ex⟩ := conv a ha
  obtain ⟨y, hy, ey⟩ := conv b hb
  cases s with
  | left =>
    refine FU.cut u0 uN hy hx ?_
    filter_upwards [ex, ey] with j r1 r2 k
    refine and_congr_right fun hk => ?_
    rw [r2 k hk.1 hk.2, ← not_le (b := k), r1 k hk.1 hk.2]
    simp only [g, look]; omega
  | right =>
    refine FU.cut u0 uN hx hy ?_
    filter_upwards [ex, ey] with j r1 r2 k
    refine and_congr_right fun hk => ?_
    rw [r1 k hk.1 hk.2, ← not_le (b := k), r2 k hk.1 hk.2]
    simp only [g, look]; omega

/-- **From a caller to the rim of a child.** -/
theorem FatS.child (G : Good p ω h m) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (A : FatS p ω h m S n (.beforeJump i)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) : FatR p ω h m S n' := by
  have Z := G.env.set
  have ok := A.anch.child Z hr ha hj hb hl hk
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧
      0 < (mosaicTrace (p.finite j ω) n').length ∧ OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child := by
    filter_upwards [hb, hl, A.anch.old] with j ⟨z, e, h1, c, h2, h3⟩ h4 h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h4, h6, oldBoundary_sub h6 hf he⟩
  have hd := born_designated Z.ready hb
  rcases hk with hk | hk
  · refine .none (.of ?_)
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
  obtain ⟨s, hs⟩ := bridge_side Z hr ha hj (by
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, _⟩ h9
    obtain ⟨s, k, h3⟩ := h9 z e h2
    exact ⟨c, z, e, s, k, h1, h2, h3⟩) hd
  have hn' : Here p ω n' := both.mono fun j ⟨_, _, _, c', _, _, _, h, _⟩ => ⟨c', h⟩
  have P : Parent p ω h m n n' := ⟨i, r, hr, ha, hj, by
    filter_upwards [hb, hk] with j ⟨z, e, h1⟩ h9
    obtain ⟨s, k, h3⟩ := h9 z e h1.1
    exact ⟨z, e, s, k, h1, h3⟩⟩
  have up : ∀ y, KK p ω h m n y → KK p ω h m n' y := fun y hy => by
    obtain ⟨i, r, hr, ha, hj, hb⟩ := P
    exact .up hr ha hj hy hb
  obtain ⟨E, HE, R⟩ := A.side s
  have hH := HE.len (.before hr ha hj : IsCut h n (.beforeJump i))
  have hK := HE.len (.after hr ha hj : IsCut h n (.afterJump i))
  have info : ∀ᶠ j in atTop, ∃ c z e c' q, mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧ e.step = .bridge s q ∧ rimLen (p.finite j ω) n' = q ∧
      (sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s : ℤ) = (z.frame.sideList s).length ∧
      (sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s : ℤ) + 2 + q = (z.frame.sideList s).length := by
    filter_upwards [both, hs, hd] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    obtain ⟨q, hq⟩ := h9 z e h2
    obtain ⟨-, k1, -⟩ := bridge_eats h1 (List.length_pos_of_mem (List.mem_of_getElem? h2.2)) h2.1 h2.2 hq
    obtain ⟨-, -, -, -, -, k2⟩ := step_data h1 h2.2
    refine ⟨c, z, e, c', q, h1, h2, h3, h4, h5, hq, by rw [rimLen_eq h4, h5, (step_lengths h2.1 h2.2).1 s q hq], by rw [sideLen_eq h2.1], ?_⟩
    rw [stp, after_eq h10, sideLen_eq k2]; exact_mod_cast k1
  obtain ⟨U, hU, bd, FU, u0, uN, RU⟩ := kid_runs HE.fam hH hK (N := fun j => rimLen (p.finite j ω) n')
    (info.mono fun j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨by omega, by omega⟩) R s
  have rimP : KK p ω h m n fun j => rimLen (p.finite j ω) n' := by
    refine (((HE.kk _ hH).sub (HE.kk _ hK)).subc 2).congr (info.mono fun j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by dsimp only; omega)
  refine .kid ⟨ok, U, fun x hx => ?_, FU, u0, uN, RU.congr ?_⟩
  · have : KK p ω h m n x := by
      rcases hU x hx with rfl | rfl | ⟨y, hy, rfl⟩
      · exact .const n 0
      · exact rimP
      · cases s with
        | left => exact (HE.kk _ hH).sub (HE.kk _ hy)
        | right => exact ((HE.kk _ hy).sub (HE.kk _ hK)).subc 2
    exact ⟨up x this, .up G.line.ready P this, bd x hx⟩
  · filter_upwards [info] with j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ k
    have key : ∀ d, OnRim p ω S n' j k d ↔ Rel e.child.boundary (S j) k d := fun d => by
      constructor
      · rintro ⟨c'', h11, h12⟩; cases h4.symm.trans h11; rwa [h5] at h12
      · exact fun h => ⟨c', h4, by rwa [h5]⟩
    simp only [key, AtS.iff h2.1, child_rel h3 h6]
    have e1 : look s (sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s) (sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s) k =
        start (z.frame.sideList s).length q s + dir s * k := by
      cases s <;> simp only [look, P1647.start, dir] <;> omega
    rw [e1, h7]
    constructor
    · rintro ⟨⟨k0, k1⟩, d, hd⟩; exact ⟨d, ⟨hd, k0⟩, k1⟩
    · rintro ⟨d, ⟨hd, k0⟩, k1⟩; exact ⟨⟨k0, k1⟩, d, hd⟩

/-- **To the rim of a named child** which is born later. -/
theorem FatS.kid (G : Good p ω h m) {t : MosaicTime} (A : FatS p ω h m S n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s) :
    FatR p ω h m S (P873.child n s) := by
  have E := G.env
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
  have B := A.move E hc hl (ho.imp (fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
    fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
  refine B.child G hi ha hjmp (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- **Down a line of children.** -/
theorem FatR.down (G : Good p ω h m) {b : S12.Address} (hu : Under b n') (A : FatR p ω h m S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : FatR p ω h m S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hoc : Occurs (mosaicRequests h) (P873.child v s) := (occurs_of hj h0).up hr
    refine ((ih (.head ⟨s, rfl⟩ hr)).start G (named_parent hoc)).kid G hj h0 hf hr ?_
    rcases order (typ_of G.env.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
    · exact .inl k
    · exact .inr k
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

end CriticalFK.P1338
