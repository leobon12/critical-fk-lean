import CriticalFK.P2037Tour
import CriticalFK.P2005Tour
import CriticalFK.P2058Defs
import CriticalFK.P1864Chart

/-! P2161, part 1 (deterministic): **two visited callers of one exploration which look the same in O and both have a route in O are one** (`single_of`); no common arc is needed.
Near a time at which a route is in O it cuts off infinitely many pieces which meet O (`busy`). They lie in the region of the one caller, so in the region of the other. Two regions are disjoint, or one lies in
a piece π which some route of the other caller cuts off and on which no target stays; and at most two pieces of one route meet such a piece (`apart_piece`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2161
open K13 P1862 P1832 S07 P1552
open S10 (childDomain MarkSample)
open P2037 (Split Splits pieceB Path Run Below Apart)

/-! ### One disk -/
section disk
variable {m : MarkSample} {c : ℝ} {J : Fld dWin} {f : ℕ → ℕ → ℝ≥0}

theorem pieceB_eq {j : ℕ} {e : ℝ≥0 × S07.Side} {k : S05.PinchDisk S05.D} (h : Piece m c J j e k) : pieceB (br m c J j) e.2 e.1 = childDomain k := by
  unfold P2037.pieceB; rw [h.2]; rfl

/-- Before the separation a piece of the one route is a piece of the other. -/
theorem piece_other (S : Split m c J f) (hM : ∀ j, MatchedJumps (br m c J j)) {i j : ℕ} (hij : i ≠ j) {e : ℝ≥0 × S07.Side} {k : S05.PinchDisk S05.D}
    (h : Piece m c J i e k) (he : e.1 < f i j) : ∃ k', Piece m c J j e k' ∧ childDomain k' = childDomain k := by
  obtain ⟨h1, h2⟩ := ((S.agree i j hij _ he _ le_rfl).2 e.2).2 h.1.1
  have hl : (e.1 : ℝ≥0∞) < (br m c J j).exploration.lifetime := by
    have := S.life j i (Ne.symm hij)
    rw [S.symm] at this
    exact lt_trans (by exact_mod_cast he) this
  have hj : IsJump (branchPath (br m c J j)) (e.1, e.2) := ⟨h.1.1, hl, h1 ▸ h.1.2.2⟩
  obtain ⟨k', hk'⟩ := P229.component_some (hM j) hj
  have h' : Piece m c J j e k' := ⟨hj, hk'⟩
  exact ⟨k', h', by rw [← pieceB_eq h', ← h2, pieceB_eq h]⟩

/-- **A piece π of the route g on which no target stays** is disjoint from all pieces of the route j, except those of two times. -/
theorem apart_piece (S : Split m c J f) (P : Pieces m c J) (hM : ∀ j, MatchedJumps (br m c J j)) {g j : ℕ} {e e' : ℝ≥0 × S07.Side} {k k' : S05.PinchDisk S05.D}
    (h : Piece m c J g e k) (hn : ¬0 < sideJump (branchPath (br m c J g)) e.2 e.1 → ¬∃ i, Stay m c J g e i) (h' : Piece m c J j e' k')
    (h1 : e'.1 ≠ e.1) (h2 : e'.1 ≠ f g j) : Disjoint (childDomain k') (childDomain k) := by
  have hne : e' ≠ e := fun he => h1 (congrArg Prod.fst he)
  by_cases hgj : g = j
  · subst hgj; exact S.disj _ _ _ _ _ h' h hne
  rcases lt_or_gt_of_ne h2 with hv | hv
  · obtain ⟨l, l1, l2⟩ := piece_other S hM (Ne.symm hgj) h' (by rw [S.symm]; exact hv)
    rw [← l2]; exact S.disj _ _ _ _ _ l1 h hne
  rcases lt_or_ge e.1 (f g j) with ht | ht
  · obtain ⟨l, l1, l2⟩ := piece_other S hM hgj h ht
    rw [← l2]; exact S.disj _ _ _ _ _ h' l1 hne
  obtain ⟨σ, s1, s2, s3⟩ := S.stay g j hgj
  obtain ⟨l, hl⟩ := P229.component_some (hM g) s1
  have hL : Piece m c J g (f g j, σ) l := ⟨s1, hl⟩
  have hel : (f g j, σ) ≠ e := by
    rintro rfl
    exact hn (not_lt.2 s2.le) ⟨j, s3⟩
  exact (S.disj _ _ _ _ _ hL h hel).mono_left (P.nest _ _ _ _ _ _ hL (not_lt.2 s2.le) s3 hv h')
end disk

/-! ### The tour -/
variable {r : P1832.Tour} {V : Visits} {τ : ℕ → ℕ → ℕ → ℝ≥0}

/-- What lies strictly below a fresh visit a, and is fresh, lies in a fresh kid of the run of a. -/
theorem first_fresh {a b : S12.Address} (h : Below a b) :
    Run V a b ∨ ∃ d i, Run V a d ∧ (V (kid d i)).fresh = true ∧ Below (kid d i) b := by
  induction h with
  | refl => exact .inl .refl
  | @step b i _ _ ih =>
    rcases ih with ih | ⟨d, l, h1, h2, h3⟩
    · cases hf : (V (kid b i)).fresh
      · exact .inl (.step i ih hf)
      · exact .inr ⟨b, i, ih, hf, .refl⟩
    · exact .inr ⟨d, l, h1, h2, .step i h3 trivial⟩

theorem run_fresh {a b : S12.Address} (h : Run V a b) (hb : (V b).fresh = true) : a = b := by
  cases h with
  | refl => rfl
  | step i _ hP => rw [hP] at hb; cases hb

/-- The region of a caller which is entered below n lies in a piece of a route of n on which no target stays. -/
theorem in_piece (G : Good r) (hV : IsTour r.2 V) {a b : S12.Address} (h : Below a b) (hb : (V b).fresh = true) (hab : a ≠ b) :
    ∃ g e k, Piece (marks r (V a).caller) (height r (V a).caller) (filling r (V a).caller) g e k ∧
      (¬0 < sideJump (branchPath (br (marks r (V a).caller) (height r (V a).caller) (filling r (V a).caller) g)) e.2 e.1 →
        ¬∃ i, Stay (marks r (V a).caller) (height r (V a).caller) (filling r (V a).caller) g e i) ∧
      region r (V b).caller ⊆ (quantum r.2.1 (V a).caller).embed '' childDomain k := by
  rcases first_fresh (V := V) h with h | ⟨d, i, h1, h2, h3⟩
  · exact absurd (run_fresh h hb) hab
  have hc := P2037.run_caller hV h1
  obtain ⟨e, he, hC⟩ := hV.children d i
  obtain ⟨k, hs⟩ := step (begun hV d) he hC
  have hR := P2037.below_reg G hV h3
  rw [(P2037.fresh_of hV hb).2.2, hs.place] at hR
  have hp := hs.piece
  have hk : ¬0 < sideJump (branchPath (br (marks r (V d).caller) (height r (V d).caller) (filling r (V d).caller) (V d).goal)) e.2 e.1 →
      ¬∃ i, Stay (marks r (V d).caller) (height r (V d).caller) (filling r (V d).caller) (V d).goal e i := by
    rintro n1 ⟨l, n2⟩
    obtain ⟨c, -, hW⟩ := hC
    dsimp only at hW
    rw [ite_eq_right (show ¬0 < sideJump ((V d).path r.2.1) e.2 e.1 from n1), ite_eq_left ⟨l, stays_iff.2 n2⟩] at hW
    rw [hW] at h2; cases h2
  rw [hc] at hR hp hk
  exact ⟨_, e, k, hp, hk, hR⟩

/-- **Two fresh visits**: their regions are disjoint, or one is below the other. -/
theorem two_fresh (G : Good r) (hA : Apart r) (hV : IsTour r.2 V) {a b : S12.Address} (ha : (V a).fresh = true) (hb : (V b).fresh = true) :
    Below a b ∨ Below b a ∨ Disjoint (region r (V a).caller) (region r (V b).caller) := by
  have ra := (P2037.fresh_of hV ha).2.2
  have rb := (P2037.fresh_of hV hb).2.2
  have two : ∀ {c : S12.Address}, Below c a → Below c b → Below a b ∨ Below b a ∨ Disjoint (region r (V a).caller) (region r (V b).caller) := by
    intro c h1 h2
    rcases h2.two h1 with h | h | ⟨d, i, j, hij, -, -, -, h3, h4⟩
    · exact .inl h
    · exact .inr (.inl h)
    · rw [← ra, ← rb]
      exact .inr (.inr ((P2037.kids_apart G hA hV d hij).mono (P2037.below_reg G hV h3) (P2037.below_reg G hV h4)))
  have hd : ∀ {x y : S12.Address}, Below [] x → Below [0] y → Disjoint (reg r (V x)) (reg r (V y)) := by
    intro x y h1 h2
    have h5 := P2037.below_reg G hV h1
    have h6 := P2037.below_reg G hV h2
    rw [reg_enters hV.blue] at h5; rw [reg_enters hV.red] at h6
    exact (root_two G hV.roots).disj.mono h5 h6
  rcases P2037.below_root a with h1 | h1 <;> rcases P2037.below_root b with h2 | h2
  · exact two h1 h2
  · exact .inr (.inr (ra ▸ rb ▸ hd h1 h2))
  · exact .inr (.inr (ra ▸ rb ▸ (hd h2 h1).symm))
  · exact two h1 h2

/-- **Near a time at which a route is in O it cuts off a piece which meets O**, and the time is none of two given ones. -/
theorem busy {n : ℕ} (F : P2005.Fan (marks r n) (height r n) (filling r n)) {O : Window} {j : ℕ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j)
    (hO : track r.2 n j u ∈ onSphere O) (s t : ℝ≥0) : ∃ e k, Piece (marks r n) (height r n) (filling r n) j e k ∧ e.1 ≠ s ∧ e.1 ≠ t ∧
      ((quantum r.2.1 n).embed '' childDomain k ∩ onSphere O).Nonempty := by
  have hop : IsOpen (onSphere O) := OnePoint.isOpenEmbedding_coe.isOpenMap _ O.isOpen
  have ho : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < life r.2 n j} := isOpen_lt ENNReal.continuous_coe continuous_const
  have hne : ∀ a : ℝ≥0, ∀ᶠ x in 𝓝[>] u, x ≠ a := fun a => by
    rcases eq_or_ne u a with rfl | h
    · filter_upwards [self_mem_nhdsWithin] with x hx using ne_of_gt hx
    · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
  have h1 : ∀ᶠ x in 𝓝[>] u, (track r.2 n j x ∈ onSphere O ∧ (x : ℝ≥0∞) < life r.2 n j) ∧ x ≠ s ∧ x ≠ t :=
    ((((P2005.track_cont F j).continuousAt (ho.mem_nhds hu)).eventually (hop.mem_nhds hO)).and (ho.mem_nhds hu)).filter_mono nhdsWithin_le_nhds
      |>.and ((hne s).and (hne t))
  obtain ⟨t₀, ht, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_of_pos_right u one_pos)).1 h1
  obtain ⟨t', t1, t2⟩ := exists_between (show u < t₀ from ht)
  obtain ⟨x, x1, x2⟩ := P472.jumps_dense (F.clock j) .left t1 (hs ⟨t1, t2⟩).1.2
  obtain ⟨⟨y1, -⟩, y2, y3⟩ := hs ⟨x1.1, x1.2.trans t2⟩
  obtain ⟨k, hk⟩ := P229.component_some (F.matched j) x2
  have hp : Piece (marks r n) (height r n) (filling r n) j (x, .left) k := ⟨x2, hk⟩
  refine ⟨_, k, hp, y2, y3, ?_⟩
  have h2 := P2005.touches F x2
  rw [P2005.piece_eq hp] at h2
  obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 h2 _ hop y1
  exact ⟨z, z2, z1⟩

/-- Callers which look the same in O have the same region in O. -/
theorem look_region {n m : ℕ} (G : Good r) (hn : Met r.2.1 n) (hm : Met r.2.1 m) {O : Window} (h : Look O r.2 n r.2 m) {z : Sph} (hz : z ∈ onSphere O)
    (hr : z ∈ region r n) : z ∈ region r m := by
  obtain ⟨w, hw, rfl⟩ := hz
  have h1 := congrArg S11.CellPattern.domain h.1
  have e : ∀ C : S11.UnroutedCaller, points (S11.restrictCaller C O []).domain = points C.node.domain ∩ points O := fun C =>
    (C.node.domain.isOpen.inter O.isOpen).interior_eq
  have h2 : points (caller r.2.1 n).node.domain ∩ points O = points (caller r.2.1 m).node.domain ∩ points O := by
    rw [← e, ← e, h1]
  have h3 : w ∈ points (caller r.2.1 n).node.domain ∩ points O := ⟨(P1864.mem_region (G.shown.charts n hn)).1 hr, hw⟩
  rw [h2] at h3
  exact (P1864.mem_region (G.shown.charts m hm)).2 h3.1

/-- **Two callers which look the same in O and have routes in O are one.** -/
theorem single_of (G : Good r) (S : Splits r τ) (F : ∀ n, Met r.2.1 n → P2005.Fan (marks r n) (height r n) (filling r n)) (hV : IsTour r.2 V) {O : Window}
    {n m : ℕ} (hn : Visited V n) (hm : Visited V m) (hL : Look O r.2 n r.2 m) {j k : ℕ} {u v : ℝ≥0} (hu : (u : ℝ≥0∞) < life r.2 n j)
    (hv : (v : ℝ≥0∞) < life r.2 m k) (hu' : track r.2 n j u ∈ onSphere O) (hv' : track r.2 m k v ∈ onSphere O) : n = m := by
  have hA : Apart r := fun n hn => (S n hn).disj
  obtain ⟨a₀, rfl⟩ := hn
  obtain ⟨b₀, rfl⟩ := hm
  obtain ⟨a, a1, a2⟩ := P2037.entrance hV a₀
  obtain ⟨b, b1, b2⟩ := P2037.entrance hV b₀
  rw [P2037.run_caller hV a2] at *
  rw [P2037.run_caller hV b2] at *
  have ma := (begun hV a).1
  have mb := (begun hV b).1
  have hL' : Look O r.2 (V b).caller r.2 (V a).caller := ⟨hL.1.symm, fun h => by
    obtain ⟨h1, h2, h3, h4⟩ := hL.2 h.symm
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩⟩
  -- one below the other
  have key : ∀ {x y : S12.Address} {i : ℕ} {t : ℝ≥0}, (V y).fresh = true → Below x y → Look O r.2 (V x).caller r.2 (V y).caller →
      (t : ℝ≥0∞) < life r.2 (V x).caller i → track r.2 (V x).caller i t ∈ onSphere O → x = y := by
    intro x y i t hy hxy hl ht htO
    by_contra hne
    have mx := (begun hV x).1
    obtain ⟨g, e, π, p1, p2, p3⟩ := in_piece G hV hxy hy hne
    obtain ⟨e', π', q1, q2, q3, z, ⟨w, hw, hz⟩, hzO⟩ := busy (F _ mx) ht htO e.1 (τ (V x).caller g i)
    have P := G.pieces _ mx
    have s1 := (P.sub _ _ _ p1).1
    have s2 := (P.sub _ _ _ q1).1
    have h1 : z ∈ region r (V x).caller := ⟨w, s2 hw, hz⟩
    obtain ⟨w', hw', hz'⟩ := p3 (look_region G mx (begun hV y).1 hl hzO h1)
    have : w' = w := inj G mx (s1 hw') (s2 hw) (hz'.trans hz.symm)
    exact disjoint_left.1 (apart_piece (S _ mx) P (F _ mx).matched p1 p2 q1 q2 q3) hw (this ▸ hw')
  rcases two_fresh G hA hV a1 b1 with h | h | h
  · rw [key b1 h hL hu hu']
  · rw [key a1 h hL' hv hv']
  · obtain ⟨e, π, q1, -, -, z, ⟨w, hw, hz⟩, hzO⟩ := busy (F _ ma) hu hu' 0 0
    have h1 : z ∈ region r (V a).caller := ⟨w, ((G.pieces _ ma).sub _ _ _ q1).1 hw, hz⟩
    exact absurd (look_region G ma mb hL hzO h1) (disjoint_left.1 h h1)

/-- The clause `P2058.Single`. -/
theorem single (G : Good r) (S : Splits r τ) (F : ∀ n, Met r.2.1 n → P2005.Fan (marks r n) (height r n) (filling r n)) {w : Full} (hw : w.2 = r.2)
    (hV : IsTour w.2 V) : P2058.Single w V := by
  intro O n m hn hm hL j k u t hut ht h
  obtain ⟨h1, γ, h2, h3⟩ := h u (left_mem_Icc.2 hut.le)
  have hu : (u : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast hut) ht
  rw [hw] at *
  exact single_of G S F hV hn hm hL hu h2 h1 (h3 ▸ h1)

end CriticalFK.P2161
#print axioms CriticalFK.P2161.single
