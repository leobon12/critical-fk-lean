import CriticalFK.P2276Find
import CriticalFK.P2246Plan

/-! P2276: **birth of a corner** (`Gap1_of : P2246.Gap1`). Two neighbours on the frontier of k: take the last step before k at which they were not neighbours (`climb`). The piece which does it (`find`) leaves
them as neighbours behind it (`finish`); without such a step they are neighbours on a root disk (`root`). If they are neighbours on the frontier of this piece already, go on with this piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2276
open I01 S03 P1856 P2051 P2052 P2129 P2246 P872 P873 P2045
open P865 (request_eq isRing Under Occurs)

variable {S : Scene}

/-! ### What a piece leaves behind -/

theorem jump_after (hF : S.Fit) {k i r} (H : Num S k i r) (hj : r.isJump = true) {e} (he : (pc S i r).events = [e]) : (pc S i r).after = some e.after := by
  have hV := (adm hF).valid i r H.2
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  refine hw.trans (congrArg some ?_)
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj
  all_goals
    simp only [readMosaicPiece] at hw he
    split at hw
    · simp at hw
    · next q hq =>
      simp only [hq] at he
      simp only [Option.some.injEq] at hw
      rw [← hw]
      simp only [List.cons.injEq, and_true] at he
      rw [he]

theorem Jump.isJump {r} (h : Jump r) : r.isJump = true := by
  rcases h with h | ⟨a, ε, rfl⟩
  · exact (P865.ring_jump h).1
  · rfl

theorem rear_jump (hF : S.Fit) {k i r} (H : Num S k i r) (hj : Jump r) {e z} (he : (Trc S r.address)[(pc S i r).first]? = some e) (hz : Stt S r.address (pc S i r).first = some z) :
    rear S k false = e.after.disk.boundary ∧ rear S k true = e.child.boundary ∧ front S k = z.disk.boundary := by
  obtain ⟨z', e', h1, h2, h3, h4⟩ := P865.jump_before H.2 hj.isJump ((adm hF).valid i r H.2)
  cases h1.symm.trans hz
  cases h2.symm.trans he
  have h5 := jump_after hF H hj.isJump h4
  unfold rear front
  rw [H.piece]
  have := hj.isJump
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at this <;>
    simp only [Option.bind_some, request_eq, h3, h4, h5, Bool.false_eq_true, ite_false, ite_true, Option.map_some, List.head?_cons, Option.getD_some, and_self]

theorem rear_sweep {k i n a b} (H : Num S k i (.sweep n a b)) {w} (hw : Stt S n (pc S i (.sweep n a b)).last = some w) : rear S k false = w.disk.boundary := by
  have : (pc S i (.sweep n a b)).after = some w := hw
  unfold rear
  rw [H.piece]
  simp only [Option.bind_some, request_eq, this, Bool.false_eq_true, ite_false, Option.map_some, Option.getD_some]

theorem rear_central {k i a b} (H : Num S k i (.central a b)) {pair} (hp : embeddedCut (markedLoop S.real.sample) = some pair) : rear S k false = pair.1.boundary ∧ rear S k true = pair.2.boundary := by
  unfold rear
  rw [H.piece]
  simp only [Option.bind_some, request_eq, hp, Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false, ite_true, and_self]

/-- The frontier of a piece is the rim of its first state. -/
theorem front_state (hF : S.Fit) {k i r} (H : Num S k i r) : ∃ z, Stt S r.address (pc S i r).first = some z ∧ front S k = z.disk.boundary := by
  have hV := (adm hF).valid i r H.2
  by_cases hj : r.isJump = true
  · obtain ⟨z, e, h1, h2, h3, h4⟩ := P865.jump_before H.2 hj hV
    refine ⟨z, h1, ?_⟩
    unfold front
    rw [H.piece]
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;> simp only [Option.bind_some, request_eq, h3, Option.map_some, Option.getD_some]
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.1
    refine ⟨z, ?_, ?_⟩
    · cases r <;> first | exact hz | exact absurd rfl hj
    · unfold front
      rw [H.piece]
      cases r with
      | terminal n t =>
        have : (pc S i (.terminal n t)).after = some z := hz
        simp only [Option.bind_some, request_eq, this, Option.map_some, Option.getD_some]
      | bridge | face | chunk => exact absurd rfl hj
      | _ => simp only [Option.bind_some, request_eq, hz, Option.map_some, Option.getD_some]

/-! ### Roots -/

theorem cons_name {i r d} (hd : d ∈ Cs S i r) : ∃ c, mosaicCaller S.real.sample r.address = some c ∧ d ∈ nameDarts S.real.sample r.address := by
  have key : ∀ m, d ∈ St S.real.sample r.address m → ∃ c', mosaicCaller S.real.sample r.address = some c' ∧ d ∈ nameDarts S.real.sample r.address := fun m hm => by
    obtain ⟨z, hz, -⟩ := id hm
    obtain ⟨c', hc'⟩ := P1118.caller_of_state hz
    exact ⟨c', hc', st_sub hc' _ hm⟩
  rcases cons_kind hd with ⟨-, l, -, -, h⟩ | ⟨-, h⟩ | ⟨-, e, -, h, -⟩
  · exact key _ (at_sub _ h)
  · exact key _ h
  · exact key _ (at_sub _ h)

/-- What `P2246.Gap1` asks for, without the clause about the frontier of E. -/
def Born (S : Scene) (k : ℕ) (d : Bool) (a a' : Spot) (v w : ℕ) : Prop :=
  ∃ E c, Door S E c ∧ Prior S E k ∧ Next d (rear S E c) v w ∧ Here S E a a' v w

theorem next_mem {d l v w} (h : Next d l v w) : v ∈ l := by
  cases d
  · exact Cyc.mem' (l := l) h
  · exact Cyc.mem (l := l) h

/-- **Neighbours on a root disk** were born at the central ring. -/
theorem root (hF : S.Fit) {k d a a' t w n c} (ha : S.flag a = some t) (hn : n = [] ∨ n = [0]) (hc : mosaicCaller S.real.sample n = some c)
    (h : Next d c.disk.boundary (label S t) w) : Born S k d a a' (label S t) w := by
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  obtain ⟨x1, x2⟩ := exact_cut hp
  obtain ⟨i1, i2⟩ := P505.embeddedCut_injective _ hp
  have hd := (P874.central_split S.real.sample hp).1
  obtain ⟨b, hb, hx, hi, hdis⟩ : ∃ b : Bool, c.disk = (if b then pair.2 else pair.1) ∧ Exact c.disk ∧ Function.Injective c.disk.dart ∧
      ∀ s, .inl s ∉ range c.disk.dart → bs S.map s ∈ range c.disk.dart → .inl s ∉ range pair.1.dart ∪ range pair.2.dart := by
    rcases hn with rfl | rfl
    · have : c = freshCaller S.real.sample.2.1 pair.1 true := by
        have : mosaicCaller S.real.sample [] = some (freshCaller S.real.sample.2.1 pair.1 true) := by simp [mosaicCaller, hp]
        exact Option.some.inj (hc.symm.trans this)
      subst this
      exact ⟨false, rfl, x1, i1, fun s h1 h2 h3 => h3.elim h1 fun h3 => disjoint_left.1 hd h2 (base_mem x2 h3)⟩
    · have : c = freshCaller S.real.sample.2.1 pair.2 true := by
        have : mosaicCaller S.real.sample [0] = some (freshCaller S.real.sample.2.1 pair.2 true) := by simp [mosaicCaller, hp, descendMosaicCaller]
        exact Option.some.inj (hc.symm.trans this)
      subst this
      exact ⟨true, rfl, x2, i2, fun s h1 h2 h3 => h3.elim (fun h3 => disjoint_left.1 hd (base_mem x1 h3) h2) h1⟩
  obtain ⟨g1, g2⟩ := (bd_iff hx hi).1 (next_mem h)
  have hout := hdis t g2 g1
  obtain ⟨i, r, H, hs⟩ := num_of_flag ha
  have hcen : ∃ x y, r = .central x y := by
    by_contra hcen
    obtain ⟨c', hc', h1⟩ := cons_name (H.side_cons hF (fun x y h => hcen ⟨x, y, h⟩) hs)
    exact hout (P865.in_roots hp hc' h1)
  obtain ⟨x, y, rfl⟩ := hcen
  have hC : Central S a.1 := ⟨x, y, H.req⟩
  refine ⟨a.1, b, .inr (.inr (.inr hC)), .inl hC, ?_, ?_⟩
  · obtain ⟨r1, r2⟩ := rear_central H hp
    cases b
    · rw [r1]; rw [hb] at h; exact h
    · rw [r2]; rw [hb] at h; exact h
  · rintro (⟨_, _, hr⟩ | ⟨_, _, _, _, hr⟩) <;> rw [H.req] at hr <;> cases hr

/-! ### Steps -/
section steps
variable {k i₀ : ℕ} {r₀ : MosaicRequest} {d₀ : TutteSide S.map}

/-- A disk in which k works is cut off at the step L of n. -/
def Cuts (S : Scene) (r₀ : MosaicRequest) (n : S12.Address) (L : ℕ) : Prop :=
  ∃ s e, Under (child n s) r₀.address ∧ (Trc S n)[L]? = some e ∧ nameDarts S.real.sample (child n s) = range e.child.dart ∧ ∃ c, mosaicCaller S.real.sample (child n s) = some c

/-- The state L of n is the last one of this caller which contains the place where k works. -/
def Ends (S : Scene) (i₀ : ℕ) (r₀ : MosaicRequest) (n : S12.Address) (L : ℕ) : Prop := (n = r₀.address ∧ L = (pc S i₀ r₀).first) ∨ Cuts S r₀ n L

theorem Cuts.above {n L l} (h : Cuts S r₀ n L) (hl : l ≤ L) : Above S i₀ r₀ n l := by
  obtain ⟨s, e, h1, h2, h3, h4⟩ := h; exact .inr ⟨s, L, e, h1, h2, h3, h4, hl⟩

theorem Ends.above {n L l} (h : Ends S i₀ r₀ n L) (hl : l < L) : Above S i₀ r₀ n l := by
  rcases h with ⟨h, rfl⟩ | h
  · exact .inl ⟨h, hl⟩
  · exact h.above hl.le

theorem Own.cut (O : Own S k i₀ r₀ d₀) {n L} (h : Cuts S r₀ n L) {e} (he : (Trc S n)[L]? = some e) : d₀ ∈ range e.child.dart := by
  obtain ⟨s, e', h1, h2, h3, -⟩ := h
  cases h2.symm.trans he
  obtain ⟨z, hz, -⟩ := id O.mem
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  exact h3 ▸ (P865.under_some h1 hc).choose_spec.2 (st_sub hc _ O.mem)

theorem Own.elder (O : Own S k i₀ r₀ d₀) {n l} (hA : Above S i₀ r₀ n l) {E i r} (H : Num S E i r) (hn : r.address = n) (hf : (pc S i r).first ≤ l) : Elder S E k := by
  refine ⟨_, _, H.piece, O.num.piece, ?_⟩
  unfold Older
  rw [request_eq, request_eq, hn]
  have hu := P865.Under.length hA.under
  refine ⟨List.prefix_iff_eq_take.2 hu.2.symm, fun h => ?_⟩
  rcases hA with ⟨-, h1⟩ | ⟨s, m, e, h1, -⟩
  · omega
  · have := (P865.Under.length h1).1
    rw [P873.child_length, ← h] at this
    omega

theorem first_last (hF : S.Fit) {k i r} (H : Num S k i r) : (pc S i r).first ≤ (pc S i r).last := by
  cases r with
  | sweep => exact (H.swept hF).choose_spec.choose_spec.lt.le
  | terminal => exact le_rfl
  | fresh => exact le_rfl
  | central => exact le_rfl
  | _ => simp only [readMosaicPiece]; split <;> simp

/-- A sweep which contains a step above k ends before k begins. -/
theorem Own.stop (hF : S.Fit) (O : Own S k i₀ r₀ d₀) {n L l} (hE : Ends S i₀ r₀ n L) (hl : l < L) {E i a b} (H : Num S E i (.sweep n a b)) (hne : E ≠ k)
    (h1 : (pc S i (.sweep n a b)).first ≤ l) : (pc S i (.sweep n a b)).last ≤ L := by
  by_contra hlt
  rcases hE with ⟨hn, rfl⟩ | hC
  · have hii : i ≠ i₀ := fun h => hne (K19.member_unique hF H.1 (h ▸ O.num.1))
    have hS := (adm hF).separate i _ i₀ r₀ H.2 O.num.2 hii
    have hfl := first_last hF O.num
    unfold MosaicPiece.Separate at hS
    rw [request_eq, request_eq] at hS
    cases r₀ with
    | central x y => exact O.notCentral ⟨x, y, rfl⟩
    | fresh m => exact Nat.not_lt_zero _ hl
    | terminal m t => exact hlt (hS hn)
    | _ =>
      rcases hS hn with h | h | h
      · exact hlt h
      · have h : (pc S i₀ _).last ≤ (pc S i (.sweep n a b)).first := h
        omega
      · exact absurd h.1 (by simp [MosaicRequest.isJump])
  · obtain ⟨s, e, -, he, -⟩ := id hC
    exact O.off H hne he (O.cut hC he) (by omega) (.inr ⟨⟨_, _, _, rfl⟩, not_le.1 hlt⟩)

/-- **The piece which does the step leaves the neighbours behind.** -/
theorem finish (hF : S.Fit) (O : Own S k i₀ r₀ d₀) {n l e z} {d a a' v w} (hA : Above S i₀ r₀ n l) (he : (Trc S n)[l]? = some e) (hz : Stt S n l = some z) {E x} (U : User S E x)
    (h1 : x ∈ At S.real.sample n l) (h2 : x ∉ range e.child.dart) (hh : a.1 = E ∨ a'.1 = E ∨ (v ∈ z.disk.boundary ∧ w ∈ z.disk.boundary))
    (hN : (Cuts S r₀ n l ∧ Next d e.child.boundary v w) ∨
      ∃ L, l < L ∧ Ends S i₀ r₀ n L ∧ ∀ m y, l < m → m ≤ L → Stt S n m = some y → Next d y.disk.boundary v w) : Born S k d a a' v w := by
  obtain ⟨hs, i, r, H, hd⟩ := U
  obtain ⟨hne, hn, K⟩ := O.owner hF hA he h1 h2 H hd
  rcases K with ⟨⟨n', b, b', rfl⟩, k1, k2⟩ | ⟨hj, k1⟩
  · obtain rfl : n' = n := hn
    have hel := O.elder hA H rfl k1
    rcases hN with ⟨hC, -⟩ | ⟨L, hL, hE, hN⟩
    · exact (O.off H hne he (O.cut hC he) k1 (.inr ⟨⟨_, _, _, rfl⟩, k2⟩)).elim
    · obtain ⟨y, y', W⟩ := H.swept hF
      refine ⟨E, false, .inl ⟨⟨_, _, _, H.req⟩, rfl⟩, .inr ⟨hel, hs⟩, ?_, ?_⟩
      · rw [rear_sweep H W.after]
        exact hN _ _ k2 (O.stop hF hE hL H hne k1) W.after
      · rintro (⟨_, _, hr⟩ | ⟨_, _, _, _, hr⟩) <;> rw [H.req] at hr <;> cases hr
  · subst hn
    have hel := O.elder hA H rfl k1.le
    subst k1
    obtain ⟨r1, r2, r3⟩ := rear_jump hF H hj he hz
    have hdoor : ∀ c, Door S E c := fun c => by
      rcases hj with hj | ⟨b, ε, rfl⟩
      · refine .inr (.inr (.inl ?_))
        cases r <;> simp only [isRing, Bool.false_eq_true] at hj
        · exact .inl ⟨_, _, H.req⟩
        · exact .inr ⟨_, _, _, _, H.req⟩
      · exact .inr (.inl ⟨_, _, H.req⟩)
    have hhere : Here S E a a' v w := fun _ => by rw [r3]; exact hh
    rcases hN with ⟨-, hN⟩ | ⟨L, hL, -, hN⟩
    · exact ⟨E, true, hdoor _, .inr ⟨hel, hs⟩, by rw [r2]; exact hN, hhere⟩
    · obtain ⟨c, hc⟩ := P1118.caller_of_trace he
      obtain ⟨-, -, -, -, -, hw⟩ := step_data hc he
      exact ⟨E, false, hdoor _, .inr ⟨hel, hs⟩, by rw [r1]; exact hN _ _ (Nat.lt_succ_self _) hL hw, hhere⟩

theorem last_fail {P : ℕ → Prop} : ∀ L, P L → (∀ m ≤ L, P m) ∨ ∃ l < L, ¬ P l ∧ ∀ m, l < m → m ≤ L → P m := by
  intro L
  induction L with
  | zero => intro h; exact .inl fun m hm => (Nat.le_zero.1 hm) ▸ h
  | succ L ih =>
    intro h
    by_cases hL : P L
    · rcases ih hL with h1 | ⟨l, h1, h2, h3⟩
      · exact .inl fun m hm => by rcases hm.eq_or_lt with rfl | hm; exacts [h, h1 m (by omega)]
      · exact .inr ⟨l, by omega, h2, fun m hm hm' => by rcases hm'.eq_or_lt with rfl | hm'; exacts [h, h3 m hm (by omega)]⟩
    · exact .inr ⟨L, by omega, hL, fun m hm hm' => (show m = L + 1 by omega) ▸ h⟩

theorem address_cases (n : S12.Address) : (n = [] ∨ n = [0]) ∨ ∃ m s, n = child m s := by
  induction n using List.reverseRecOn with
  | nil => exact .inl (.inl rfl)
  | append_singleton m s _ =>
    by_cases hm : m = []
    · subst hm
      rcases s with _ | s
      · exact .inl (.inr rfl)
      · exact .inr ⟨[], s, by simp [child]⟩
    · exact .inr ⟨m, s, by simp [child, hm]⟩

/-- `find` for both directions. -/
theorem find' {η : ℝ} {Z : Set ℂ} (X : Sound S η Z) {n l e z} (he : (Trc S n)[l]? = some e) (hz : Stt S n l = some z) {d} {a a' : Spot} {t u : Fl S} (ha : S.flag a = some t) (ha' : S.flag a' = some u)
    (hP : corner S d t u ∈ IGBlueprint.pt '' Z) {D : EmbeddedDisk S.map} (hD : D = e.child ∨ D = e.after.disk) (h : Next d D.boundary (label S t) (label S u)) (hn : ¬ Next d z.disk.boundary (label S t) (label S u)) :
    ∃ E x, User S E x ∧ x ∈ At S.real.sample n l ∧ x ∉ range e.child.dart ∧ (a.1 = E ∨ a'.1 = E ∨ (label S t ∈ z.disk.boundary ∧ label S u ∈ z.disk.boundary)) := by
  cases d
  · obtain ⟨E, x, g1, g2, g3, g4⟩ := find X he hz ha' ha hP hD h hn
    exact ⟨E, x, g1, g2, g3, by tauto⟩
  · exact find X he hz ha ha' hP hD h hn

/-- **Back along the states above k.** -/
theorem climb {η : ℝ} {Z : Set ℂ} (X : Sound S η Z) (O : Own S k i₀ r₀ d₀) {d} {a a' : Spot} {t u : Fl S} (ha : S.flag a = some t) (ha' : S.flag a' = some u)
    (hP : corner S d t u ∈ IGBlueprint.pt '' Z) : ∀ N n L z, n.length = N → Ends S i₀ r₀ n L → Stt S n L = some z → Next d z.disk.boundary (label S t) (label S u) →
      Born S k d a a' (label S t) (label S u) := by
  have hF := X.fit
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n L z hN hE hz h
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  have hlen := P1374.state_length (show (mosaicState S.real.sample n L).isSome from by rw [show mosaicState S.real.sample n L = _ from hz]; rfl)
  rcases last_fail (P := fun m => ∀ y, Stt S n m = some y → Next d y.disk.boundary (label S t) (label S u)) L (fun y hy => by cases hz.symm.trans hy; exact h) with h1 | ⟨l, h1, h2, h3⟩
  swap
  · -- a step of n
    obtain ⟨y, hy⟩ := not_forall.1 h2
    obtain ⟨hy, hy'⟩ := Classical.not_imp.1 hy
    have he := List.getElem?_eq_getElem (show l < (mosaicTrace S.real.sample n).length by omega)
    obtain ⟨-, -, -, -, -, hw⟩ := step_data hc he
    obtain ⟨E, x, g1, g2, g3, g4⟩ := find' X he hy ha ha' hP (.inr rfl) (h3 _ (Nat.lt_succ_self l) h1 _ hw) hy'
    exact finish hF O (hE.above h1) he hy g1 g2 g3 g4 (.inr ⟨L, h1, hE, fun m y hm hm' hy => h3 m hm hm' y hy⟩)
  -- the first state of n
  have h0 := h1 0 (Nat.zero_le _) _ (P874.requestState_zero hc)
  rcases address_cases n with hn | ⟨m, s, rfl⟩
  · exact root hF ha hn hc h0
  obtain ⟨l, e, he, hd, hnm, -⟩ := P865.child_darts hc
  obtain ⟨c', hc'⟩ := P1118.caller_of_trace he
  obtain ⟨y, hy, -⟩ := step_data hc' he
  have hu : Under (child m s) r₀.address := by
    rcases hE with ⟨h, -⟩ | h
    · rw [h]; exact .refl
    · exact (Cuts.above (i₀ := i₀) h le_rfl).under
  have hC : Cuts S r₀ m l := ⟨s, e, hu, he, hnm, c, hc⟩
  have h0 : Next d e.child.boundary (label S t) (label S u) := hd ▸ h0
  by_cases hY : Next d y.disk.boundary (label S t) (label S u)
  · exact ih m.length (by rw [← hN, child_length]; omega) m l y rfl (.inr hC) hy hY
  · obtain ⟨E, x, g1, g2, g3, g4⟩ := find' X he hy ha ha' hP (.inl rfl) h0 hY
    exact finish hF O (hC.above le_rfl) he hy g1 g2 g3 g4 (.inl ⟨hC, h0⟩)
end steps

/-- Some piece leaves the two neighbours behind. -/
theorem born {η : ℝ} {Z : Set ℂ} (X : Sound S η Z) {k d} {a a' : Spot} {t u : Fl S} (ha : S.flag a = some t) (ha' : S.flag a' = some u) (hs : Solid S k)
    (hP : corner S d t u ∈ IGBlueprint.pt '' Z) (h : Beside S k d (label S t) (label S u)) : Born S k d a a' (label S t) (label S u) := by
  have hF := X.fit
  have h : Next d (front S k) (label S t) (label S u) := h
  by_cases hc : Central S k
  · obtain ⟨x, y, hr⟩ := hc
    obtain ⟨i, H⟩ := num_of_request hr
    obtain ⟨z, hz, hf⟩ := front_state hF H
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    have h0 := P874.requestState_zero hc
    cases hz.symm.trans h0
    exact root hF ha (.inl rfl) hc (hf ▸ h)
  · obtain ⟨i, r, x, O⟩ := own_of hF hs hc
    obtain ⟨z, hz, hf⟩ := front_state hF O.num
    exact climb X O ha ha' hP _ _ _ _ rfl (.inl ⟨rfl, rfl⟩) hz (hf ▸ h)

/-- **Birth of a corner.** -/
theorem Gap1_of : CriticalFK.P2246.Gap1 := by
  intro _ S η Z X k d a a' t u ha ha' hs hZ hb
  have hP : corner S d t u ∈ IGBlueprint.pt '' Z := hZ _ (by rw [dist_self]; linarith [X.pos])
  suffices ∀ n k, age S k < n → Solid S k → Beside S k d (label S t) (label S u) → ∃ E c, Door S E c ∧ Prior S E k ∧ Next d (rear S E c) (label S t) (label S u) ∧
      (¬ Central S E → ¬ Beside S E d (label S t) (label S u)) ∧ Here S E a a' (label S t) (label S u) from this _ k (Nat.lt_succ_self _) hs hb
  intro n
  induction n with
  | zero => intro k h; omega
  | succ n ih =>
    intro k hk hs hb
    obtain ⟨E, c, h1, h2, h3, h4⟩ := born X ha ha' hs hP hb
    by_cases hE : ¬ Central S E ∧ Beside S E d (label S t) (label S u)
    swap
    · exact ⟨E, c, h1, h2, h3, fun h h' => hE ⟨h, h'⟩, h4⟩
    obtain ⟨g1, g2⟩ := h2.resolve_left hE.1
    obtain ⟨E', c', k1, k2, k3⟩ := ih E (lt_of_lt_of_le (age_lt g1) (Nat.lt_succ_iff.1 hk)) g2 hE.2
    exact ⟨E', c', k1, k2.imp id fun h => ⟨h.1.trans g1, h.2⟩, k3⟩
end CriticalFK.P2276
