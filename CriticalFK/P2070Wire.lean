import CriticalFK.P2070Honest
import CriticalFK.P2070Chain
import CriticalFK.K16Wiring

/-! P2070: **the block has the same wiring in both codes** (`wire`): sides, order, neighbours in one ring and births of the pieces agree at one pair of realizations; after K16Table, K16Wiring (one code). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 I01.Wiring P866
open P865 (firstAt adm_of)
open P1629 (Slices)
open P1995 (SameForm SameRequest SameTime)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}

/-- `K16.slices_joined` for two chains with the same places in two lists. -/
theorem slices_joined2 {q q' : MosaicRequests} {mk mk' : MosaicTime → MosaicTime → MosaicRequest} {F F' : MosaicTime → ℕ} {o o' e e' : ℕ → ℕ} {t C} (h : Slices q mk t C) (h0 : F .start = 0) (h0' : F' .start = 0) :
    ∀ {t'}, Slices q' mk' t' C → (∀ i ∈ C, ∀ t u, q[i]? = some (mk t u) → o i = F t ∧ e i = F u ∧ F t < F u) →
    (∀ i ∈ C, ∀ t u, q'[i]? = some (mk' t u) → o' i = F' t ∧ e' i = F' u ∧ F' t < F' u) →
    (∀ i ∈ C, o i < F t ∧ o' i < F' t' ∧ e i ≤ F t ∧ e' i ≤ F' t') ∧ (∀ i ∈ C, (e i = F t ↔ e' i = F' t') ∧ (o i = 0 ↔ o' i = 0)) ∧
      ∀ i ∈ C, ∀ j ∈ C, (e i = o j ↔ e' i = o' j) := by
  induction h with
  | nil => intro t' _; simp
  | @slice t u C k hC hk ih =>
    intro u' h' h1 h2
    cases h' with
    | @slice t' _ _ _ hC' hk' =>
    obtain ⟨a, b, d⟩ := ih hC' (fun i hi => h1 i (List.mem_cons_of_mem _ hi)) fun i hi => h2 i (List.mem_cons_of_mem _ hi)
    obtain ⟨p1, p2, p3⟩ := h1 k List.mem_cons_self _ _ hk
    obtain ⟨r1, r2, r3⟩ := h2 k List.mem_cons_self _ _ hk'
    have z : F t = 0 ↔ F' t' = 0 := by
      cases hC with
      | nil => cases hC'; simp [h0, h0']
      | @slice t1 _ C1 k1 _ hk1 =>
        have := a k1 (by simp)
        omega
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := a i hi; omega
    · rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := a i hi; have := b i hi; omega
    · rcases List.mem_cons.1 hi with e1 | h3 <;> rcases List.mem_cons.1 hj with e2 | h4
      · rw [e1, e2]; omega
      · have := a j h4; rw [e1]; omega
      · have := a i h3; have := b i h3; rw [e2]; omega
      · exact d i h3 j h4

theorem central_chain (hf : SameForm (reqs c) (reqs c')) (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') {C} (h : Slices (reqs c) .central .stop C) : Slices (reqs c') .central .stop C :=
  let ⟨_, hb⟩ := slices_stop (β := Unit) (mk' := fun _ => .central) (marks_separate hx') (fun i t u hi => by
    obtain ⟨r', g1, g2, -⟩ := form_get hf hi
    cases r' with
    | central t' u' => exact ⟨(), t', u', g1, g2⟩
    | _ => exact g2.elim) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl) (fun i t u hi => central_cuts hx hi) h
  hb

theorem chunk_chain (hf : SameForm (reqs c) (reqs c')) (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') {n n' κ C} (h1 : Mate c c' n n') (h : Slices (reqs c) (.chunk n κ) .stop C) :
    ∃ b, Slices (reqs c') (.chunk n' b) .stop C :=
  slices_stop (mk' := fun κ => .chunk n' κ) (marks_separate hx') (fun i t u hi => by
    obtain ⟨r', g1, g2, -⟩ := form_get hf hi
    cases r' with
    | chunk a' κ' t' u' =>
      obtain rfl : a' = n' := (mate_inj hf (mate_address hf hi g1) h1).1 rfl
      exact ⟨κ', t', u', g1, g2⟩
    | _ => exact g2.elim) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ h => by simpa [I01.markAxis] using (congrArg (fun z => z.2.2.1) h)) (fun i t u hi => chunk_cuts hx hi) h

section links
variable (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') {i j : ℕ} {r s r' s' : MosaicRequest}
include K hx hx'

theorem right_mate (hi : (reqs c)[i]? = some r) (hi' : (reqs c')[i]? = some r') (h : FoundRight (readMosaicPiece x P (reqs c) m i r)) : FoundRight (readMosaicPiece x' P' (reqs c') m' i r') := by
  unfold FoundRight at h ⊢
  rw [P865.request_eq] at h ⊢
  have g := (K.form.form i _ _ hi hi').1
  have key : r.isJump = true → (∃ e ∈ (readMosaicPiece x P (reqs c) m i r).events, e.step.side = .right) → ∃ e ∈ (readMosaicPiece x' P' (reqs c') m' i r').events, e.step.side = .right := by
    rintro hr ⟨e, he, hs⟩
    obtain ⟨e1, h1, h2⟩ := K16.jump_one hx hi hr
    obtain ⟨e2, h3, h4⟩ := K16.jump_one hx' hi' (by rw [SR.jump g]; exact hr)
    erw [h1, List.mem_singleton] at he
    subst he
    have := (K.walk _ _ _ _ _ _ hx hx').side i r hi hr
    rw [h2, h4] at this
    refine ⟨e2, by erw [h3]; exact List.mem_singleton_self _, ?_⟩
    rw [← hs]
    exact (Option.some.inj this).symm
  cases r <;> cases r' <;> first | exact h.elim | exact g.elim | exact key rfl h

theorem older_mate (hi : (reqs c)[i]? = some r) (hj : (reqs c)[j]? = some s) (hi' : (reqs c')[i]? = some r') (hj' : (reqs c')[j]? = some s')
    (h : Older (readMosaicPiece x P (reqs c) m i r) (readMosaicPiece x P (reqs c) m j s)) : Older (readMosaicPiece x' P' (reqs c') m' i r') (readMosaicPiece x' P' (reqs c') m' j s') := by
  unfold Older at h ⊢
  rw [P865.request_eq, P865.request_eq] at h ⊢
  have g := (K.form.form i _ _ hi hi').1
  have g' := (K.form.form j _ _ hj hj').1
  have M := mate_address K.form hi hi'
  have M' := mate_address K.form hj hj'
  refine ⟨(prefix_iff K.form M' M).1 h.1, fun ha => ?_⟩
  have ha0 := (mate_inj K.form M M').2 ha
  have h2 := h.2 ha0
  have hs : moves s = true := by
    by_contra hs
    rw [K16.first_still (i := j) (by simpa using hs)] at h2
    omega
  have hs' : moves s' = true := by rw [SR.moves g']; exact hs
  rw [← P865.firstAt_eq hj] at h2
  rw [← P865.firstAt_eq hj']
  by_cases hr : moves r = true
  · rw [← P865.firstAt_eq hi] at h2
    rw [← P865.firstAt_eq hi']
    have := (K.walk _ _ _ _ _ _ hx hx').order j i s r hj hi hs hr ha0.symm
    rw [P1803.firstStep_eq hi, P1803.firstStep_eq hj, P1803.firstStep_eq hi', P1803.firstStep_eq hj'] at this
    simp only [P866.reqs, P865.reqs] at this h2 ⊢
    omega
  · rw [K16.first_still (i := i) (by rw [SR.moves g]; simpa using hr)]
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := zero_mate K.symm hx' hx hj' hs' h0
    exact absurd h2 (by rw [show firstAt x P m (reqs c) j = 0 from this]; exact Nat.not_lt_zero _)

theorem born_mate (hi : (reqs c)[i]? = some r) (hj : (reqs c)[j]? = some s) (hi' : (reqs c')[i]? = some r') (hj' : (reqs c')[j]? = some s')
    (h : Wiring.Born (readMosaicPiece x P (reqs c) m i r) (readMosaicPiece x P (reqs c) m j s)) : Wiring.Born (readMosaicPiece x' P' (reqs c') m' i r') (readMosaicPiece x' P' (reqs c') m' j s') := by
  have ha : Known c s.address := ⟨s, List.mem_of_getElem? hj, List.prefix_rfl⟩
  have g := (K.form.form i _ _ hi hi').1
  obtain ⟨e, he, d, hd, hk⟩ := h
  rw [P865.request_eq] at hd
  by_cases hr : r.isJump = true
  · obtain ⟨e1, h1, h2⟩ := K16.jump_one hx hi hr
    erw [h1, List.mem_singleton] at he
    subst he
    have B := (K.walk _ _ _ _ _ _ hx hx').born i r j s s' s.address.length hi hr hj hj' le_rfl
    rw [List.take_length, ← (K.form.form j _ _ hj hj').2.2, List.take_length] at B
    obtain ⟨e2, d2, k1, k2, k3⟩ := B.1 ⟨e, d, h2, hd, hk⟩
    obtain ⟨e3, h3, h4⟩ := K16.jump_one hx' hi' (by rw [SR.jump g]; exact hr)
    cases k1.symm.trans h4
    exact ⟨e2, by erw [h3]; exact List.mem_singleton_self _, d2, by rw [P865.request_eq]; exact k2, k3⟩
  · exfalso
    cases r with
    | sweep n t u => exact K16.sweep_none K.normal hx hi ha hd he hk
    | bridge => exact hr rfl
    | face => exact hr rfl
    | chunk => exact hr rfl
    | _ => cases he

theorem joined_mate (hi : (reqs c)[i]? = some r) (hj : (reqs c)[j]? = some s) (hi' : (reqs c')[i]? = some r') (hj' : (reqs c')[j]? = some s')
    (h : Wiring.Joined (readMosaicPiece x P (reqs c) m i r) (readMosaicPiece x P (reqs c) m j s)) : Wiring.Joined (readMosaicPiece x' P' (reqs c') m' i r') (readMosaicPiece x' P' (reqs c') m' j s') := by
  unfold Wiring.Joined at h ⊢
  rw [P865.request_eq, P865.request_eq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have g := (K.form.form i _ _ hi hi').1
  have g' := (K.form.form j _ _ hj hj').1
  have M := mate_address K.form hi hi'
  have M' := mate_address K.form hj hj'
  refine ⟨by rw [SR.chunk g]; exact h1, by rw [SR.chunk g']; exact h2, (mate_inj K.form M M').1 h3, ?_⟩
  have H := K.normal.form
  have A : P865.Adm x P (reqs c) m := adm_of hx.1
  have A' : P865.Adm x' P' (reqs c') m' := adm_of hx'.1
  have noface : ∀ {k : ℕ} {r : MosaicRequest}, (reqs c)[k]? = some r → r.isChunk = true → (∃ t u, r = .central t u) ∨ ∃ a κ t u, r = .chunk a κ t u := fun {k r} hk hr => by
    cases r with
    | central t u => exact .inl ⟨t,u,rfl⟩
    | chunk a κ t u => exact .inr ⟨a,κ,t,u,rfl⟩
    | face a κ => exact absurd rfl ((H.plain _ (List.mem_of_getElem? hk) a).2 κ)
    | _ => cases hr
  have last1 : ∀ {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (_ : P865.Adm x P (reqs c) m) {k : ℕ} {a κ t u}, (reqs c)[k]? = some (.chunk a κ t u) →
      (readMosaicPiece x P (reqs c) m k (.chunk a κ t u)).last = (readMosaicPiece x P (reqs c) m k (.chunk a κ t u)).first + 1 := fun {c x P m} A {k a κ t u} hk => by
    obtain ⟨_, _, _, _, _, -, -, -, -, h, -⟩ := P865.ring_read (r := .chunk a κ t u) rfl (A.valid k _ hk); exact h
  let o : ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks), ℕ → ℕ := fun c x P m k => (((reqs c)[k]?).map fun r => (readMosaicPiece x P (reqs c) m k r).outerStart).getD 0
  let e : ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks), ℕ → ℕ := fun c x P m k => (((reqs c)[k]?).map fun r => (readMosaicPiece x P (reqs c) m k r).outerStop).getD 0
  rcases noface hi h1 with ⟨t, u, rfl⟩ | ⟨a, κ, t, u, rfl⟩ <;> rcases noface hj h2 with ⟨t', u', rfl⟩ | ⟨a', κ', t', u', rfl⟩
  · cases r' <;> first | exact g.elim | skip
    cases s' <;> first | exact g'.elim | skip
    rename_i t1 u1 t1' u1'
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨C, hC, hall⟩ := H.central
    have key : ∀ {c : FiniteChartCode} {x P m}, c.Realized x P m → ∀ i ∈ C, ∀ t u, (reqs c)[i]? = some (.central t u) →
        ((readMosaicPiece x P (reqs c) m i (.central t u)).outerStart = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ ∧
        (readMosaicPiece x P (reqs c) m i (.central t u)).outerStop = ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ ∧
          ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ < ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊) := fun {c x P m} hx i _ t u hi => by
      have hv := ((adm_of hx.1).valid i _ hi).2.2.2
      rw [P865.request_eq] at hv
      exact ⟨rfl, rfl, hv.2.2.2.2.2.2.1⟩
    obtain ⟨-, k1, k2⟩ := slices_joined2 (F := fun t => ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊) (F' := fun t => ⌊(palmBlue x' : ℝ) * mosaicTime m' t⌋₊)
      (o := o c x P m) (o' := o c' x' P' m') (e := e c x P m) (e' := e c' x' P' m') hC (by simp [mosaicTime]) (by simp [mosaicTime]) (central_chain K.form hx hx' hC)
      (fun k hk t u h => by simpa [o, e, h] using key hx k hk t u h) (fun k hk t u h => by simpa [o, e, h] using key hx' k hk t u h)
    have a1 := k2 i (hall i _ _ hi) j (hall j _ _ hj)
    have a2 := (k1 i (hall i _ _ hi)).1
    have a3 := (k1 j (hall j _ _ hj)).2
    simp only [o, e, hi, hj, hi', hj', Option.map_some, Option.getD_some, mosaicTime, mul_one, Nat.floor_natCast] at a1 a2 a3
    erw [K16.central_panel hx hi] at h6
    erw [K16.central_panel hx' hi']
    exact h6.imp a1.1 fun h => ⟨a2.1 h.1, a3.1 h.2⟩
  · exfalso
    have := last1 A hj
    have e1 : (readMosaicPiece x P (reqs c) m i (.central t u)).last = 0 := rfl
    omega
  · exfalso
    have := last1 A hi
    have e1 : (readMosaicPiece x P (reqs c) m j (.central t' u')).last = 0 := rfl
    omega
  · cases r' <;> first | exact g.elim | skip
    cases s' <;> first | exact g'.elim | skip
    rename_i b1 κ1 t1 u1 b2 κ2 t2 u2
    obtain rfl : a = a' := h3
    obtain rfl : b1 = b2 := (mate_inj K.form M M').1 rfl
    have W := K.walk _ _ _ _ _ _ hx hx'
    have o1 := W.order i j _ _ hi hj rfl rfl rfl
    have o2 := W.order j i _ _ hj hi rfl rfl rfl
    rw [P1803.firstStep_eq hi, P1803.firstStep_eq hj, P1803.firstStep_eq hi', P1803.firstStep_eq hj', P865.firstAt_eq hi, P865.firstAt_eq hj, P865.firstAt_eq hi', P865.firstAt_eq hj'] at o1 o2
    have hf' : (readMosaicPiece x' P' (reqs c') m' i (.chunk b1 κ1 t1 u1)).first = (readMosaicPiece x' P' (reqs c') m' j (.chunk b1 κ2 t2 u2)).first := by omega
    refine ⟨hf', by rw [last1 A' hi', last1 A' hj', hf'], ?_⟩
    obtain ⟨C, c1, c2, hC⟩ := K16.same_chain H hx hi hj (by rw [P865.firstAt_eq hi, P865.firstAt_eq hj]; exact h4)
    obtain ⟨b, hC'⟩ := chunk_chain K.form hx hx' M hC
    obtain ⟨_, _, c3⟩ := P1800.slices_get hC i c1
    cases hi.symm.trans c3
    obtain ⟨_, _, c4⟩ := P1800.slices_get hC' i c1
    cases hi'.symm.trans c4
    obtain ⟨_, _, c5⟩ := P1800.slices_get hC' j c2
    cases hj'.symm.trans c5
    obtain ⟨F, f0, f1⟩ := K16.chunk_panel hx hC
    obtain ⟨F', f0', f1'⟩ := K16.chunk_panel hx' hC'
    obtain ⟨-, k1, k2⟩ := slices_joined2 (F := F) (F' := F') (o := o c x P m) (o' := o c' x' P' m') (e := e c x P m) (e' := e c' x' P' m') hC f0 f0' hC'
      (fun k hk t u h => by have := f1 k hk t u h; simp only [o, e, h, Option.map_some, Option.getD_some]; exact ⟨this.1, this.2.1, this.2.2.1⟩)
      (fun k hk t u h => by have := f1' k hk t u h; simp only [o, e, h, Option.map_some, Option.getD_some]; exact ⟨this.1, this.2.1, this.2.2.1⟩)
    have a1 := k2 i c1 j c2
    have a2 := (k1 i c1).1
    have a3 := (k1 j c2).2
    simp only [o, e, hi, hj, hi', hj', Option.map_some, Option.getD_some] at a1 a2 a3
    erw [(f1 i c1 _ _ hi).2.2.2] at h6
    erw [(f1' i c1 _ _ hi').2.2.2]
    exact h6.imp a1.1 fun h => ⟨a2.1 h.1, a3.1 h.2⟩

/-- **The links agree.** -/
theorem link_mate (i j : ℕ) : linkAt c x P m i j = linkAt c' x' P' m' i j := by
  unfold linkAt
  have get : ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (k : ℕ), (finiteMosaicPieces x P c.key.requests m)[k]? =
      ((reqs c)[k]?).map (readMosaicPiece x P (reqs c) m k) := fun c x P m k => P865.pieces_get x P c.key.requests m k
  rw [get, get, get, get]
  have none' : ∀ k, (reqs c)[k]? = none → (reqs c')[k]? = none := fun k h => by rw [List.getElem?_eq_none_iff, K.form.length]; exact List.getElem?_eq_none_iff.1 h
  cases hi : (reqs c)[i]? with
  | none => rw [none' i hi]; rfl
  | some r =>
    obtain ⟨r', hi', -⟩ := form_get K.form hi
    cases hj : (reqs c)[j]? with
    | none => rw [none' j hj, hi']; rfl
    | some s =>
      obtain ⟨s', hj', -⟩ := form_get K.form hj
      rw [hi', hj']
      have K' := K.symm
      refine Prod.ext (decide_eq_decide.2 ?_) (Prod.ext (decide_eq_decide.2 ?_) (Prod.ext (decide_eq_decide.2 ?_) (decide_eq_decide.2 ?_)))
      · exact ⟨right_mate K hx hx' hi hi', right_mate K' hx' hx hi' hi⟩
      · exact ⟨older_mate K hx hx' hi hj hi' hj', older_mate K' hx' hx hi' hj' hi hj⟩
      · exact ⟨joined_mate K hx hx' hi hj hi' hj', joined_mate K' hx' hx hi' hj' hi hj⟩
      · exact ⟨born_mate K hx hx' hi hj hi' hj', born_mate K' hx' hx hi' hj' hi hj⟩
end links

/-- The ends of the interfaces agree: they are read from the ports. -/
theorem ends_mate (K : Kin c c') (i j : ℕ) : Wiring.ends c i j = Wiring.ends c' i j := by
  have h : ∀ l p q, endIn c l p q = endIn c' l p q := fun l p q => by
    unfold endIn portPlace
    rw [K.ports, K.ports_eq, K.ports_eq]
  unfold Wiring.ends
  simp only [h]

/-- **The block has the same wiring in both codes.** -/
theorem wire (K : Kin c c') (hL : P1800.Large c) (hL' : P1800.Large c') (b : Fin c.blocks) (b' : Fin c'.blocks) (hb : b'.val = b.val) : blockWiring ⟨c, b⟩ = blockWiring ⟨c', b'⟩ := by
  obtain ⟨x, P, m, hx⟩ := K.real
  obtain ⟨x', P', m', hx'⟩ := K.real'
  refine K16.wiring_of_sample (q := ⟨c, b⟩) (q' := ⟨c', b'⟩) K.normal hL K.normal' hL' hx hx' ?_ ?_
  · unfold K16.tableAt
    dsimp only
    rw [K.groups, hb]
    simp only [link_mate K hx hx']
  · dsimp only
    rw [K.groups, hb]
    simp only [ends_mate K]

end CriticalFK.P2070
