import CriticalFK.P1473Rim
import CriticalFK.P1683Cover
import CriticalFK.P1824Defs

/-! P1473: at a late stage every flag has a corner in the cell of a sweep or of a terminal. Every disk of the plan which no
sweep swallows has a terminal; so a vertex on its boundary is followed until a sweep or the terminal takes it. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1473
open I01 S03 ST1 P872 P873 P875 P1514 P1376
open P865 hiding reqs
open P1683 (Clean reqs covered jump_data)

/-- The union of the cells of sweeps and terminals. -/
def Body (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) : Set (FlagSphere (representative x.2.1.1.1).1.val) :=
  {y | ∃ i r, q[i]? = some r ∧ P1824.Solid r ∧ y ∈ (readMosaicPiece x P q m i r).cell}

/-- The disk lies in a disk which a sweep or a terminal swallows. -/
def Taken (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (n : S12.Address) : Prop :=
  ∃ a s i r, Occurs q (child a s) ∧ Under (child a s) n ∧ Covers x P m q i r a (birthStep x a s)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode}

theorem covers_body {q : MosaicRequests} {i r n l} (h : Covers x P m q i r n l) : (readMosaicPiece x P q m i r).cell ⊆ Body x P m q := by
  obtain ⟨h0, ⟨⟨u, v, rfl⟩, -⟩ | ⟨⟨u, rfl⟩, -⟩⟩ := h <;> exact fun y hy => ⟨i, _, h0, trivial, hy⟩

/-- A swallowed flag has a corner in the body. -/
theorem range_body {q : MosaicRequests} {i r n l t} (h : Covers x P m q i r n l) (ht : P874.flagRange x t ⊆ (readMosaicPiece x P q m i r).cell) :
    ∃ k : Fin 3, flagInclusion (representative x.2.1.1.1).1.val t (triangleCorner k) ∈ Body x P m q :=
  ⟨0, covers_body h (ht ⟨_, rfl⟩)⟩

theorem sweep_end {q : MosaicRequests} {i n t u} (h0 : q[i]? = some (.sweep n t u))
    (hv : (readMosaicPiece x P q m i (.sweep n t u)).Valid P q m) : lastAt x P m q i ≤ (mosaicTrace x n).length := by
  rw [lastAt_eq h0]
  have h3 : (((mosaicTrace x n).drop (readMosaicPiece x P q m i (.sweep n t u)).first).take
    ((readMosaicPiece x P q m i (.sweep n t u)).last - (readMosaicPiece x P q m i (.sweep n t u)).first)).length =
    (readMosaicPiece x P q m i (.sweep n t u)).last - (readMosaicPiece x P q m i (.sweep n t u)).first := hv.2.2.2.2.2.2
  have h4 : (readMosaicPiece x P q m i (.sweep n t u)).first < (readMosaicPiece x P q m i (.sweep n t u)).last := hv.2.2.2.2.2.1
  rw [List.length_take, List.length_drop] at h3
  omega

theorem not_taken_root {q : MosaicRequests} : ¬ Taken x P m q [] ∧ ¬ Taken x P m q [0] := by
  constructor
  · rintro ⟨b, s, -, -, -, hu, -⟩
    have := hu.length.1; rw [child_length] at this; simp at this
  · rintro ⟨b, s, -, -, -, hu, -⟩
    have h1 := hu.length
    rw [child_length] at h1
    have hb : b = [] := List.length_eq_zero_iff.mp (by
      have h2 : b.length + 1 ≤ 1 := h1.1
      omega)
    subst hb
    have := h1.2
    simp [child] at this

theorem not_taken_child {q : MosaicRequests} {n s} (h : ¬ Taken x P m q n) (h' : ¬ ∃ i r, Covers x P m q i r n (birthStep x n s)) :
    ¬ Taken x P m q (child n s) := by
  rintro ⟨a, s', i, r, ho, hu, hc⟩
  rcases Relation.ReflTransGen.cases_tail hu with he | ⟨b, hb, s1, h1⟩
  · have h2 := congrArg (List.take n.length) he
    have hl := congrArg List.length he
    rw [child_length, child_length] at hl
    obtain rfl : n = a := by
      rw [child_take, show n.length = a.length by omega, child_take] at h2; exact h2
    obtain rfl := child_inj he
    exact h' ⟨i, r, hc⟩
  · have h2 := congrArg (List.take n.length) h1
    have hl := congrArg List.length h1
    rw [child_length, child_length] at hl
    obtain rfl : n = b := by
      rw [child_take, show n.length = b.length by omega, child_take] at h2; exact h2
    exact h ⟨a, s', i, r, ho, hb, hc⟩

/-- **A named disk which nothing swallows has a terminal.** -/
theorem has_terminal {q : MosaicRequests} (A : Adm x P q m) (S : Sit x P q m) {n} (hn : Named q n) (hT : ¬ Taken x P m q n) :
    ∃ (i : ℕ) (u : MosaicTime), q[i]? = some (.terminal n u) := by
  have B := births_of S A.unique
  obtain ⟨d, hd⟩ := S.caller hn
  obtain ⟨u, hu, -, hu2⟩ := last_label (y := x) (P' := P) (m := m) (q := q) n (mosaicTrace x n).length
  obtain ⟨l, e, t, a1, a2, a3, a4, a5⟩ := S.flag n hn u hu
  have hlen := (List.getElem?_eq_some_iff.mp a2).1
  rcases who A S B hn (child_at hd a2 a3) with ⟨i, r, h⟩ | ⟨s, ho, hb, -⟩ | h | ⟨i, r, -, -, -, -, -, h⟩
  · have hw := h.works
    obtain ⟨h0, ⟨⟨t1, u1, rfl⟩, h1, h2⟩ | ⟨⟨u1, rfl⟩, h1⟩⟩ := h
    · have h3 := hu2 (.last i) ⟨_, hw⟩ (lt_of_le_of_lt a1 h2)
      have h4 := sweep_end h0 (S.valid i _ h0)
      change _ < lastAt x P m q i at h3
      omega
    · exact ⟨i, u1, h0⟩
  · have h1 := a5 s ho hb
    have h2 := hu2 (.after s) ho (by rw [← h1]; exact Nat.lt_succ_self _)
    change _ < birthStep x n s + 1 at h2
    omega
  · exact (hT h).elim
  · exact (h e a2 a3).elim

/-- **At a designated jump the child is a disk of the plan.** -/
theorem born (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) {n i r} (hn : Named (reqs c) n) (hT : ¬ Taken x P m (reqs c) n)
    (hi : (reqs c)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (hcv : ¬ ∃ i' r', Covers x P m (reqs c) i' r' n (firstAt x P m (reqs c) i)) :
    ∃ s, Occurs (reqs c) (child n s) ∧ birthStep x n s = firstAt x P m (reqs c) i := by
  obtain ⟨d, z, e0, hd, -, -, -, -, hl⟩ := jump_data A hi ha hj
  have hw : ∃ r, Works (reqs c) n i r := ⟨r, hi, ha, .inr (.inl hj)⟩
  obtain ⟨l, e, t, a1, a2, a3, a4, -⟩ := S.flag n hn (.first i) hw
  have h1 := a4 (.last i) hw (by change firstAt x P m _ i < lastAt x P m _ i; omega)
  change l < lastAt x P m _ i at h1
  change firstAt x P m _ i ≤ l at a1
  obtain rfl : firstAt x P m (reqs c) i = l := by omega
  rcases who A S (births_of S A.unique) hn (child_at hd a2 a3) with h | ⟨s, ho, hb, -⟩ | h | ⟨_, _, -, -, -, -, -, h⟩
  · exact (hcv h).elim
  · exact ⟨s, ho, hb⟩
  · exact (hT h).elim
  · exact (h e a2 a3).elim

/-- The child of a designated jump has a boundary, and what is known of the disks of the plan holds for it. -/
theorem born_rim (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) {n i r} (hn : Named (reqs c) n) (hT : ¬ Taken x P m (reqs c) n)
    (hi : (reqs c)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (hcv : ¬ ∃ i' r', Covers x P m (reqs c) i' r' n (firstAt x P m (reqs c) i)) {B}
    (H : ∀ s, Occurs (reqs c) (child n s) → ¬ Taken x P m (reqs c) (child n s) → ∀ z, mosaicState x (child n s) 0 = some z → Rim z.disk B)
    {e} (he : (mosaicTrace x n)[firstAt x P m (reqs c) i]? = some e) : 0 < e.child.filling.1 ∧ Rim e.child B := by
  obtain ⟨s, ho, hb⟩ := born A S hn hT hi ha hj hcv
  obtain ⟨d, hd⟩ := S.caller (named_of_occurs ho)
  obtain ⟨e', -, -, he', hde, -⟩ := birth_data hd
  rw [hb] at he'
  obtain rfl := Option.some.inj (he.symm.trans he')
  have hz := P874.requestState_zero hd
  have hnt : ¬ Taken x P m (reqs c) (child n s) := not_taken_child hT (by rw [hb]; exact hcv)
  constructor
  · obtain ⟨l, e1, -, -, h1, -⟩ := S.flag _ (named_of_occurs ho) .zero trivial
    obtain ⟨z, hz', hpe, -⟩ := step_data hd (List.getElem?_eq_getElem (i := 0)
      (lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp h1).1))
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    have := P874.valid_pos hpe.1
    change 0 < d.disk.filling.1 at this
    rwa [hde] at this
  · have := H s ho hnt _ hz
    change Rim d.disk B at this
    rwa [hde] at this

/-- **Every vertex on the boundary of a disk of the plan lies in the body.** -/
theorem rim_all (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) (C : Clean x P (reqs c) m) : ∀ (k : ℕ) (n : S12.Address),
    Named (reqs c) n → ((reqs c).map fun r => r.address.length).sum + 2 ≤ n.length + k → ¬ Taken x P m (reqs c) n →
      ∀ l z, mosaicState x n l = some z → Rim z.disk (Body x P m (reqs c)) := by
  intro k
  induction k with
  | zero => intro n hn hk; have := named_length hn; omega
  | succ k ih =>
    intro n hn hk hT
    obtain ⟨d, hd⟩ := S.caller hn
    obtain ⟨i0, u0, h0⟩ := has_terminal A S hn hT
    obtain ⟨z0, hz0⟩ := terminal_state (S.valid i0 _ h0)
    have hc0 := (terminal_cell hz0).1
    rw [← firstAt_eq h0] at hz0
    have base : ∀ l z, firstAt x P m (reqs c) i0 ≤ l → mosaicState x n l = some z → Rim z.disk (Body x P m (reqs c)) := by
      intro l z hl hz b _
      obtain ⟨b0, hb0⟩ := (state_anti hd hl hz0 hz).2 ⟨b, rfl⟩
      rw [← hb0]
      exact ⟨i0, _, h0, trivial, hc0 ▸ P1284.origin_mem_cell z0.disk b0⟩
    have main : ∀ r l z, firstAt x P m (reqs c) i0 ≤ l + r → mosaicState x n l = some z → Rim z.disk (Body x P m (reqs c)) := by
      intro r
      induction r with
      | zero => exact fun l z hl hz => base l z hl hz
      | succ r ihr =>
        intro l z hl hz
        by_cases hlT : firstAt x P m (reqs c) i0 ≤ l
        · exact base l z hlT hz
        rw [not_le] at hlT
        have step : ∀ e, (mosaicTrace x n)[l]? = some e → (0 < e.child.filling.1 ∨ activeEdgeTrace z ⊆ Body x P m (reqs c)) →
            Rim e.child (Body x P m (reqs c)) → Rim z.disk (Body x P m (reqs c)) := by
          intro e he h1 h2
          obtain ⟨z', hz', hpe, hx, -, hs⟩ := step_data hd he
          obtain rfl := Option.some.inj (hz.symm.trans hz')
          exact event_rim hx (vert_state hz) hpe h1 h2 (ihr (l + 1) _ (by omega) hs)
        by_cases hcv : ∃ i r, Covers x P m (reqs c) i r n l
        · obtain ⟨i, r, hcv⟩ := hcv
          have hb := covers_body hcv
          obtain ⟨hi, ⟨⟨t, u, rfl⟩, h1, h2⟩ | ⟨⟨u, rfl⟩, h1⟩⟩ := hcv
          · have hlen := sweep_end hi (S.valid i _ hi)
            have he := List.getElem?_eq_getElem (lt_of_lt_of_le h2 hlen)
            rw [firstAt_eq hi] at h1
            rw [lastAt_eq hi] at h2
            have hsub := (sweep_covers hd P (reqs c) m i t u h1 h2 he hz).trans hb
            exact step _ he (.inr ((P1312.active_exposed.trans subset_union_right).trans hsub))
              (rim_cell _ (subset_union_left.trans hsub))
          · rw [terminal_unique A hi h0] at h1; omega
        · obtain ⟨i, r, ⟨hi, ha, hk'⟩, h1, h2⟩ := covered A S C hn (T := firstAt x P m (reqs c) i0)
            (fun i u hi => by rw [terminal_unique A hi h0]) hT l hlT
          rcases hk' with hk' | hk'
          · refine (hcv ⟨i, r, hi, .inl ⟨?_, h1, h2⟩⟩).elim
            cases r <;> simp [MosaicRequest.isSweep] at hk'
            subst ha
            exact ⟨_, _, rfl⟩
          · obtain ⟨-, -, e, -, -, he, -, -, h3⟩ := jump_data A hi ha hk'
            obtain rfl : firstAt x P m (reqs c) i = l := by omega
            obtain ⟨g1, g2⟩ := born_rim A S hn hT hi ha hk' hcv (B := Body x P m (reqs c)) (fun s ho hnt z hz =>
              ih (child n s) (named_of_occurs ho) (by rw [child_length]; omega) hnt 0 z hz) he
            exact step e he (.inl g1) g2
    exact fun l z hz => main (firstAt x P m (reqs c) i0) l z (Nat.le_add_left _ _) hz

/-- **Every flag has a corner in the cell of a sweep or of a terminal.** -/
theorem covers_all (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) (C : Clean x P (reqs c) m) : P1824.Covers c x P m := by
  intro t
  suffices h : ∃ k : Fin 3, flagInclusion (representative x.2.1.1.1).1.val t (triangleCorner k) ∈ Body x P m (reqs c) by
    obtain ⟨k, i, r, h1, h2, h3⟩ := h
    exact ⟨i, r, h1, h2, k, h3⟩
  have R := fun n hn => rim_all A S C _ n hn (Nat.le_add_left _ _)
  obtain ⟨i, r, hi, hcell⟩ := A.cover (centreOf x t)
  have hv := A.valid i r hi
  by_cases hr : IsCentral r
  · obtain ⟨t1, u1, rfl⟩ := hr
    obtain ⟨d, hd⟩ := S.caller (n := []) (.inl rfl)
    obtain ⟨d', hd'⟩ := S.caller (n := [0]) (.inr (.inl rfl))
    obtain ⟨pair, hp⟩ := cut_of hd
    have h1 : d = freshCaller x.2.1 pair.1 true := by simpa [mosaicCaller, hp] using hd.symm
    have h2 : d' = freshCaller x.2.1 pair.2 true := by simpa [mosaicCaller, hp, descendMosaicCaller] using hd'.symm
    have g1 : Rim d.disk (Body x P m (reqs c)) := R [] (.inl rfl) not_taken_root.1 0 _ (P874.requestState_zero hd)
    have g2 : Rim d'.disk (Body x P m (reqs c)) := R [0] (.inr (.inl rfl)) not_taken_root.2 0 _ (P874.requestState_zero hd')
    rw [h1] at g1
    rw [h2] at g2
    exact central_corner x hp hcell g1 g2
  obtain ⟨d, hd⟩ := caller_of hv hr
  have hn : Named (reqs c) r.address := named_of_occurs (occurs_of hi hr)
  have hd' := centre_name hd hv hr hcell
  by_cases hT : Taken x P m (reqs c) r.address
  · obtain ⟨a, s, i', r', ho, hu, hcv⟩ := hT
    obtain ⟨e, c', hc', -, k1, k2⟩ := below_birth hu hd
    exact range_body hcv ((swallow hc' (A.valid i' r' hcv.1) hcv).2 t (k2 (k1 hd')))
  have hat : ∀ l, (.inl t) ∈ At x r.address l → (∃ i r', Covers x P m (reqs c) i r' r.address l) →
      ∃ k : Fin 3, flagInclusion (representative x.2.1.1.1).1.val t (triangleCorner k) ∈ Body x P m (reqs c) := by
    rintro l hl ⟨i', r', hcv⟩
    exact range_body hcv ((swallow hd (A.valid i' r' hcv.1) hcv).2 t hl)
  rcases centre_cases hv hr hcell with ⟨hk, l, h1, h2, h3⟩ | ⟨⟨u, hk⟩, h2⟩ | ⟨hj, e, he, h2, h3⟩
  · exact hat l h3 ⟨i, r, hi, .inl ⟨hk, by rw [firstAt_eq hi]; exact h1, by rw [lastAt_eq hi]; exact h2⟩⟩
  · generalize r.address = n at *
    subst hk
    exact range_body (n := n) (l := firstAt x P m (reqs c) i) ⟨hi, .inr ⟨⟨u, rfl⟩, le_rfl⟩⟩ ((swallow_st hd hv le_rfl).2 t h2)
  · by_cases hcv : ∃ i' r', Covers x P m (reqs c) i' r' r.address (firstAt x P m (reqs c) i)
    · exact hat _ (by rw [firstAt_eq hi]; exact h2) hcv
    rw [← firstAt_eq hi] at he h2
    obtain ⟨z, hz, hpe, hx, -, hs⟩ := step_data hd he
    rcases at_cases hd he hz h2 with h | ⟨side, runs, hst, o, -, h⟩
    · exact (h3 h).elim
    · obtain ⟨-, g2⟩ := born_rim A S hn hT hi rfl hj hcv (B := Body x P m (reqs c)) (fun s ho hnt z hz =>
        R (child r.address s) (named_of_occurs ho) hnt 0 z hz) he
      exact face_corner hx (vert_state hz) hpe hst (h ⟨P874.centre, rfl⟩) g2 (R _ hn hT _ _ hs) (R _ hn hT _ _ hz)

end CriticalFK.P1473
#print axioms CriticalFK.P1473.covers_all
