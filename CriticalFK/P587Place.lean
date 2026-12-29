import CriticalFK.P587Skeleton

/-! Distinct original slots stay distinct in the polygons of a helper, and two targets with
long transmitted arcs which are separated in the disk are separated in the polygon. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P587
open I01 F14 S19

lemma dest_zero (q : ℕ) (w : Word) : slotDestination q 0 w = none := by
  cases w <;> simp [slotDestination]

lemma child_zero (q : ℕ) (a : Step) (w : Word) : childPerimeter q (a::w) 0 = a.child := by
  simp [childPerimeter, children]

lemma child_succ (q : ℕ) (a : Step) (w : Word) (u : ℕ) :
    childPerimeter q (a::w) (u+1) = childPerimeter (a.next q) w u := by
  simp [childPerimeter, children]

/-- One step: the slot is detached, or it goes on in the retained polygon. -/
def stepSlot (q s : ℕ) : Step → Option ℕ × ℕ
  | .bridge .left j => if s-1 < j then (some (s-1),0) else (none,s-(j+2))
  | .bridge .right j => if q < s+1+j then (some (s+j-q),0) else
      if q = s+1+j then (none,0) else (none,s % (q-(j+2)))
  | .face .left runs => (none,s+runs.length-2)
  | .face .right runs => (none,s % (q+runs.length-2))

lemma dest_cons {q s : ℕ} (hs : 0 < s) (a : Step) (w : Word) :
    slotDestination q s (a::w) = match (stepSlot q s a).1 with
      | some i => some (0,i)
      | none => (slotDestination (a.next q) (stepSlot q s a).2 w).map fun x => (x.1+1,x.2) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rcases a with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side
  · simp only [slotDestination, stepSlot, Nat.succ_sub_one, Step.next, Nat.succ_eq_add_one,
      Nat.sub_sub]
    split_ifs <;> rfl
  · simp only [slotDestination, stepSlot, Nat.succ_eq_add_one, Step.next, Nat.sub_sub]
    have h1 : i+1+1+j = i+2+j := by omega
    rw [h1]
    split_ifs with h2 h3
    · rfl
    · simp [dest_zero]
    · rfl
  · rfl
  · rfl

lemma right_fact {q s j : ℕ} (h : (stepSlot q s (.bridge .right j)).1 = none)
    (h' : (stepSlot q s (.bridge .right j)).2 ≠ 0) :
    s+1+j < q ∧ (stepSlot q s (.bridge .right j)).2 = s % (q-(j+2)) := by
  simp only [stepSlot] at h h' ⊢
  split_ifs at h h' ⊢ with h2 h3
  · exact absurd rfl h'
  · exact ⟨by omega,rfl⟩

lemma step_facts {q s s' : ℕ} {a : Step} (ha : a.Valid q) (hs : 0 < s) (hs' : 0 < s') (hq : s < q)
    (hq' : s' < q) :
    (∀ i, (stepSlot q s a).1 = some i → i < a.child) ∧
    ((stepSlot q s a).1 = none → (stepSlot q s a).2 ≠ 0 → (stepSlot q s a).2 < a.next q) ∧
    (∀ i, (stepSlot q s a).1 = some i → (stepSlot q s' a).1 = some i → s = s') ∧
    ((stepSlot q s a).1 = none → (stepSlot q s' a).1 = none → (stepSlot q s a).2 ≠ 0 →
      (stepSlot q s a).2 = (stepSlot q s' a).2 → s = s') := by
  have hmod : ∀ {x m : ℕ}, 0 < x → x ≤ m → x % m ≠ 0 → x % m = x := fun {x m} _ h1 h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · exact absurd (Nat.mod_self x) h2
    · exact Nat.mod_eq_of_lt h1
  rcases a with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side
  · obtain ⟨h1,-,-⟩ := ha
    simp only [stepSlot, Step.child, Step.next]
    split_ifs <;> simp <;> omega
  · obtain ⟨h1,-,-⟩ := ha
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      simp only [stepSlot, Step.child]
      split_ifs <;> simp <;> omega
    · intro h2 h3
      obtain ⟨h4,h5⟩ := right_fact h2 h3
      rw [h5] at h3
      change (stepSlot q s (.bridge .right j)).2 < q-j-2
      have h6 := Nat.mod_lt s (show 0 < q-(j+2) by omega)
      rw [h5]; omega
    · intro i hi hi'
      simp only [stepSlot] at hi hi'
      split_ifs at hi hi' <;> simp only [Option.some.injEq] at hi hi'
      omega
    · intro h2 h2' h3 he
      have h3' : (stepSlot q s' (.bridge .right j)).2 ≠ 0 := he ▸ h3
      obtain ⟨h4,h5⟩ := right_fact h2 h3
      obtain ⟨h4',h5'⟩ := right_fact h2' h3'
      rw [h5] at h3
      rw [h5'] at h3'
      have he' : (stepSlot q s (.bridge .right j)).2 = (stepSlot q s' (.bridge .right j)).2 := he
      rw [h5, h5', hmod hs (by omega) h3, hmod hs' (by omega) h3'] at he'
      exact he'
  · obtain ⟨h1,h2⟩ := ha
    simp only [stepSlot, Step.next]
    refine ⟨by simp,fun _ h => by omega,by simp,fun _ _ h h' => by omega⟩
  · obtain ⟨h1,h2⟩ := ha
    simp only [stepSlot, Step.next]
    refine ⟨by simp,fun _ h => ?_,by simp,fun _ _ h h' => ?_⟩
    · have h3 := hmod hs (by omega) h
      rw [h3]
      rcases (show s ≤ q+runs.length-2 by omega).eq_or_lt with h4 | h4
      · rw [← h4, Nat.mod_self] at h; exact absurd rfl h
      · exact h4
    · have h8 : s' % (q+runs.length-2) ≠ 0 := h' ▸ h
      rw [hmod hs (by omega) h, hmod hs' (by omega) h8] at h'
      exact h'

theorem dest_facts (w : Word) : ∀ (q : ℕ), ValidWord q w → ∀ s z, s < q →
    slotDestination q s w = some z → z.1 ≤ w.length ∧ z.2 < childPerimeter q w z.1 ∧
      ∀ s', s' < q → slotDestination q s' w = some z → s = s' := by
  induction w with
  | nil =>
    intro q _ s z hs h
    rcases s with _ | s
    · simp [dest_zero] at h
    simp only [slotDestination, Option.some.injEq] at h
    subst h
    refine ⟨le_rfl, by simpa [childPerimeter, children] using hs, ?_⟩
    intro s' _ h'
    rcases s' with _ | s'
    · simp [dest_zero] at h'
    · simpa [slotDestination] using h'.symm
  | cons a w ih =>
    intro q hq s z hs h
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp [dest_zero] at h
    have hf := fun s' (h0 : 0 < s') h1 => step_facts hq.1 hs0 h0 hs h1
    rw [dest_cons hs0] at h
    cases h1 : (stepSlot q s a).1 with
    | some i =>
      rw [h1] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨Nat.zero_le _, by rw [child_zero]; exact (hf s hs0 hs).1 i h1, ?_⟩
      intro s' hs' h'
      rcases Nat.eq_zero_or_pos s' with rfl | hs0'
      · simp [dest_zero] at h'
      rw [dest_cons hs0'] at h'
      cases h2 : (stepSlot q s' a).1 with
      | some i' =>
        rw [h2] at h'
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h'
        exact (hf s' hs0' hs').2.2.1 i h1 (h' ▸ h2)
      | none =>
        rw [h2] at h'
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
        obtain ⟨x,-,h3,-⟩ := h'
        omega
    | none =>
      rw [h1] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨x,hx,rfl⟩ := h
      have hne : (stepSlot q s a).2 ≠ 0 := fun h0 => by simp [h0, dest_zero] at hx
      have hlt := (hf s hs0 hs).2.1 h1 hne
      obtain ⟨g1,g2,g3⟩ := ih (a.next q) hq.2 _ x hlt hx
      refine ⟨by simpa using g1, by rw [child_succ]; exact g2, ?_⟩
      intro s' hs' h'
      rcases Nat.eq_zero_or_pos s' with rfl | hs0'
      · simp [dest_zero] at h'
      rw [dest_cons hs0'] at h'
      cases h2 : (stepSlot q s' a).1 with
      | some i' =>
        rw [h2] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        omega
      | none =>
        rw [h2] at h'
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h'
        obtain ⟨x',hx',h3,h4⟩ := h'
        have hxx : x' = x := Prod.ext (by omega) h4
        rw [hxx] at hx'
        have hne' : (stepSlot q s' a).2 ≠ 0 := fun h0 => by simp [h0, dest_zero] at hx'
        exact (hf s' hs0' hs').2.2.2 h1 h2 hne
          (g3 _ ((step_facts hq.1 hs0' hs0 hs' hs).2.1 h2 hne') hx')

/-! ### The words of the runs are valid -/

lemma run_valid (p n : ℕ) (d : DiskCode) (hd : d.WellFormed) :
    ValidWord d.perimeter (runSegment p n d).word := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    simp only [runSegment]
    split_ifs with h
    · refine ⟨step_valid d hd h.2, ?_⟩
      rw [← retained_perimeter d hd]
      exact ih d.retained (retained_wf d hd)
    · trivial

lemma segment_valid {F : S08.Filling} {i : ℕ} {coins : List Bool} {T : SegmentTrace}
    (h : segmentFrom F i coins = some T) : ValidWord F.1 (T.steps.map Prod.fst) := by
  unfold segmentFrom at h
  split_ifs at h with h0
  obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1,h2,-⟩ := code_facts E (fun k => coins[k]?.getD false)
  rw [P574.trace_word]
  have := run_valid (diskCode E fun k => coins[k]?.getD false).perimeter
    (segmentBudget (diskCode E fun k => coins[k]?.getD false).perimeter) _ h1
  rw [h2] at this
  unfold balancedSegment
  rw [h2]
  exact this

/-! ### Places -/

structure Good (k : ℕ) (P : PolygonState) : Prop where
  bound : ∀ y z, P.place y = some z → ∃ F, P.polygon z.1 = some F ∧ z.2 < F.1
  inj : ∀ y y' z, P.place y = some z → P.place y' = some z → y = y'
  name : ∀ y z, P.place y = some z → ∀ l i v, z.1 = l ++ [i,v] → i < k

lemma run_from {P : PolygonState} {seed : Option ℕ} {c : List Bool} {r : HelperRun}
    (h : P.run seed c = some r) : ∃ y, seed = some y ∧ P.place y = some (r.key,r.slot) := by
  simp only [PolygonState.run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x,⟨y,hy,hx⟩,F,hF,T,hT,he⟩ := h
  obtain rfl := Option.some.inj he
  exact ⟨y,hy,hx⟩

lemma rot_lt {a s F : ℕ} (ha : a < F) (hs : s < F) :
    (a+F-s) % F = if s ≤ a then a-s else a+F-s := by
  split_ifs with h
  · rw [show a+F-s = (a-s)+F by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma good_after {k : ℕ} {P : PolygonState} (h : Good k P) {seed : Option ℕ} {c : List Bool}
    {r : HelperRun} (hr : P.run seed c = some r) : Good (k+1) (P.after k r) := by
  obtain ⟨hF,hT⟩ := P574.run_some hr
  obtain ⟨y₀,-,hy₀⟩ := run_from hr
  have hslot : r.slot < r.filling.1 := by
    obtain ⟨F,h1,h2⟩ := h.bound _ _ hy₀
    dsimp only at h1 h2
    rw [hF] at h1
    rw [Option.some.inj h1]; exact h2
  have hval := segment_valid hT
  have hlen : (r.trace.steps.map Prod.fst).length = r.trace.steps.length := List.length_map _
  -- the two cases of a place
  have hcase : ∀ y z, (P.after k r).place y = some z →
      (∃ a, P.place y = some (r.key,a) ∧ a < r.filling.1 ∧ ∃ v, z = (r.key ++ [k,v.1],v.2) ∧
        slotDestination r.filling.1 ((a+r.filling.1-r.slot) % r.filling.1)
          (r.trace.steps.map Prod.fst) = some v) ∨ (P.place y = some z ∧ z.1 ≠ r.key) := by
    intro y z hz
    simp only [PolygonState.after, Option.bind_eq_some_iff] at hz
    obtain ⟨x,hx,hz⟩ := hz
    split_ifs at hz with hk
    · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.1 hz
      obtain ⟨F,h1,h2⟩ := h.bound _ _ hx
      rw [hk, hF] at h1
      refine Or.inl ⟨x.2,by rw [hx, ← hk],by rw [Option.some.inj h1]; exact h2,v,rfl,hv⟩
    · obtain rfl := Option.some.inj hz
      exact Or.inr ⟨hx,hk⟩
  have hmod : ∀ a, a < r.filling.1 → (a+r.filling.1-r.slot) % r.filling.1 < r.filling.1 :=
    fun a ha => Nat.mod_lt _ (by omega)
  constructor
  · intro y z hz
    rcases hcase y z hz with ⟨a,ha,ha',v,rfl,hv⟩ | ⟨h1,h2⟩
    · obtain ⟨g1,g2,-⟩ := dest_facts _ _ hval _ v (hmod a ha') hv
      rw [hlen] at g1
      have hne : ¬ r.key ++ [k,v.1] = r.key := by simp
      have hex : ∃ u ≤ r.trace.steps.length, r.key ++ [k,v.1] = r.key ++ [k,u] := ⟨v.1,g1,rfl⟩
      refine ⟨r.trace.fillingAt hex.choose, ?_, ?_⟩
      · simp only [PolygonState.after, hne, ite_false, hex, dite_true]
      · have hc := hex.choose_spec.2
        have hc' : v.1 = hex.choose := by simpa using hc
        rw [(segment_facts hT).2.1, ← hc']
        exact g2
    · obtain ⟨F,h3,h4⟩ := h.bound _ _ h1
      refine ⟨F, ?_, h4⟩
      have hex : ¬ ∃ u ≤ r.trace.steps.length, z.1 = r.key ++ [k,u] := by
        rintro ⟨u,-,hu⟩
        exact lt_irrefl _ (h.name _ _ h1 _ _ _ hu)
      simp only [PolygonState.after, h2, ite_false, hex, dite_false]
      exact h3
  · intro y y' z hz hz'
    rcases hcase y z hz with ⟨a,ha,ha',v,rfl,hv⟩ | ⟨h1,h2⟩
    · rcases hcase y' _ hz' with ⟨b,hb,hb',v',he,hv'⟩ | ⟨h1',-⟩
      · have hvv : v' = v := by
          simp only [Prod.mk.injEq, List.append_cancel_left_eq, List.cons.injEq, true_and,
            and_true] at he
          exact Prod.ext he.1.symm he.2.symm
        rw [hvv] at hv'
        have h3 := (dest_facts _ _ hval _ v (hmod a ha') hv).2.2 _ (hmod b hb') hv'
        rw [rot_lt ha' hslot, rot_lt hb' hslot] at h3
        have h4 : a = b := by split_ifs at h3 <;> omega
        exact h.inj _ _ _ ha (h4 ▸ hb)
      · exact absurd (h.name _ _ h1' _ _ _ rfl) (lt_irrefl _)
    · rcases hcase y' _ hz' with ⟨b,hb,hb',v',he,hv'⟩ | ⟨h1',-⟩
      · exact absurd (h.name _ _ h1 _ _ _ (congrArg Prod.fst he)) (lt_irrefl _)
      · exact h.inj _ _ _ h1 h1'
  · intro y z hz l i v he
    rcases hcase y z hz with ⟨a,-,-,u,rfl,-⟩ | ⟨h1,-⟩
    · have h2 : (r.key ++ [k,u.1]).dropLast = (l ++ [i,v]).dropLast := congrArg _ he
      rw [show r.key ++ [k,u.1] = (r.key ++ [k]) ++ [u.1] by simp,
        show l ++ [i,v] = (l ++ [i]) ++ [v] by simp, List.dropLast_concat,
        List.dropLast_concat] at h2
      have h3 := List.append_inj_right' h2 rfl
      simp only [List.cons.injEq, and_true] at h3
      omega
    · exact (h.name _ _ h1 _ _ _ he).trans (Nat.lt_succ_self k)

theorem good_before (J : S08.Filling) (seed : ℕ → Option ℕ) (c : ℕ → List Bool) (k : ℕ) :
    Good k (polygonsBefore J seed c k) := by
  induction k with
  | zero =>
    have hp : ∀ y z, (initialPolygons J).place y = some z → y < J.1 ∧ z = ([],y) := by
      intro y z hz
      simp only [initialPolygons] at hz
      split_ifs at hz with h
      exact ⟨h,(Option.some.inj hz).symm⟩
    refine ⟨fun y z hz => ?_,fun y y' z hz hz' => ?_,fun y z hz l i v he => ?_⟩
    · obtain ⟨h1,rfl⟩ := hp y z hz
      exact ⟨J,by simp [polygonsBefore, initialPolygons],h1⟩
    · obtain ⟨-,rfl⟩ := hp y z hz
      exact congrArg Prod.snd (hp y' _ hz').2
    · obtain ⟨-,rfl⟩ := hp y z hz
      simp at he
  | succ k ih =>
    simp only [polygonsBefore]
    cases hr : (polygonsBefore J seed c k).run (seed k) (c k) with
    | none => exact ⟨ih.bound,ih.inj,fun y z hz l i v he =>
        (ih.name y z hz l i v he).trans (Nat.lt_succ_self k)⟩
    | some r => exact good_after ih hr

end CriticalFK.P587
