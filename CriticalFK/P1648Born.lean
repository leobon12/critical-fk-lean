import CriticalFK.P1514Late
import CriticalFK.P1645Caller

/-! P1648: a disk with a consuming request in it is cut off at a requested jump; the order of the cuts of one caller settles. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1648
open S08 I01 P1153 P1374 P1160 P865 P1514 P873

section finite
variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests}

/-- No sweep or terminal takes a step at which a disk with another request is cut off. -/
theorem not_covered (A : Adm x P q m) (S : Sit x P q m) {i0 : ℕ} {r0 : MosaicRequest} (h0 : q[i0]? = some r0) (hc0 : ¬ IsCentral r0)
    (hf : ∀ a, r0 ≠ .fresh a) {a : S12.Address} {s : ℕ} (hu : Under (child a s) r0.address) {i : ℕ} {r : MosaicRequest}
    (h : Covers x P m q i r a (birthStep x a s)) : False := by
  obtain ⟨c, hc⟩ := S.caller (named_of_occurs (occurs_of h0 hc0))
  obtain ⟨e, c', hc', he, k1, k2⟩ := below_birth hu hc
  have hi := h.1
  have hij : i ≠ i0 := by
    rintro rfl
    obtain rfl := Option.some.inj (hi.symm.trans h0)
    have := hu.length.1; rw [P873.child_length, h.address] at this; omega
  obtain ⟨a1, a2⟩ := A.apart i r i0 r0 hi h0 hij
  have hsw := swallow hc' (S.valid i r hi) h
  rcases witness S h0 hc0 hf with ⟨d, h1, h2⟩ | ⟨t, h1, h2⟩
  · exact Set.disjoint_left.mp a1 (hsw.1 e he (k1 h2)) h1
  · exact a2 t ⟨hsw.2 t (k2 (k1 h2)), h1⟩
end finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}

local notation "Q" => mosaicRequests h

/-- A listed step is not the step after another jump, for large sizes. -/
theorem ne_jump (H : Typ p ω m h) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {I : ℕ → ℕ} {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0)
    (hI : At p ω a v I τ) {f s} (hs : P1374.End p ω a v f s) (hne : s ≠ τ) : ∀ᶠ j in atTop, f j ≠ I j ∧ f j ≠ I j + 1 := by
  have e1 : P1374.End p ω a v I τ := .inr ⟨h0, I, 0, zero_le_one, hI, .of_forall fun j => rfl⟩
  have e2 : P1374.End p ω a v (fun j => I j + 1) τ := .inr ⟨h0, I, 1, le_rfl, hI, .of_forall fun j => rfl⟩
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact (lt_end H.base hv hs e1 h1).mono fun j hj => ⟨by omega, by omega⟩
  · exact (lt_end H.base hv e2 hs h1).mono fun j hj => ⟨by omega, by omega⟩

/-- **Births are requested.** -/
theorem born (H : Typ p ω m h) (hA : ∀ᶠ j in atTop, Adm (p.finite j ω) (p.scale j) Q m) {n : S12.Address} {s i0 : ℕ} {r0 : MosaicRequest}
    (hi0 : Q[i0]? = some r0) (hc0 : ¬ IsCentral r0) (hf0 : ∀ a, r0 ≠ .fresh a) (hu : Under (child n s) r0.address) :
    ∃ i r, Q[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧
      ∀ᶠ j in atTop, firstAt (p.finite j ω) (p.scale j) m Q i = birthStep (p.finite j ω) n s := by
  have ho : Occurs Q (child n s) := (occurs_of hi0 hc0).up hu
  have hn : Named Q n := named_parent ho
  obtain ⟨a, v, hv, hf⟩ := node_of H hn
  obtain ⟨I, τ, E1, E2⟩ := birth_ends H hv hf ho
  obtain ⟨h0, hI⟩ := E1.jump (.inr ⟨s, rfl⟩)
  by_contra hno
  push Not at hno
  have jumps : ∀ i r, Q[i]? = some r → r.address = n → r.isJump = true →
      ∀ᶠ j in atTop, firstAt (p.finite j ω) (p.scale j) m Q i ≠ I j ∧ firstAt (p.finite j ω) (p.scale j) m Q i ≠ I j + 1 := by
    intro i r hi ha hj
    obtain ⟨f, s', E⟩ := lab_ends H hv hf (u := .first i) ⟨r, hi, ha, .inr (.inl hj)⟩
    obtain ⟨h1, h2⟩ := E.jump (.inl ⟨i, r, rfl, hi, hj⟩)
    have hne : s' ≠ τ := by
      rintro rfl
      refine hno i r hi ha hj ?_
      filter_upwards [E.eq, E1.eq, h2.same H.base hv hI] with j e1 e2 e3
      exact not_not.2 (e1.trans (e3.trans e2.symm))
    filter_upwards [E.eq, ne_jump H hv h0 hI E.isEnd hne] with j e1 e2
    rw [show firstAt (p.finite j ω) (p.scale j) m Q i = f j from e1]; exact e2
  have times : ∀ t, (∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) Q m n t) →
      ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) Q m n t ≠ I j + 1 := by
    intro t ht
    have des : ∀ i, (∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) Q m n i).isSome) →
        ∀ᶠ j in atTop, ∃ k, designatedStep (p.finite j ω) (p.scale j) Q m n i = some k ∧ k ≠ I j ∧ k ≠ I j + 1 := by
      intro i hd
      obtain ⟨r, hr, ha, hj⟩ := P1645.designated_request hd.exists.choose_spec
      subst ha
      filter_upwards [jumps i r hr rfl hj, H.legal.at hr] with j k1 k2
      rw [firstAt_eq hr] at k1
      exact ⟨_, (jump_first hj hr k2).1, k1⟩
    cases t with
    | start => exact .of_forall fun j => by simp [requestStep]
    | stop => obtain ⟨j, hj⟩ := ht.exists; exact absurd rfl hj.2.1
    | mark lo hi k =>
      obtain ⟨j, hj⟩ := ht.exists
      obtain ⟨g1, g2, g3, -⟩ := hj.1
      have hG := (H.quiet lo hi k g2 a v hv).1
      have hE : P1374.End p ω a v (fun j => requestStep (p.finite j ω) (p.scale j) Q m n (.mark lo hi k)) (mosaicTime m (.mark lo hi k)).toNNReal :=
        .inl ⟨hG, fun j => by rw [Real.coe_toNNReal _ (g1.trans g3.le)]; rfl⟩
      exact (ne_jump H hv h0 hI hE (by rintro h; rw [h] at hG; exact h0 hG)).mono fun j hj => hj.2
    | beforeJump i =>
      filter_upwards [des i (ht.mono fun j hj => hj.2.2 i (.inl rfl))] with j ⟨k, h1, h2⟩
      simp only [requestStep, h1, Option.getD_some]; exact h2.2
    | afterJump i =>
      filter_upwards [des i (ht.mono fun j hj => hj.2.2 i (.inr rfl))] with j ⟨k, h1, h2⟩
      simp only [requestStep, h1, Option.map_some, Option.getD_some]; omega
  have firsts : ∀ᶠ j in atTop, ∀ u ∈ {u | IsLab Q n u}, ∀ i r, u = .first i → Works Q n i r →
      firstAt (p.finite j ω) (p.scale j) m Q i ≠ I j + 1 := by
    refine (lab_finite _ n).eventually_all.2 fun u _ => ?_
    by_cases hw : ∃ i r, u = .first i ∧ Works Q n i r
    swap
    · exact .of_forall fun j i r h1 h2 => (hw ⟨i, r, h1, h2⟩).elim
    obtain ⟨i, r, rfl, hw⟩ := hw
    have key : ∀ᶠ j in atTop, firstAt (p.finite j ω) (p.scale j) m Q i ≠ I j + 1 := by
      obtain ⟨hi, ha, hk⟩ := hw
      have hV := H.legal.at hi
      rcases hk with hk | hk | ⟨t, rfl⟩
      · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at hk
        rename_i b t u
        cases ha
        exact (times t (hV.mono fun j hj => hj.2.2.2.1)).mono fun j hj => by rw [firstAt_eq hi]; exact hj
      · exact (jumps i r hi ha hk).mono fun j hj => hj.2
      · exact (times t (hV.mono fun j hj => hj.2.2.2.1)).mono fun j hj => by rw [firstAt_eq hi]; exact hj
    refine key.mono fun j hj i' r' h1 _ => ?_
    cases h1; exact hj
  have births : ∀ᶠ j in atTop, ∀ u ∈ {u | IsLab Q n u}, ∀ s', u = .birth s' → birthStep (p.finite j ω) n s' ≠ I j + 1 := by
    refine (lab_finite _ n).eventually_all.2 fun u hu => ?_
    by_cases hw : ∃ s', u = .birth s'
    swap
    · exact .of_forall fun j s' h1 => (hw ⟨s', h1⟩).elim
    obtain ⟨s', rfl⟩ := hw
    obtain ⟨I', τ', E, -⟩ := birth_ends H hv hf hu
    obtain ⟨-, hI'⟩ := E.jump (.inr ⟨s', rfl⟩)
    have key : ∀ᶠ j in atTop, birthStep (p.finite j ω) n s' ≠ I j + 1 := by
      by_cases hτ : τ' = τ
      · subst hτ
        filter_upwards [E.eq, hI'.same H.base hv hI] with j e1 e2
        rw [show birthStep (p.finite j ω) n s' = I' j from e1, e2]; omega
      · filter_upwards [E.eq, ne_jump H hv h0 hI E.isEnd hτ] with j e1 e2
        rw [show birthStep (p.finite j ω) n s' = I' j from e1]; exact e2.2
    exact key.mono fun j hj s'' h1 => by cases h1; exact hj
  obtain ⟨j, A, S, k1, k2, k3⟩ := (hA.and ((sit_ev H).and (E1.eq.and (firsts.and births)))).exists
  have k1 : birthStep (p.finite j ω) n s = I j := k1
  obtain ⟨c, hc⟩ := S.caller hn
  obtain ⟨l, e, t, g1, he, ht, g2, g3⟩ := S.flag n hn (.after s) ho
  have g1 : birthStep (p.finite j ω) n s + 1 ≤ l := g1
  have first_le : ∀ i r, Works Q n i r → firstAt (p.finite j ω) (p.scale j) m Q i ≤ l →
      firstAt (p.finite j ω) (p.scale j) m Q i ≤ I j := by
    intro i r hw hl
    have h1 := k2 _ (show IsLab Q n (.first i) from ⟨r, hw⟩) i r rfl hw
    by_contra h2
    exact absurd (g2 (.first i) ⟨r, hw⟩ (show birthStep (p.finite j ω) n s + 1 < firstAt (p.finite j ω) (p.scale j) m Q i by omega))
      (not_lt.2 hl)
  rcases who A S (births_of S A.unique) hn (P872.child_at hc he ht) with ⟨i, r, hcov⟩ | ⟨s', ho', hb, -⟩ | ⟨b, s', i, r, ho', hu', hcov⟩ |
    ⟨i, r, hi, ha, hj, hl, -⟩
  · refine not_covered A S hi0 hc0 hf0 hu (i := i) (r := r) ?_
    have hw := hcov.works
    obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3⟩⟩ := hcov
    · exact ⟨h1, .inl ⟨h2, (first_le i r hw h3).trans k1.ge, by omega⟩⟩
    · exact ⟨h1, .inr ⟨h2, (first_le i r hw h3).trans k1.ge⟩⟩
  · have h1 := g3 s' ho' hb
    exact k3 _ (show IsLab Q n (.birth s') from ho') s' rfl (h1.trans (by change birthStep _ n s + 1 = _; rw [k1]))
  · exact not_covered A S hi0 hc0 hf0 (hu'.trans ((Relation.ReflTransGen.single ⟨s, rfl⟩).trans hu)) hcov
  · have h1 := first_le i r ⟨hi, ha, .inr (.inl hj)⟩ hl.le
    omega

/-- A cut is a listed step. -/
theorem cut_lab (H : Typ p ω m h) {n t} (ht : P965.IsCut h n t) : ∃ u, IsLab Q n u ∧
    ∀ᶠ j in atTop, P1514.val (p.finite j ω) (p.scale j) m Q n u = requestStep (p.finite j ω) (p.scale j) Q m n t := by
  cases ht with
  | start => exact ⟨.zero, trivial, .of_forall fun j => rfl⟩
  | @sweep_first t u hr =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    exact ⟨.first i, ⟨_, hi, rfl, .inl rfl⟩, .of_forall fun j => (firstAt_eq hi).trans rfl⟩
  | @sweep_last t u hr =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    exact ⟨.last i, ⟨_, hi, rfl, .inl rfl⟩, .of_forall fun j => (lastAt_eq hi).trans rfl⟩
  | stop hr =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    exact ⟨.first i, ⟨_, hi, rfl, .inr (.inr ⟨_, rfl⟩)⟩, .of_forall fun j => (firstAt_eq hi).trans rfl⟩
  | @before i r hi ha hj =>
    subst ha
    refine ⟨.first i, ⟨_, hi, rfl, .inr (.inl hj)⟩, (H.legal.at hi).mono fun j hv => (firstAt_eq hi).trans ?_⟩
    simp [requestStep, (jump_first hj hi hv).1]
  | @after i r hi ha hj =>
    subst ha
    refine ⟨.last i, ⟨_, hi, rfl, .inr (.inl hj)⟩, (H.legal.at hi).mono fun j hv => (lastAt_eq hi).trans ?_⟩
    simp [requestStep, (jump_first hj hi hv).1, (jump_first hj hi hv).2]

/-- **The order of two cuts settles.** -/
theorem cuts_order (H : Typ p ω m h) {n t u} (hn : Named Q n) (ht : P965.IsCut h n t) (hu : P965.IsCut h n u) :
    (∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) Q m n t ≤ requestStep (p.finite j ω) (p.scale j) Q m n u) ∨
      ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) Q m n u < requestStep (p.finite j ω) (p.scale j) Q m n t := by
  obtain ⟨a, v, hv, hf⟩ := node_of H hn
  obtain ⟨l, h1, e1⟩ := cut_lab H ht
  obtain ⟨l', h2, e2⟩ := cut_lab H hu
  obtain ⟨f, s, E⟩ := lab_ends H hv hf h1
  obtain ⟨f', s', E'⟩ := lab_ends H hv hf h2
  refine (end_order H.base hv E.isEnd E'.isEnd).imp (fun k => ?_) fun k => ?_
  all_goals
    filter_upwards [e1, e2, E.eq, E'.eq, k] with j q1 q2 q3 q4 q5
    rw [← q1, ← q2, q3, q4]; exact q5

end CriticalFK.P1648
