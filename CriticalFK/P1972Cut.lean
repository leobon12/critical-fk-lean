import CriticalFK.P1972Defs

/-! P1972: the cut of one map: the two disks, the ring, and every flag in one of them; and what the runs fix of the ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659
open P1596 (wordRuns blues blues_mono blues_le runs_eq fib fib_pos fib_large mono_unique)

/-- Every flag lies in one of the disks or in the ring, and the disks have no common dart. -/
theorem cut_all {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    Disjoint (range pair.1.dart) (range pair.2.dart) ∧ pair.1.blue = true ∧ pair.2.blue = false ∧
    ∀ t, (.inl t : TutteSide (Mp x)) ∈ range pair.1.dart ∪ range pair.2.dart ∨
      ∃ i u, (centralPanel x).flag i = some u ∧ triangleOf (Mp x) t = triangleOf (Mp x) u := by
  unfold embeddedCut at hp
  dsimp only at hp
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at hp; simp only [bind, Option.bind] at hp; contradiction
  | some c =>
    rw [hq] at hp
    simp only [bind, Option.bind] at hp
    split at hp
    case isFalse => contradiction
    case isTrue h =>
    cases Option.some.inj hp
    have H := h.choose_spec
    have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
        (fun i => (ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
        c.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dite_eq_left h
    refine ⟨?_, rfl, rfl, ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have := h.choose.symm.injective hb
      simp at this
    · intro t
      have key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = centralPanel x →
          (∀ a, h.choose (.inl t) ≠ .inl a) →
          ∃ i u, r.flag i = some u ∧ triangleOf (Mp x) t = triangleOf (Mp x) u := by
        intro r hr hn
        rw [hpanel] at hr
        subst hr
        cases he : h.choose (.inl t) with
        | inl a => exact absurd he (hn a)
        | inr ib =>
          obtain ⟨i, b⟩ := ib
          by_cases hb : b = c.1.val i
          · refine ⟨i, t, ?_, rfl⟩
            dsimp only
            rw [← hb, ← he, Equiv.symm_apply_apply]; rfl
          · obtain ⟨u, hu⟩ := (H.2.2.1 (h.choose.symm (.inr (i, c.1.val i)))).2 (by
              rw [Equiv.apply_symm_apply]; trivial)
            refine ⟨i, u, by dsimp only; rw [hu]; rfl, ?_⟩
            have h1 := H.2.1 (.inl u)
            rw [← hu, Equiv.apply_symm_apply] at h1
            have h2 : ringNext c.1 c.2.1 c.2.2 (.inr (i, c.1.val i)) = .inr (i, !c.1.val i) := ite_eq_left rfl
            rw [h2, show (!c.1.val i) = b by cases b <;> cases h : c.1.val i <;> simp_all, ← he] at h1
            have h3 := h.choose.injective h1
            rw [hu] at h3
            rw [P874.next_flag h3]
            exact Quotient.sound (.symm _ _ (.rel _ _ rfl))
      by_cases hn : ∀ a, h.choose (.inl t) ≠ .inl a
      · exact .inr (key _ rfl hn)
      · push Not at hn
        obtain ⟨a | a, ha⟩ := hn
        · exact .inl (.inl ⟨a, (congrArg h.choose.symm ha.symm).trans (h.choose.symm_apply_apply _)⟩)
        · exact .inl (.inr ⟨a, (congrArg h.choose.symm ha.symm).trans (h.choose.symm_apply_apply _)⟩)

/-- Length and numbering of the bases of the ring. -/
theorem panel_read {x : PalmSample} (hb : x.2.2.2 = false) :
    (⟨(centralPanel x).length, (centralPanel x).baseIndex⟩ : Σ n, Fin n → ℕ) =
      ⟨(readCode x).1.1 + (readCode x).1.2, fun i => blues (readCode x).2.1 i - 1⟩ := by
  obtain ⟨q, hq'⟩ : ∃ q : RingWord (palmBlue x) (palmRed x) × (Disk (palmBlue x) × Disk (palmRed x)),
      selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q :=
    P85.selected_exists P505.ring_law (m := markedLoop x) hb rfl rfl
  have hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e :=
    P505.ringInOriginal_of_cut (P85.selected_spec hq')
  rw [readCode_of_selected hq']
  unfold centralPanel
  dsimp only
  rw [hq']
  dsimp only
  exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) => (⟨r.length, r.baseIndex⟩ : Σ n, Fin n → ℕ))
    (dite_eq_left hex)

/-- Words with the same runs number their bases in the same way. -/
theorem numbers_same {k l : ℕ} (hk : 0 < k) {w v : RingWord k l} (h : wordRuns w = wordRuns v) :
    (fun i => blues w i - 1) = fun i => blues v i - 1 := by
  refine mono_unique (fun i j h => Nat.sub_le_sub_right (blues_mono w h) 1) (fun i j h => Nat.sub_le_sub_right (blues_mono v h) 1)
    fun j => ?_
  change fib w j = fib v j
  by_cases hj : j < k
  · have h1 := congrArg (·[j]?) h
    simp only [runs_eq, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at h1
    have := fib_pos w hj; have := fib_pos v hj; omega
  · rw [fib_large w hk (not_lt.1 hj), fib_large v hk (not_lt.1 hj)]

theorem numbers_code {c c' : P191.CutCode} (h : c.1 = c'.1) (hk : 0 < c.1.1) (hr : wordRuns c.2.1 = wordRuns c'.2.1) :
    (⟨c.1.1 + c.1.2, fun i => blues c.2.1 i - 1⟩ : Σ n, Fin n → ℕ) = ⟨c'.1.1 + c'.1.2, fun i => blues c'.2.1 i - 1⟩ := by
  obtain ⟨⟨k, l⟩, w, D⟩ := c
  obtain ⟨⟨k', l'⟩, w', D'⟩ := c'
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
  exact congrArg (Sigma.mk (k + l)) (numbers_same hk hr)

/-- Red bases before a blue one are counted by the numbering. -/
theorem before_count {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {k l : ℕ} {f g : ℕ → ℕ}
    (H : P1646.Ring r false k l f g) {o : ℕ} (ho : o ≤ k) :
    P965.innerBefore r o = ((List.finRange r.length).filter fun i => r.baseIndex i < o).length - o := by
  obtain ⟨R, S, hR, -, hb, -, -, -, -⟩ := H.ex
  have h1 := congrArg List.length (hR.interval (P := fun i => r.baseIndex i < o) (u := 0) ho fun i hi => by
    rw [hb i hi]; simp)
  rw [List.length_map, List.length_range', Nat.sub_zero] at h1
  rw [P1646.before_eq]
  have h2 : ∀ L : List (Fin r.length), (L.filter fun i => r.baseIndex i < o).length =
      (L.filter fun i => r.baseIndex i < o ∧ r.outerBase i = true).length +
        (L.filter fun i => r.baseIndex i < o ∧ r.outerBase i = false).length := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.filter_cons]
      by_cases g1 : r.baseIndex a < o <;> cases g2 : r.outerBase a <;> simp [g1, ih] <;> omega
  rw [h2, h1]; omega

end CriticalFK.P1972
