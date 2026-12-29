import CriticalFK.P1595Sep

/-! P1595: the source slots and the codes determine the disk; the product of the weights. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1595
open I01 S03 S08 S48 P490 P656 P659 F14 P952
open P1302 (CallerCode codeOf stepCaller targetIndex callerMass)

variable {k : ℕ} {A : Finset (List ℕ)} {En : List ℕ → List ℕ} {L : List ℕ → ℕ} {src tgt : List ℕ → Bool}
  {o : List ℕ → CallerCode}

theorem Good.fillings {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)} {d}
    (h : Good A En L src tgt o x R d) {a} (ha : a ∈ A) {i : ℕ} {e}
    (he : ((callerTrace x (d a)).take (L a))[i]? = some e) (hi : i ∉ En a) :
    ((o a).steps[i]?).map Prod.snd = some e.child.filling := by
  rw [← h.code a ha]
  simp only [codeOf, List.getElem?_map, List.getElem?_zipIdx, he, Option.map_some, hi, ite_false, Nat.zero_add]

theorem Good.rest {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)} {d}
    (h : Good A En L src tgt o x R d) {a} (ha : a ∈ A) :
    (o a).rest = restOf ((callerTrace x (d a)).take (L a)) (d a).disk.filling := by
  rw [← h.code a ha]; rfl

theorem Good.len {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)} {d}
    (h : Good A En L src tgt o x R d) {a} (ha : a ∈ A) :
    ((callerTrace x (d a)).take (L a)).length = (o a).steps.length := by
  have := congrArg List.length (h.steps ha)
  simpa [stepsOf] using this.symm

/-- From below upwards the codes and the sources give the fillings. -/
theorem Good.same {k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'} {R : EmbeddedDisk (ST1.representative x.1.1)}
    {R' : EmbeddedDisk (ST1.representative x'.1.1)} {d d'} (hA : IsTree A En L)
    (h : Good A En L src tgt o x R d) (h' : Good A En L src tgt o x' R' d')
    (hs : ∀ a ∈ A, (d a).sourceIndex = (d' a).sourceIndex) : R.filling = R'.filling := by
  have main : ∀ m : ℕ, ∀ a ∈ A, A.sup List.length < a.length + m →
      (d a).disk.filling = (d' a).disk.filling := by
    intro m
    induction m with
    | zero =>
      intro a ha hm
      exact absurd (Finset.le_sup (f := List.length) ha) (by omega)
    | succ m ih =>
      intro a ha hm
      have hr := h.rest ha
      have hr' := h'.rest ha
      have hl := h.len ha
      have hl' := h'.len ha
      by_cases h0 : (o a).steps.length = 0
      · rw [h0, List.length_eq_zero_iff] at hl hl'
        rw [hl] at hr; rw [hl'] at hr'
        exact hr.symm.trans hr'
      obtain ⟨hv, hlo⟩ := h.valid hA a ha
      obtain ⟨hv', hlo'⟩ := h'.valid hA a ha
      obtain ⟨Q, w1, w2, w3, -⟩ := caller_chain hv hlo (L a)
      obtain ⟨Q', w1', w2', w3', -⟩ := caller_chain hv' hlo' (L a)
      rw [← h.steps ha] at w1 w2
      rw [← h'.steps ha] at w1' w2'
      have hQ : Q.1 = Q'.1 := by
        rw [← w3, ← w3']
        have hne : ∀ {n : ℕ+} {M : ST1.Decorated n} (tr : List (PeelEvent M)) (D E : Filling), tr.length ≠ 0 →
            restOf tr D = restOf tr E := by
          intro n M tr D E ht
          have : tr ≠ [] := fun hh => ht (by rw [hh]; rfl)
          rw [restOf, restOf, List.getLast?_eq_getLast_of_ne_nil this]; rfl
        exact ((hne _ _ _ (by omega)).trans hr.symm).trans (hr'.trans (hne _ _ _ (by omega)))
      have hch : (chain x (d a) ((o a).steps.map Prod.fst)).map (fun p => p.2.1) =
          (chain x' (d' a) ((o a).steps.map Prod.fst)).map (fun p => p.2.1) := by
        have e1 : (chain x (d a) ((o a).steps.map Prod.fst)).map (fun p => p.2.1) =
            ((callerTrace x (d a)).take (L a)).map fun e => e.child.filling := by
          have := congrArg (List.map Sigma.fst) w2
          rw [List.map_map, List.map_map] at this
          exact this
        have e2 : (chain x' (d' a) ((o a).steps.map Prod.fst)).map (fun p => p.2.1) =
            ((callerTrace x' (d' a)).take (L a)).map fun e => e.child.filling := by
          have := congrArg (List.map Sigma.fst) w2'
          rw [List.map_map, List.map_map] at this
          exact this
        rw [e1, e2]
        refine List.ext_getElem? fun i => ?_
        rw [List.getElem?_map, List.getElem?_map]
        by_cases hi : i < (o a).steps.length
        · have he := List.getElem?_eq_getElem (l := (callerTrace x (d a)).take (L a)) (i := i) (by omega)
          have he' := List.getElem?_eq_getElem (l := (callerTrace x' (d' a)).take (L a)) (i := i) (by omega)
          by_cases hE : i ∈ En a
          · have hb := (hA.step a i).2 ⟨ha, hE⟩
            obtain ⟨e, -, g1, -, g2⟩ := h.event hA hb
            obtain ⟨e', -, g1', -, g2'⟩ := h'.event hA hb
            rw [g1, g1', Option.map_some, Option.map_some, ← g2, ← g2',
              ih _ hb (by simp only [List.length_append, List.length_singleton]; omega)]
          · have g1 := h.fillings ha he hE
            have g2 := h'.fillings ha he' hE
            rw [he, he', Option.map_some, Option.map_some, ← g1, ← g2]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
      have hst := w1.source w1' hch hQ
      have r1 := startOf_spec (pictOf (d a).disk) (d a).sourceIndex
      have r2 := startOf_spec (pictOf (d' a).disk) (d' a).sourceIndex
      rw [hst, hs a ha] at r1
      exact r1.right_unique r2
  have := main (A.sup List.length + 1) [] hA.root (by simp)
  rwa [h.root, h'.root] at this

/-- Everything but the numbers of sources and lists. -/
def bodyMass (c : CallerCode) : ℝ≥0∞ :=
  ENNReal.ofReal (S03.f c.rest.1 / S03.f c.size) *
    (c.steps.zipIdx.map fun q => ENNReal.ofReal (S08.markedWeight q.1.1) *
      if q.2 ∈ c.entered then 1 else S13.terminalAtomMass (some q.1.1.child) q.1.2).prod *
    S13.terminalAtomMass (some c.rest.1) c.rest

theorem atom_start (P : Pict (ST1.representative (n := ST4.size k) x)) (i : ℕ) : atom (startOf P i).1 = atom P.1 := by
  have h := startOf_spec P i
  rw [atom, atom, P480.crit_self, P480.crit_self, h.weight, h.per]

theorem Walk.kids {n : ℕ+} {M : ST1.Decorated n} {P Q : Pict M} {w l} (h : Walk P w l Q) : ∀ (i : ℕ)
    (p : Pict M × Pict M) (a : Step), l[i]? = some p → w[i]? = some a → p.2.1.1 = a.child := by
  induction h with
  | nil => intro i p a h; simp at h
  | cons h hw ih =>
    intro i p a h1 h2
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2; exact h.child
    | succ i => exact ih i p a (by simpa using h1) (by simpa using h2)

/-- One caller. -/
theorem Good.one {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)} {d} (hA : IsTree A En L)
    (h : Good A En L src tgt o x R d) {a} (ha : a ∈ A) :
    atom (d a).disk.filling * ((o a).steps.map fun q => (volume : Measure unitInterval) (P480.fitSet q.1)).prod =
      bodyMass (o a) * ∏ i ∈ (Finset.range (o a).steps.length).filter (· ∈ En a),
        atom (d (a ++ [i])).disk.filling := by
  obtain ⟨hv, hlo⟩ := h.valid hA a ha
  obtain ⟨Q, w1, w2, w3, -⟩ := caller_chain hv hlo (L a)
  have hl := h.len ha
  have hm := w1.mass
  have hper : (startOf (pictOf (d a).disk) (d a).sourceIndex).1.1 = (o a).size :=
    (startOf_spec (pictOf (d a).disk) (d a).sourceIndex).per.trans (congrArg CallerCode.size (h.code a ha))
  have hent : (o a).entered = En a := by rw [← h.code a ha]; rfl
  have e1 : (chain x (d a) (stepsOf x (d a) (L a))).map (fun p => atom p.2.1) =
      ((callerTrace x (d a)).take (L a)).map fun e => atom e.child.filling := by
    have := congrArg (List.map fun P : Pict (ST1.representative x.1.1) => atom P.1) w2
    rw [List.map_map, List.map_map] at this
    exact this
  -- the filling left over
  have hr : atom Q.1 = atom (o a).rest ∧ Q.1.1 = (o a).rest.1 := by
    rw [← w3, h.rest ha]
    unfold restOf
    cases ((callerTrace x (d a)).take (L a)).getLast? with
    | none =>
      exact ⟨atom_start _ _, (startOf_spec (pictOf (d a).disk) (d a).sourceIndex).per⟩
    | some e => exact ⟨rfl, rfl⟩
  rw [atom_start, e1, hr.1, hr.2, hper, ← h.steps ha, List.map_map, List.map_map] at hm
  refine hm.trans ?_
  -- the product over the steps
  set tr := (callerTrace x (d a)).take (L a) with htr
  have key : ((o a).steps.map ((fun a => ENNReal.ofReal (markedWeight a)) ∘ Prod.fst)).prod *
      (tr.map fun e => atom e.child.filling).prod =
      ((o a).steps.zipIdx.map fun q => ENNReal.ofReal (S08.markedWeight q.1.1) *
        if q.2 ∈ (o a).entered then 1 else S13.terminalAtomMass (some q.1.1.child) q.1.2).prod *
      ∏ i ∈ (Finset.range (o a).steps.length).filter (· ∈ En a), atom (d (a ++ [i])).disk.filling := by
    have p1 : ((o a).steps.map ((fun a => ENNReal.ofReal (markedWeight a)) ∘ Prod.fst)).prod =
        ∏ i : Fin (o a).steps.length, ENNReal.ofReal (markedWeight (o a).steps[i].1) := by
      rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]; rfl
    have p2 : (tr.map fun e => atom e.child.filling).prod =
        ∏ i : Fin (o a).steps.length, atom (tr[i.1]'(by have := i.2; omega)).child.filling := by
      rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
      exact Fintype.prod_equiv (finCongr hl) _ _ fun i => rfl
    have p3 : ((o a).steps.zipIdx.map fun q => ENNReal.ofReal (S08.markedWeight q.1.1) *
        if q.2 ∈ (o a).entered then 1 else S13.terminalAtomMass (some q.1.1.child) q.1.2).prod =
        ∏ i : Fin (o a).steps.length, (ENNReal.ofReal (markedWeight (o a).steps[i].1) *
          if i.1 ∈ En a then 1 else S13.terminalAtomMass (some (o a).steps[i].1.child) (o a).steps[i].2) := by
      rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
      refine Fintype.prod_equiv (finCongr List.length_zipIdx) _ _ fun i => ?_
      simp [hent]
    rw [p1, p2, p3, Finset.prod_filter, Finset.prod_range, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : i.1 < tr.length := by have := i.2; omega
    have he : tr[i.1]? = some tr[i.1] := List.getElem?_eq_getElem hi
    by_cases hE : i.1 ∈ En a
    · obtain ⟨e, -, g1, -, g2⟩ := h.event hA ((hA.step a i).2 ⟨ha, hE⟩)
      rw [← htr, he] at g1
      cases g1
      simp only [hE, ite_true, mul_one, g2]
    · have g1 := h.fillings ha he hE
      rw [List.getElem?_eq_getElem i.2, Option.map_some, Option.some.injEq] at g1
      have g2 : (o a).steps[i.1].1 = tr[i.1].step := by
        have := congrArg (fun l => l[i.1]?) (h.steps ha)
        simp only [stepsOf, ← htr, List.getElem?_map, he, List.getElem?_eq_getElem i.2, Option.map_some, Option.some.injEq] at this
        exact this
      have g3 : tr[i.1].child.filling.1 = tr[i.1].step.child := by
        have h5 := congrArg (fun l => l[i.1]?) w2
        simp only [List.getElem?_map, he, Option.map_some] at h5
        obtain ⟨p, h6, h7⟩ := Option.map_eq_some_iff.1 h5
        have h8 := w1.kids i.1 p tr[i.1].step h6 (by rw [stepsOf, List.getElem?_map, he, Option.map_some])
        rw [h7] at h8; exact h8
      have g4 : (o a).steps[i.1].2 = tr[i.1].child.filling := g1
      simp only [hE, ite_false, mul_one]
      change _ = _ * S13.terminalAtomMass (some (o a).steps[i.1].1.child) (o a).steps[i.1].2
      rw [g4, g2, ← g3, ← atom_eq]
  unfold bodyMass
  rw [← atom_eq, mul_assoc (ENNReal.ofReal _), key]
  ring

/-- The whole tree. -/
theorem Good.all {x : FiniteSample k} {R : EmbeddedDisk (ST1.representative x.1.1)} {d} (hA : IsTree A En L)
    (h : Good A En L src tgt o x R d) :
    atom R.filling * ∏ a ∈ A, ((o a).steps.map fun q => (volume : Measure unitInterval) (P480.fitSet q.1)).prod =
      ∏ a ∈ A, bodyMass (o a) := by
  have h1 := Finset.prod_congr rfl fun a (ha : a ∈ A) => h.one hA ha
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h1
  have h2 : ∏ a ∈ A, ∏ i ∈ (Finset.range (o a).steps.length).filter (· ∈ En a), atom (d (a ++ [i])).disk.filling =
      ∏ b ∈ A.erase [], atom (d b).disk.filling := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun q _ => q.1 ++ [q.2]) ?_ ?_ ?_ fun _ _ => rfl
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.1 hq
      exact Finset.mem_erase.2 ⟨by simp, (hA.step _ _).2 ⟨hq1, (Finset.mem_filter.1 hq2).2⟩⟩
    · rintro ⟨a, i⟩ - ⟨b, j⟩ - he
      obtain ⟨rfl, hh⟩ := List.append_inj' he rfl
      cases hh; rfl
    · intro b hb
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hb
      rcases List.eq_nil_or_concat b with rfl | ⟨a, i, rfl⟩
      · exact (h3 rfl).elim
      · rw [List.concat_eq_append] at h4 ⊢
        obtain ⟨h5, h6⟩ := (hA.step a i).1 h4
        obtain ⟨e, -, g, -⟩ := h.event hA h4
        have := (List.getElem?_eq_some_iff.1 g).1
        rw [h.len h5] at this
        exact ⟨⟨a, i⟩, Finset.mem_sigma.2 ⟨h5, Finset.mem_filter.2 ⟨Finset.mem_range.2 this, h6⟩⟩, rfl⟩
  rw [h2, ← Finset.mul_prod_erase A _ hA.root, h.root] at h1
  set W := ∏ b ∈ A.erase [], atom (d b).disk.filling with hW
  have w0 : W ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => atom_ne_zero _
  have w1 : W ≠ ⊤ := ENNReal.prod_ne_top fun b _ => atom_ne_top _
  refine (ENNReal.mul_left_inj w0 w1).1 ?_
  rw [← h1]
  change _ = atom R.filling * W * _
  ring

end CriticalFK.P1595
