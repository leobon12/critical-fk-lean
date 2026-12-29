import CriticalFK.P2113Algebra

/-! P2113: the transfer of constants for readings WITH ring numbers. The marks are removed one after the other as in `P1681.Site.all`: in a constant reading the coefficients of all numbers cut by one mark add up to 0, and these numbers are
equal, in B as in A (`RingsMatch`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ} {B : Run} {N : S12.Address → S12.Address → Prop}

/-- The end e of the slice i is a neutral mark, and the ring is seen at n (from outside if b = false, from inside if b = true). -/
def Cutting (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n _n' : S12.Address) (b : Bool) (i : ℕ) (e : Bool) : Prop := P1681.Legit p ω h n (1, b, i, (run p (ω, m) h).cut i e)

/-- Two ends of slices of one ring which are the same number in A are the same number in B. -/
def RingsMatch (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (B : Run) : Prop := ∀ {b i i' e e' r r'}, (mosaicRequests h)[i]? = some r → (mosaicRequests h)[i']? = some r' → P1681.Cuts r → P1681.Cuts r' →
  markAxis (m.2[i]?.getD 0) r = markAxis (m.2[i']?.getD 0) r' → (∀ᶠ j in atTop, (run p (ω, m) h).ring false i e j = (run p (ω, m) h).ring false i' e' j) → ∀ᶠ j in atTop, B.ring b i e j = B.ring b i' e' j

abbrev End := ℤ × Bool × ℕ × Bool
def numR (A : Run) (l : List End) (j : ℕ) : ℤ := (l.map fun a => a.1 * A.ring a.2.1 a.2.2.1 a.2.2.2 j).sum
def piece (A : Run) (a : End) : P1681.Piece := (a.1, a.2.1, a.2.2.1, A.cut a.2.2.1 a.2.2.2)

theorem num_eq (A : Run) (l : List End) (j : ℕ) : numR A l j = P1681.numSum (A.X j) (A.P j) A.h A.m (l.map (piece A)) := by
  unfold numR P1681.numSum; rw [List.map_map]; rfl

theorem numR_sub (A : Run) (l l' : List End) (j : ℕ) : numR A (l ++ l'.map fun a => (-a.1, a.2)) j = numR A l j - numR A l' j := by
  induction l' with
  | nil => simp [numR]
  | cons a l' ih =>
    simp only [numR, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-- **Every pair of readings splits.** -/
theorem split (g : P1513.Ready p ω m) {n n' y y'} (H : Both (run p (ω, m) h) B (Cutting p ω h m) n n' y y') : ∃ (w : P1681.Word) (l : List End) (u : ℕ → ℤ), (∀ a ∈ w, P1681.Clock h a.2) ∧
    Both (run p (ω, m) h) B NoRing n n' (fun j => P1681.evalW (p.finite j ω) (p.scale j) h m w) u ∧ (∀ a ∈ l, Cutting p ω h m n n' a.2.1 a.2.2.1 a.2.2.2) ∧
    y =ᶠ[atTop] (fun j => P1681.evalW (p.finite j ω) (p.scale j) h m w + numR (run p (ω, m) h) l j) ∧ y' =ᶠ[atTop] fun j => u j + numR B l j := by
  induction H with
  | const n n' c => exact ⟨[(c, .one)], [], _, by simp [P1681.Clock], (Both.const n n' c).congr (.of_forall fun j => by simp [P1681.evalW, P1681.Atom.num]) .rfl, by simp,
      .of_forall fun j => by simp [P1681.evalW, P1681.Atom.num, numR], .of_forall fun j => by simp [numR]⟩
  | @low n n' t t' u u' s a b => exact ⟨[(1, .low n t u s)], [], _, by simp [P1681.Clock, show IsCut h n t from a.cut, show IsCut h n u from b.cut],
      (Both.low s a b).congr (.of_forall fun j => by simp only [P1681.evalW, P1681.Atom.num, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [add_zero, one_mul]; rfl) .rfl, by simp,
      .of_forall fun j => by simp only [P1681.evalW, P1681.Atom.num, numR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [add_zero, add_zero, one_mul]; rfl, .of_forall fun j => by simp [numR]⟩
  | source n n' => exact ⟨[(1, .source n)], [], _, by simp [P1681.Clock], (Both.source n n').congr (.of_forall fun j => by simp [P1681.evalW, P1681.Atom.num, Run.source, run]) .rfl, by simp,
      .of_forall fun j => by simp [P1681.evalW, P1681.Atom.num, numR, Run.source, run], .of_forall fun j => by simp [numR]⟩
  | @sub n n' y₁ y₁' y₂ y₂' _ _ i₁ i₂ =>
    obtain ⟨w, l, u, h1, h2, h3, h4, h5⟩ := i₁
    obtain ⟨w', l', u', h1', h2', h3', h4', h5'⟩ := i₂
    refine ⟨w ++ w'.map fun a => (-a.1, a.2), l ++ l'.map fun a => (-a.1, a.2), _, ?_, (h2.sub h2').congr (.of_forall fun j => ?_) .rfl, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h1 a ha
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h1' a' ha'
    · simp only [P1681.eval_append, P1681.eval_neg]; ring
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h3 a ha
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h3' a' ha'
    · filter_upwards [h4, h4'] with j q1 q2
      simp only [P1681.eval_append, P1681.eval_neg, numR_sub, q1, q2]; ring
    · filter_upwards [h5, h5'] with j q1 q2
      simp only [numR_sub, q1, q2]; ring
  | congr _ a b i =>
    obtain ⟨w, l, u, h1, h2, h3, h4, h5⟩ := i
    exact ⟨w, l, u, h1, h2, h3, a.symm.trans h4, b.symm.trans h5⟩
  | @up n n' k k' i y y' _ a b ih =>
    obtain ⟨w, l, u, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨w, l, u, h1, h2.up a b, fun q hq => ⟨(h3 q hq).1, (h3 q hq).2.1, (h3 q hq).2.2.up g (i' := i) ?_⟩, h4, h5⟩
    exact a.2.mono fun j ⟨z, e, s, k, q1, q2⟩ => ⟨z, e, q1, by rw [q2]; rfl⟩
  | @ring n n' b i e hL => exact ⟨[], [(1, b, i, e)], fun _ => 0, by simp, (Both.const n n' 0).congr (.of_forall fun j => by simp [P1681.evalW]) .rfl, by simpa using hL,
      .of_forall fun j => by simp [P1681.evalW, numR], .of_forall fun j => by simp [numR]⟩

theorem numR_split (A : Run) (Q : End → Prop) (l : List End) (j : ℕ) : numR A l j = numR A (l.filter fun a => Q a) j + numR A (l.filter fun a => ¬ Q a) j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [numR, List.filter_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases hQ : Q a
    · simp only [hQ, decide_true, ite_true, not_true, decide_false, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]; rw [ih]; ring
    · simp only [hQ, decide_false, Bool.false_eq_true, ite_false, not_false_iff, decide_true, ite_true, List.map_cons, List.sum_cons]; rw [ih]; ring

theorem numR_const (A : Run) (c : ℕ → ℤ) (l : List End) (hl : ∀ a ∈ l, ∀ᶠ j in atTop, A.ring a.2.1 a.2.2.1 a.2.2.2 j = c j) : ∀ᶠ j in atTop, numR A l j = (l.map fun a => a.1).sum * c j := by
  induction l with
  | nil => exact .of_forall fun j => by simp [numR]
  | cons a l ih =>
    filter_upwards [ih fun a ha => hl a (List.mem_cons_of_mem _ ha), hl a List.mem_cons_self] with j h1 h2
    simp only [numR, List.map_cons, List.sum_cons] at h1 ⊢
    rw [h1, h2]; ring

/-- Two pieces with one mark at one caller: one side of one ring. -/
theorem same_axis (T : P1681.Site p ω h m) {n} {a a' : P1681.Piece} (ha : P1681.Legit p ω h n a) (ha' : P1681.Legit p ω h n a') {lo hi lo' hi' k} (ht : a.2.2.2 = .mark lo hi k) (ht' : a'.2.2.2 = .mark lo' hi' k) :
    a'.2.1 = a.2.1 ∧ a'.2.2.2 = a.2.2.2 ∧ ∃ r r', (mosaicRequests h)[a.2.2.1]? = some r ∧ (mosaicRequests h)[a'.2.2.1]? = some r' ∧ P1681.Cuts r ∧ P1681.Cuts r' ∧
      markAxis (m.2[a.2.2.1]?.getD 0) r = markAxis (m.2[a'.2.2.1]?.getD 0) r' := by
  obtain ⟨⟨r, hr, hcr, htr⟩, -, hR⟩ := ha
  obtain ⟨⟨r', hr', hcr', htr'⟩, -, hR'⟩ := ha'
  obtain ⟨e, b, i, t⟩ := a
  obtain ⟨e', b', i', t'⟩ := a'
  dsimp only at *
  subst ht ht'
  obtain ⟨rfl, rfl, hax⟩ := T.separate _ _ r r' hr hr' lo hi lo' hi' k htr htr'
  refine ⟨?_, rfl, r, r', hr, hr', hcr, hcr', hax⟩
  cases b <;> cases b' <;> first | rfl | skip
  · exact (P1681.Reach.not_both T.ready hr hr' hax hR hR').elim
  · exact (P1681.Reach.not_both T.ready hr' hr hax.symm hR' hR).elim

/-- **Transfer with ring numbers.** -/
theorem transfer_ring (S : P1680.Site p ω h m) (S3 : P1644.Set3 p ω m) (T : P1681.Site p ω h m) (M : Match (run p (ω, m) h) B N) (R : RimUp (run p (ω, m) h) B) (KR : RingsMatch p ω h m B) {n n' y y'} (hn : N n n')
    (hh : Here p ω n) (H : Both (run p (ω, m) h) B (Cutting p ω h m) n n' y y') (hf : Fixed y) : Agree y y' := by
  obtain ⟨w, l, u, hw, hb, hleg, e1, e2⟩ := split S.ready H
  have hP := S.ready.base.scale
  suffices key : ∀ (K : ℕ) (l : List End), l.length ≤ K → (∀ a ∈ l, Cutting p ω h m n n' a.2.1 a.2.2.1 a.2.2.2) →
      Fixed (fun j => P1681.evalW (p.finite j ω) (p.scale j) h m w + numR (run p (ω, m) h) l j) → Agree (fun j => P1681.evalW (p.finite j ω) (p.scale j) h m w + numR (run p (ω, m) h) l j) fun j => u j + numR B l j from
    (key _ l le_rfl hleg (hf.imp fun c hc => by filter_upwards [hc, e1] with j q1 q2 using q2.symm.trans q1)).congr e1.symm e2.symm
  clear hleg e1 e2
  intro K
  induction K with
  | zero =>
    intro l hl _ hf
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    simp only [numR, List.map_nil, List.sum_nil, add_zero] at hf ⊢
    exact transfer_all S S3 M R hn hh hb hf
  | succ K ih =>
    intro l hl hleg hf
    rcases l with _ | ⟨a₀, l'⟩
    · exact ih [] (Nat.zero_le _) (by simp) hf
    set l := a₀ :: l' with hlst
    set A := run p (ω, m) h with hA
    have hmem : a₀ ∈ l := List.mem_cons_self
    have ha₀ := hleg a₀ hmem
    obtain ⟨lo, hi, k, ht⟩ := ha₀.2.1
    let Q : End → Prop := fun a => ∃ lo' hi', A.cut a.2.2.1 a.2.2.2 = .mark lo' hi' k
    set U := l.filter fun a => ¬ Q a with hU
    have hUleg : ∀ a ∈ U, Cutting p ω h m n n' a.2.1 a.2.2.1 a.2.2.2 := fun a ha => hleg a (List.mem_filter.1 ha).1
    set E : ℤ := ((l.filter fun a => Q a).map fun a => a.1).sum with hE
    have hsame : ∀ a ∈ l.filter fun a => Q a, (∀ j, A.ring a.2.1 a.2.2.1 a.2.2.2 j = A.ring a₀.2.1 a₀.2.2.1 a₀.2.2.2 j) ∧ ∀ᶠ j in atTop, B.ring a.2.1 a.2.2.1 a.2.2.2 j = B.ring a₀.2.1 a₀.2.2.1 a₀.2.2.2 j := by
      intro a ha
      obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
      obtain ⟨lo', hi', h3⟩ := of_decide_eq_true h2
      obtain ⟨f1, f2, r, r', g1, g2, g3, g4, g5⟩ := same_axis T ha₀ (hleg a h1) ht h3
      have f1 : a.2.1 = a₀.2.1 := f1
      have f2 : A.cut a.2.2.1 a.2.2.2 = A.cut a₀.2.2.1 a₀.2.2.2 := f2
      have ring : ∀ b j, A.ring b a.2.2.1 a.2.2.2 j = A.ring b a₀.2.2.1 a₀.2.2.2 j := fun b j => by
        unfold Run.ring; rw [f2]
        exact_mod_cast ((P1681.ringNum_axis g1 g2 g3 g5 b _).2).symm
      rw [f1]
      exact ⟨ring _, KR g2 g1 g4 g3 g5.symm (.of_forall (ring _))⟩
    have hsum : ∀ᶠ j in atTop, numR A l j = E * A.ring a₀.2.1 a₀.2.2.1 a₀.2.2.2 j + numR A U j := by
      filter_upwards [numR_const A _ _ fun a ha => .of_forall (hsame a ha).1] with j hj
      rw [numR_split A Q l j, hj]
    have hsum' : ∀ᶠ j in atTop, numR B l j = E * B.ring a₀.2.1 a₀.2.2.1 a₀.2.2.2 j + numR B U j := by
      filter_upwards [numR_const B _ _ fun a ha => (hsame a ha).2] with j hj
      rw [numR_split B Q l j, hj]
    by_cases hE0 : E = 0
    · have hlen : U.length ≤ K := by
        have h1 : U.length < l.length := by
          refine List.length_filter_lt_length_iff_exists.2 ⟨a₀, hmem, ?_⟩
          simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
          exact ⟨lo, hi, ht⟩
        omega
      have h1 : ∀ᶠ j in atTop, numR A l j = numR A U j := hsum.mono fun j hj => by rw [hj, hE0]; ring
      have h2 : ∀ᶠ j in atTop, numR B l j = numR B U j := hsum'.mono fun j hj => by rw [hj, hE0]; ring
      refine (ih U hlen hUleg (hf.imp fun c hc => ?_)).congr (h1.mono fun j hj => by simp only [hj]) (h2.mono fun j hj => by simp only [hj])
      filter_upwards [hc, h1] with j q1 q2
      rw [← q1, q2]
    exfalso
    obtain ⟨c0, hc0⟩ := (T.tame n _ hb.seen).limit hP
    obtain ⟨L, hL1, hL2⟩ := T.sum (n := n) (U.map (piece A)) fun a ha => by
      obtain ⟨a', h1, rfl⟩ := List.mem_map.1 ha
      exact hUleg a' h1
    obtain ⟨⟨r, hr, hc, -⟩, -, -⟩ := id ha₀
    obtain ⟨y, hy, hy1, hy2⟩ := P1681.ring_limits T.ready T.slice T.legal hr hc
    obtain ⟨t0, t1, t2⟩ := T.times ha₀
    have hlim : Tendsto (fun j => ((P1681.evalW (p.finite j ω) (p.scale j) h m w + numR A l j : ℤ) : ℝ) / p.scale j) atTop (𝓝 (c0 + L + E * (y * mosaicTime m (A.cut a₀.2.2.1 a₀.2.2.2)))) := by
      refine ((hc0.add hL1).add ((hy2 a₀.2.1 _ t0 t1).const_mul (E : ℝ))).congr' ?_
      filter_upwards [hsum] with j hj
      rw [hj, num_eq]
      change _ = ((P1681.evalW (p.finite j ω) (p.scale j) h m w + (E * (P1681.ringNum (p.finite j ω) (p.scale j) h m a₀.2.1 a₀.2.2.1 (A.cut a₀.2.2.1 a₀.2.2.2) : ℤ) + P1681.numSum (p.finite j ω) (p.scale j) h m (U.map (piece A))) : ℤ) : ℝ) / p.scale j
      rw [← hA]
      push_cast; ring
    have hz := tendsto_nhds_unique hlim (P1645.fixed_limit hP hf)
    obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hy
    refine T.free w ((U.map (piece A)).map fun a => (a.1, a.2.2)) E a₀.2.2.1 lo hi k η (fun a ha => ?_) (fun a ha => ?_) hE0 (t2 lo hi k ht) (by exact_mod_cast hη) ⟨?_, ?_⟩
    · have h1 := hw a ha
      obtain ⟨e, a⟩ := a
      cases a with
      | low n t u s => exact ⟨T.clock ha₀ ht h1.1, T.clock ha₀ ht h1.2⟩
      | _ => trivial
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨a'', ha'', rfl⟩ := List.mem_map.1 ha'
      have h2 := of_decide_eq_true (List.mem_filter.1 ha'').2
      exact fun lo' hi' h3 => h2 ⟨lo', hi', h3⟩
    · rw [← hz]
      refine ((hc0.add hL2).add ((hy1.mul_const (mosaicTime m (A.cut a₀.2.2.1 a₀.2.2.2))).const_mul (E : ℝ))).congr fun j => ?_
      have ht : A.cut a₀.2.2.1 a₀.2.2.2 = .mark lo hi k := ht
      rw [ht]; unfold P1681.rest; ring
    · exact (hy1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le

/-- Every reading of A is tame. -/
theorem tame_ring (T : P1681.Site p ω h m) {n n' y y'} (H : Both (run p (ω, m) h) B (Cutting p ω h m) n n' y y') : Tame p.scale y := by
  obtain ⟨w, l, u, hw, hb, hleg, e1, -⟩ := split T.ready H
  have h1 := T.all hw hb.seen _ (l.map (piece (run p (ω, m) h))) le_rfl fun a ha => by
    obtain ⟨a', h1, rfl⟩ := List.mem_map.1 ha
    exact hleg a' h1
  have e : y =ᶠ[atTop] fun j => P1681.evalW (p.finite j ω) (p.scale j) h m w + P1681.numSum (p.finite j ω) (p.scale j) h m (l.map (piece (run p (ω, m) h))) := e1.mono fun j hj => hj.trans (congrArg _ (num_eq _ l j))
  rcases h1 with ⟨d, h5⟩ | ⟨c, hc, h5⟩
  · exact .inl ⟨d, by filter_upwards [e, h5] with j r1 r2; rw [r1, r2]⟩
  · exact .inr ⟨c, hc, h5.congr' (e.mono fun j hj => by simp only [hj])⟩

end
end CriticalFK.P2113
#print axioms CriticalFK.P2113.transfer_ring
