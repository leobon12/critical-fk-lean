import CriticalFK.P1681Lines

/-! P1681: a reading is a word in the side minima and sources, plus integer multiples of the numbers which marks cut from rings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1681
open I01 S08 P965 P1153 P1374 P1513

/-- A coefficient, outside or inside, a request, a time. -/
abbrev Piece := ℤ × Bool × ℕ × MosaicTime

def numSum (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (l : List Piece) : ℤ := (l.map fun a => a.1 * (ringNum x P h m a.2.1 a.2.2.1 a.2.2.2 : ℤ)).sum

section algebra
variable (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks)

theorem eval_append (w w' : Word) : evalW x P h m (w ++ w') = evalW x P h m w + evalW x P h m w' := by simp [evalW]
theorem num_append (l l' : List Piece) : numSum x P h m (l ++ l') = numSum x P h m l + numSum x P h m l' := by simp [numSum]

theorem eval_neg (w : Word) : evalW x P h m (w.map fun a => (-a.1, a.2)) = - evalW x P h m w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [evalW, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

theorem num_neg (l : List Piece) : numSum x P h m (l.map fun a => (-a.1, a.2)) = - numSum x P h m l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [numSum, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
end algebra

/-- The atoms of a word read cuts of clocks only. -/
def Clock (h : ℕ) : Atom → Prop
  | .low n t u _ => IsCut h n t ∧ IsCut h n u
  | _ => True

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- What is used of a ring cut which is seen at `n`. -/
def Legit (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (n : S12.Address) (a : Piece) : Prop :=
  (∃ r, (mosaicRequests h)[a.2.2.1]? = some r ∧ Cuts r ∧ a.2.2.2 ∈ r.times) ∧ P1645.Neutral a.2.2.2 ∧ Reach p ω h a.2.1 a.2.2.1 n

/-- **Every reading splits.** -/
theorem split (g : Ready p ω m) {n : S12.Address} {y : ℕ → ℤ} (H : P1645.Seen true (fun j => p.finite j ω) p.scale h m n y) :
    ∃ (w : Word) (l : List Piece), (∀ a ∈ w, Clock h a.2) ∧
      P1645.Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m w) ∧ (∀ a ∈ l, Legit p ω h n a) ∧
      y =ᶠ[atTop] fun j => evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l := by
  have zero : ∀ n, P1645.Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m []) := fun n => .const n 0
  have one : ∀ {n : S12.Address} {y : ℕ → ℤ} {b i t}, Legit p ω h n (1, b, i, t) →
      (∀ᶠ j in atTop, y j = ringNum (p.finite j ω) (p.scale j) h m b i t) → ∃ (w : Word) (l : List Piece), (∀ a ∈ w, Clock h a.2) ∧
      P1645.Seen false (fun j => p.finite j ω) p.scale h m n (fun j => evalW (p.finite j ω) (p.scale j) h m w) ∧ (∀ a ∈ l, Legit p ω h n a) ∧
      y =ᶠ[atTop] fun j => evalW (p.finite j ω) (p.scale j) h m w + numSum (p.finite j ω) (p.scale j) h m l := fun {n y b i t} hl hy =>
    ⟨[], [(1, b, i, t)], by simp, zero n, by simpa using hl, hy.mono fun j hj => by simp [evalW, numSum, hj]⟩
  induction H with
  | const n c => exact ⟨[(c, .one)], [], by simp [Clock], (P1645.Seen.const n c).congr (.of_forall fun j => by simp [evalW, Atom.num]), by simp,
      .of_forall fun j => by simp [evalW, Atom.num, numSum]⟩
  | @low n s t u ht hu => exact ⟨[(1, .low n t u s)], [], by simp [Clock, ht, hu],
      (P1645.Seen.low (s := s) ht hu).congr (.of_forall fun j => by simp [evalW, Atom.num, lowAt]), by simp,
      .of_forall fun j => by simp [evalW, Atom.num, numSum, lowAt]⟩
  | source n => exact ⟨[(1, .source n)], [], by simp [Clock], (P1645.Seen.source n).congr (.of_forall fun j => by simp [evalW, Atom.num]), by simp,
      .of_forall fun j => by simp [evalW, Atom.num, numSum]⟩
  | @sub n y y' _ _ ih ih' =>
    obtain ⟨w, l, h1, h2, h3, h4⟩ := ih
    obtain ⟨w', l', h1', h2', h3', h4'⟩ := ih'
    refine ⟨w ++ w'.map fun a => (-a.1, a.2), l ++ l'.map fun a => (-a.1, a.2), ?_, (h2.sub h2').congr (.of_forall fun j => ?_), ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h1 a ha
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h1' a' ha'
    · simp only [eval_append, eval_neg]; ring
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h3 a ha
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h3' a' ha'
    · filter_upwards [h4, h4'] with j q1 q2
      simp only [eval_append, eval_neg, num_append, num_neg, q1, q2]; ring
  | congr _ he ih =>
    obtain ⟨w, l, h1, h2, h3, h4⟩ := ih
    exact ⟨w, l, h1, h2, h3, he.symm.trans h4⟩
  | @up n n' i r y hr ha hj _ hb ih =>
    obtain ⟨w, l, h1, h2, h3, h4⟩ := ih
    refine ⟨w, l, h1, h2.up hr ha hj hb, fun a ha => ⟨(h3 a ha).1, (h3 a ha).2.1, (h3 a ha).2.2.up g (i' := i) ?_⟩, h4⟩
    exact hb.mono fun j ⟨z, e, s, k, q1, q2⟩ => ⟨z, e, q1, by rw [q2]; rfl⟩
  | @slice n i ε a b t N _ hr ht hneu hN =>
    have hn : P1645.Here p ω n := hN.mono fun j ⟨z, e, s, runs, ⟨h1, _⟩, _⟩ => P1311.state_caller (Option.isSome_iff_exists.2 ⟨z, h1⟩)
    refine one (b := false) (i := i) (t := t) ⟨⟨_, hr, .inr ⟨n, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu, .outside g hr hn⟩ ?_
    filter_upwards [hN] with j ⟨z, e, s, runs, h1, h2, h3⟩
    simp only [ringNum, ringLen_chunk hr h1 h2, h3, Bool.false_eq_true, ite_false]
  | @blue a b t _ hr ht hneu =>
    obtain ⟨i, hr⟩ := List.getElem?_of_mem hr
    refine one (b := false) (i := i) (t := t) ⟨⟨_, hr, .inl ⟨a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu, (Reach.root hr).1⟩ (.of_forall fun j => ?_)
    simp only [ringNum, ringLen_central hr, Bool.false_eq_true, ite_false]
  | @red a b t _ hr ht hneu =>
    obtain ⟨i, hr⟩ := List.getElem?_of_mem hr
    refine one (b := true) (i := i) (t := t) ⟨⟨_, hr, .inl ⟨a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu, (Reach.root hr).2⟩ (.of_forall fun j => ?_)
    rw [ringNum_central hr]
  | @inner n n' i ε a b t y _ hr ht hneu hy =>
    refine one (b := true) (i := i) (t := t) ⟨⟨_, hr, .inr ⟨n, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hneu,
      .inside g hr (hy.mono fun j ⟨z, e, s, runs, h1, h2, _⟩ => ⟨z, e, h1, by rw [h2]; rfl⟩)⟩ ?_
    filter_upwards [hy] with j ⟨z, e, s, runs, h1, h2, h3⟩
    rw [h3, ringNum_chunk hr h1.1 h2]

end CriticalFK.P1681
#print axioms CriticalFK.P1681.split
