import CriticalFK.P866Defs

/-! P866: calculus of affine observations, rows of realized codes, and the telescope along the callers. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P866
open I01

variable {c : FiniteChartCode}

theorem AffineOn.congr {f g : Obs} (hf : AffineOn c f)
    (h : ∀ x P m, c.Realized x P m → g x P m = f x P m) : AffineOn c g := by
  obtain ⟨e, he⟩ := hf
  exact ⟨e, fun x P m hx => (h x P m hx).trans (he x P m hx)⟩

theorem AffineOn.const (n : ℤ) : AffineOn c fun _ _ _ => n := ⟨.unit n, fun _ _ _ _ => rfl⟩

theorem AffineOn.add {f g : Obs} (hf : AffineOn c f) (hg : AffineOn c g) :
    AffineOn c fun x P m => f x P m + g x P m := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨e', he'⟩ := hg
  exact ⟨.add e e', fun x P m hx => congrArg₂ (· + ·) (he x P m hx) (he' x P m hx)⟩

theorem AffineOn.neg {f : Obs} (hf : AffineOn c f) : AffineOn c fun x P m => -f x P m := by
  obtain ⟨e, he⟩ := hf
  exact ⟨.neg e, fun x P m hx => congrArg (- ·) (he x P m hx)⟩

theorem AffineOn.sub {f g : Obs} (hf : AffineOn c f) (hg : AffineOn c g) :
    AffineOn c fun x P m => f x P m - g x P m :=
  (hf.add hg.neg).congr fun _ _ _ _ => sub_eq_add_neg _ _

/-- Multiplication by a sign. -/
theorem AffineOn.sgn {f : Obs} (hf : AffineOn c f) (k : ℕ) :
    AffineOn c fun x P m => sgn k * f x P m := by
  unfold P866.sgn
  split_ifs
  · exact hf.congr fun _ _ _ _ => one_mul _
  · exact hf.neg.congr fun _ _ _ _ => by ring

/-- A code without realizations has only affine observations. -/
theorem AffineOn.empty (h : ∀ x P m, ¬ c.Realized x P m) (f : Obs) : AffineOn c f :=
  ⟨.unit 0, fun x P m hx => (h x P m hx).elim⟩

/-- The coordinates themselves. -/
theorem AffineOn.first (i : Fin c.key.schema.first.length) :
    AffineOn c fun x P m => (chartCoordinates c.key x P m).Y i := ⟨.first i, fun _ _ _ _ => rfl⟩
theorem AffineOn.discrepancy (i : Fin c.key.schema.chunks) :
    AffineOn c fun x P m => (chartCoordinates c.key x P m).e i := ⟨.discrepancy i, fun _ _ _ _ => rfl⟩

/-- A finite sum. -/
theorem AffineOn.sum {ι : Type} (s : Finset ι) (f : ι → Obs) (h : ∀ i ∈ s, AffineOn c (f i)) :
    AffineOn c fun x P m => ∑ i ∈ s, f i x P m := by
  induction s using Finset.induction_on with
  | empty => exact (AffineOn.const 0).congr fun _ _ _ _ => by simp
  | insert a s ha ih =>
    exact ((h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr
        fun _ _ _ _ => Finset.sum_insert ha

/-! ### Rows of a realized code -/

theorem values_eq (s t : List (ℕ × ℕ)) (rev : Bool) :
    transportValues s t rev = ((pairs s t).map (pairValue rev)).dedup := by
  simp only [transportValues, pairs, List.map_flatMap, List.map_map]
  rfl

theorem witness_mem {s t : List (ℕ × ℕ)} {rev : Bool} {r : ℕ} {z} (h : witness s t rev r = some z) : z ∈ branchPairs s t rev r := by
  unfold witness at h
  simp only [Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · exact List.mem_of_find?_eq_some h
  · exact List.mem_of_find?_eq_some h
  · exact List.mem_of_head? h

theorem witness_exists {s t : List (ℕ × ℕ)} {rev : Bool} {r : ℕ} (h : r < (transportValues s t rev).length) :
    ∃ z, witness s t rev r = some z ∧ z ∈ pairs s t ∧ (transportValues s t rev)[r]? = some (pairValue rev z) := by
  have hv := List.getElem?_eq_getElem h
  have hm : (transportValues s t rev)[r] ∈ transportValues s t rev := List.getElem_mem h
  obtain ⟨y, hy, hyv⟩ : ∃ y ∈ pairs s t, pairValue rev y = (transportValues s t rev)[r] := by
    have h2 : ∀ v ∈ transportValues s t rev, ∃ y ∈ pairs s t, pairValue rev y = v := by
      intro v hv
      rw [values_eq] at hv
      simpa using hv
    exact h2 _ hm
  have hb : y ∈ branchPairs s t rev r := by
    unfold branchPairs; rw [hv]; exact List.mem_filter.2 ⟨hy, by simpa using hyv⟩
  obtain ⟨z, hz⟩ : ∃ z, witness s t rev r = some z := by
    cases hw : witness s t rev r with
    | some z => exact ⟨z, rfl⟩
    | none =>
      unfold witness at hw
      simp only [Option.or_eq_none_iff, List.head?_eq_none_iff] at hw
      rw [hw.2.2] at hb; exact (List.not_mem_nil hb).elim
  have h1 := witness_mem hz
  unfold branchPairs at h1
  rw [hv] at h1
  obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
  exact ⟨z, hz, h2, by rw [hv, of_decide_eq_true h3]⟩

/-- Where a row of a code comes from, in EVERY realization of the code. -/
theorem row_origin {q : Row} (hq : q.In c) {x P m} (hx : c.Realized x P m) :
    ∃ g ∈ c.groups, q.source ∈ g.flatMap (piecePorts · true) ∧
      q.consumer ∈ g.flatMap (piecePorts · false) ∧
      q.rev = transportReversed (chartInterface x P c.key.requests m q.source)
        (chartInterface x P c.key.requests m q.consumer) ∧
      q.branch < (transportValues (chartInterface x P c.key.requests m q.source)
        (chartInterface x P c.key.requests m q.consumer) q.rev).length := by
  obtain ⟨b, hb⟩ := hq
  have hs : c.rows = c.groups.map fun g =>
      (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup :=
    (congrArg FiniteChartCode.rows hx.2).symm
  have hm : c.rows[b] ∈ c.rows := List.getElem_mem b.isLt
  obtain ⟨g, hgc, hg⟩ := List.mem_map.mp ((congrArg (c.rows[b] ∈ ·) hs).mp hm)
  rw [← hg] at hb
  simp only [List.mem_dedup, List.mem_append] at hb
  obtain ⟨y, hy, h⟩ : ∃ y : SlotRowQuery, (y = .transport q.source q.consumer q.rev q.branch ∨
      y = .threshold q.source q.consumer q.rev q.branch) ∧
      (y ∈ g.flatMap (pieceRows c.key.requests) ∨ y ∈ transportRows x P c.key.requests m g) := by
    rcases hb with hb | hb
    · exact ⟨_, .inl rfl, hb⟩
    · exact ⟨_, .inr rfl, hb⟩
  refine ⟨g, hgc, ?_⟩
  rcases h with h | h
  · obtain ⟨k, -, hk⟩ := List.mem_flatMap.mp h
    unfold pieceRows at hk
    split at hk
    · rename_i r hr
      rcases hy with rfl | rfl <;>
        cases r <;> simp_all [MosaicRequest.isChunk, MosaicRequest.isSweep, retainedTerminal]
    · simp at hk
  · obtain ⟨s, hs', h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht', h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
    have hr' := List.mem_range.mp hr
    rcases hy with rfl | rfl <;>
      · simp only [List.mem_cons, SlotRowQuery.transport.injEq, SlotRowQuery.threshold.injEq,
          List.not_mem_nil, or_false, false_or, reduceCtorEq] at h
        obtain ⟨h1, h2, h3, h4⟩ := h
        rw [h3, h1, h2, h4]
        exact ⟨hs', ht', rfl, hr'⟩

theorem row_lt {q : Row} (hq : q.In c) {x P m} (hx : c.Realized x P m) :
    q.branch < (transportValues (chartInterface x P c.key.requests m q.source)
      (chartInterface x P c.key.requests m q.consumer) q.rev).length :=
  (row_origin hq hx).choose_spec.2.2.2.2

theorem port_kind {g : List ℕ} {o : Bool} {t : BoundaryPort} (h : t ∈ g.flatMap (piecePorts · o)) :
    t.2.1 = o ∧ (t.2.2 = 0 ∨ t.2.2 = 1) := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
  simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> simp

/-- The row is the difference of the two positions of its witness. -/
theorem row_value {q : Row} (hq : q.In c) {x P m} (hx : c.Realized x P m) :
    chartTransport x P c.key.requests m q.source q.consumer q.rev q.branch =
      some (pairValue q.rev (wit c q x P m)) := by
  obtain ⟨z, hz, -, hv⟩ := witness_exists (row_lt hq hx)
  rw [wit, hz]
  exact hv

theorem wit_mem {q : Row} (hq : q.In c) {x P m} (hx : c.Realized x P m) :
    wit c q x P m ∈ pairs (chartInterface x P c.key.requests m q.source)
      (chartInterface x P c.key.requests m q.consumer) := by
  obtain ⟨z, hz, hm, -⟩ := witness_exists (row_lt hq hx)
  rw [wit, hz]
  exact hm

theorem sgn_cases (k : ℕ) : sgn k = 1 ∨ sgn k = -1 := by unfold sgn; split_ifs <;> simp

/-- It is enough to compare the two signed positions. -/
theorem row_affine {q : Row} (hq : q.In c) (hd : Directed c)
    (h : AffineOn c fun x P m => consumerPos c q x P m - sourcePos c q x P m) :
    AffineOn c fun x P m => pairValue q.rev (wit c q x P m) := by
  rcases hd q hq with hr | h0
  · refine (h.sgn q.consumer.2.2).congr fun x P m _ => ?_
    simp only [pairValue, hr, Row.natural, consumerPos, sourcePos]
    rcases sgn_cases q.source.2.2 with h1 | h1 <;> rcases sgn_cases q.consumer.2.2 with h2 | h2 <;>
      simp [h1, h2] <;> ring
  · -- the consumer position is zero
    have hs : AffineOn c fun x P m => ((wit c q x P m).1.2 : ℤ) := by
      refine (h.sgn q.source.2.2).neg.congr fun x P m hx => ?_
      simp only [consumerPos, sourcePos, h0 x P m hx]
      rcases sgn_cases q.source.2.2 with h1 | h1 <;> simp [h1]
    cases hr : q.rev
    · refine hs.neg.congr fun x P m hx => ?_
      simp [pairValue, h0 x P m hx]
    · refine hs.congr fun x P m hx => ?_
      simp [pairValue, h0 x P m hx]

theorem transportRows_of {c : FiniteChartCode} (hd : Directed c)
    (h : ∀ q : Row, q.In c → AffineOn c fun x P m => consumerPos c q x P m - sourcePos c q x P m) :
    P550.TransportRows c := by
  have key : ∀ q : Row, q.In c → ∃ e : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks,
      ∀ x P m, c.Realized x P m →
        chartTransport x P c.key.requests m q.source q.consumer q.rev q.branch =
          some (e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e) := by
    intro q hq
    obtain ⟨e, he⟩ := row_affine hq hd (h q hq)
    exact ⟨e, fun x P m hx => (row_value hq hx).trans (congrArg some (he x P m hx))⟩
  intro b i
  have hmem : c.rows[b][i] ∈ c.rows[b] := List.getElem_mem i.isLt
  split
  · rename_i s t rev k hq
    exact key ⟨s, t, rev, k⟩ ⟨b, .inl (hq ▸ hmem)⟩
  · rename_i s t rev k hq
    exact key ⟨s, t, rev, k⟩ ⟨b, .inr (hq ▸ hmem)⟩
  · trivial

/-! ### Telescope along the callers -/

/-- The slot of the row is on the rim of the caller `a` in every realization. -/
def OnRim (c : FiniteChartCode) (q : Row) (a : S12.Address) : Prop :=
  ∀ x P m, c.Realized x P m → slot c q x P m ∈ rim x a
def OffRim (c : FiniteChartCode) (q : Row) (a : S12.Address) : Prop :=
  ∀ x P m, c.Realized x P m → slot c q x P m ∉ rim x a

theorem rim_dichotomy (hl : Lifts c) {q : Row} (hq : q.In c) {a : S12.Address}
    (ha : a <+: q.address c) : OnRim c q a ∨ OffRim c q a := by
  by_cases h : ∃ x P m, c.Realized x P m ∧ slot c q x P m ∈ rim x a
  · obtain ⟨x, P, m, hx, hm⟩ := h
    exact .inl fun x' P' m' hx' => ((hl q hq x P m x' P' m' hx hx').rim a ha).mp hm
  · exact .inr fun x P m hx hm => h ⟨x, P, m, hx, hm⟩

theorem telescope {q : Row} (a₀ : S12.Address)
    (h0 : OnRim c q a₀)
    (h0' : AffineOn c fun x P m => rimPos x a₀ (slot c q x P m) - sourcePos c q x P m)
    (hstep : ∀ a n, a ++ [n] <+: q.address c → OnRim c q a → OnRim c q (a ++ [n]) ∧
      AffineOn c fun x P m => rimPos x (a ++ [n]) (slot c q x P m) - rimPos x a (slot c q x P m)) :
    ∀ d : List ℕ, a₀ ++ d <+: q.address c → OnRim c q (a₀ ++ d) ∧
      AffineOn c fun x P m => rimPos x (a₀ ++ d) (slot c q x P m) - sourcePos c q x P m := by
  intro d
  induction d using List.reverseRecOn with
  | nil => intro _; simpa using ⟨h0, h0'⟩
  | append_singleton d n ih =>
    intro hd
    rw [← List.append_assoc] at hd ⊢
    obtain ⟨h1, h2⟩ := ih ((List.prefix_append _ _).trans hd)
    obtain ⟨h3, h4⟩ := hstep _ n hd h1
    exact ⟨h3, (h4.add h2).congr fun _ _ _ _ => by ring⟩

/-- Among the prefixes with a property there is a shortest one. -/
theorem shortest {p : S12.Address → Prop} {b : S12.Address} (h : ∃ a, a <+: b ∧ p a) :
    ∃ a, a <+: b ∧ p a ∧ ∀ a', a' <+: a → a' ≠ a → ¬ p a' := by
  have hn : ∃ n, ∃ a, a <+: b ∧ p a ∧ a.length = n := by
    obtain ⟨a, h1, h2⟩ := h; exact ⟨_, a, h1, h2, rfl⟩
  obtain ⟨a, h1, h2, h3⟩ := Nat.find_spec hn
  refine ⟨a, h1, h2, fun a' ha hne hp => ?_⟩
  have hlt : a'.length < a.length := lt_of_le_of_ne ha.length_le fun he => hne (ha.eq_of_length he)
  exact Nat.find_min hn (h3 ▸ hlt) ⟨a', ha.trans h1, hp, rfl⟩

/-- Assembly of one row: from the source to the first rim, from rim to rim, from the last rim to
the consumer; or directly, if the slot is created and consumed by the same caller. -/
theorem positions_of (hl : Lifts c) {q : Row} (hq : q.In c)
    (hdirect : (∀ a, a <+: q.address c → OffRim c q a) →
      AffineOn c fun x P m => consumerPos c q x P m - sourcePos c q x P m)
    (hfirst : ∀ a, a <+: q.address c → OnRim c q a → (∀ a', a' <+: a → a' ≠ a → OffRim c q a') →
      AffineOn c fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m)
    (hstep : ∀ a n, a ++ [n] <+: q.address c → OnRim c q a → OnRim c q (a ++ [n]) ∧
      AffineOn c fun x P m => rimPos x (a ++ [n]) (slot c q x P m) - rimPos x a (slot c q x P m))
    (hlast : OnRim c q (q.address c) → AffineOn c fun x P m =>
      consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m)) :
    AffineOn c fun x P m => consumerPos c q x P m - sourcePos c q x P m := by
  by_cases h : ∃ a, a <+: q.address c ∧ OnRim c q a
  · obtain ⟨a, h1, h2, h3⟩ := shortest h
    obtain ⟨d, hd⟩ := h1
    have hoff : ∀ a', a' <+: a → a' ≠ a → OffRim c q a' := fun a' ha hne =>
      (rim_dichotomy hl hq (ha.trans ⟨d, hd⟩)).resolve_left (h3 a' ha hne)
    obtain ⟨h4, h5⟩ := telescope a h2 (hfirst a ⟨d, hd⟩ h2 hoff) hstep d (hd ▸ List.prefix_rfl)
    rw [hd] at h4 h5
    exact ((hlast h4).add h5).congr fun _ _ _ _ => by ring
  · exact hdirect fun a ha => (rim_dichotomy hl hq ha).resolve_left fun h' => h ⟨a, ha, h'⟩

end CriticalFK.P866
