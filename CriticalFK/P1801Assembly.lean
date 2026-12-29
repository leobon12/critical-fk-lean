import CriticalFK.P1801Classes

/-! P1801: the repaired lifts of a code from its classes and one good sample (`lifts_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1801
open I01 P866

variable {c : FiniteChartCode} {s t : BoundaryPort} {x x' x0 : PalmSample} {P P' P0 : ℝ} {m m' m0 : MosaicMarks} {a a' a0 b b0 : ℕ}

theorem Near.symm (h : Near c s x P m a x' P' m' a') : Near c s x' P' m' a' x P m a := fun r l => (h r l).symm
theorem Near.trans (h : Near c s x P m a x' P' m' a') (h' : Near c s x' P' m' a' x0 P0 m0 a0) : Near c s x P m a x0 P0 m0 a0 :=
  fun r l => (h r l).trans (h' r l)

/-- Positions with different classes have the same order at two samples. -/
theorem near_order (h1 : Near c s x0 P0 m0 a0 x P m a) (h2 : Near c s x0 P0 m0 b0 x P m b) (hne : ¬ Near c s x0 P0 m0 a0 x0 P0 m0 b0) (h : a < b) : a0 < b0 := by
  unfold Near at hne
  push Not at hne
  obtain ⟨r, l, hne⟩ := hne
  have e1 := h1 r l
  have e2 := h2 r l
  cases h3 : endAt c s x0 P0 m0 r l with
  | none => rw [h3] at hne; exact (hne rfl).elim
  | some p0 =>
    cases h4 : endAt c s x P m r l with
    | none => rw [h3, h4] at e1; cases e1
    | some p =>
      rw [h3, h4] at e1 e2
      rw [h3] at hne
      simp only [Option.map_some, Option.some.injEq, ne_eq] at e1 e2 hne
      rcases lt_trichotomy p a with k | k | k <;> rcases lt_trichotomy p b with k' | k' | k' <;>
        rcases lt_trichotomy p0 a0 with j | j | j <;> rcases lt_trichotomy p0 b0 with j' | j' | j' <;>
        first
        | omega
        | (exfalso; simp [compare_lt_iff_lt.2, compare_gt_iff_gt.2, k, k', j, j', compare_lt_iff_lt, compare_gt_iff_gt] at e1 e2 hne; done)
        | (exfalso; have q1 := compare_lt_iff_lt (a := p) (b := a); have q2 := compare_lt_iff_lt (a := p) (b := b); have q3 := compare_lt_iff_lt (a := p0) (b := a0)
           have q4 := compare_lt_iff_lt (a := p0) (b := b0); have q5 := compare_gt_iff_gt (a := p) (b := a); have q6 := compare_gt_iff_gt (a := p) (b := b)
           have q7 := compare_gt_iff_gt (a := p0) (b := a0); have q8 := compare_gt_iff_gt (a := p0) (b := b0)
           rw [e1] at q3 q7; rw [e2] at q4 q8; first | omega | (apply hne; simp_all))

theorem mem_comm {y} : y ∈ Comm c s t x P m ↔ y.1 ∈ chartInterface x P c.key.requests m s ∧ y.2 ∈ chartInterface x P c.key.requests m t ∧ y.2.1 = y.1.1 := by
  obtain ⟨u, w⟩ := y
  simp only [Comm, pairs, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u', h1, w', ⟨h2, h3⟩, rfl, rfl⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨u, h1, w, ⟨h2, h3⟩, rfl, rfl⟩

theorem once {S : List (ℕ × ℕ)} (h : (S.map Prod.fst).Nodup) {u v : ℕ × ℕ} (hu : u ∈ S) (hv : v ∈ S) (e : u.1 = v.1) : u = v :=
  List.inj_on_of_nodup_map h hu hv e

theorem at_pos {S : List (ℕ × ℕ)} (h : S.Pairwise fun u v => u.2 < v.2) {u v : ℕ × ℕ} (hu : u ∈ S) (hv : v ∈ S) (e : u.2 = v.2) : u = v :=
  List.inj_on_of_nodup_map (f := Prod.snd) (List.pairwise_map.2 (h.imp fun h => h.ne)) hu hv e

section plain
variable (hs : (chartInterface x P c.key.requests m s).Pairwise (fun u v => u.2 < v.2))
  (hS : ((chartInterface x P c.key.requests m s).map Prod.fst).Nodup) (hT : ((chartInterface x P c.key.requests m t).map Prod.fst).Nodup)
include hs hT

/-- A common slot is known by its position in the source. -/
theorem comm_eq {y w} (hy : y ∈ Comm c s t x P m) (hw : w ∈ Comm c s t x P m) (e : y.1.2 = w.1.2) : y = w := by
  obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
  obtain ⟨k1, k2, k3⟩ := mem_comm.1 hw
  have e1 := at_pos hs h1 k1 e
  exact Prod.ext e1 (once hT h2 k2 (by rw [h3, k3, e1]))

theorem comm_sorted : (Comm c s t x P m).Pairwise fun y w => y.1.2 < w.1.2 := by
  unfold Comm pairs
  rw [List.pairwise_flatMap]
  refine ⟨fun u _ => ?_, hs.imp ?_⟩
  · have : ((chartInterface x P c.key.requests m t).filter fun b => b.1 = u.1).Pairwise fun _ _ => False := by
      have h1 : ((chartInterface x P c.key.requests m t).filter fun b => b.1 = u.1).Pairwise fun a b => a.1 ≠ b.1 :=
        (List.pairwise_map.1 hT).sublist List.filter_sublist
      refine h1.imp_of_mem ?_
      intro a b ha hb h
      have k1 : a.1 = u.1 := by simpa using (List.mem_filter.1 ha).2
      have k2 : b.1 = u.1 := by simpa using (List.mem_filter.1 hb).2
      exact h (k1.trans k2.symm)
    rw [List.pairwise_map]
    exact this.imp fun h => h.elim
  · intro u v h y hy w hw
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hw
    exact h
end plain

/-! ### The number of branches -/

theorem port_lt {i : ℕ} {o : Bool} {k : ℕ} {u} (h : u ∈ chartInterface x P c.key.requests m (i, o, k)) : i < (P865.reqs c).length := by
  by_contra hi
  have : (finiteMosaicPieces x P c.key.requests m)[i]? = none := by
    rw [P865.pieces_get, P865.pieceAt, List.getElem?_eq_none (not_lt.1 hi)]; rfl
  simp only [chartInterface, this] at h
  exact List.not_mem_nil h

theorem branches_eq (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (hp : Ports s t) (h1 : s.1 < (P865.reqs c).length) (h2 : t.1 < (P865.reqs c).length)
    {rev : Bool} (e1 : rev = transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t))
    (e2 : rev = transportReversed (chartInterface x' P' c.key.requests m' s) (chartInterface x' P' c.key.requests m' t)) :
    (transportValues (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) rev).length =
      (transportValues (chartInterface x' P' c.key.requests m' s) (chartInterface x' P' c.key.requests m' t) rev).length := by
  have e := (congrArg FiniteChartCode.transports hx.2).trans (congrArg FiniteChartCode.transports hx'.2).symm
  obtain ⟨i, o, k⟩ := s
  obtain ⟨i', o', k'⟩ := t
  obtain ⟨rfl, rfl, hk, hk'⟩ := hp
  have h := P1629.flat_inj e (i, true, k) (P1629.port_range h1 true hk) (i', false, k') (P1629.port_range h2 false hk')
  dsimp only at h
  rw [← e1, ← e2] at h
  have := congrArg List.length h
  rwa [P965.signature_length, P965.signature_length] at this

/-! ### The witness -/

theorem mem_branch {S T : List (ℕ × ℕ)} {rev : Bool} {r : ℕ} {y} : y ∈ branchPairs S T rev r ↔ y ∈ pairs S T ∧ (transportValues S T rev)[r]? = some (pairValue rev y) := by
  unfold branchPairs
  cases h : (transportValues S T rev)[r]? with
  | none => simp
  | some v => simp only [List.mem_filter, decide_eq_true_eq, Option.some.injEq]; exact and_congr_right fun _ => eq_comm

theorem witness_first {S T : List (ℕ × ℕ)} {rev : Bool} {r : ℕ} {z y} (h : witness S T rev r = some z) (hy : y ∈ branchPairs S T rev r) (h0 : y.2.2 = 0) : z.2.2 = 0 := by
  unfold witness at h
  simp only at h
  cases hf : (branchPairs S T rev r).find? fun z => z.2.2 = 0 with
  | none => exact ((List.find?_eq_none.1 hf y hy) (by simpa using h0)).elim
  | some w =>
    rw [hf] at h
    obtain rfl : w = z := by simpa using h
    simpa using List.find?_some hf

theorem witness_second {S T : List (ℕ × ℕ)} {rev : Bool} {r : ℕ} {z y} (h : witness S T rev r = some z) (hz : z.2.2 ≠ 0) (hy : y ∈ branchPairs S T rev r) (h0 : y.1.2 = 0) :
    z.1.2 = 0 := by
  have hn : (branchPairs S T rev r).find? (fun z => z.2.2 = 0) = none :=
    List.find?_eq_none.2 fun w hw hw0 => hz (witness_first h hw (by simpa using hw0))
  unfold witness at h
  simp only at h
  rw [hn, Option.none_or] at h
  cases hf : (branchPairs S T rev r).find? fun z => z.1.2 = 0 with
  | none => exact ((List.find?_eq_none.1 hf y hy) (by simpa using h0)).elim
  | some w =>
    rw [hf] at h
    obtain rfl : w = z := by simpa using h
    simpa using List.find?_some hf

theorem wit_spec {q : Row} (hq : q.In c) (hx : c.Realized x P m) :
    witness (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev q.branch = some (wit c q x P m) := by
  obtain ⟨z, hz, -⟩ := witness_exists (row_lt hq hx)
  rw [wit, hz]; rfl

/-! ### Types -/

theorem known_of {r : MosaicRequest} (hr : (P866.reqs c)[t.1]? = some r) {a : S12.Address} (ha : a <+: adr c t) : Known c a :=
  ⟨r, List.mem_of_getElem? hr, by simpa [adr, hr] using ha⟩

theorem SameType.symm (hf : ∀ a, a <+: adr c t → freshAt x a = freshAt x' a) {v v'} (h : SameType c t x v x' v') : SameType c t x' v' x v := by
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  refine ⟨h1.symm, fun hv hb => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (h1.2 hv) (by rwa [hf a ha])
  exact ⟨h3.symm, h4.symm⟩

theorem SameType.trans (hf : ∀ a, a <+: adr c t → freshAt x a = freshAt x' a) {v v' v0} (h : SameType c t x v x' v') (h' : SameType c t x' v' x0 v0) :
    SameType c t x v x0 v0 := by
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  obtain ⟨k1, k2⟩ := h' a ha
  refine ⟨h1.trans k1, fun hv hb => ?_⟩
  obtain ⟨h3, h4⟩ := h2 hv hb
  obtain ⟨k3, k4⟩ := k2 (h1.1 hv) (by rwa [← hf a ha])
  exact ⟨h3.trans k3, h4.trans k4⟩

/-! ### Assembly -/

/-- The compiler took the real direction at this sample, or every common slot stands at the consumer position 0. -/
def Direct (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  ∀ s t, Ports s t → transportReversed (chartInterface x P c.key.requests m s) (chartInterface x P c.key.requests m t) = P1684.nat s.2.2 t.2.2 ∨
    ∀ y ∈ Comm c s t x P m, y.2.2 = 0

/-- The first slot of the consumer has a class. -/
theorem head_near (H : Plain c) (hp : Ports s t) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {y y'} (hy : y ∈ Comm c s t x P m) (hy' : y' ∈ Comm c s t x' P' m')
    (hn : Near c s x P m y.1.2 x' P' m' y'.1.2) (h : ((chartInterface x P c.key.requests m t).head?).map Prod.fst = some y.1.1) :
    ((chartInterface x' P' c.key.requests m' t).head?).map Prod.fst = some y'.1.1 := by
  obtain ⟨p1, p2, -, -⟩ := H s t hp x P m hx
  obtain ⟨q1, q2, -, -⟩ := H s t hp x' P' m' hx'
  have hS := (mem_comm.1 hy).1
  have e1 : endAt c s x P m t false = some y.1.2 := by
    unfold endAt P965.endOf
    rw [ite_eq_right (by simp), List.head?_map, h, Option.bind_some]
    cases hf : (chartInterface x P c.key.requests m s).find? fun u => u.1 = y.1.1 with
    | none => exact ((List.find?_eq_none.1 hf y.1 hS) (by simp)).elim
    | some w => rw [once p2 (List.mem_of_find?_eq_some hf) hS (by simpa using List.find?_some hf)]; rfl
  have e2 := hn t false
  rw [e1] at e2
  cases h3 : endAt c s x' P' m' t false with
  | none => rw [h3] at e2; cases e2
  | some p =>
    rw [h3] at e2
    have e3 : p = y'.1.2 := by
      have : compare p y'.1.2 = .eq := by simpa using e2.symm
      exact compare_eq_iff_eq.1 this
    unfold endAt P965.endOf at h3
    rw [ite_eq_right (by simp), List.head?_map] at h3
    obtain ⟨e, he, h4⟩ := Option.bind_eq_some_iff.1 h3
    obtain ⟨w, h5, h6⟩ := Option.map_eq_some_iff.1 h4
    have h7 := at_pos q1 (List.mem_of_find?_eq_some h5) (mem_comm.1 hy').1 (h6.trans e3)
    rw [he, ← h7, show w.1 = e by simpa using List.find?_some h5]

/-- **The code fixes the lifts**, if one good sample has all classes and honest values. -/
theorem lifts_of (h0 : c.Realized x0 P0 m0) (hSt : Steady c) (A : Shadow c) (H : Plain c) (R : Roles c) (F : Full c x0 P0 m0) (V : Honest c x0 P0 m0)
    (D : Direct c x0 P0 m0) : Lifts c := by
  intro q hq x P m x' P' m' hx hx'
  obtain ⟨g, -, o1, o2, -, -⟩ := row_origin hq h0
  have hp : Ports q.source q.consumer := ⟨(port_kind o1).1, (port_kind o2).1, (port_kind o1).2, (port_kind o2).2⟩
  have rv : ∀ {x P m}, c.Realized x P m → q.rev = transportReversed (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) :=
    fun hx => (row_origin hq hx).choose_spec.2.2.2.1
  have hr : q.rev = P1684.nat q.source.2.2 q.consumer.2.2 ∨ ∀ y ∈ Comm c q.source q.consumer x0 P0 m0, y.2.2 = 0 := by rw [rv h0]; exact D _ _ hp
  obtain ⟨v1, v2⟩ := V _ _ q.rev hp hr
  have W : ∀ {x P m}, c.Realized x P m → wit c q x P m ∈ branchPairs (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev q.branch :=
    fun hx => witness_mem (wit_spec hq hx)
  have Wm : ∀ {x P m}, c.Realized x P m → wit c q x P m ∈ Comm c q.source q.consumer x P m := fun hx => (mem_branch.1 (W hx)).1
  have i1 : q.source.1 < (P865.reqs c).length := port_lt (mem_comm.1 (Wm h0)).1
  have i2 : q.consumer.1 < (P865.reqs c).length := port_lt (mem_comm.1 (Wm h0)).2.1
  -- branches correspond
  have M : ∀ {x P m}, c.Realized x P m → ∀ y0 ∈ Comm c q.source q.consumer x0 P0 m0, ∀ y ∈ Comm c q.source q.consumer x P m,
      Near c q.source x0 P0 m0 y0.1.2 x P m y.1.2 →
      ((transportValues (chartInterface x0 P0 c.key.requests m0 q.source) (chartInterface x0 P0 c.key.requests m0 q.consumer) q.rev)[q.branch]? = some (pairValue q.rev y0) ↔
        (transportValues (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev)[q.branch]? = some (pairValue q.rev y)) := by
    intro x P m hx y0 hy0 y hy hn
    obtain ⟨p1, p2, p3, -⟩ := H _ _ hp x0 P0 m0 h0
    obtain ⟨q1, q2, q3, -⟩ := H _ _ hp x P m hx
    rw [values_eq, values_eq]
    refine match_values (R := fun y0 y => Near c q.source x0 P0 m0 y0.1.2 x P m y.1.2) (comm_sorted p1 p3) (comm_sorted q1 q3)
      (fun y hy => F _ _ hp x P m hx y hy) (fun y0 a w0 b y a' w b' h1 h2 e => (v2 y0 a w0 b e).1 x P m hx y a' w b' h1 h2) ?_
      (fun y0 a w0 b y a' w b' h1 h2 e l => near_order h1 h2 (fun h => e (v1 y0 a w0 b h)) l) (fun y a w b u d e => (v2 y a w b e).2.1 u d) hy0 hy hn
    rw [← values_eq, ← values_eq]
    exact branches_eq h0 hx hp i1 i2 (rv h0) (rv hx)
  -- a slot with the class of a slot of the branch is in the branch
  have B : ∀ {x P m x' P' m'}, c.Realized x P m → c.Realized x' P' m' → ∀ y ∈ branchPairs (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev q.branch,
      ∀ y' ∈ Comm c q.source q.consumer x' P' m', Near c q.source x P m y.1.2 x' P' m' y'.1.2 →
        y' ∈ branchPairs (chartInterface x' P' c.key.requests m' q.source) (chartInterface x' P' c.key.requests m' q.consumer) q.rev q.branch := by
    intro x P m x' P' m' hx hx' y hy y' hy' hn
    obtain ⟨k1, k2⟩ := mem_branch.1 hy
    obtain ⟨y0, hy0, hn0⟩ := F _ _ hp x P m hx y k1
    exact mem_branch.2 ⟨hy', (M hx' y0 hy0 y' hy' (hn0.trans hn)).1 ((M hx y0 hy0 y k1 hn0).2 k2)⟩
  -- equal values and equal position in the consumer
  have U : ∀ {x P m}, c.Realized x P m → ∀ y w, y ∈ branchPairs (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev q.branch →
      w ∈ branchPairs (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev q.branch → y.2.2 = w.2.2 → y.1.2 = w.1.2 := by
    intro x P m _ y w hy hw e
    have h1 := (mem_branch.1 hy).2.symm.trans (mem_branch.1 hw).2
    simp only [Option.some.injEq, pairValue, e] at h1
    split_ifs at h1 <;> omega
  -- a role passes over
  have role : ∀ {x P m x' P' m'}, c.Realized x P m → c.Realized x' P' m' → ((wit c q x P m).2.2 = 0 ∨ ((wit c q x' P' m').2.2 ≠ 0 ∧ (wit c q x P m).1.2 = 0)) →
      Near c q.source x P m (wit c q x P m).1.2 x' P' m' (wit c q x' P' m').1.2 := by
    intro x P m x' P' m' hx hx' h
    obtain ⟨y, hy, hn⟩ := R _ _ hp x P m x' P' m' hx hx' _ (Wm hx) (h.imp_right And.right)
    have hb := B hx hx' _ (W hx) y hy hn
    obtain ⟨z1, z2, -⟩ := A _ _ hp x P m x' P' m' hx hx' _ (Wm hx) y hy hn
    rcases h with h | ⟨h, h'⟩
    · have := witness_first (wit_spec hq hx') hb (z2.1 h)
      rwa [U hx' _ _ hb (W hx') ((z2.1 h).trans this.symm)] at hn
    · have := witness_second (wit_spec hq hx') h hb (z1.1 h')
      rwa [(z1.1 h').trans this.symm] at hn
  have same : ∀ {x P m x' P' m'}, c.Realized x P m → c.Realized x' P' m' → SameType c q.consumer x (slot c q x P m) x' (slot c q x' P' m') →
      ((wit c q x P m).1.2 = 0 ↔ (wit c q x' P' m').1.2 = 0) →
      ((((chartInterface x P c.key.requests m q.consumer).head?).map Prod.fst = some (slot c q x P m)) ↔
        (((chartInterface x' P' c.key.requests m' q.consumer).head?).map Prod.fst = some (slot c q x' P' m'))) → SameLift c q x P m x' P' m' :=
    fun _ _ h1 h2 h3 => ⟨fun a ha => (h1 a ha).1, fun a ha => (h1 a ha).2, h2, h3⟩
  have near : Near c q.source x P m (wit c q x P m).1.2 x' P' m' (wit c q x' P' m').1.2 → SameLift c q x P m x' P' m' := fun hn => by
    obtain ⟨z1, -, z3⟩ := A _ _ hp x P m x' P' m' hx hx' _ (Wm hx) _ (Wm hx') hn
    exact same hx hx' z3 z1 ⟨head_near H hp hx hx' (Wm hx) (Wm hx') hn, head_near H hp hx' hx (Wm hx') (Wm hx) hn.symm⟩
  by_cases c1 : (wit c q x P m).2.2 = 0
  · exact near (role hx hx' (.inl c1))
  by_cases c2 : (wit c q x' P' m').2.2 = 0
  · exact near (role hx' hx (.inl c2)).symm
  by_cases c3 : (wit c q x P m).1.2 = 0
  · exact near (role hx hx' (.inr ⟨c2, c3⟩))
  by_cases c4 : (wit c q x' P' m').1.2 = 0
  · exact near (role hx' hx (.inr ⟨c1, c4⟩)).symm
  -- no role: through the good sample
  obtain ⟨y0, hy0, n1⟩ := F _ _ hp x P m hx _ (Wm hx)
  obtain ⟨w0, hw0, n2⟩ := F _ _ hp x' P' m' hx' _ (Wm hx')
  have b1 := (M hx y0 hy0 _ (Wm hx) n1).2 (mem_branch.1 (W hx)).2
  have b2 := (M hx' w0 hw0 _ (Wm hx') n2).2 (mem_branch.1 (W hx')).2
  obtain ⟨k1, k2, k3⟩ := A _ _ hp x0 P0 m0 x P m h0 hx y0 hy0 _ (Wm hx) n1
  obtain ⟨l1, l2, l3⟩ := A _ _ hp x0 P0 m0 x' P' m' h0 hx' w0 hw0 _ (Wm hx') n2
  have ty := (v2 y0 hy0 w0 hw0 (Option.some.inj (b1.symm.trans b2))).2.2 (fun h => c1 (k2.1 h)) (fun h => c2 (l2.1 h)) (fun h => c3 (k1.1 h)) (fun h => c4 (l1.1 h))
  obtain ⟨r, hr'⟩ : ∃ r, (P866.reqs c)[q.consumer.1]? = some r := ⟨_, List.getElem?_eq_getElem i2⟩
  have fr : ∀ {x P m x' P' m'}, c.Realized x P m → c.Realized x' P' m' → ∀ a, a <+: adr c q.consumer → freshAt x a = freshAt x' a :=
    fun hx hx' a ha => (hSt.1 _ _ _ _ _ _ hx hx').fresh a (known_of hr' ha)
  have hd : ∀ {x P m}, c.Realized x P m → (wit c q x P m).2.2 ≠ 0 → ¬ ((chartInterface x P c.key.requests m q.consumer).head?).map Prod.fst = some (slot c q x P m) := by
    intro x P m hx hne h
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, -, p3, p4⟩ := H _ _ hp x P m hx
    have := once p3 (List.mem_of_head? hu) (mem_comm.1 (Wm hx)).2.1 (e.trans (mem_comm.1 (Wm hx)).2.2.symm)
    exact hne (this ▸ p4 u hu)
  exact same hx hx' (((k3.symm (fr h0 hx)).trans (fr hx h0) ty).trans (fr hx h0) l3) ⟨fun h => (c3 h).elim, fun h => (c4 h).elim⟩
    ⟨fun h => (hd hx c1 h).elim, fun h => (hd hx' c2 h).elim⟩

end CriticalFK.P1801
#print axioms CriticalFK.P1801.lifts_of
