import CriticalFK.P2140Swallow
import CriticalFK.P1879List

/-! P2140: what must be known of the labels of an entry (`Mark`) for the finite statement: each of the first N labels has a label on both sides, with the
approximate slot between them, and these three labels have the same fate at every listed caller which keeps the list; and the sides are long up to
the listed births. Then slot and label have the same fate, and no listed birth separates them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2140
open I01 S03 S08 S48 P656 P659 P2046 P1291
open P1825 (Arc)

variable {k : ℕ} {x : FiniteSample k} {d c : FanCaller (ST1.representative x.1.1)} {T : Table} {N : ℕ} {σ Q : ℕ → ℕ}

/-- A caller below d which keeps the list of d. -/
structure Below (x : FiniteSample k) (d c : FanCaller (ST1.representative x.1.1)) : Prop where
  good : P1589.Good x c
  zero : c.sourceIndex = 0
  lab : ∀ m, c.targetAt x m = d.targetAt x m
  elig : ∀ t, t ∈ c.eligible ↔ t ∈ d.eligible ∧ t ∈ c.disk.boundary
  rim : P964.Rimmed (x := x) d.disk.boundary c.disk
  arc : Arc d.disk.boundary c.disk.boundary

theorem Below.child (P : Below x d c) (hsd : ∀ t ∈ d.eligible, t ∈ d.disk.boundary) {e} (he : e ∈ callerTrace x c)
    (hf : (detachedCaller x c e).fresh = false) : Below x d (detachedCaller x c e) := by
  have hdisk : (detachedCaller x c e).disk = e.child := P505.detachedCaller_disk _ _ _
  have hsub : ∀ t ∈ e.child.boundary, t ∈ d.disk.boundary → t ∈ c.disk.boundary := by
    intro t h1 h2
    obtain ⟨b, hb, rfl⟩ := P964.boundary_slot h1
    obtain ⟨b', hb'⟩ := (P1589.event_below he).1 b
    rw [hb'] at h2 ⊢
    exact P964.slot_boundary (P.rim b' h2)
  have hform := P1825.old_form hf
  obtain ⟨r1, r2⟩ := P1825.arc_child P.good.1 P.good.2 P.zero P.rim P.arc he hf
  refine ⟨⟨detached_valid he, detached_located P.good.2 he⟩, by rw [hform], fun j => ?_, fun t => ?_, hdisk ▸ r1, hdisk ▸ r2⟩
  · rw [hform]; exact P.lab j
  · rw [hform]
    simp only [List.mem_filter, decide_eq_true_eq, P.elig]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub t h.2 (hsd t h.1)⟩, h.2⟩⟩

/-- The address a is in the table. -/
def InT (T : Table) (a : S12.Address) : Prop := ∃ w Bs, (a,w,Bs) ∈ T

/-- The labels m₁, m₂ around the label with slot t and the slot u. -/
structure Around (x : FiniteSample k) (T : Table) (d : FanCaller (ST1.representative x.1.1)) (N : ℕ) (σ : ℕ → ℕ) (t u v₁ v₂ : ℕ) : Prop where
  el : v₁ ∈ d.eligible ∧ v₂ ∈ d.eligible
  low : d.disk.boundary.idxOf v₁ + 3 ≤ d.disk.boundary.idxOf t ∧ d.disk.boundary.idxOf v₁ + 3 ≤ d.disk.boundary.idxOf u
  top : d.disk.boundary.idxOf t + 3 ≤ d.disk.boundary.idxOf v₂ ∧ d.disk.boundary.idxOf u + 3 ≤ d.disk.boundary.idxOf v₂
  fate : ∀ a c, InT T a → descendCaller x d a = some c → Keeps x d a → (t ∈ c.disk.boundary ↔ v₁ ∈ c.disk.boundary) ∧
    (t ∈ c.disk.boundary ↔ v₂ ∈ c.disk.boundary) ∧ ∀ i < N, ∀ s, d.targetAt x (σ i) = some s → s ∈ d.disk.boundary → s ∈ c.disk.boundary →
      d.disk.boundary.idxOf v₁ ≤ d.disk.boundary.idxOf s → d.disk.boundary.idxOf s ≤ d.disk.boundary.idxOf v₂ → t ∈ c.disk.boundary
  long : ∀ a i w Bs c n, (a ++ [i],w,Bs) ∈ T → descendCaller x d a = some c → Keeps x d a → stepOf x c w = some n → ∀ m ≤ n, ∀ s,
    d.disk.boundary.idxOf v₂ < d.disk.boundary.idxOf t + (P661.callerSides x c m).get s ∧
      d.disk.boundary.idxOf t < d.disk.boundary.idxOf v₁ + (P661.callerSides x c m).get s

/-- What is used of the entry and its listed callers without the labels. -/
structure Pre (x : FiniteSample k) (T : Table) (d : FanCaller (ST1.representative x.1.1)) : Prop where
  good : P1589.Good x d
  zero : d.sourceIndex = 0
  old : d.fresh = false
  clear : ∀ t, t ∈ d.eligible ↔ t ∈ d.originalRim ∧ t ∈ d.disk.boundary
  root : InT T []
  closed : ∀ a i, InT T (a ++ [i]) → InT T a
  kid : ∀ a i w Bs c, (a ++ [i],w,Bs) ∈ T → descendCaller x d a = some c → ∃ j e, stepOf x c w = some j ∧ (callerTrace x c)[j]? = some e ∧
    descendCaller x d (a ++ [i]) = some (detachedCaller x c e)

structure Mark (x : FiniteSample k) (T : Table) (d : FanCaller (ST1.representative x.1.1)) (N : ℕ) (σ Q : ℕ → ℕ) : Prop extends Pre x T d where
  first : ∀ j < N, ∀ m < σ j, ∀ t, d.targetAt x m = some t → t ∈ d.disk.boundary → ∃ i < j, m = σ i
  seen : ∀ a c, InT T a → descendCaller x d a = some c → Keeps x d a → ∃ j < N, ∃ t, d.targetAt x (σ j) = some t ∧ t ∈ c.disk.boundary
  near : ∀ j < N, ∃ t u v₁ v₂, d.targetAt x (σ j) = some t ∧ t ∈ d.eligible ∧ d.disk.boundary[Q j]? = some u ∧ u ∈ d.eligible ∧
    Around x T d N σ t u v₁ v₂

theorem targetAt_rim {m t : ℕ} (h : d.targetAt x m = some t) : t ∈ d.originalRim := by
  unfold FanCaller.targetAt at h
  obtain ⟨i, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact List.mem_of_getElem? h

section
variable (M : Pre x T d)
include M

theorem Pre.sub : ∀ t ∈ d.eligible, t ∈ d.disk.boundary := fun t ht => ((M.clear t).1 ht).2

theorem Pre.below : ∀ (a : List ℕ) (c), InT T a → descendCaller x d a = some c → Keeps x d a → Below x d c := by
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro c _ hc _
    cases Option.some.inj (show some d = some c from hc)
    exact ⟨M.good, M.zero, fun _ => rfl, fun t => ⟨fun h => ⟨h, M.sub t h⟩, fun h => h.1⟩, rimmed_self M.good.1.1, .refl _⟩
  | append_singleton a i ih =>
    intro c ha hc hk
    have ha' := M.closed a i ha
    obtain ⟨c', hc'⟩ := P505.descendCaller_prefix x d a i ⟨c, hc⟩
    have hk' : Keeps x d a := fun n hn c hc => hk n (by simp; omega) c (by rwa [List.take_append_of_le_length hn])
    obtain ⟨w, Bs, hr⟩ := ha
    obtain ⟨j, e, -, h2, h3⟩ := M.kid a i w Bs c' hr hc'
    cases hc.symm.trans h3
    exact (ih c' ha' hc' hk').child M.sub (List.mem_of_getElem? h2) (hk _ le_rfl _ (by rw [List.take_of_length_le le_rfl]; exact hc))

end

section
variable (M : Mark x T d N σ Q)
include M

theorem Mark.aim : Aim x d N σ Q := by
  refine ⟨M.good, M.zero, M.old, M.sub, fun m t h1 h2 => (M.clear t).2 ⟨targetAt_rim h1, h2⟩, fun j hj => ?_, M.first⟩
  obtain ⟨t, u, v₁, v₂, h1, h2, h3, h4, -⟩ := M.near j hj
  exact ⟨t, u, h1, M.sub t h2, h3, h4⟩

/-- Slots of d on the boundary of c: one interval. -/
theorem Mark.window {a c} (ha : InT T a) (hc : descendCaller x d a = some c) (hk : Keeps x d a) : ∃ X n b : ℕ,
    (∀ u ∈ d.disk.boundary, (u ∈ c.disk.boundary ↔ X ≤ d.disk.boundary.idxOf u ∧ d.disk.boundary.idxOf u < X + b)) ∧
      ∀ u ∈ d.disk.boundary, u ∈ c.disk.boundary → d.disk.boundary.idxOf u + n = c.disk.boundary.idxOf u + X := by
  have P := M.below a c ha hc hk
  obtain ⟨X, n, b, h1, -, h3⟩ := P1879.arc_place P.arc (boundary_nodup _ M.good.1.1) (boundary_nodup _ P.good.1.1)
  exact ⟨X, n, b, h1, h3⟩

theorem Mark.lead {a c} (ha : InT T a) (hc : descendCaller x d a = some c) (hk : Keeps x d a) : Lead x d N σ Q c := by
  obtain ⟨X, n, b, h1, h2⟩ := M.window ha hc hk
  refine ⟨fun j hj t u ht hu => ?_, M.seen a c ha hc hk⟩
  obtain ⟨t', u', v₁, v₂, q1, q2, q3, q4, A⟩ := M.near j hj
  cases ht.symm.trans q1
  cases hu.symm.trans q3
  have b0 := M.sub t q2; have b1 := M.sub u q4
  have b2 := M.sub _ A.el.1; have b3 := M.sub _ A.el.2
  obtain ⟨f1, f2, f3⟩ := A.fate a c ha hc hk
  have l1 := A.low; have l2 := A.top
  constructor
  · constructor
    · intro h
      have g1 := (h1 v₁ b2).1 (f1.1 h); have g2 := (h1 v₂ b3).1 (f2.1 h)
      exact (h1 u b1).2 ⟨by omega, by omega⟩
    · intro h
      by_contra hn
      have g1 : ¬ (X ≤ d.disk.boundary.idxOf v₁ ∧ d.disk.boundary.idxOf v₁ < X + b) := fun h => hn (f1.2 ((h1 v₁ b2).2 h))
      have g2 : ¬ (X ≤ d.disk.boundary.idxOf v₂ ∧ d.disk.boundary.idxOf v₂ < X + b) := fun h => hn (f2.2 ((h1 v₂ b3).2 h))
      have g := (h1 u b1).1 h
      obtain ⟨i, hi, s, hs, hsc⟩ := M.seen a c ha hc hk
      obtain ⟨s', -, -, -, r1, r2, -⟩ := M.near i hi
      cases hs.symm.trans r1
      have g3 := (h1 s (M.sub s r2)).1 hsc
      exact hn (f3 i hi s hs (M.sub s r2) hsc (by omega) (by omega))
  · intro h
    have g1 := (h1 v₁ b2).1 (f1.1 h); have g2 := (h1 v₂ b3).1 (f2.1 h)
    have e1 := h2 v₁ b2 (f1.1 h)
    have e2 := h2 t b0 h
    have e3 := h2 u b1 ((h1 u b1).2 ⟨by omega, by omega⟩)
    omega

theorem Mark.high {a i w Bs c n} (ha : InT T a) (hr : (a ++ [i],w,Bs) ∈ T) (hc : descendCaller x d a = some c) (hk : Keeps x d a)
    (hn : stepOf x c w = some n) {l t u : ℕ} (hl : l < N) (ht : c.target x = some t) (hlt : d.targetAt x (σ l) = some t)
    (hu : d.disk.boundary[Q l]? = some u) (hne : c.disk.boundary.idxOf u ≠ c.disk.boundary.idxOf t) :
    ∀ m ≤ n + 1, heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u) <
      (P661.callerSides x c m).get (sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u)) := by
  have P := M.below a c ha hc hk
  have R : Ready x c t := ⟨P.good.1, P.good.2, P.zero, ht⟩
  obtain ⟨X, n', b, h1, h2⟩ := M.window ha hc hk
  obtain ⟨t', u', v₁, v₂, q1, q2, q3, q4, A⟩ := M.near l hl
  cases hlt.symm.trans q1
  cases hu.symm.trans q3
  have b0 := M.sub t q2; have b1 := M.sub u q4
  have b2 := M.sub _ A.el.1; have b3 := M.sub _ A.el.2
  obtain ⟨f1, f2, -⟩ := A.fate a c ha hc hk
  have l1 := A.low; have l2 := A.top
  have c0 : t ∈ c.disk.boundary := R.mem
  have c2 := f1.1 c0; have c3 := f2.1 c0
  have g1 := (h1 v₁ b2).1 c2; have g2 := (h1 v₂ b3).1 c3
  have c1 : u ∈ c.disk.boundary := (h1 u b1).2 ⟨by omega, by omega⟩
  have e0 := h2 t b0 c0; have e1 := h2 u b1 c1; have e2 := h2 v₁ b2 c2; have e3 := h2 v₂ b3 c3
  have i0 := R.index_pos
  -- the label v on the side of u
  obtain ⟨v, hv, hvc, hve, hv0, hvn, hs, hh, hfar, hfate⟩ : ∃ v, v ∈ d.disk.boundary ∧ v ∈ c.disk.boundary ∧ v ∈ d.eligible ∧
      0 < c.disk.boundary.idxOf v ∧ c.disk.boundary.idxOf v ≠ c.disk.boundary.idxOf t ∧
      sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf v) = sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u) ∧
      heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u) + 3 ≤ heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf v) ∧
      (∀ m ≤ n, ∀ s, heightOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf v) < (P661.callerSides x c m).get s) ∧
      ∀ a c, InT T a → descendCaller x d a = some c → Keeps x d a → v ∈ c.disk.boundary → t ∈ c.disk.boundary := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have z := (A.long a i w Bs c n hr hc hk hn 0 (Nat.zero_le _) .left).2
      rw [sides_zero, R.split] at z
      dsimp only [SideLengths.get] at z
      refine ⟨v₁, b2, c2, A.el.1, by omega, by omega, ?_, ?_, fun m hm s => ?_, fun a c h1 h2 h3 => (A.fate a c h1 h2 h3).1.2⟩
      · unfold sideOf; rw [ite_eq_left (by omega), ite_eq_left h]
      · unfold heightOf; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
      · have := (A.long a i w Bs c n hr hc hk hn m hm s).2
        unfold heightOf; rw [ite_eq_left (by omega)]; omega
    · refine ⟨v₂, b3, c3, A.el.2, by omega, by omega, ?_, ?_, fun m hm s => ?_, fun a c h1 h2 h3 => (A.fate a c h1 h2 h3).2.1.2⟩
      · unfold sideOf; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · unfold heightOf; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      · have := (A.long a i w Bs c n hr hc hk hn m hm s).1
        unfold heightOf; rw [ite_eq_right (by omega)]; omega
  have hst := height_start R hvc hv0 hvn
  rw [hs] at hst
  intro m hm
  rcases Nat.lt_or_ge n m with h | h
  swap
  · have := hfar m h (sideOf (c.disk.boundary.idxOf t) (c.disk.boundary.idxOf u)); omega
  obtain rfl : m = n + 1 := by omega
  by_contra hcon
  obtain ⟨j, e, k1, k2, k3⟩ := M.kid a i w Bs c hr hc
  cases hn.symm.trans k1
  obtain ⟨⟨r, hb⟩, hin⟩ := swallowed R k2 hst (fun m hm => hfar m hm _) (by omega)
  have hf : (detachedCaller x c e).fresh = false := by
    by_contra hf
    rw [Bool.not_eq_false, P1825.fresh_iff] at hf
    rcases hf with ⟨s, runs, h3⟩ | h3
    · rw [hb] at h3; cases h3
    · exact h3 v ((P.elig v).2 ⟨hve, hvc⟩) hin
  have hdisk : (detachedCaller x c e).disk = e.child := P505.detachedCaller_disk _ _ _
  have := hfate _ _ ⟨w, Bs, hr⟩ k3 (hk.child k3 hf) (hdisk ▸ hin)
  rw [hdisk] at this
  exact target_out R k2 hb this

theorem Mark.table : Table' x T d N σ Q where
  root := M.root
  kid := M.kid
  lead := fun _ w Bs _ hr hc hk => M.lead ⟨w, Bs, hr⟩ hc hk
  high := fun _ _ _ _ _ _ ha hr hc hk hj _ hl _ _ ht h1 h2 hne => M.high ha hr hc hk hj hl ht h1 h2 hne
end

end CriticalFK.P2140
