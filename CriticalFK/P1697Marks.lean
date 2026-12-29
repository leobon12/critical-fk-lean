import CriticalFK.P1697Fine
import CriticalFK.P1337Mark

/-! P1697: the list of marks of a chart code shows the number of the target of every explored caller: two realizations of one code
give the same numbers. One sample of each. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1697
open I01 P865 P872 P1337
open P873 (IsCentral)

theorem dedup_map {A B : Type*} [DecidableEq A] [DecidableEq B] (f : A → B) : ∀ (l : List A), (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
    (l.map f).dedup = l.dedup.map f
  | [], _ => rfl
  | a :: l, h => by
    have ih := dedup_map f l fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons]
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha, List.dedup_cons_of_mem (List.mem_map_of_mem ha), ih]
    · rw [List.dedup_cons_of_notMem ha, List.dedup_cons_of_notMem, ih, List.map_cons]
      intro hm
      obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
      exact ha (h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e ▸ hb)

theorem dedup_filter {A : Type*} [DecidableEq A] (q : A → Bool) : ∀ l : List A, l.dedup.filter q = (l.filter q).dedup
  | [] => rfl
  | a :: l => by
    have ih := dedup_filter q l
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha, ih]
      by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hq, List.dedup_cons_of_mem (List.mem_filter.2 ⟨ha, hq⟩)]
      · rw [List.filter_cons_of_neg hq]
    · rw [List.dedup_cons_of_notMem ha]
      by_cases hq : q a = true
      · rw [List.filter_cons_of_pos hq, List.filter_cons_of_pos hq, List.dedup_cons_of_notMem fun h => ha (List.mem_filter.1 h).1, ih]
      · rw [List.filter_cons_of_neg hq, List.filter_cons_of_neg hq, ih]

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n n' : S12.Address}

/-- Different callers with a request have different targets, by the numbers in their pools. -/
theorem key_inj {q : MosaicRequests} (U : Unique x q) (hn : Occurs q n) (hn' : Occurs q n') (hA : Apart x n) (hA' : Apart x n') {c c' u u'}
    (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u) (hc' : mosaicCaller x n' = some c') (hu' : c'.target x.2.1 = some u')
    (hb : poolBirth x n = poolBirth x n') (hN : targetPoolIndex x n = targetPoolIndex x n') : n = n' := by
  obtain ⟨N, h1, h2⟩ := index_of hc hu
  obtain ⟨N', h1', h2'⟩ := index_of hc' hu'
  obtain rfl : N = N' := Option.some.inj (h1.symm.trans (hN.trans h1'))
  obtain ⟨b, h3, h4, h5, -⟩ := birth_of hA hc
  obtain ⟨b', h3', h4', h5', -⟩ := birth_of hA' hc'
  rw [hb] at h3
  cases h3.symm.trans h3'
  rw [targetAt_congr h4 h5] at h2
  rw [targetAt_congr h4' h5'] at h2'
  obtain rfl : u = u' := Option.some.inj (h2.symm.trans h2')
  have dart : ∀ {n : S12.Address} {c}, mosaicCaller x n = some c → c.target x.2.1 = some u → ∃ d ∈ P873.nameDarts x n, sideNumber d = u := by
    intro n c hc hu
    have K := P964.clear_mosaic n hc
    obtain ⟨a, -, ha⟩ := P964.boundary_slot ((K.el _).1 (P656.target_spec hu).1).2
    exact ⟨_, by rw [nameDarts_eq hc]; exact ⟨a, rfl⟩, ha⟩
  have strict : ∀ {n n' : S12.Address} {c c'}, mosaicCaller x n = some c → c.target x.2.1 = some u → mosaicCaller x n' = some c' →
      c'.target x.2.1 = some u → ¬ ∃ s, Under (P873.child n s) n' := by
    rintro n n' c c' hc hu hc' hu' ⟨s, hs⟩
    obtain ⟨d, h6, h7⟩ := dart hc' hu'
    obtain ⟨e, -, -, he, h8, -⟩ := P1514.below_birth hs hc'
    exact target_out hc hu he (h8 h6) h7
  have head : ∀ {n n' : S12.Address}, Under n n' → n = n' ∨ ∃ s, Under (P873.child n s) n' := fun h => by
    rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, h⟩
    exacts [.inl h, .inr ⟨s, h⟩]
  rcases nest U hn hn' hc hc' with h | h | h
  · exact (head h).resolve_right (strict hc hu hc' hu')
  · exact ((head h).resolve_right (strict hc' hu' hc hu)).symm
  · obtain ⟨d, h6, h7⟩ := dart hc hu
    obtain ⟨d', h6', h7'⟩ := dart hc' hu'
    obtain rfl := P656.sideNumber_injective (h7.trans h7'.symm)
    exact (Set.disjoint_left.mp h h6 h6').elim

/-- The caller whose marks a request puts into the list. -/
def explores : MosaicRequest → Option S12.Address
  | .terminal _ .start | .central _ _ => none
  | r => some r.address

/-- A request works on the caller, not only a stop at its start. -/
def Explored (c : FiniteChartCode) (e : S12.Address) : Prop := e ∈ (mosaicRequests c.key.requests).filterMap explores

theorem explores_some {r : MosaicRequest} {e} (h : explores r = some e) : r.address = e ∧ ¬ IsCentral r := by
  unfold explores at h
  split at h
  · cases h
  · cases h
  · rename_i h1 h2
    exact ⟨Option.some.inj h, fun ⟨t, u, hr⟩ => h2 t u hr⟩

theorem explored_or {r : MosaicRequest} (h : ¬ IsCentral r) : explores r = some r.address ∨ r = .terminal r.address .start := by
  unfold explores
  split
  · exact .inr rfl
  · exact (h ⟨_, _, rfl⟩).elim
  · exact .inl rfl

def keyAt (x : PalmSample) (n : S12.Address) : BirthMark := (poolBirth x n, (targetPoolIndex x n).getD 0 + 1)

/-- The target marks, in the order of the list. -/
theorem marks_filter (h : ℕ) (ht : ∀ e ∈ (mosaicRequests h).filterMap explores, (targetPoolIndex x e).isSome) :
    ((mosaicRequests h).flatMap fun q => match q with
      | .terminal _ .start | .central _ _ => []
      | _ => callerMarkKeys x q.address).filter (fun k => decide (k.2 ≠ 0)) = ((mosaicRequests h).filterMap explores).map (keyAt x) := by
  generalize mosaicRequests h = l at ht
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.flatMap_cons, List.filter_append]
    have ih' := fun h => ih h
    have key : ∀ e, explores r = some e → (callerMarkKeys x e).filter (fun k => decide (k.2 ≠ 0)) = [keyAt x e] := by
      intro e he
      obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 (ht e (List.mem_filterMap.2 ⟨r, List.mem_cons_self, he⟩))
      simp [callerMarkKeys, keyAt, hN]
    have rest := ih fun e he => ht e (by
      rw [List.filterMap_cons]; split
      · exact he
      · exact List.mem_cons_of_mem _ he)
    cases hr : explores r with
    | none =>
      rw [List.filterMap_cons_none hr, ← rest]
      unfold explores at hr
      split at hr <;> first | rfl | cases hr
    | some e =>
      rw [List.filterMap_cons_some hr, List.map_cons, ← rest, ← List.singleton_append, ← key e hr]
      have h1 := (explores_some hr).1
      unfold explores at hr
      split at hr
      · cases hr
      · cases hr
      · rename_i h2 h3
        subst h1
        rfl

/-- Every explored caller has a target in this sample. -/
def Aims (c : FiniteChartCode) (x : PalmSample) : Prop :=
  ∀ e, Explored c e → ∃ d u, mosaicCaller x e = some d ∧ d.target x.2.1 = some u

theorem marks_eq {c : FiniteChartCode} (hR : c.Realized x P m) (hT : Aims c x) :
    c.key.marks.filter (fun k => decide (k.2 ≠ 0)) = ((mosaicRequests c.key.requests).filterMap explores).dedup.map (keyAt x) := by
  have hm : c.key.marks = chartMarkKeys x c.key.requests := (congrArg (fun c : FiniteChartCode => c.key.marks) hR.2).symm
  have hi : ∀ e, Explored c e → (targetPoolIndex x e).isSome := fun e he => by
    obtain ⟨d, u, h1, h2⟩ := hT e he
    obtain ⟨N, h3, -⟩ := index_of h1 h2
    simp [h3]
  have hr : ∀ e, Explored c e → ∃ r ∈ mosaicRequests c.key.requests, r.address = e ∧ ¬ IsCentral r := fun e he => by
    obtain ⟨r, h1, h2⟩ := List.mem_filterMap.1 he
    exact ⟨r, h1, explores_some h2⟩
  rw [hm, chartMarkKeys, dedup_filter]
  refine (congrArg List.dedup (marks_filter _ hi)).trans ?_
  refine dedup_map _ _ fun a ha b hb hab => ?_
  obtain ⟨d, u, h1, h2⟩ := hT a ha
  obtain ⟨d', u', h1', h2'⟩ := hT b hb
  obtain ⟨r, h3, h4, h5⟩ := hr a ha
  obtain ⟨r', h3', h4', h5'⟩ := hr b hb
  obtain ⟨e1, e2⟩ := Prod.mk.inj hab
  obtain ⟨N, h6⟩ := Option.isSome_iff_exists.1 (hi a ha)
  obtain ⟨N', h6'⟩ := Option.isSome_iff_exists.1 (hi b hb)
  refine key_inj (unique_of hR.1) ⟨r, h3, h5, h4 ▸ .refl⟩ ⟨r', h3', h5', h4' ▸ .refl⟩ (h4 ▸ apart_of hR.1 h3) (h4' ▸ apart_of hR.1 h3')
    h1 h2 h1' h2' e1 ?_
  rw [h6, h6'] at e2 ⊢
  simpa using e2

/-- **One code, one number**: the target of an explored caller has the same number in its pool in all realizations. -/
theorem same_target {c : FiniteChartCode} {y : PalmSample} {P' : ℝ} {m' : MosaicMarks} (hR : c.Realized x P m) (hT : Aims c x)
    (hR' : c.Realized y P' m') (hT' : Aims c y) {e : S12.Address} (he : Explored c e) :
    (targetPoolIndex x e).getD 0 = (targetPoolIndex y e).getD 0 := by
  have h := List.map_inj_left.1 ((marks_eq hR hT).symm.trans (marks_eq hR' hT')) e (List.mem_dedup.2 he)
  exact Nat.succ_injective (Prod.mk.inj h).2

end CriticalFK.P1697
#print axioms CriticalFK.P1697.same_target
