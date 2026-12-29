import CriticalFK.P1779Caller

/-! P1779: two steps which expose the same loop are one step of one caller (possibly under two names). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1779
open I01 S03 P84 P865 P872 P873

variable {x : PalmSample}

/-- The dart is taken off at step `i` of the caller and does not belong to the child. -/
def On (x : PalmSample) (a : S12.Address) (i : ℕ) (d : TutteSide (Sp x)) : Prop :=
  d ∈ At x a i ∧ ∀ e, (mosaicTrace x a)[i]? = some e → d ∉ Set.range e.child.dart

theorem trace_congr {a b : S12.Address} (h : mosaicCaller x a = mosaicCaller x b) : mosaicTrace x a = mosaicTrace x b := by
  unfold mosaicTrace; rw [h]

theorem at_congr {a b : S12.Address} (h : mosaicCaller x a = mosaicCaller x b) (i : ℕ) : At x a i = At x b i := by
  unfold At mosaicState; rw [trace_congr h, h]

theorem On.congr {a b : S12.Address} (h : mosaicCaller x a = mosaicCaller x b) {i d} (hd : On x a i d) : On x b i d := by
  unfold On at *; rwa [at_congr h, trace_congr h] at hd

theorem On.name {a : S12.Address} {i d} (hd : On x a i d) : d ∈ nameDarts x a := by
  obtain ⟨z, e, -, he, -⟩ := id hd.1
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  exact st_sub hc i (at_sub i hd.1)

/-- A child is the caller detached at one step of its parent. -/
theorem child_full {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (c : _) (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), mosaicCaller x n = some c ∧
      (mosaicTrace x n)[l]? = some e ∧ d = detachedCaller x.2.1 c e := by
  rw [mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, q, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨c, j, e, hc, by rw [mosaicTrace, hc]; exact he, rfl⟩

/-- Everything below a child was detached at one step. -/
theorem below {n a : S12.Address} {s : ℕ} (h : Under (child n s) a) {d} (hd : mosaicCaller x a = some d) :
    ∃ c l e, mosaicCaller x n = some c ∧ (mosaicTrace x n)[l]? = some e ∧
      mosaicCaller x (child n s) = some (detachedCaller x.2.1 c e) ∧ nameDarts x a ⊆ Set.range e.child.dart ∧
      Set.range e.child.dart ⊆ At x n l := by
  obtain ⟨d', hd', hs⟩ := under_some h hd
  obtain ⟨c, l, e, hc, he, rfl⟩ := child_full hd'
  refine ⟨c, l, e, hc, he, hd', hs.trans ?_, child_at hc he⟩
  rw [nameDarts_eq hd', P505.detachedCaller_disk]

theorem On.not_below {n a : S12.Address} {s i : ℕ} (h : Under (child n s) a) {d} (hd : mosaicCaller x a = some d) {t}
    (ht : On x n i t) : t ∉ nameDarts x a := by
  obtain ⟨c, l, e, hc, he, -, h1, h2⟩ := below h hd
  intro h3
  by_cases hl : l = i
  · subst hl; exact ht.2 e he (h1 h3)
  · exact Set.disjoint_left.1 (at_disj hc hl) (h2 (h1 h3)) ht.1

theorem same_caller {a a' : S12.Address} {c c'} (hc : mosaicCaller x a = some c) (hc' : mosaicCaller x a' = some c') {i i' : ℕ} {t}
    (h : On x a i t) (h' : On x a' i' t) {ρ : S12.Address} (hr : Under ρ a) :
    ∀ ρ', Under ρ' a' → mosaicCaller x ρ = mosaicCaller x ρ' → mosaicCaller x a = mosaicCaller x a' := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro ρ' hr' he
    rcases Relation.ReflTransGen.cases_head hr' with rfl | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact he
    · exact absurd h'.name ((h.congr he).not_below hw hc')
  | @head u v hu hv ih =>
    intro ρ' hr' he
    obtain ⟨s, rfl⟩ := hu
    rcases Relation.ReflTransGen.cases_head hr' with rfl | ⟨w, ⟨s', rfl⟩, hw⟩
    · exact absurd h.name ((h'.congr he.symm).not_below hv hc)
    · obtain ⟨d, l, e, h1, h2, h3, h4, h5⟩ := below hv hc
      obtain ⟨d', l', e', h1', h2', h3', h4', h5'⟩ := below hw hc'
      cases h1.symm.trans (he.trans h1')
      by_cases hl : l = l'
      · subst hl
        rw [trace_congr he] at h2
        cases h2.symm.trans h2'
        exact ih _ hw (h3.trans h3'.symm)
      · refine absurd (h5' (h4' h'.name)) ?_
        rw [← at_congr he]
        exact Set.disjoint_left.1 (at_disj h1 hl) (h5 (h4 h.name))

theorem same_of {a a' : S12.Address} {i i' : ℕ} {t} (h : On x a i t) (h' : On x a' i' t) :
    (a = a' → i = i') ∧ ∃ c, mosaicCaller x a = some c ∧ mosaicCaller x a' = some c := by
  obtain ⟨z, e, -, he, -⟩ := id h.1
  obtain ⟨z', e', -, he', -⟩ := id h'.1
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨c', hc'⟩ := P1118.caller_of_trace he'
  refine ⟨?_, c, hc, ?_⟩
  · rintro rfl
    by_contra hi
    exact Set.disjoint_left.1 (at_disj hc hi) h.1 h'.1
  · rw [← hc]
    symm
    obtain ⟨pair, hp⟩ := cut_of hc
    have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
      rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
    rcases under_root a with k | k <;> rcases under_root a' with k' | k'
    · exact same_caller hc hc' h h' k _ k' rfl
    · exact (Set.disjoint_left.1 hroot ((under_some k hc).choose_spec.2 h.name) ((under_some k' hc').choose_spec.2 h'.name)).elim
    · exact (Set.disjoint_left.1 hroot ((under_some k' hc').choose_spec.2 h'.name) ((under_some k hc).choose_spec.2 h.name)).elim
    · exact same_caller hc hc' h h' k _ k' rfl

end CriticalFK.P1779
