import CriticalFK.P865Steps
import CriticalFK.P874Central
import CriticalFK.P873Outline

/-! P865: callers are nested or have no dart in common. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 P873 P872

theorem child_inj {a : S12.Address} {s s' : ℕ} (h : child a s = child a s') : s = s' := by
  unfold child at h
  split_ifs at h <;> simpa using h

theorem Under.length {n a : S12.Address} (h : Under n a) : n.length ≤ a.length ∧ a.take n.length = n := by
  induction h with
  | refl => simp
  | @tail u v _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    refine ⟨by rw [child_length]; omega, ?_⟩
    have h1 : (child u s).take n.length = ((child u s).take u.length).take n.length := by
      rw [List.take_take, min_eq_left ih.1]
    rw [h1, child_take, ih.2]

theorem under_root (a : S12.Address) : Under [] a ∨ Under [0] a := by
  induction a using List.reverseRecOn with
  | nil => exact Or.inl .refl
  | append_singleton a s ih =>
    by_cases ha : a = []
    · subst ha
      rcases s with _ | s
      · exact Or.inr .refl
      · exact Or.inl (.single ⟨s, by simp [child]⟩)
    · have : a ++ [s] = child a s := by simp [child, ha]
      exact ih.imp (fun h => h.tail ⟨s, this⟩) (fun h => h.tail ⟨s, this⟩)

/-- Two descendants of one root: one lies below the other, or they part at some caller. -/
theorem under_cases {ρ n n' : S12.Address} (h : Under ρ n) (h' : Under ρ n') :
    Under n n' ∨ Under n' n ∨ ∃ b s s', s ≠ s' ∧ Under (child b s) n ∧ Under (child b s') n' := by
  induction h with
  | refl => exact Or.inl h'
  | @tail u v hu hv ih =>
    obtain ⟨s, rfl⟩ := hv
    rcases ih with h | h | ⟨b, r, r', h1, h2, h3⟩
    · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, ⟨s', rfl⟩, hw⟩
      · exact Or.inr (Or.inl (.single ⟨s, rfl⟩))
      · by_cases hs : s = s'
        · subst hs; exact Or.inl hw
        · exact Or.inr (Or.inr ⟨u, s, s', hs, .refl, hw⟩)
    · exact Or.inr (Or.inl (h.tail ⟨s, rfl⟩))
    · exact Or.inr (Or.inr ⟨b, r, r', h1, h2.tail ⟨s, rfl⟩, h3⟩)

variable {x : PalmSample}

/-- A child is detached at one step of its parent. -/
theorem child_step {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (c : _) (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), mosaicCaller x n = some c ∧
      (mosaicTrace x n)[l]? = some e ∧ d.disk = e.child := by
  rw [mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, q, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨c, j, e, hc, by rw [mosaicTrace, hc]; exact he, P505.detachedCaller_disk _ _ _⟩

theorem nameDarts_eq {n : S12.Address} {c} (h : mosaicCaller x n = some c) :
    nameDarts x n = range c.disk.dart := by simp [nameDarts, h]

theorem child_darts {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), (mosaicTrace x n)[l]? = some e ∧ d.disk = e.child ∧
      nameDarts x (child n s) = range e.child.dart ∧ range e.child.dart ⊆ At x n l := by
  obtain ⟨c, l, e, hc, he, hd⟩ := child_step h
  exact ⟨l, e, he, hd, by rw [nameDarts_eq h, hd], child_at hc he⟩

theorem under_some {n a : S12.Address} (h : Under n a) {d} (hd : mosaicCaller x a = some d) :
    ∃ c, mosaicCaller x n = some c ∧ nameDarts x a ⊆ nameDarts x n := by
  induction h generalizing d with
  | refl => exact ⟨d, hd, subset_rfl⟩
  | @tail u v _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    obtain ⟨c, l, e, hc, he, hde⟩ := child_step hd
    obtain ⟨c', hc', hs⟩ := ih hc
    refine ⟨c', hc', subset_trans ?_ hs⟩
    rw [nameDarts_eq hd, hde]
    exact (child_at hc he).trans ((at_sub l).trans (st_sub hc l))

/-- The names of the disks which carry requests are unique. -/
def Unique (x : PalmSample) (q : MosaicRequests) : Prop :=
  ∀ n n', Occurs q n → Occurs q n' → ∀ c d, mosaicCaller x n = some c → mosaicCaller x n' = some d →
    c.disk.key = d.disk.key → n = n'

theorem unique_of {P : ℝ} {h : ℕ} {m : MosaicMarks} (H : finiteMosaicAdmissible x P h m) :
    Unique x (mosaicRequests h) := by
  rintro n n' ⟨r, hr, -, hn⟩ ⟨r', hr', -, hn'⟩ c d hc hd hk
  have h1 := hn.length
  have h2 := hn'.length
  have := H.2.2.2.2.2.2.2.2.2 r hr r' hr' _ h1.1 _ h2.1 c d (by rw [h1.2]; exact hc) (by rw [h2.2]; exact hd) hk
  rwa [h1.2, h2.2] at this

theorem Occurs.up {q : MosaicRequests} {n a : S12.Address} (h : Under n a) (ha : Occurs q a) : Occurs q n := by
  obtain ⟨r, hr, hc, hu⟩ := ha
  exact ⟨r, hr, hc, h.trans hu⟩

/-- Different children are detached at different steps. -/
theorem child_apart {q : MosaicRequests} (U : Unique x q) {b : S12.Address} {s s' : ℕ} (hs : s ≠ s')
    (h : Occurs q (child b s)) (h' : Occurs q (child b s')) {d d'}
    (hd : mosaicCaller x (child b s) = some d) (hd' : mosaicCaller x (child b s') = some d') :
    Disjoint (nameDarts x (child b s)) (nameDarts x (child b s')) := by
  obtain ⟨c, hc, -⟩ := under_some (.single ⟨s, rfl⟩) hd
  obtain ⟨l, e, he, hde, hn, ha⟩ := child_darts hd
  obtain ⟨l', e', he', hde', hn', ha'⟩ := child_darts hd'
  rw [hn, hn']
  refine (at_disj hc ?_).mono ha ha'
  rintro rfl
  obtain rfl := Option.some.inj (he.symm.trans he')
  exact hs (child_inj (U _ _ h h' d d' hd hd' (by rw [hde, hde'])))

theorem cut_of {n : S12.Address} {c} (h : mosaicCaller x n = some c) :
    ∃ pair, embeddedCut (markedLoop x) = some pair := by
  unfold mosaicCaller at h
  obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨pair, hp⟩

theorem root_darts {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    nameDarts x [] = range pair.1.dart ∧ nameDarts x [0] = range pair.2.dart := by
  constructor
  · rw [nameDarts_eq (c := freshCaller x.2.1 pair.1 true) (by simp [mosaicCaller, hp])]; rfl
  · rw [nameDarts_eq (c := freshCaller x.2.1 pair.2 true) (by simp [mosaicCaller, hp, descendMosaicCaller])]; rfl

theorem in_roots {pair} (hp : embeddedCut (markedLoop x) = some pair) {n : S12.Address} {d}
    (hd : mosaicCaller x n = some d) : nameDarts x n ⊆ range pair.1.dart ∪ range pair.2.dart := by
  rcases under_root n with h | h
  · exact ((under_some h hd).choose_spec.2.trans (root_darts hp).1.le).trans subset_union_left
  · exact ((under_some h hd).choose_spec.2.trans (root_darts hp).2.le).trans subset_union_right

/-- Two callers with requests: one lies below the other or the disks have no common dart. -/
theorem nest {q : MosaicRequests} (U : Unique x q) {n n' : S12.Address}
    (h : Occurs q n) (h' : Occurs q n') {c c'} (hc : mosaicCaller x n = some c)
    (hc' : mosaicCaller x n' = some c') :
    Under n n' ∨ Under n' n ∨ Disjoint (nameDarts x n) (nameDarts x n') := by
  obtain ⟨pair, hp⟩ := cut_of hc
  have key : ∀ ρ, Under ρ n → Under ρ n' →
      Under n n' ∨ Under n' n ∨ Disjoint (nameDarts x n) (nameDarts x n') := by
    intro ρ h1 h2
    rcases under_cases h1 h2 with h3 | h3 | ⟨b, s, s', hs, h3, h4⟩
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · obtain ⟨d, hd, k⟩ := under_some h3 hc
      obtain ⟨d', hd', k'⟩ := under_some h4 hc'
      exact Or.inr (Or.inr ((child_apart U hs (h.up h3) (h'.up h4) hd hd').mono k k'))
  have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
    rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
  rcases under_root n with h1 | h1 <;> rcases under_root n' with h2 | h2
  · exact key _ h1 h2
  · exact Or.inr (Or.inr (hroot.mono (under_some h1 hc).choose_spec.2 (under_some h2 hc').choose_spec.2))
  · exact Or.inr (Or.inr (hroot.symm.mono (under_some h1 hc).choose_spec.2 (under_some h2 hc').choose_spec.2))
  · exact key _ h1 h2

end CriticalFK.P865
