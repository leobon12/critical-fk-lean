import CriticalFK.P2164Coin

/-! P2164: new seeds for labels which are not in the key. If they avoid `Barred`, every reader of the chart finds its old target, so
callers, indices and raw key stay; and seeds which keep callers and indices avoid `Barred`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2164
open I01 P564 P2126
open P1302 (callers readsTarget setTape targetIndex)
open P1920 (reads_mem)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {S : Finset (S12.Address × ℕ)}

/-- Seed of label number e.2 of the pool born at e.1. -/
def labelKey (x : PalmSample) (e : S12.Address × ℕ) : SeedKey := (2,poolAt x e.1,e.2)

def newTape (x : PalmSample) (S : Finset (S12.Address × ℕ)) (r : S → ℝ) : Seeds :=
  fun q => if h : ∃ e : S, q = (2,poolAt x e.1.1,e.1.2) then r h.choose else x.2.1.2 q

theorem relabel_eq (r : S → ℝ) : relabel x S r = setTape x (newTape x S r) := rfl

/-- The chart is realized, the labels in S are free and their births are complete. -/
structure Ready (c : FiniteChartCode) (S : Finset (S12.Address × ℕ)) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop where
  base : Base c P m x
  free : ∀ e ∈ S, Free c e
  born : ∀ e ∈ S, Born x e.1

theorem pool_at {a : S12.Address} {d} (hd : mosaicCaller x a = some d) : poolAt x a = d.poolKey := by simp [poolAt, hd]

theorem key_inj (R : Ready c S P m x) {e f : S} (h : labelKey x e.1 = labelKey x f.1) : e = f := by
  obtain ⟨d, hd, h1, -⟩ := R.born _ e.2
  obtain ⟨d', hd', h2, -⟩ := R.born _ f.2
  have h3 : poolAt x e.1.1 = poolAt x f.1.1 := congrArg (fun q : SeedKey => q.2.1) h
  have h4 : e.1.2 = f.1.2 := congrArg (fun q : SeedKey => q.2.2) h
  rw [pool_at hd, pool_at hd'] at h3
  exact Subtype.ext (Prod.ext (birth_unique R.base.1 (R.free _ e.2).1 (R.free _ f.2).1 hd hd' h1 h2 h3) h4)

theorem new_at (R : Ready c S P m x) (r : S → ℝ) (e : S) : newTape x S r (labelKey x e.1) = r e := by
  have h : ∃ f : S, labelKey x e.1 = (2,poolAt x f.1.1,f.1.2) := ⟨e, rfl⟩
  unfold newTape
  rw [dite_eq_left h]
  exact congrArg r (key_inj R (f := e) (h.choose_spec.symm))

theorem new_off (r : S → ℝ) {q : SeedKey} (h : ∀ e : S, q ≠ labelKey x e.1) : newTape x S r q = x.2.1.2 q := by
  unfold newTape
  exact dite_eq_right fun ⟨e, he⟩ => h e he

/-- The birth of a pool which a caller of the chart has. -/
theorem born_at (R : Ready c S P m x) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) {e : S}
    (h : poolAt x e.1.1 = d.poolKey) : e.1.1 = poolBirth x a ∧ ∃ D, mosaicCaller x e.1.1 = some D ∧ D.poolKey = d.poolKey ∧
      D.originalRim = d.originalRim := by
  obtain ⟨hb, D, b, hD, h1, h2⟩ := P1598.birth_data R.base.1 ha hd
  obtain ⟨d', hd', h3, -⟩ := R.born _ e.2
  rw [pool_at hd'] at h
  have e1 : e.1.1 = poolBirth x a := birth_unique R.base.1 (R.free _ e.2).1 (callers_chart hb) hd' hD h3 rfl (h.trans h1)
  exact ⟨e1, _, by rw [e1]; exact hD, h1.symm, h2.symm⟩

theorem reader_swept (R : Base c P m x) {a : S12.Address} (hr : readsTarget c a) : Swept c a := by
  obtain ⟨q, hq, rfl, h1, h2⟩ := hr
  rcases R.2 _ ⟨q, hq, List.prefix_rfl⟩ with h | ⟨-, h⟩
  · exact h
  · rcases h q hq List.prefix_rfl with h | ⟨t, u, h⟩ | ⟨h, l, h'⟩
    · exact absurd h h1
    · exact absurd h (h2 t u)
    · rw [h] at h'; cases h'

/-- The first legal label is the target. -/
theorem first_index {k : ℕ} {y : FiniteSample k} {d : FanCaller (ST1.representative y.1.1)} {i : ℕ}
    (h1 : ∃ t, d.targetAt y i = some t ∧ t ∈ d.eligible ∧ t ≠ d.active)
    (h2 : ∀ j < i, ¬ ∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) : targetIndex y d = some i := by
  have h : ∃ j, ∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨i, h1⟩
  unfold targetIndex
  rw [dite_eq_left h]
  exact congrArg some ((Nat.find_eq_iff h).2 ⟨h1, h2⟩)

theorem index_first {k : ℕ} {y : FiniteSample k} {d : FanCaller (ST1.representative y.1.1)} {i : ℕ} (h : targetIndex y d = some i) :
    (∃ t, d.targetAt y i = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) ∧
      ∀ j < i, ¬ ∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := by
  unfold targetIndex at h
  split_ifs at h with he
  exact (Nat.find_eq_iff he).1 (Option.some.inj h)

/-- **Seeds which avoid `Barred` keep all targets.** -/
theorem turn (R : Ready c S P m x) {r : S → ℝ} (h : ∀ e : S, r e ∈ freeSeeds c x e.1.1 e.1.2) : Turn c P m x (newTape x S r) := by
  refine ⟨R.base, fun q hq => new_off r fun e he => hq (by rw [he]; rfl), fun a hr d hd => ?_⟩
  obtain ⟨i, hi⟩ := P1920.index_some R.base.1 hr
  have hm := P1598.read_mark R.base.1 hr hi
  have hi' : targetIndex x.2.1 d = some i := (P1598.index_eq hd).trans hi
  obtain ⟨g1, g2⟩ := index_first hi'
  have ha := reads_mem hr
  have old : ∀ k, (∀ e : S, (2,d.poolKey,k) ≠ labelKey x e.1) → d.targetAt (setTape x (newTape x S r)).2.1 k = d.targetAt x.2.1 k := by
    intro k hk
    have h1 : targetSeed (newTape x S r) d.poolKey k = targetSeed x.2.1.2 d.poolKey k := new_off r hk
    change (cyclicSlot d.originalRim.length (targetSeed (newTape x S r) d.poolKey k)).bind _ = _
    rw [h1]; rfl
  have hit : ∀ k, ∀ e : S, (2,d.poolKey,k) = labelKey x e.1 → k ≠ i ∧ (k < i → ∀ t, d.targetAt (setTape x (newTape x S r)).2.1 k = some t →
      ¬ (t ∈ d.eligible ∧ t ≠ d.active)) := by
    intro k e he
    have h3 : d.poolKey = poolAt x e.1.1 := congrArg (fun q : SeedKey => q.2.1) he
    have h4 : k = e.1.2 := congrArg (fun q : SeedKey => q.2.2) he
    obtain ⟨h5, D, hD, h6, h7⟩ := born_at R ha hd h3.symm
    constructor
    · rintro rfl
      rw [← h5, h4] at hm
      exact (R.free _ e.2).2 hm
    · intro hlt t ht hbad
      have h8 : targetSeed (newTape x S r) d.poolKey k = r e := by
        rw [← new_at R r e, ← he]; rfl
      change (cyclicSlot d.originalRim.length (targetSeed (newTape x S r) d.poolKey k)).bind _ = _ at ht
      rw [h8] at ht
      have h9 := h e
      unfold freeSeeds at h9
      rw [hD] at h9
      obtain ⟨u, hu⟩ := reader_swept R.base hr
      refine h9 t ?_ ⟨a, u, hu, d, hd, h6.symm, i, hi, h4 ▸ hlt, hbad⟩
      unfold P2126.seedSlot
      rw [h7]; exact ht
  have hnew : targetIndex (setTape x (newTape x S r)).2.1 d = some i := by
    refine first_index (y := (setTape x (newTape x S r)).2.1) ?_ fun k hk => ?_
    · rw [old i fun e he => (hit i e he).1 rfl]; exact g1
    · by_cases he : ∃ e : S, (2,d.poolKey,k) = labelKey x e.1
      · obtain ⟨e, he⟩ := he
        exact fun ⟨t, ht, hb⟩ => (hit k e he).2 hk t ht hb
      · rw [old k (not_exists.1 he)]; exact g2 k hk
  refine ⟨hnew.trans hi'.symm, ?_⟩
  obtain ⟨t, ht, ht'⟩ := P1595.target_eq (x := x.2.1) d hi'
  obtain ⟨s, hs, hs'⟩ := P1595.target_eq (x := (setTape x (newTape x S r)).2.1) d hnew
  rw [ht', hs', ← hs, ← ht]
  exact old i fun e he => (hit i e he).1 rfl

/-- **Seeds which keep callers and targets avoid `Barred`.** -/
theorem free_of (R : Ready c S P m x) {u : Seeds} {r : S → ℝ} (hu : ∀ e : S, u (labelKey x e.1) = r e)
    (hF : ∀ a, Swept c a → mosaicCaller (setTape x u) a = mosaicCaller x a ∧ targetPoolIndex (setTape x u) a = targetPoolIndex x a) (e : S) :
    r e ∈ freeSeeds c x e.1.1 e.1.2 := by
  obtain ⟨D, hD, -⟩ := R.born _ e.2
  unfold freeSeeds
  rw [hD]
  rintro t ht ⟨a, s, hs, d, hd, hp, i, hi, hlt, hbad⟩
  have hw : Swept c a := ⟨s, hs⟩
  obtain ⟨f1, f2⟩ := hF a hw
  obtain ⟨-, D', hD', h6, h7⟩ := born_at R (reads_mem hw.reads) hd (e := e) ((pool_at hD).trans hp.symm)
  cases Option.some.inj (hD.symm.trans hD')
  have h1 : targetIndex (setTape x u).2.1 d = some i := (P1598.index_eq (x := setTape x u) (f1.trans hd)).trans (f2.trans hi)
  refine (index_first h1).2 e.1.2 hlt ⟨t, ?_, hbad⟩
  have h8 : targetSeed u d.poolKey e.1.2 = r e := by
    rw [← hu e, ← h6, ← pool_at hD]; rfl
  change (cyclicSlot d.originalRim.length (targetSeed u d.poolKey e.1.2)).bind _ = _
  rw [h8, ← h7]; exact ht

end CriticalFK.P2164
