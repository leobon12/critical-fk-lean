import CriticalFK.P2069Assembly
import CriticalFK.P1983Main
import CriticalFK.P2070Kin

/-! P2112: the chart of y is admissible (`P2069.Gap3`). Part 1: two maps x, y with two lists of requests of the same form (`Pair`). Names, births and the order of the ends of the pieces go over. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2112
open I01 S03 P873 P865 P1995
open P1302 (callers childStep)
open P1598 (rq pc pc_request pc_get pc_mem mem_pc)
open P2069 (Stage SameClock)
open P2070 (form_get form_symm form_address)
open P1374 (Positive)

/-- What is used of the two maps: x shows a chart without gaps, y has the clock of x; the last group of clauses speaks about y alone and comes from the limit. -/
structure Pair (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (c' : FiniteChartCode) (P' : ℝ) (m' : MosaicMarks) (y : PalmSample) : Prop where
  form : SameForm (rq c) (rq c')
  root : ∀ (i : ℕ) (r r' : MosaicRequest), (rq c)[i]? = some r → (rq c')[i]? = some r' → (r.address.head? = some 0 ↔ r'.address.head? = some 0)
  clock : SameClock ⟨x,P,c.key.requests,m⟩ ⟨y,P',c'.key.requests,m'⟩
  fresh : ∀ (i : ℕ) (r r' : MosaicRequest), (rq c)[i]? = some r → (rq c')[i]? = some r' → P866.freshAt x r.address = P866.freshAt y r'.address
  st : P1921.St c P m x
  redx : [0] ∈ callers c
  bluex : 0 < palmBlue x
  one : ∀ r ∈ rq c, ∀ lo hi k, MosaicTime.mark lo hi k ∈ r.times → mosaicTime m (.mark lo hi k) ≠ 1
  scale : 1 < P'
  shape : marksHaveShape (rq c') m'
  inter : ∀ r ∈ rq c', ∀ t ∈ r.times, t.Interior m'
  pos : Positive (rq c')
  seeds : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1
  live : ∀ a ∈ callers c', Live y a
  stop : ∀ (i : ℕ) (a : S12.Address) (t : MosaicTime), (rq c')[i]? = some (.terminal a t) → (pc c' y P' m' i (.terminal a t)).first ≤ (mosaicTrace y a).length
  blue : 0 < palmBlue y

/-! ### Names -/

theorem take_mem {c : FiniteChartCode} {i : ℕ} {r : MosaicRequest} {n : ℕ} (hi : (rq c)[i]? = some r) (h : 0 < n ∨ r.address.head? ≠ some 0) (hn : n ≤ r.address.length) : r.address.take n ∈ callers c := by
  refine P1596.mem_callers.2 ⟨r, List.mem_of_getElem? hi, P1596.mem_ancestors.2 ⟨List.take_prefix _ _, ?_⟩⟩
  rcases h with h | h
  · by_cases h0 : r.address.take n = []
    · rcases List.take_eq_nil_iff.1 h0 with h1 | h1
      · omega
      · rw [h1] at hn; simp at hn; omega
    · exact .inl h0
  · exact .inr h

theorem mem_take {c : FiniteChartCode} {b : S12.Address} (h : b ∈ callers c) : ∃ (i : ℕ) (r : MosaicRequest) (n : ℕ), (rq c)[i]? = some r ∧ n ≤ r.address.length ∧ b = r.address.take n ∧ (0 < n ∨ r.address.head? ≠ some 0) := by
  obtain ⟨r, hr, h1⟩ := P1596.mem_callers.1 h
  obtain ⟨h1, h2⟩ := P1596.mem_ancestors.1 h1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  refine ⟨i, r, b.length, hi, h1.length_le, List.prefix_iff_eq_take.1 h1, h2.imp_left fun h => List.length_pos_iff.2 h⟩

/-- Two lists of the same form with the same red names. -/
structure Names (c c' : FiniteChartCode) : Prop where
  form : SameForm (rq c) (rq c')
  root : ∀ (i : ℕ) (r r' : MosaicRequest), (rq c)[i]? = some r → (rq c')[i]? = some r' → (r.address.head? = some 0 ↔ r'.address.head? = some 0)

theorem Names.symm {c c' : FiniteChartCode} (N : Names c c') : Names c' c := ⟨form_symm N.form, fun i r r' h h' => (N.root i r' r h' h).symm⟩

/-- The children (j,n+1) of the callers (j,n). -/
structure Kids (c c' : FiniteChartCode) (a : S12.Address) (s : ℕ) (a' : S12.Address) (s' : ℕ) (j n : ℕ) (t t' : MosaicRequest) : Prop where
  get : (rq c)[j]? = some t
  get' : (rq c')[j]? = some t'
  lt : n < t.address.length
  lt' : n < t'.address.length
  up : a = t.address.take n
  up' : a' = t'.address.take n
  kid : child a s = t.address.take (n+1)
  kid' : child a' s' = t'.address.take (n+1)
  mem : child a s ∈ callers c
  mem' : child a' s' ∈ callers c'

theorem Kids.symm {c c' : FiniteChartCode} {a a' : S12.Address} {s s' j n : ℕ} {t t' : MosaicRequest} (K : Kids c c' a s a' s' j n t t') : Kids c' c a' s' a s j n t' t :=
  ⟨K.get', K.get, K.lt', K.lt, K.up', K.up, K.kid', K.kid, K.mem', K.mem⟩

theorem Names.kids {c c' : FiniteChartCode} (N : Names c c') {a : S12.Address} {s : ℕ} (h : child a s ∈ callers c) : ∃ a' s' j n t t', Kids c c' a s a' s' j n t t' := by
  obtain ⟨j, t, k, hj, hk, he, -⟩ := mem_take h
  obtain ⟨t', hj', -, -, hl⟩ := form_get N.form hj
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd he (P1596.child_ne a s).1
    · exact h
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hup : a = t.address.take n := by
    rw [← P1596.child_drop a s, he, List.dropLast_eq_take, List.length_take, min_eq_left hk, List.take_take]
    congr 1; omega
  have h1 : t'.address.take (n+1) ≠ [] := by
    intro h; rcases List.take_eq_nil_iff.1 h with h | h
    · omega
    · rw [h] at hl; simp at hl; omega
  have h2 : t'.address.take (n+1) ≠ [0] := by
    intro h
    have hn : n = 0 := by
      have := congrArg List.length h
      rw [List.length_take] at this; simp at this; omega
    subst hn
    have h3 : t'.address.head? = some 0 := by
      cases hc : t'.address with
      | nil => rw [hc] at h; cases h
      | cons d l => rw [hc] at h; simpa using h
    have h4 := (N.root j t t' hj hj').2 h3
    refine (P1596.child_ne a s).2 (he.trans ?_)
    cases hc : t.address with
    | nil => rw [hc] at h4; cases h4
    | cons d l => rw [hc] at h4; simpa using h4
  obtain ⟨s', hs'⟩ := P1596.child_of h1 h2
  have hd : (t'.address.take (n+1)).dropLast = t'.address.take n := by
    rw [List.dropLast_eq_take, List.length_take, min_eq_left (by omega), List.take_take]
    congr 1; omega
  rw [hd] at hs'
  exact ⟨_, s', j, n, t, t', hj, hj', by omega, by omega, hup, rfl, he, hs'.symm, h, hs' ▸ take_mem hj' (.inl (by omega)) (by omega)⟩

theorem Kids.address {c c' : FiniteChartCode} {a a' : S12.Address} {s s' j n : ℕ} {t t' : MosaicRequest} (K : Kids c c' a s a' s' j n t t') (hf : SameForm (rq c) (rq c')) {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') :
    r'.address = a' ↔ r.address = a := by
  have := hf.names i j r t r' t' hi K.get hi' K.get' _ le_rfl n K.lt.le
  rw [List.take_length, ← K.up, ← K.up', ← (hf.form i r r' hi hi').2.2, List.take_length] at this
  exact this

theorem Kids.same {c c' : FiniteChartCode} {a a' b b' : S12.Address} {s s' j n q q' k l : ℕ} {t t' u u' : MosaicRequest} (K : Kids c c' a s a' s' j n t t') (M : Kids c c' b q b' q' k l u u') (hf : SameForm (rq c) (rq c')) :
    child a' s' = child b' q' ↔ child a s = child b q := by
  rw [K.kid, K.kid', M.kid, M.kid']
  exact hf.names j k t u t' u' K.get M.get K.get' M.get' _ K.lt _ M.lt

end CriticalFK.P2112
