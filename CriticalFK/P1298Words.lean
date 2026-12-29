import CriticalFK.P1298Weak
import CriticalFK.P1117Final

/-! A retained sweep belongs to one block only, so the raw key returns the word of that block. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace CriticalFK.P1298
open I01

theorem sweep_row (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ)
    (h : i ∈ (compiledLayout c b).sweeps) : SlotRowQuery.left i ∈ c.rows[b] := by
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap] at h
  obtain ⟨q, hq, h⟩ := h
  cases q <;> simp only [reduceCtorEq, Option.some.injEq] at h
  exact h ▸ hq

theorem sweep_lt (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (i : ℕ)
    (h : i ∈ (compiledLayout c b).sweeps) : i < c.key.schema.sweeps := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc.1
  obtain ⟨k, hk, hq⟩ := List.getElem_of_mem (sweep_row c b i h)
  have h1 := compiledProgram_exact c hc.1 x P m hx b ⟨k,hk⟩
  have h0 : c.rows[b][(⟨k,hk⟩ : Fin (c.dim b))] = .left i := hq
  rw [h0] at h1
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp h1
  have h2 := (List.getElem?_eq_some_iff.mp hp).1
  rw [P562.sweep_count] at h2
  exact h2

/-- One sweep cannot be retained by two blocks of a separable chart. -/
theorem sweep_owner (c : FiniteChartCode) (hc : c.Separable) {b b' : Fin c.blocks} {i : ℕ}
    (h : i ∈ (compiledLayout c b).sweeps) (h' : i ∈ (compiledLayout c b').sweeps) : b = b' := by
  by_contra hb
  have h1 := sweep_row c b i h
  have h2 := sweep_row c b' i h'
  obtain ⟨n, hn, hq⟩ := List.getElem_of_mem h1
  obtain ⟨n', hn', hq'⟩ := List.getElem_of_mem h2
  obtain ⟨k, hk, hkey⟩ := List.getElem_of_mem (P553.retained_key_mem c hc.1 b _ h1 rfl)
  let M := (compiledProgram c).compile.M
  have e1 : ∀ y, M y b ⟨n,hn⟩ = (compiledRow c (.left i)).compile.first y := by
    intro y; rw [← hq]; rfl
  have e2 : ∀ y, M y b' ⟨n',hn'⟩ = (compiledRow c (.left i)).compile.first y := by
    intro y; rw [← hq']; rfl
  have e3 : (compiledRow c (.left i)).compile =
      (S12.SlotExpression.first ⟨k,hk⟩).compile := by
    have h0 : c.rows[b][(⟨n,hn⟩ : Fin (c.dim b))] = .left i := hq
    have := P553.retained_compiled c hc.1 b ⟨n,hn⟩ (by rw [h0]; rfl)
      ⟨k,hk⟩ (by rw [h0]; exact hkey)
    rw [h0] at this
    exact this
  let y : F07.IntVec c.key.schema.first.length := fun _ => 1
  have hv : (fun a => if a = b then M y a else 0) ∈ LinearMap.range M := by
    rw [hc.2.1]
    intro a _
    by_cases ha : a = b
    · simp only [ite_eq_left ha]; exact ⟨y, rfl⟩
    · simp only [ite_eq_right ha]; exact Submodule.zero_mem _
  obtain ⟨y', hy⟩ := hv
  have f1 := congrFun (congrFun hy b) ⟨n,hn⟩
  have f2 := congrFun (congrFun hy b') ⟨n',hn'⟩
  simp only [ite_true, ite_eq_right (Ne.symm hb)] at f1 f2
  rw [e1, e1] at f1
  rw [e2] at f2
  rw [f1, e3] at f2
  exact one_ne_zero (α := ℤ) f2

/-- The raw word of retained sweep number s of block b. -/
theorem keyWord_retained (c : FiniteChartCode) (hc : c.Separable) (k : RawChartKey c)
    (b : Fin c.blocks) (s : ℕ) (hs : s < (compiledLayout c b).sweeps.length) :
    keyWord c k (compiledLayout c b).sweeps[s] =
      List.ofFn fun q => ((k.1 b).1.1.1.2 ⟨s,hs⟩ q).1 := by
  have hn : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
  have hm : (compiledLayout c b).sweeps[s] ∈ (compiledLayout c b).sweeps := List.getElem_mem hs
  unfold keyWord
  split
  next w hw =>
    obtain ⟨l, b', r, _, hb, _⟩ := List.findSome?_eq_some_iff.mp hw
    split at hb
    next h =>
      have hb' : b' = b := sweep_owner c hc (List.idxOf_lt_length_iff.mp h) hm
      subst hb'
      have hi : (compiledLayout c b').sweeps.idxOf (compiledLayout c b').sweeps[s] = s :=
        hn.idxOf_getElem s hs
      rw [← Option.some.inj hb]
      have hg : ∀ t (ht : t < (compiledLayout c b').sweeps.length), t = s →
          (List.ofFn fun q => ((k.1 b').1.1.1.2 ⟨t,ht⟩ q).1) =
            List.ofFn fun q => ((k.1 b').1.1.1.2 ⟨s,hs⟩ q).1 := by
        rintro t ht rfl; rfl
      exact hg _ h hi
    next h => simp at hb
  next hw =>
    have := List.findSome?_eq_none_iff.mp hw b (by simp)
    simp [List.idxOf_lt_length_iff.mpr hm] at this

end CriticalFK.P1298
