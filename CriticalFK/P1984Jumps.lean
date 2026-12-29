import CriticalFK.P1984Legal
import CriticalFK.P1980Link

/-! P1984: the search of the r-th big step reads a prefix only (`jumps_prefix`); the names in the blueprint (`print_selects`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {R : List ℕ} {I : S12.Address → ℕ → Item}
  {Z : S12.Address → Filling}

/-- Numbers of the steps which count. -/
def jumps (w : List F14.Step) (f : Bool) (θ : ℝ) : List ℕ := (List.range w.length).filter fun i => decide (∃ s, w[i]? = some s ∧ Counts s f θ)

theorem indices_jumps (κ : ℚ) (f : Bool) : mosaicJumpIndices x a P κ f = jumps ((mosaicTrace x a).map (·.step)) f (κ * P) := by
  unfold mosaicJumpIndices jumps
  rw [List.length_map]
  refine List.filter_congr fun i _ => ?_
  rw [List.getElem?_map]
  cases ((mosaicTrace x a)[i]?).map (·.step) with
  | none => simp
  | some s => cases s <;> simp [Counts]

theorem big_jumps (w : List (F14.Step × Filling)) (f : Bool) (θ : ℝ) : bigSteps w f θ = jumps (w.map Prod.fst) f θ := by
  unfold bigSteps jumps
  rw [List.length_map]
  refine List.filter_congr fun i _ => ?_
  rw [List.getElem?_map]
  cases (w[i]?).map Prod.fst with
  | none => simp
  | some s => cases s <;> simp [Counts]

theorem jumps_prefix {w w' : List F14.Step} {f : Bool} {θ : ℝ} {N : ℕ}
    (h : ∀ t < N, ∃ s s', w[t]? = some s ∧ w'[t]? = some s' ∧ (Counts s' f θ ↔ Counts s f θ)) {r l : ℕ} (hl : l < N) (hr : (jumps w f θ)[r]? = some l) :
    (jumps w' f θ)[r]? = some l := by
  have hN : N ≤ w.length ∧ N ≤ w'.length := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    obtain ⟨s, s', h1, h2, -⟩ := h n (by omega)
    have := (List.getElem?_eq_some_iff.1 h1).1
    have := (List.getElem?_eq_some_iff.1 h2).1
    omega
  have cut : ∀ v : List F14.Step, N ≤ v.length → ∃ B, jumps v f θ = ((List.range N).filter fun i => decide (∃ s, v[i]? = some s ∧ Counts s f θ)) ++ B ∧ ∀ i ∈ B, N ≤ i := by
    intro v hv
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hv
    refine ⟨((List.range k).map (N + ·)).filter fun i => decide (∃ s, v[i]? = some s ∧ Counts s f θ), ?_, ?_⟩
    · unfold jumps
      rw [hk, List.range_add, List.filter_append]
      exact congrArg₂ _ (List.filter_congr fun _ _ => decide_eq_decide.2 .rfl) (List.filter_congr fun _ _ => decide_eq_decide.2 .rfl)
    · intro i hi
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hi).1
      omega
  obtain ⟨B, h1, h2⟩ := cut w hN.1
  obtain ⟨B', h1', -⟩ := cut w' hN.2
  have h3 : ((List.range N).filter fun i => decide (∃ s, w'[i]? = some s ∧ Counts s f θ)) =
      (List.range N).filter fun i => decide (∃ s, w[i]? = some s ∧ Counts s f θ) := by
    refine List.filter_congr fun i hi => ?_
    obtain ⟨s, s', e1, e2, e3⟩ := h i (List.mem_range.1 hi)
    simp only [e1, e2, Option.some.injEq, exists_eq_left', e3]
  rw [h1', h3]
  rw [h1] at hr
  rcases Nat.lt_or_ge r ((List.range N).filter fun i => decide (∃ s, w[i]? = some s ∧ Counts s f θ)).length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hr ⊢; exact hr
  · rw [List.getElem?_append_right hge] at hr
    have := h2 l (List.mem_of_getElem? hr)
    omega

/-- The name of a caller and its step. -/
theorem name_step (h1 : b ≠ []) (h2 : b ≠ [0]) {l : ℕ} : childStep x b = some l ↔ ∃ f κ r, P1923.childName b = some (f, κ, r) ∧ 0 < κ ∧
    (jumps ((mosaicTrace x b.dropLast).map (·.step)) f (κ * palmBlue x))[r]? = some l := by
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [hs, P1596.child_step, P1980.child_name, P1597.child_dropLast]
  cases (Encodable.decode s : Option (Bool × ℚ × ℕ)) with
  | none => simp
  | some q =>
    obtain ⟨f, κ, r⟩ := q
    simp only [Option.bind_some, indices_jumps, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro h
      split_ifs at h with h3
      exact ⟨f, κ, r, ⟨rfl, rfl, rfl⟩, not_le.1 h3, h⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h3, h4⟩
      rw [ite_eq_right (not_le.2 h3)]; exact h4

theorem print_selects (W : H22.Whole c P m x) (S : Swap c P m x R I Z) : Selects (trim c x) (print c P m x R I Z) := by
  intro b hb h1 h2
  have hbc := ((trim_callers W).1 hb).1
  have hp := P1596.drop_mem hbc h1 h2
  have G := P1921.st_of W
  obtain ⟨l, hl⟩ := (whole_half W).kid b hbc h1 h2
  have hlt : l < stopStep c x P m b.dropLast := P1597.entered_lt (P1596.mem_entered.2 ⟨b, hbc, ⟨h1, h2, rfl⟩, hl⟩)
  obtain ⟨f, κ, r, q1, q2, q3⟩ := (name_step h1 h2).1 hl
  refine ⟨f, κ, r, q1, q2, ?_⟩
  rw [print_born hl, big_jumps]
  change (jumps _ f (κ * R.length))[r]? = _
  rw [S.len]
  refine jumps_prefix (N := stopStep c x P m b.dropLast) (fun t ht => ?_) hlt q3
  have he : (mosaicTrace x b.dropLast)[t]? = some _ := List.getElem?_eq_getElem (ht.trans_le (G.stop_le hp))
  exact ⟨_, _, by rw [List.getElem?_map, he]; rfl, by rw [List.getElem?_map, print_get ht]; rfl, S.name b hbc h1 h2 f κ r q1 q2 t ht _ he⟩

end CriticalFK.P1984
