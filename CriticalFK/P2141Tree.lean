import CriticalFK.P2141Step

/-! P2141: if the listed callers are there and their listed children are found at different steps, then every side gets a ball. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2141
open I01 P2046

variable {k : ℕ} {x : FiniteSample k}

/-- The listed callers below d are there, with as many balls as stretches, and `stepOf` finds the births of their listed children. -/
structure Ready (x : FiniteSample k) (h : Table) (d : FanCaller (ST1.representative x.1.1)) : Prop where
  row : ∀ a w Bs, (a,w,Bs) ∈ h → ∃ c, descendCaller x d a = some c ∧ P872.Exact c.disk ∧ (cuts x h c a).Finite ∧
    Bs.length = (cuts x h c a).ncard + 1
  kid : ∀ a i w Bs c, (a ++ [i],w,Bs) ∈ h → descendCaller x d a = some c → ∃ l e, stepOf x c w = some l ∧ (callerTrace x c)[l]? = some e ∧
    0 < e.child.filling.1 ∧ descendCaller x d (a ++ [i]) = some (detachedCaller x c e)

theorem state_before {c : FanCaller (ST1.representative x.1.1)} {l : ℕ} {e} (h : (callerTrace x c)[l]? = some e) :
    ∃ z, stateAt x c l = some z ∧ P872.before (P872.start x c) (callerTrace x c) l = some z := by
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at h
  | some t =>
    have e1 : stateAt x c l = P872.before (P872.start x c) (callerTrace x c) l := by
      unfold stateAt P872.before P872.start
      rw [ht]; rfl
    rw [e1]
    unfold P872.before
    split_ifs with h0
    · exact ⟨_, rfl, rfl⟩
    · have := (List.getElem?_eq_some_iff.1 h).1
      rw [List.getElem?_eq_getElem (by omega)]
      exact ⟨_, rfl, rfl⟩

theorem at_of {h : Table} {d : FanCaller (ST1.representative x.1.1)} (H : Ready x h d) {N : ℕ} (hN : ∀ r ∈ h, r.1.length ≤ N) (n : ℕ) :
    ∀ a w Bs c, (a,w,Bs) ∈ h → descendCaller x d a = some c → N < a.length + n → ∀ s ∈ c.disk.sides, ∃ B, At x h n c a s B := by
  induction n with
  | zero => intro a w Bs c hr _ hl; have := hN _ hr; dsimp only at this; omega
  | succ n ih =>
    intro a w Bs c hr hc hl s hs
    obtain ⟨c', hc', hx, hf, hlen⟩ := H.row a w Bs hr
    cases hc.symm.trans hc'
    set S := {l | l ∈ cuts x h c a ∧ ∀ e, (callerTrace x c)[l]? = some e → s ∉ e.after.disk.sides} with hS
    by_cases hne : S.Nonempty
    swap
    · -- all listed steps leave s
      have hlt : (cuts x h c a).ncard < Bs.length := by omega
      refine ⟨Bs[(cuts x h c a).ncard], w, Bs, hr, .inl ⟨List.getElem?_eq_getElem hlt, fun l => ⟨hs, fun i hi _ e he => ?_⟩⟩⟩
      by_contra h1
      refine hne ⟨i, hi, fun e' he' => ?_⟩
      cases he.symm.trans he'
      exact h1
    -- the first listed step which takes s off
    obtain ⟨hl1, hl2⟩ : sInf S ∈ S := Nat.sInf_mem hne
    set l := sInf S
    have hstay : Stays x h c a l s := by
      refine ⟨hs, fun i hi hil e he => ?_⟩
      by_contra h1
      refine Nat.notMem_of_lt_sInf hil ⟨hi, fun e' he' => ?_⟩
      cases he.symm.trans he'
      exact h1
    have hlt : (cuts x h c a ∩ Iio l).ncard < Bs.length := by
      have := ncard_le_ncard (inter_subset_left : cuts x h c a ∩ Iio l ⊆ cuts x h c a) hf
      omega
    have hl1' := hl1
    obtain ⟨i, w', Bs', hr', hstep⟩ := hl1'
    obtain ⟨l', e, h1, he, hp, hd⟩ := H.kid a i w' Bs' c hr' hc
    obtain rfl : l = l' := Option.some.inj (hstep.symm.trans h1)
    obtain ⟨z, hz, hz'⟩ := state_before he
    obtain ⟨hv, hzx⟩ := P872.callerTrace_step hx he hz'
    have second : (s ∉ z.disk.sides ∨ Glued x z e s) → ∃ B, At x h (n+1) c a s B := fun h2 => by
      refine ⟨Bs[(cuts x h c a ∩ Iio l).ncard], w, Bs, hr, .inr (.inl ⟨l, hl1, List.getElem?_eq_getElem hlt, hstay, fun z' h3 => ?_⟩)⟩
      cases hz.symm.trans h3
      exact h2.imp id fun h2 => ⟨e, he, h2⟩
    have third : ∀ s', s' ∈ e.child.sides → ((s' = s ∧ s ∈ e.child.sides) ∨ Mate x z e s s') → ∃ B, At x h (n+1) c a s B := fun s' h2 h3 => by
      have hd' : (detachedCaller x c e).disk = e.child := P505.detachedCaller_disk _ _ _
      obtain ⟨B, hB⟩ := ih (a ++ [i]) w' Bs' _ hr' hd (by simp only [List.length_append, List.length_singleton]; omega) s' (by rw [hd']; exact h2)
      exact ⟨B, w, Bs, hr, .inr (.inr ⟨i, w', Bs', l, z, e, s', hr', hstep, hz, he, h3, hB⟩)⟩
    by_cases hsz : s ∈ z.disk.sides
    swap
    · exact second (.inl hsz)
    rcases step_side hzx hv hp hsz with h2 | h2 | h2 | ⟨s', h2⟩
    · exact absurd h2 (hl2 e he)
    · exact third s h2 (.inl ⟨rfl, h2⟩)
    · exact second (.inr h2)
    · exact third s' h2.1 (.inr h2)

/-- **Every side gets a ball.** -/
theorem gives_of {h : Table} {d : FanCaller (ST1.representative x.1.1)} (H : Ready x h d) (hr : ∃ w Bs, ([],w,Bs) ∈ h) :
    ∀ s ∈ d.disk.sides, ∃ B, Gives x h d s B := by
  intro s hs
  obtain ⟨w, Bs, hr⟩ := hr
  obtain ⟨N, hN⟩ : ∃ N, ∀ r ∈ h, r.1.length ≤ N := ⟨(h.map fun r => r.1.length).sum, fun r hr => List.le_sum_of_mem (List.mem_map_of_mem hr)⟩
  obtain ⟨B, hB⟩ := at_of H hN (N + 1) [] w Bs d hr rfl (by simp) s hs
  exact ⟨B, _, hB⟩

end CriticalFK.P2141
#print axioms CriticalFK.P2141.gives_of
