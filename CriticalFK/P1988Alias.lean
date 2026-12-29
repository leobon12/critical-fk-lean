import CriticalFK.P1988Elig

/-! P1988: one disk of the exploration may have many names (a jump has a rank for each cutoff). If a caller of the chart is the disk which leaves the
disk of any name at some step, then its parent in the chart is the same disk, and it leaves there at the same step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P873 P872 P865 P1893 P1920 P1649
open P1302 (callers childStep readsTarget)
open P1514 (birthStep)

variable {x : PalmSample} {a b n : S12.Address}

theorem trace_same (h : mosaicCaller x a = mosaicCaller x b) : mosaicTrace x a = mosaicTrace x b := by unfold mosaicTrace; rw [h]
theorem state_same (h : mosaicCaller x a = mosaicCaller x b) (l : ℕ) : mosaicState x a l = mosaicState x b l := by unfold mosaicState; rw [h]
theorem darts_same (h : mosaicCaller x a = mosaicCaller x b) : nameDarts x a = nameDarts x b := by unfold nameDarts; rw [h]
theorem at_same (h : mosaicCaller x a = mosaicCaller x b) (l : ℕ) : At x a l = At x b l := by
  unfold At; rw [trace_same h]; simp only [state_same h]
theorem birth_same (h : mosaicCaller x a = mosaicCaller x b) (s : ℕ) : birthStep x a s = birthStep x b s := by
  unfold birthStep mosaicJumpIndices; rw [trace_same h]
theorem child_same (h : mosaicCaller x a = mosaicCaller x b) (s : ℕ) : mosaicCaller x (child a s) = mosaicCaller x (child b s) := by
  rw [mosaicCaller_child, mosaicCaller_child, h]

/-- The caller at the birth step. -/
theorem child_call {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) : ∃ c e, mosaicCaller x n = some c ∧ (mosaicTrace x n)[birthStep x n s]? = some e ∧
    d = detachedCaller x.2.1 c e := by
  obtain ⟨c, l, e, h1, h2, h3, h4⟩ := P1596.child_exists h
  refine ⟨c, e, h1, ?_, h4⟩
  rw [P1986.birth_child h2]; exact h3

/-- Two names of disks with a common dart: one name, or a name of the other disk, stands above the other. -/
theorem common {c0} (hb : mosaicCaller x b = some c0) {d0} (h0 : d0 ∈ nameDarts x b) : ∀ (k : ℕ) (a : S12.Address), a.length = k → (∃ d, mosaicCaller x a = some d) →
    d0 ∈ nameDarts x a → (∃ a', Under a' a ∧ mosaicCaller x a' = mosaicCaller x b) ∨ ∃ b', Under b' b ∧ mosaicCaller x b' = mosaicCaller x a := by
  have roots : ∀ {ρ : S12.Address}, ρ = [] ∨ ρ = [0] → d0 ∈ nameDarts x ρ → ∃ b', Under b' b ∧ mosaicCaller x b' = mosaicCaller x ρ := by
    intro ρ hρ h
    rcases under_root b with hu | hu <;> rcases hρ with rfl | rfl
    · exact ⟨_, hu, rfl⟩
    · exact (Set.disjoint_left.1 (P1804.roots_disjoint hb) ((under_some hu hb).choose_spec.2 h0) h).elim
    · exact (Set.disjoint_left.1 (P1804.roots_disjoint hb) h ((under_some hu hb).choose_spec.2 h0)).elim
    · exact ⟨_, hu, rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro a hk ⟨d, hd⟩ ha
    rcases P1649.child_cases a with rfl | rfl | ⟨n, s, rfl⟩
    · exact .inr (roots (.inl rfl) ha)
    · exact .inr (roots (.inr rfl) ha)
    obtain ⟨e, c1, hc, he, h1, h2, h3, -⟩ := P1514.birth_data hd
    have hat : d0 ∈ At x n (birthStep x n s) := h3 (h2 ▸ ha)
    have hlen : n.length < k := by
      have := congrArg List.length (P1596.child_drop n s)
      have h4 : (child n s) ≠ [] := (P1596.child_ne n s).1
      have h5 := List.length_pos_of_ne_nil h4
      rw [List.length_dropLast] at this; omega
    rcases ih _ hlen n rfl ⟨c1, hc⟩ (st_sub hc _ (at_sub _ hat)) with ⟨a', g1, g2⟩ | ⟨b', g1, g2⟩
    · exact .inl ⟨a', g1.tail ⟨s, rfl⟩, g2⟩
    rcases P1404.split_under g1 with rfl | ⟨s', g3⟩
    · exact .inl ⟨n, .single ⟨s, rfl⟩, g2.symm⟩
    obtain ⟨d', hd', hsub⟩ := under_some g3 hb
    obtain ⟨e', c2, hc', he', h1', h2', h3', -⟩ := P1514.birth_data hd'
    have hat' : d0 ∈ At x n (birthStep x b' s') := by rw [← at_same g2]; exact h3' (h2' ▸ hsub h0)
    have hl : birthStep x b' s' = birthStep x n s := by
      by_contra hl
      exact Set.disjoint_left.1 (at_disj hc hl) hat' hat
    refine .inr ⟨_, g3, ?_⟩
    obtain ⟨u1, e1, p1, p2, p3⟩ := child_call hd
    obtain ⟨u2, e2, q1, q2, q3⟩ := child_call hd'
    rw [g2] at q1
    rw [trace_same g2, hl] at q2
    cases p1.symm.trans q1
    cases p2.symm.trans q2
    rw [hd, hd', p3, q3]

/-- The disk which leaves at a step is not everything. -/
theorem proper {c0} (hc : mosaicCaller x n = some c0) {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) : ∃ d ∈ nameDarts x n, d ∉ range e.child.dart := by
  obtain ⟨z, hz, hv, hx, hs, -⟩ := step_data hc he
  have hm : z.frame.active ∈ z.disk.boundary := (P1649.mem_boundary hv.1).2 (.inl rfl)
  obtain ⟨i, -, d, -, hd⟩ := (P656.boundary_mem _).1 hm
  exact ⟨_, st_sub hc l ⟨z, hz, ⟨d, rfl⟩⟩, fun h => hs.slot _ (.inl h) hd⟩

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks}

/-- **The parent of a caller, under any name.** -/
theorem parent_of (D : Draft c P m x) {p : S12.Address} (hp : p ∈ callers c) {c0} (hc : mosaicCaller x n = some c0) {l : ℕ} {e}
    (he : (mosaicTrace x n)[l]? = some e) (h : mosaicCaller x p = some (detachedCaller x.2.1 c0 e)) :
    ∃ b s, p = child b s ∧ mosaicCaller x n = mosaicCaller x b ∧ birthStep x b s = l := by
  have hdisk : (detachedCaller x.2.1 c0 e).disk = e.child := by
    rcases P1595.detached_cases (x := x.2.1) c0 e with ⟨b, h⟩ | h <;> rw [h]
    rfl
  have hD : nameDarts x p = range e.child.dart := by rw [nameDarts_eq h, hdisk]
  have hpos := rim_pos D hp h
  obtain ⟨d0, h0⟩ : ∃ d0, d0 ∈ nameDarts x p := by
    have h1 : 0 < (detachedCaller x.2.1 c0 e).disk.boundary.length := by rw [P656.boundary_length]; exact hpos
    obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos h1
    obtain ⟨i, -, d, -, -⟩ := (P656.boundary_mem _).1 hv
    exact ⟨_, by rw [nameDarts_eq h]; exact ⟨d, rfl⟩⟩
  have hat : range e.child.dart ⊆ At x n l := child_at hc he
  have hsub : nameDarts x p ⊆ nameDarts x n := by rw [hD]; exact fun d hd => st_sub hc _ (at_sub _ (hat hd))
  obtain ⟨d1, k1, k2⟩ := proper hc he
  have no : ∀ {a'}, mosaicCaller x a' = mosaicCaller x p → Under a' n → False := by
    intro a' g1 g2
    have := (under_some g2 hc).choose_spec.2 k1
    rw [darts_same g1, hD] at this
    exact k2 this
  rcases common h h0 _ n rfl ⟨c0, hc⟩ (hsub h0) with ⟨a', g1, g2⟩ | ⟨b, g1, g2⟩
  · exact (no g2 g1).elim
  rcases P1404.split_under g1 with rfl | ⟨s, g3⟩
  · exact (no g2.symm .refl).elim
  obtain ⟨d', hd', hs⟩ := under_some g3 h
  obtain ⟨e', c2, hc', he', h1', h2', h3', -⟩ := P1514.birth_data hd'
  have hl : birthStep x b s = l := by
    by_contra hl
    refine Set.disjoint_left.1 (at_disj hc hl) (?_ : d0 ∈ _) (hat (hD ▸ h0))
    rw [← at_same g2]; exact h3' (h2' ▸ hs h0)
  refine ⟨b, s, ?_, g2.symm, hl⟩
  obtain ⟨u2, e2, q1, q2, q3⟩ := child_call hd'
  rw [g2, hc] at q1
  rw [trace_same g2, hl, he] at q2
  cases q1; cases q2
  exact unique D hp (P1983.up_mem g3 hp) h hd' (by rw [q3])

end CriticalFK.P1988
