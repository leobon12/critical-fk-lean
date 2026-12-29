import CriticalFK.P1598Class
import CriticalFK.P1311Birth

/-! P1598: a caller keeps the rim and the private list of its birth, and the birth is a caller of the chart. The
recorded slots of the code are the values of the marks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

theorem rim_origin (n : S12.Address) (hn : n ∈ callers c) : ∀ {d}, mosaicCaller x n = some d →
    ∃ b ∈ callers c, ∃ D e, mosaicCaller x b = some (freshCaller x.2.1 D e) ∧ d.poolKey = D.key ∧
      d.originalRim = (freshCaller x.2.1 D e).originalRim := by
  induction hL : n.length using Nat.strong_induction_on generalizing n with
  | _ L ih =>
  intro d hd
  have hfr : ∀ D e, d = freshCaller x.2.1 D e → ∃ b ∈ callers c, ∃ D e, mosaicCaller x b = some (freshCaller x.2.1 D e) ∧
      d.poolKey = D.key ∧ d.originalRim = (freshCaller x.2.1 D e).originalRim := by
    rintro D e rfl
    exact ⟨n, hn, D, e, hd, rfl, rfl⟩
  by_cases h1 : n = []
  · subst h1
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    exact hfr _ _ (Option.some.inj h).symm
  by_cases h2 : n = [0]
  · subst h2
    obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
    exact hfr _ _ (Option.some.inj h).symm
  obtain ⟨u, hu⟩ := P1596.child_of h1 h2
  obtain ⟨d', l, e, h3, -, -, h4⟩ := P1596.child_exists (n := n.dropLast) (s := u) (by rw [← hu]; exact hd)
  unfold detachedCaller at h4
  split at h4
  · exact hfr _ _ h4
  · dsimp only at h4
    split_ifs at h4
    · exact hfr _ _ h4
    · have hlt : n.dropLast.length < L := by
        rw [List.length_dropLast, ← hL]
        have := List.length_pos_of_ne_nil h1
        omega
      obtain ⟨b, hb, D, e', h5, h6, h7⟩ := ih _ hlt n.dropLast (P1596.drop_mem hn h1 h2) rfl h3
      exact ⟨b, hb, D, e', h5, by rw [h4]; exact h6, by rw [h4]; exact h7⟩

theorem caller_unique (hx : c.Realized x P m) {a b : S12.Address} (ha : a ∈ callers c) (hb : b ∈ callers c) {d e}
    (hd : mosaicCaller x a = some d) (he : mosaicCaller x b = some e) (h : d.disk.key = e.disk.key) : a = b := by
  obtain ⟨i, r, h1, h2⟩ := P1596.caller_req ha
  obtain ⟨j, r', h3, h4⟩ := P1596.caller_req hb
  have hu := hx.1.2.2.2.2.2.2.2.2.2
  have hl : ∀ {u v : S12.Address}, u.take v.length = v → v.length ≤ u.length := by
    intro u v h; have := congrArg List.length h; rw [List.length_take] at this; omega
  have := hu r (List.mem_of_getElem? h1) r' (List.mem_of_getElem? h3) a.length (hl h2) b.length (hl h4) d e
    (by rw [h2]; exact hd) (by rw [h4]; exact he) h
  rwa [h2, h4] at this

/-- **The birth of a caller.** -/
theorem birth_data (hx : c.Realized x P m) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    poolBirth x a ∈ callers c ∧ ∃ D e, mosaicCaller x (poolBirth x a) = some (freshCaller x.2.1 D e) ∧ d.poolKey = D.key ∧
      d.originalRim = (freshCaller x.2.1 D e).originalRim := by
  obtain ⟨b, hb, D, e, h1, h2, h3⟩ := rim_origin a ha hd
  obtain ⟨D', e', h4⟩ := P1311.birth_fresh hd
  have h5 : ((mosaicCaller x (poolBirth x a)).map (·.poolKey)) = some d.poolKey := by
    have hb' := h4
    unfold poolBirth at hb' ⊢
    simp only [hd] at hb' ⊢
    set f : ℕ → Bool := fun j => decide (((mosaicCaller x (a.take j)).map (fun d' => d'.poolKey = d.poolKey)).getD (false = true))
    have hf : ∀ j, f j = true ↔ ∃ d', mosaicCaller x (a.take j) = some d' ∧ d'.poolKey = d.poolKey := by
      intro j
      simp only [f]
      cases mosaicCaller x (a.take j) <;> simp
    obtain ⟨j, hj⟩ : ∃ j, (List.range (a.length + 1)).find? f = some j := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨a.length, by simp, (hf _).mpr ⟨d, by simpa using hd, rfl⟩⟩
    obtain ⟨g1, g2, g3⟩ := List.find?_range_eq_some.mp hj
    change (mosaicCaller x (a.take (((List.range (a.length + 1)).find? f).getD a.length))).map _ = _
    rw [hj, Option.getD_some]
    obtain ⟨d', hd', hk⟩ := (hf j).mp g1
    rw [hd', Option.map_some, hk]
  rw [h4, Option.map_some, Option.some.injEq] at h5
  have hmem : poolBirth x a ∈ callers c := by
    by_cases h0 : poolBirth x a = []
    · -- the blue root and a descendant of the red one do not share a list
      by_contra hn
      obtain ⟨r, hr, hra⟩ := P1596.mem_callers.1 ha
      obtain ⟨h6, h7⟩ := P1596.mem_ancestors.1 hra
      have hu := hx.1.2.2.2.2.2.2.2.2.2
      obtain ⟨i, r', g1, g2⟩ := P1596.caller_req hb
      have hkk : (freshCaller x.2.1 D' e').disk.key = (freshCaller x.2.1 D e).disk.key := h5.trans h2
      have := hu r hr r' (List.mem_of_getElem? g1) 0 (Nat.zero_le _) b.length
        (by have := congrArg List.length g2; rw [List.length_take] at this; omega) _ _
        (by rw [List.take_zero, ← h0]; exact h4) (by rw [g2]; exact h1)
        hkk
      rw [List.take_zero, g2] at this
      rw [h0, this] at hn
      exact hn hb
    · obtain ⟨r, hr, hra⟩ := P1596.mem_callers.1 ha
      obtain ⟨h6, h7⟩ := P1596.mem_ancestors.1 hra
      refine P1596.mem_callers.2 ⟨r, hr, P1596.mem_ancestors.2 ⟨?_, .inl h0⟩⟩
      rw [birth_take]
      exact (List.take_prefix _ _).trans h6
  have h8 : poolBirth x a = b := caller_unique hx hmem hb h4 h1 (h5.trans h2)
  rw [h8] at h4 ⊢
  exact ⟨hb, D, e, h1, h2, h3⟩

theorem rim_length (D : EmbeddedDisk (ST1.representative x.2.1.1.1)) (e : Bool) :
    (freshCaller x.2.1 D e).originalRim.length = D.filling.1 := by
  simp [freshCaller, P656.boundary_length]

/-- Length of the rim of the birth. -/
theorem birth_perim (hx : c.Realized x P m) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    d.originalRim.length = perim x (poolBirth x a) 0 := by
  obtain ⟨-, D, e, h1, -, h3⟩ := birth_data hx ha hd
  rw [h3, rim_length]
  simp [perim, mosaicState, h1, freshCaller]

/-- The recorded slot of a target is the value of its mark. -/
theorem target_value (hx : c.Realized x P m) {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) (j : ℕ) :
    (((d.targetAt x.2.1 j).map d.originalRim.idxOf).getD 0 : ℤ) = birthMarkValue x (poolBirth x a, j+1) := by
  obtain ⟨-, D, e, h1, h2, h3⟩ := birth_data hx ha hd
  have h4 : d.targetAt x.2.1 j = (freshCaller x.2.1 D e).targetAt x.2.1 j := by
    unfold FanCaller.targetAt; rw [h3, h2]; rfl
  rw [h4, h3]
  simp [birthMarkValue, h1]

theorem marks_eq (hx : c.Realized x P m) : c.key.marks = chartMarkKeys x c.key.requests := by
  have h := congrArg (fun q : FiniteChartCode => q.key.marks) hx.2
  exact h.symm

/-- Every mark comes from a caller whose target is read. -/
theorem mark_source (hx : c.Realized x P m) {b : BirthMark} (hb : b ∈ c.key.marks) : ∃ a ∈ callers c, readsTarget c a ∧
    b.1 = poolBirth x a ∧ (b.2 = 0 ∨ ∃ j, targetPoolIndex x a = some j ∧ b.2 = j + 1) := by
  rw [marks_eq hx] at hb
  unfold chartMarkKeys at hb
  obtain ⟨q, hq, hb⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hb)
  have key : q ≠ .terminal q.address .start ∧ (∀ t u, q ≠ .central t u) ∧ b ∈ callerMarkKeys x q.address := by
    cases q with
    | terminal a t => cases t <;> simp_all [MosaicRequest.address]
    | central t u => simp at hb
    | _ => simp_all [MosaicRequest.address]
  obtain ⟨h1, h2, h3⟩ := key
  refine ⟨q.address, List.mem_dedup.2 (List.mem_flatMap.2 ⟨q, hq, self_ancestor _⟩), ⟨q, hq, rfl, h1, h2⟩, ?_⟩
  unfold callerMarkKeys at h3
  dsimp only at h3
  rcases List.mem_cons.1 h3 with rfl | h3
  · exact ⟨rfl, .inl rfl⟩
  · cases h4 : targetPoolIndex x q.address with
    | none => simp [h4] at h3
    | some j =>
      simp only [h4, Option.map_some, Option.toList_some, List.mem_singleton] at h3
      subst h3
      exact ⟨rfl, .inr ⟨j, rfl, rfl⟩⟩

/-- A read target is a mark. -/
theorem read_mark (hx : c.Realized x P m) {a : S12.Address} (h : readsTarget c a) {j : ℕ} (hj : targetPoolIndex x a = some j) :
    (poolBirth x a, j+1) ∈ c.key.marks := by
  rw [marks_eq hx]
  obtain ⟨q, hq, rfl, h1, h2⟩ := h
  refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨q, hq, ?_⟩)
  have h3 : (poolBirth x q.address, j+1) ∈ callerMarkKeys x q.address := by simp [callerMarkKeys, hj]
  cases q with
  | terminal a t => cases t <;> simp_all [MosaicRequest.address]
  | central t u => exact absurd rfl (h2 t u)
  | _ => exact h3

theorem source_fresh (G : Good c K P m x) {a : S12.Address} (h : (a, 0) ∈ c.key.marks) :
    a ∈ callers c ∧ ∃ D e, mosaicCaller x a = some (freshCaller x.2.1 D e) := by
  obtain ⟨b, hb, -, h1, -⟩ := mark_source G.real h
  obtain ⟨d, hd⟩ := G.caller hb
  obtain ⟨h2, D, e, h3, -⟩ := birth_data G.real hb hd
  change a = _ at h1
  rw [h1]
  exact ⟨h2, D, e, h3⟩

theorem index_eq {a : S12.Address} {d} (hd : mosaicCaller x a = some d) : targetIndex x.2.1 d = targetPoolIndex x a := by
  unfold targetIndex targetPoolIndex
  rw [hd]

end CriticalFK.P1598
