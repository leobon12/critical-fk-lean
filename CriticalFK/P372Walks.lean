import CriticalFK.S17StatementsRetests

/-! P372. Finite walks: the drawn range is the union of the drawn edges, concatenation, and
closed walks which run through a given finite chain of walks (with backtracking). -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W} {ω : Ω} {j : ℕ}

/-- A monotone finite partition of the unit interval covers it. -/
theorem exists_partition_index {n : ℕ} {t : Fin (n + 1) → unitInterval} (hn : 0 < n)
    (h0 : t 0 = 0) (h1 : t (Fin.last n) = 1) (s : unitInterval) :
    ∃ a : Fin n, s ∈ Icc (t a.castSucc) (t a.succ) := by
  by_contra hc
  push Not at hc
  have h : ∀ a : ℕ, ∀ ha : a < n + 1, t ⟨a, ha⟩ ≤ s := by
    intro a
    induction a with
    | zero => intro ha; exact (h0.le).trans s.2.1
    | succ a ih =>
      intro ha
      by_contra hh
      exact hc ⟨a, by omega⟩ ⟨ih (by omega), (not_le.1 hh).le⟩
  have hs : s = 1 := le_antisymm s.2.2 (h1.symm.le.trans (h n (by omega)))
  refine hc ⟨n - 1, by omega⟩ ⟨by rw [hs]; exact (t _).2.2, ?_⟩
  have : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by
    ext; simp; omega
  rw [this, h1]
  exact s.2.2

theorem mem_range_iff_edge (hE : OrderedWalkLaws E) {w : W j} (hw : E.available ω j w)
    (hn : 0 < E.edges ω j w) (x : O) :
    x ∈ range (E.draw ω j w) ↔
      ∃ a < E.edges ω j w, x ∈ range (E.draw ω j (E.part j w a (a + 1))) := by
  constructor
  · obtain ⟨t, -, h0, h1, -, hr⟩ := (hE.2 ω j w hw).2 hn
    rintro ⟨s, rfl⟩
    obtain ⟨a, ha⟩ := exists_partition_index hn h0 h1 s
    refine ⟨a, a.2, ?_⟩
    have := hr a.castSucc a.succ (Fin.castSucc_lt_succ).le
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    rw [this]
    exact ⟨s, ha, rfl⟩
  · rintro ⟨a, ha, hx⟩
    exact ((hE.1 ω j w hw).2.2.1 a (a + 1) (by omega) ha).2.2.2.2 hx

theorem range_zero (hE : OrderedWalkLaws E) {w : W j} (hw : E.available ω j w)
    (hn : E.edges ω j w = 0) : range (E.draw ω j w) = {E.draw ω j w 0} := by
  ext x
  simp only [mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩; exact (hE.2 ω j w hw).1 hn s
  · rintro rfl; exact ⟨0, rfl⟩

/-- Concatenation, with the exact range. -/
theorem exists_concat (hE : Splicing E) {u v : W j} (hu : E.available ω j u)
    (hv : E.available ω j v) (h : E.draw ω j u 1 = E.draw ω j v 0) :
    ∃ w : W j, E.available ω j w ∧ E.edges ω j w = E.edges ω j u + E.edges ω j v ∧
      E.draw ω j w 0 = E.draw ω j u 0 ∧ E.draw ω j w 1 = E.draw ω j v 1 ∧
      range (E.draw ω j w) = range (E.draw ω j u) ∪ range (E.draw ω j v) := by
  obtain ⟨w, hw, hn, ha, hb, hra, hrb⟩ := hE.2.1 ω j u v hu hv h
  have Lw := hE.1.1 ω j w hw
  have Lu := hE.1.1 ω j u hu
  have Lv := hE.1.1 ω j v hv
  have e0 : E.draw ω j w 0 = E.draw ω j u 0 := by
    rw [← Lw.1, ← Lu.1]; exact ha 0 (Nat.zero_le _)
  have e1 : E.draw ω j w 1 = E.draw ω j v 1 := by
    rw [← Lw.2.1, ← Lv.2.1, hn]; exact hb _ le_rfl
  refine ⟨w, hw, hn, e0, e1, ?_⟩
  rcases Nat.eq_zero_or_pos (E.edges ω j w) with hz | hp
  · have hu0 : E.edges ω j u = 0 := by omega
    have hv0 : E.edges ω j v = 0 := by omega
    rw [range_zero hE.1 hw hz, range_zero hE.1 hu hu0, range_zero hE.1 hv hv0, e0, ← h,
      (hE.1.2 ω j u hu).1 hu0 1, union_self]
  · ext x
    rw [mem_range_iff_edge hE.1 hw hp]
    constructor
    · rintro ⟨a, ha', hx⟩
      by_cases hau : a < E.edges ω j u
      · left
        rw [hra a hau] at hx
        exact ((Lu.2.2.1 a (a + 1) (by omega) hau).2.2.2.2) hx
      · right
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hau)
        have hbv : b < E.edges ω j v := by omega
        rw [hrb b hbv] at hx
        exact ((Lv.2.2.1 b (b + 1) (by omega) hbv).2.2.2.2) hx
    · rintro (hx | hx)
      · rcases Nat.eq_zero_or_pos (E.edges ω j u) with hz | hpu
        · rw [range_zero hE.1 hu hz, mem_singleton_iff] at hx
          rw [← mem_range_iff_edge hE.1 hw hp, hx, ← e0]
          exact ⟨0, rfl⟩
        · obtain ⟨a, ha', hx⟩ := (mem_range_iff_edge hE.1 hu hpu x).1 hx
          exact ⟨a, by omega, by rwa [hra a ha']⟩
      · rcases Nat.eq_zero_or_pos (E.edges ω j v) with hz | hpv
        · rw [range_zero hE.1 hv hz, mem_singleton_iff] at hx
          rw [← mem_range_iff_edge hE.1 hw hp, hx, ← (hE.1.2 ω j v hv).1 hz 1, ← e1]
          exact ⟨1, rfl⟩
        · obtain ⟨a, ha', hx⟩ := (mem_range_iff_edge hE.1 hv hpv x).1 hx
          exact ⟨E.edges ω j u + a, by omega, by rwa [hrb a ha']⟩

/-- A cut at a vertex, both parts with their exact ranges. -/
theorem range_parts (hE : OrderedWalkLaws E) {w : W j} (hw : E.available ω j w) {a : ℕ}
    (ha : a ≤ E.edges ω j w) :
    range (E.draw ω j w) = range (E.draw ω j (E.part j w 0 a)) ∪
      range (E.draw ω j (E.part j w a (E.edges ω j w))) := by
  have L := (hE.1 ω j w hw).2.2.1
  apply Subset.antisymm
  · rcases Nat.eq_zero_or_pos (E.edges ω j w) with hz | hp
    · rw [range_zero hE hw hz, singleton_subset_iff, ← (hE.1 ω j w hw).1]
      left
      exact ⟨0, (L 0 a (Nat.zero_le _) ha).2.2.1⟩
    · obtain ⟨t, hm, h0, h1, -, hr⟩ := (hE.2 ω j w hw).2 hp
      have r1 := hr 0 ⟨a, by omega⟩ (Fin.zero_le _)
      have r2 := hr ⟨a, by omega⟩ (Fin.last _) (Fin.le_last _)
      simp only [Fin.val_zero, Fin.val_last] at r1 r2
      rw [r1, r2, h0, h1]
      rintro _ ⟨s, rfl⟩
      rcases le_total s (t ⟨a, by omega⟩) with h | h
      · exact Or.inl ⟨s, ⟨s.2.1, h⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨h, s.2.2⟩, rfl⟩
  · exact union_subset (L 0 a (Nat.zero_le _) ha).2.2.2.2 (L a _ ha le_rfl).2.2.2.2

/-- A closed walk absorbs a walk which it meets, going along it and back. -/
theorem absorb (hE : Splicing E) {c v : W j} (hc : E.available ω j c) (hv : E.available ω j v)
    (hcl : E.draw ω j c 0 = E.draw ω j c 1)
    (h : (range (E.draw ω j c) ∩ range (E.draw ω j v)).Nonempty) :
    ∃ w : W j, E.available ω j w ∧ E.draw ω j w 0 = E.draw ω j w 1 ∧
      E.edges ω j w = E.edges ω j c + 2 * E.edges ω j v ∧
      range (E.draw ω j w) = range (E.draw ω j c) ∪ range (E.draw ω j v) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hE.2.2.1 ω j c v hc hv h
  have Lc := (hE.1.1 ω j c hc).2.2.1
  have Lv := (hE.1.1 ω j v hv).2.2.1
  obtain ⟨c1, n1, s1, f1, -⟩ := Lc 0 a (Nat.zero_le _) ha
  obtain ⟨c2, n2, s2, f2, -⟩ := Lc a _ ha le_rfl
  obtain ⟨v1, m1, t1, g1, -⟩ := Lv 0 b (Nat.zero_le _) hb
  obtain ⟨v2, m2, t2, g2, -⟩ := Lv b _ hb le_rfl
  obtain ⟨r1, k1, x1, y1, z1⟩ := (hE.1.1 ω j _ v1).2.2.2
  obtain ⟨r2, k2, x2, y2, z2⟩ := (hE.1.1 ω j _ v2).2.2.2
  -- c up to a, v forward from b and back, v backward from b and back, rest of c
  obtain ⟨p1, hp1, l1, i1, e1, q1⟩ := exists_concat hE c1 v2 (by rw [f1, t2, hab])
  obtain ⟨p2, hp2, l2, i2, e2, q2⟩ := exists_concat hE hp1 r2 (by rw [e1, x2])
  obtain ⟨p3, hp3, l3, i3, e3, q3⟩ := exists_concat hE hp2 r1 (by rw [e2, y2, x1, t2, g1])
  obtain ⟨p4, hp4, l4, i4, e4, q4⟩ := exists_concat hE hp3 v1 (by rw [e3, y1])
  obtain ⟨p5, hp5, l5, i5, e5, q5⟩ := exists_concat hE hp4 c2 (by rw [e4, g1, s2, hab])
  refine ⟨p5, hp5, ?_, ?_, ?_⟩
  · rw [i5, i4, i3, i2, i1, s1, e5, f2, (hE.1.1 ω j c hc).1, (hE.1.1 ω j c hc).2.1, hcl]
  · omega
  · rw [q5, q4, q3, q2, q1, z1, z2, range_parts hE.1 hc ha, range_parts hE.1 hv hb]
    ext x
    simp only [mem_union]
    tauto

/-- One walk and back. -/
theorem doubled (hE : Splicing E) {v : W j} (hv : E.available ω j v) :
    ∃ w : W j, E.available ω j w ∧ E.draw ω j w 0 = E.draw ω j w 1 ∧
      E.edges ω j w = 2 * E.edges ω j v ∧ range (E.draw ω j w) = range (E.draw ω j v) := by
  obtain ⟨r1, k1, x1, y1, z1⟩ := (hE.1.1 ω j _ hv).2.2.2
  obtain ⟨w, hw, l, i, e, q⟩ := exists_concat hE hv r1 x1.symm
  exact ⟨w, hw, by rw [i, e, y1], by omega, by rw [q, z1, union_self]⟩

/-- A closed walk through a finite chain of walks, each meeting an earlier one. -/
theorem closed_tour (hE : Splicing E) (n : ℕ) (v : ℕ → W j)
    (hv : ∀ i ≤ n, E.available ω j (v i))
    (h : ∀ i < n, ∃ k ≤ i,
      (range (E.draw ω j (v k)) ∩ range (E.draw ω j (v (i + 1)))).Nonempty) :
    ∃ w : W j, E.available ω j w ∧ E.draw ω j w 0 = E.draw ω j w 1 ∧
      E.edges ω j w = 2 * ∑ i ∈ Finset.range (n + 1), E.edges ω j (v i) ∧
      range (E.draw ω j w) = ⋃ i ∈ Finset.range (n + 1), range (E.draw ω j (v i)) := by
  induction n with
  | zero =>
    obtain ⟨w, h1, h2, h3, h4⟩ := doubled hE (hv 0 le_rfl)
    exact ⟨w, h1, h2, by simpa using h3, by simpa using h4⟩
  | succ n ih =>
    obtain ⟨c, h1, h2, h3, h4⟩ := ih (fun i hi => hv i (by omega)) (fun i hi => h i (by omega))
    obtain ⟨k, hk, x, hx, hx'⟩ := h n (by omega)
    obtain ⟨w, k1, k2, k3, k4⟩ := absorb hE h1 (hv (n + 1) le_rfl) h2
      ⟨x, by rw [h4]; exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) hx, hx'⟩
    refine ⟨w, k1, k2, ?_, ?_⟩
    · rw [k3, h3, Finset.sum_range_succ _ (n + 1)]; ring
    · rw [k4, h4]
      ext y
      simp only [mem_union, mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · rintro (⟨i, hi, hy⟩ | hy)
        · exact ⟨i, by omega, hy⟩
        · exact ⟨n + 1, by omega, hy⟩
      · rintro ⟨i, hi, hy⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl ⟨i, hi, hy⟩
        · exact Or.inr hy

end CriticalFK.P372
