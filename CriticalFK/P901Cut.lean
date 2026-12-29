import CriticalFK.P901Edge

/-! P901: a simple closed curve in the union of the primal edges, extended with period one,
is cut at its vertex times into finitely many whole directed edges. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P901
open I01 P502

variable {k : ℕ} (c : ST1.F (ST4.size k))

theorem dart_same {d d' : DartCode} (h : (dartOf k d).1 = (dartOf k d').1) :
    dartOf k d = dartOf k d' ∨ dartOf k d = dartOf k (flipCode d') := by
  obtain ⟨e, b⟩ := d
  obtain ⟨e', b'⟩ := d'
  change (dartOf k (e, b)).1 = (dartOf k (e', b')).1 at h
  cases b <;> cases b' <;> simp_all [dartOf, flipCode]

theorem liftEdge_congr {d d' : DartCode} (h : dartOf k d = dartOf k d') (t : ℝ) :
    liftEdge c d t = liftEdge c d' t := by
  simp only [liftEdge, h]

theorem edge_same {d d' : DartCode} (h : (dartOf k d).1 = (dartOf k d').1) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : ∃ s' ∈ Icc (0:ℝ) 1, liftEdge c d s = liftEdge c d' s' := by
  rcases dart_same h with h | h
  · exact ⟨s, hs, liftEdge_congr c h s⟩
  · exact ⟨1-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by
      rw [liftEdge_congr c h, P897.liftEdge_flip]⟩

theorem vertex_finite : (range (liftVertex c)).Finite :=
  (Set.finite_range (ST1.vertexPoint (ST1.representative c).1.val)).subset (by
    rintro _ ⟨d, rfl⟩
    exact ⟨_, rfl⟩)

variable {c} {g : ℝ → ST1.FlagSphere (ST1.representative c).1.val}

theorem ends {d : DartCode} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : liftEdge c d s ∈ range (liftVertex c)) : s = 0 ∨ s = 1 := by
  obtain ⟨d', h⟩ := h
  exact edge_vertex c hs.1 hs.2 h.symm

theorem inner {d : DartCode} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : liftEdge c d s ∉ range (liftVertex c)) : s ∈ Ioo (0:ℝ) 1 := by
  refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
  · rintro rfl
    exact h ⟨d, (liftEdge_zero c d).symm⟩
  · rintro rfl
    exact h ⟨flipCode d, (liftEdge_one c d).symm⟩

/-- Away from the vertices a connected piece of the curve stays on one edge. -/
theorem stay (hg : Continuous g)
    (hG : ∀ t, ∃ d : DartCode, d.1 < k+1 ∧ ∃ s ∈ Icc (0:ℝ) 1, g t = liftEdge c d s)
    {S : Set ℝ} (hS : IsPreconnected S) {m : ℝ} (hm : m ∈ S)
    (hv : ∀ t ∈ S, g t ∉ range (liftVertex c)) :
    ∃ d : DartCode, d.1 < k+1 ∧ ∀ t ∈ S, ∃ s ∈ Ioo (0:ℝ) 1, g t = liftEdge c d s := by
  have := P70.flagSphere_t2 (ST1.representative c).1.val
  obtain ⟨d, hd, s0, hs0, hgm⟩ := hG m
  refine ⟨d, hd, ?_⟩
  let A : DartCode → Set (ST1.FlagSphere (ST1.representative c).1.val) :=
    fun d => liftEdge c d '' Icc 0 1
  have hA : ∀ d, IsClosed (A d) := fun d =>
    (isCompact_Icc.image (liftEdge_continuous c d)).isClosed
  let I : Set DartCode := {d' | d'.1 < k+1 ∧ (dartOf k d').1 ≠ (dartOf k d).1}
  have hI : I.Finite := ((Set.finite_Iio (k+1)).prod (Set.finite_univ (α := Bool))).subset
    fun d' h => ⟨h.1, mem_univ _⟩
  have hB : IsClosed (⋃ d' ∈ I, A d') := hI.isClosed_biUnion fun d' _ => hA d'
  have hcov : g '' S ⊆ A d ∪ ⋃ d' ∈ I, A d' := by
    rintro _ ⟨t, -, rfl⟩
    obtain ⟨d', hd', s, hs, h⟩ := hG t
    by_cases he : (dartOf k d').1 = (dartOf k d).1
    · obtain ⟨s', hs', h'⟩ := edge_same c he hs
      exact .inl ⟨s', hs', by rw [h, h']⟩
    · exact .inr (mem_iUnion₂.2 ⟨d', ⟨hd', he⟩, s, hs, h.symm⟩)
  have hsep : ¬ (g '' S ∩ ⋃ d' ∈ I, A d').Nonempty := by
    intro hne
    obtain ⟨_, ⟨t, ht, rfl⟩, ⟨s, hs, h1⟩, h2⟩ := isPreconnected_closed_iff.1
      (hS.image g hg.continuousOn) _ _ (hA d) hB hcov
      ⟨g m, ⟨m, hm, rfl⟩, s0, hs0, hgm.symm⟩ hne
    obtain ⟨d', hd', s', hs', h2⟩ := mem_iUnion₂.1 h2
    have hin := inner hs (h1 ▸ hv t ht)
    exact hd'.2 (edge_common c hin.1 hin.2 hs'.1 hs'.2 (h1.trans h2.symm)).symm
  intro t ht
  rcases hcov ⟨t, ht, rfl⟩ with ⟨s, hs, h⟩ | h
  · exact ⟨s, inner hs (h ▸ hv t ht), h.symm⟩
  · exact absurd ⟨g t, ⟨t, ht, rfl⟩, h⟩ hsep

/-- On `[a,b]` the curve runs once through the directed edge `d`. -/
structure Runs (g : ℝ → ST1.FlagSphere (ST1.representative c).1.val) (d : DartCode)
    (a b : ℝ) : Prop where
  bound : d.1 < k+1
  zero : liftEdge c d 0 = g a
  one : liftEdge c d 1 = g b
  inside : ∀ s ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo a b, liftEdge c d s = g r
  covers : ∀ r ∈ Icc a b, ∃ s ∈ Icc (0:ℝ) 1, g r = liftEdge c d s

theorem piece (hg : Continuous g)
    (hG : ∀ t, ∃ d : DartCode, d.1 < k+1 ∧ ∃ s ∈ Icc (0:ℝ) 1, g t = liftEdge c d s)
    {a b : ℝ} (hab : a < b) (hi : InjOn g (Ioo a b))
    (ha : g a ∈ range (liftVertex c)) (hb : g b ∈ range (liftVertex c))
    (hv : ∀ t ∈ Ioo a b, g t ∉ range (liftVertex c)) : ∃ d, Runs g d a b := by
  have := P70.flagSphere_t2 (ST1.representative c).1.val
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab
  obtain ⟨d, hd, hS⟩ := stay hg hG isPreconnected_Ioo hm hv
  obtain ⟨h1, h2⟩ := pass hg (liftEdge_continuous c d) hab hi hS
    (fun s hs s' hs' h => edge_inj c hs.1 hs.2 hs'.1 hs'.2 h)
    (fun s hs h => ends hs (h ▸ ha)) (fun s hs h => ends hs (h ▸ hb))
  have flip : ∀ s ∈ Ioo (0:ℝ) 1, 1 - s ∈ Ioo (0:ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have cov : ∀ d', liftEdge c d' 0 = g a → liftEdge c d' 1 = g b →
      (∀ t ∈ Ioo a b, ∃ s ∈ Ioo (0:ℝ) 1, g t = liftEdge c d' s) →
      ∀ r ∈ Icc a b, ∃ s ∈ Icc (0:ℝ) 1, g r = liftEdge c d' s := by
    intro d' h0 h1 h r hr
    rcases hr.1.eq_or_lt with rfl | h2
    · exact ⟨0, by simp, h0.symm⟩
    rcases hr.2.eq_or_lt with rfl | h3
    · exact ⟨1, by simp, h1.symm⟩
    obtain ⟨s, hs, h⟩ := h r ⟨h2, h3⟩
    exact ⟨s, Ioo_subset_Icc_self hs, h⟩
  rcases h1 with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact ⟨d, hd, h0, h1, h2, cov d h0 h1 hS⟩
  · have e0 : liftEdge c (flipCode d) 0 = g a := by rw [P897.liftEdge_flip, sub_zero, h1]
    have e1 : liftEdge c (flipCode d) 1 = g b := by rw [P897.liftEdge_flip, sub_self, h0]
    refine ⟨flipCode d, hd, e0, e1, fun s hs => ?_, cov _ e0 e1 fun t ht => ?_⟩
    · rw [P897.liftEdge_flip]
      exact h2 _ (flip s hs)
    · obtain ⟨s, hs, h⟩ := hS t ht
      exact ⟨1-s, flip s hs, by rw [P897.liftEdge_flip, sub_sub_cancel, h]⟩

theorem vertex_time (hg : Continuous g) (h01 : g 0 = g 1) (hi : InjOn g (Ico 0 1))
    (hG : ∀ t, ∃ d : DartCode, d.1 < k+1 ∧ ∃ s ∈ Icc (0:ℝ) 1, g t = liftEdge c d s) :
    ∃ t, g t ∈ range (liftVertex c) := by
  have := P70.flagSphere_t2 (ST1.representative c).1.val
  by_contra! hv
  obtain ⟨d, -, hS⟩ := stay hg hG (S := Icc (0:ℝ) 1) isPreconnected_Icc (m := 0) (by simp)
    fun t _ => hv t
  exact no_loop hg (liftEdge_continuous c d) h01 hi hS
    fun s hs s' hs' h => edge_inj c hs.1 hs.2 hs'.1 hs'.2 h

/-- The cyclic list of edges, read from a vertex time. -/
theorem cut (hg : Continuous g) (hper : ∀ t, g (t+1) = g t)
    (hi : ∀ a, InjOn g (Ico a (a+1)))
    (hG : ∀ t, ∃ d : DartCode, d.1 < k+1 ∧ ∃ s ∈ Icc (0:ℝ) 1, g t = liftEdge c d s) :
    ∃ (N : ℕ) (D : ℕ → DartCode) (t : ℕ → ℝ), 0 < N ∧ t N = t 0 + 1 ∧
      (∀ i j, i < j → j ≤ N → t i < t j) ∧ ∀ i < N, Runs g (D i) (t i) (t (i+1)) := by
  obtain ⟨t0, ht0⟩ := vertex_time hg (by simpa using (hper 0).symm) (by simpa using hi 0) hG
  have hfin : {t | t ∈ Icc t0 (t0+1) ∧ g t ∈ range (liftVertex c)}.Finite := by
    have h1 : {t | t ∈ Ico t0 (t0+1) ∧ g t ∈ range (liftVertex c)}.Finite :=
      Set.Finite.of_finite_image ((vertex_finite c).subset (by
        rintro _ ⟨t, ht, rfl⟩; exact ht.2)) ((hi t0).mono fun t ht => ht.1)
    refine (h1.insert (t0+1)).subset fun t ht => ?_
    rcases ht.1.2.eq_or_lt with h | h
    · exact .inl h
    · exact .inr ⟨⟨ht.1.1, h⟩, ht.2⟩
  let T := hfin.toFinset
  have hT : ∀ t, t ∈ T ↔ t ∈ Icc t0 (t0+1) ∧ g t ∈ range (liftVertex c) := fun t => by
    simp [T]
  have m0 : t0 ∈ T := (hT _).2 ⟨by simp, ht0⟩
  have m1 : t0+1 ∈ T := (hT _).2 ⟨by simp, by rwa [hper]⟩
  have hcard : 1 < T.card := Finset.one_lt_card.2 ⟨t0, m0, t0+1, m1, by linarith⟩
  obtain ⟨N, hN⟩ : ∃ N, T.card = N+1 := ⟨T.card-1, by omega⟩
  let e := T.orderEmbOfFin hN
  have he : ∀ i, e i ∈ T := fun i => T.orderEmbOfFin_mem hN i
  have hsurj : ∀ t ∈ T, ∃ i, e i = t := fun t ht => by
    have : t ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact ht
    exact this
  let t : ℕ → ℝ := fun i => if h : i < N+1 then e ⟨i, h⟩ else 0
  have ht : ∀ i (h : i < N+1), t i = e ⟨i, h⟩ := fun i h => dite_eq_left h
  have hmono : ∀ i j, i < j → j ≤ N → t i < t j := fun i j hij hj => by
    rw [ht i (by omega), ht j (by omega)]
    exact e.strictMono hij
  have h0 : t 0 = t0 := by
    obtain ⟨j, hj⟩ := hsurj t0 m0
    rw [ht 0 (by omega)]
    exact le_antisymm ((e.monotone (Fin.zero_le j)).trans_eq hj) ((hT _).1 (he _)).1.1
  have h1 : t N = t0+1 := by
    obtain ⟨j, hj⟩ := hsurj _ m1
    rw [ht N (by omega)]
    exact le_antisymm ((hT _).1 (he _)).1.2 (hj.symm.trans_le (e.monotone (Fin.le_last j)))
  have hmem : ∀ i, i < N+1 → t i ∈ T := fun i h => by
    rw [ht i h]
    exact he _
  have hp : ∀ i < N, ∃ d, Runs g d (t i) (t (i+1)) := by
    intro i hiN
    have ha := (hT _).1 (hmem i (by omega))
    have hb := (hT _).1 (hmem (i+1) (by omega))
    have hsub : Ioo (t i) (t (i+1)) ⊆ Ico t0 (t0+1) := fun r hr =>
      ⟨ha.1.1.trans hr.1.le, hr.2.trans_le hb.1.2⟩
    refine piece hg hG (hmono i (i+1) (by omega) hiN) ((hi t0).mono hsub)
      ha.2 hb.2 fun r hr hrv => ?_
    obtain ⟨j, hj⟩ := hsurj r ((hT r).2
      ⟨⟨ha.1.1.trans hr.1.le, hr.2.le.trans hb.1.2⟩, hrv⟩)
    rw [ht i (by omega), ht (i+1) (by omega), ← hj] at hr
    have l1 := e.lt_iff_lt.1 hr.1
    have l2 := e.lt_iff_lt.1 hr.2
    simp only [Fin.lt_def] at l1 l2
    omega
  choose! D hD using hp
  exact ⟨N, D, t, by omega, by rw [h0, h1], hmono, hD⟩

#print axioms cut
end CriticalFK.P901
