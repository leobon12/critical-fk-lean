import CriticalFK.P546Within

/-! P546 (K39). A passage input and its restriction to sets which exhaust the window have the same limits: comparisons,
small circuits, shells, protected records. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P546
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W} {Q : Ω → ℕ → Set O} {ω : Ω}

theorem exists_between_compact {K V : Set O} (hK : IsCompact K) (hV : IsOpen V) (h : K ⊆ V) :
    ∃ L : Set O, IsCompact L ∧ K ⊆ interior L ∧ L ⊆ V :=
  have : LocallyCompactSpace O := O.2.locallyCompactSpace
  exists_compact_between hK hV h

theorem protected_tail (hQ : Exhausts Q) {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)} {K : Set O} {x y : O}
    (h : Protected E ω r w K x y) :
    ∃ N, Protected (within E Q) ω (fun n => r (n + N)) (fun n => w (n + N)) K x y := by
  obtain ⟨hr, hK, hx, hy, ha, h0, h1, hV⟩ := h
  obtain ⟨L, hL, hKL, -⟩ := exists_between_compact hK isOpen_univ (subset_univ K)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hV _ isOpen_interior hKL).and
    (hr.tendsto_atTop.eventually (hQ ω L hL)))
  have ht := tendsto_add_atTop_nat N
  exact ⟨N, fun a b hab => hr (Nat.add_lt_add_right hab N), hK, hx, hy,
    fun n => ⟨ha _, ((hN _ (Nat.le_add_left N n)).1.trans interior_subset).trans (hN _ (Nat.le_add_left N n)).2⟩,
    h0.comp ht, h1.comp ht, fun V hO hKV => ht.eventually (hV V hO hKV)⟩

theorem lowerAt_near {d : P02.Distance O} {c : ℝ≥0} (h : LowerAt E d c ω) : LowerAt (within E Q) d c ω :=
  fun r w K x y hp B hB => h r w K x y
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun n => (hp.2.2.2.2.1 n).1, hp.2.2.2.2.2⟩ B hB

theorem lowerAt_of_near (hQ : Exhausts Q) {d : P02.Distance O} {c : ℝ≥0} (h : LowerAt (within E Q) d c ω) :
    LowerAt E d c ω := by
  intro r w K x y hp B hB
  obtain ⟨N, hN⟩ := protected_tail hQ hp
  refine (h _ _ K x y hN B ((tendsto_add_atTop_nat N).eventually hB)).trans (le_of_eq ?_)
  exact Filter.liminf_nat_add (fun n => E.cost ω (r n) (w n)) N

theorem upperAt_of_near {d : P02.Distance O} {C : ℝ≥0} (h : UpperAt (within E Q) d C ω) : UpperAt E d C ω :=
  fun γ hγ hl p hp ε hε => (h γ hγ hl p hp ε hε).mono fun _ ⟨w, h1, h2, h3⟩ => ⟨w, h1.1, h2, h3⟩

/-- Ordered times from 0 to 1 cut the interval into blocks. -/
theorem mem_block {n : ℕ} {t : Fin (n + 1) → unitInterval} (h0 : t 0 = 0) (h1 : t (Fin.last n) = 1)
    (u : unitInterval) : ∃ i : Fin n, u ∈ Icc (t i.castSucc) (t i.succ) := by
  have hA : (Finset.univ.filter fun a => t a ≤ u).Nonempty := ⟨0, by simp [h0]⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ id hA
  have hau : t a ≤ u := (Finset.mem_filter.1 ha).2
  by_cases hl : a = Fin.last n
  · have hu : u = 1 := le_antisymm u.2.2 (by rw [← h1, ← hl]; exact hau)
    rcases n with - | n
    · exact absurd (h0.symm.trans h1) (by simp)
    · exact ⟨Fin.last n, by rw [hu]; exact unitInterval.le_one', by
        rw [Fin.succ_last, h1]; exact unitInterval.le_one'⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hl
    refine ⟨i, hau, ?_⟩
    by_contra hc
    exact absurd (hmax i.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 hc).le⟩))
      (not_le.2 (Fin.castSucc_lt_succ))

theorem upperAt_near (hQ : Exhausts Q) {d : P02.Distance O} {C : ℝ≥0} (h : UpperAt E d C ω) :
    UpperAt (within E Q) d C ω := by
  intro γ hγ hl p hp ε hε
  obtain ⟨hpo, r, hr, t, ht, t0, t1, hport, htube⟩ := hp
  have hK := isCompact_range γ.continuous
  obtain ⟨L, hL, hKL, -⟩ := exists_between_compact hK isOpen_univ (subset_univ _)
  obtain ⟨δ, hδ, hδL⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  have hball : ∀ u, Metric.closedBall (γ u) (min r δ) ⊆ interior L := fun u =>
    (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans
      ((Metric.closedBall_subset_cthickening (mem_range_self u) δ).trans hδL)
  have hsm : ∀ x : O, Metric.closedBall x (min r δ) ⊆ Metric.closedBall x r := fun x =>
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  filter_upwards [h γ hγ hl ⟨p.segments, fun i => p.port i ∩ interior L, fun i => p.tube i ∩ interior L⟩
    ⟨⟨fun i => (hpo.1 i).inter isOpen_interior, fun i => (hpo.2 i).inter isOpen_interior⟩, min r δ,
      lt_min hr hδ, t, ht, t0, t1, fun i => subset_inter ((hsm _).trans (hport i)) (hball _),
      fun i s hs => subset_inter ((hsm _).trans (htube i s hs)) (hball _)⟩ ε hε, hQ ω L hL] with j ⟨w, hw, hf, hc⟩ hj
  obtain ⟨u, hu, u0, u1, hup, hut⟩ := hf
  refine ⟨w, ⟨hw, ?_⟩, ⟨u, hu, u0, u1, fun i => (hup i).1, fun i s hs => (hut i s hs).1⟩, hc⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨i, hi⟩ := mem_block u0 u1 s
  exact hj (interior_subset (hut i s hi).2)

theorem circuits_of_near (h : SmallCircuitsAt (within E Q) ω) : SmallCircuitsAt E ω :=
  fun x V hV hx η hη => by
    obtain ⟨r, R, h1, h2, h3, h4⟩ := h x V hV hx η hη
    exact ⟨r, R, h1, h2, h3, h4.mono fun _ ⟨w, h5, h6⟩ => ⟨w, h5.1, h6⟩⟩

theorem circuits_near (hQ : Exhausts Q) (h : SmallCircuitsAt E ω) : SmallCircuitsAt (within E Q) ω := by
  intro x V hV hx η hη
  obtain ⟨L, hL, hxL, hLV⟩ := exists_between_compact isCompact_singleton hV (singleton_subset_iff.2 hx)
  obtain ⟨r, R, h1, h2, h3, h4⟩ := h x (interior L) isOpen_interior (hxL rfl) η hη
  refine ⟨r, R, h1, h2, h3, ?_⟩
  filter_upwards [h4, hQ ω L hL] with j ⟨w, h5, h6, h7, h8, h9⟩ hj
  exact ⟨w, ⟨h5, (h8.trans interior_subset).trans hj⟩, h6, h7, (h8.trans interior_subset).trans hLV, h9⟩

theorem isCompact_ball {c : ℂ} {r : ℝ} (h : Metric.closedBall c r ⊆ (O : Set ℂ)) :
    IsCompact (Subtype.val ⁻¹' Metric.closedBall c r : Set O) :=
  (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe_subtype])).2
    (isCompact_closedBall c r)

theorem winds_ball {g : S15.ShellGeometry} {s : S15.Shell} (hg : g.Valid) (hs : 0 < s.radius)
    {γ : C(unitInterval, O)} (h : Winds g s γ) :
    range γ ⊆ Subtype.val ⁻¹' Metric.closedBall s.center (g.enlargement * s.radius) := by
  rintro _ ⟨t, rfl⟩
  exact Metric.mem_closedBall.2 ((h.2.2.2.1 t).2.le.trans (mul_le_mul_of_nonneg_right hg.2.2.2.1.le hs.le))

theorem upperCover_near (hQ : Exhausts Q) {D : P02.Distance O} {g : S15.ShellGeometry} (hg : g.Valid) {K : Set O}
    {S : Finset S15.Shell} {r a K₀ ξ : ℝ} (h : UpperCover E ω D g K S r a K₀ ξ) :
    UpperCover (within E Q) ω D g K S r a K₀ ξ := by
  refine ⟨h.1, fun s hs => ⟨fun ε hε => ?_, (h.2 s hs).2⟩⟩
  obtain ⟨h0, -, hO⟩ := h.1.2 s hs
  filter_upwards [(h.2 s hs).1 ε hε, hQ ω _ (isCompact_ball hO)] with j ⟨w, h1, h2, h3, h4⟩ hj
  exact ⟨w, ⟨h1, (winds_ball hg h0 h3).trans hj⟩, h2, h3, h4⟩

theorem lowerCover_near {D : P02.Distance O} {g : S15.ShellGeometry} {K : Set O} {S : Finset S15.Shell}
    {r b k ξ : ℝ} (h : LowerCover E ω D g K S r b k ξ) : LowerCover (within E Q) ω D g K S r b k ξ :=
  ⟨h.1, fun s hs => ⟨fun ε hε => ((h.2 s hs).1 ε hε).mono fun _ hj w hw ht => hj w hw.1 ht, (h.2 s hs).2⟩⟩

theorem attainable_near (hQ : Exhausts Q) (h : ClosedAttainability E ω) : ClosedAttainability (within E Q) ω := by
  intro K x y t hK hx hy hb V hV hKV ε η hε hη
  obtain ⟨L, hL, hKL, hLV⟩ := exists_between_compact hK hV hKV
  have hb' : lowerProtectedBudget E ω K x y ≤ t := by
    refine le_trans (le_iInf fun r => le_iInf fun w => le_iInf fun hp => ?_) hb
    exact iInf_le_of_le r (iInf_le_of_le w (iInf_le_of_le
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun n => (hp.2.2.2.2.1 n).1, hp.2.2.2.2.2⟩ le_rfl))
  filter_upwards [h K x y t hK hx hy hb' _ isOpen_interior hKL ε η hε hη, hQ ω L hL] with j ⟨w, h1, h2, h3, h4, h5⟩ hj
  exact ⟨w, ⟨h1, (h4.trans interior_subset).trans hj⟩, h2, h3, (h4.trans interior_subset).trans hLV, h5⟩

theorem realizes_of_near {R : CertificateRecord O} (h : RealizesRecord (within E Q) ω R) : RealizesRecord E ω R :=
  fun n s hs h0 h1 V hV ε η hε hη => (h n s hs h0 h1 V hV ε η hε hη).mono
    fun _ ⟨w, k, a1, a2, a3, a4, a5, a6⟩ => ⟨w, k, a1.1, a2, a3, a4, a5, fun a b hab =>
      ⟨(a6 a b hab).1.1, (a6 a b hab).2⟩⟩

theorem certificate_near (hl : OrderedWalkLaws E) (hQ : Exhausts Q) {K : Set O} {x y : O} {t : ℝ≥0} :
    ProtectedCertificate (within E Q) ω K x y t ↔ ProtectedCertificate E ω K x y t := by
  refine ⟨fun ⟨R, h1, h2⟩ => ⟨R, h1, realizes_of_near h2⟩, fun ⟨R, h1, h2⟩ => ⟨R, h1, ?_⟩⟩
  intro n s hs h0 h1' V hV ε η hε hη
  obtain ⟨L, hL, hKL, -⟩ := exists_between_compact h1.1 isOpen_univ (subset_univ K)
  have hsub : ∀ a b, a ≤ b → R.subrange a b ⊆ K := fun a b hab => by
    have h3 := h1.2.2.2.2.2.2.2.2 0 a b a.2.1 hab
    have h4 := h1.2.2.2.2.2.2.2.2 0 b 1 b.2.1 b.2.2
    exact (subset_union_right.trans h3.symm.subset).trans
      ((subset_union_left.trans h4.symm.subset).trans h1.2.2.2.2.2.2.1)
  filter_upwards [h2 n s hs h0 h1' (fun a b => V a b ∩ interior L) (fun a b hab =>
    ⟨(hV a b hab).1.inter isOpen_interior, subset_inter (hV a b hab).2 ((hsub _ _ (hs hab)).trans hKL)⟩) ε η hε hη,
    hQ ω L hL] with j ⟨w, k, a1, a2, a3, a4, a5, a6⟩ hj
  have hin : ∀ a b, a ≤ b → range (E.draw ω j (E.part j w (k a) (k b))) ⊆ Q ω j := fun a b hab =>
    (((a6 a b hab).2.1.trans inter_subset_right).trans interior_subset).trans hj
  refine ⟨w, k, ⟨a1, ?_⟩, a2, a3, a4, a5, fun a b hab => ⟨⟨(a6 a b hab).1, hin a b hab⟩,
    (a6 a b hab).2.1.trans inter_subset_left, (a6 a b hab).2.2⟩⟩
  have hall := hin 0 (Fin.last n) (Fin.zero_le _)
  rw [a3, a4] at hall
  obtain ⟨v0, -, hp, -⟩ := hl.1 ω j w a1
  refine range_subset hl a1 (hall ⟨0, ?_⟩) fun a ha => ?_
  · rw [(hp 0 _ (Nat.zero_le _) le_rfl).2.2.1, v0]
  · obtain ⟨t, -, t0, t1, -, hr⟩ := (hl.2 ω j w a1).2 (by omega)
    have e1 := hr ⟨a, by omega⟩ ⟨a + 1, by omega⟩ (Fin.mk_le_mk.2 (Nat.le_succ a))
    have e2 := hr 0 (Fin.last _) (Fin.zero_le _)
    simp only [Fin.val_last, Fin.val_zero, t0, t1] at e1 e2
    rw [e2] at hall
    rw [e1]
    exact (image_mono (Icc_subset_Icc unitInterval.nonneg' unitInterval.le_one')).trans hall

theorem F_U_near (hl : OrderedWalkLaws E) (hQ : Exhausts Q) (U : Set O) (x y : O) :
    F_U (within E Q) ω U x y = F_U E ω U x y := by
  simp only [F_U, CertificateBudget, certificate_near hl hQ]

theorem absence_near {D : P02.Distance O} {g : S15.ShellGeometry} {K : Set O} {S : Finset S15.Shell}
    {r d δ a b ξ : ℝ} {c₁ : ℝ≥0} (h : AbsenceCover E ω D g K S r d δ a b ξ c₁) :
    AbsenceCover (within E Q) ω D g K S r d δ a b ξ c₁ := by
  refine ⟨h.1, fun s hs => ⟨(h.2 s hs).1, (h.2 s hs).2.1, fun hR => (h.2 s hs).2.2 ?_⟩⟩
  obtain ⟨R, x, y, t, h1, h2, h3, ⟨C, h4, h5⟩, h6⟩ := hR
  exact ⟨R, x, y, t, h1, h2, h3, ⟨C, h4, realizes_of_near h5⟩, h6⟩

end CriticalFK.P546
