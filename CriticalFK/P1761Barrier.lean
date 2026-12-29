import CriticalFK.P1587Barrier

/-! P1761: topology for `CoresAreSides`. If the loops `T j` of a barrier (`P1587.Barrier`) between the cells `W j` and the outsides
`O j` have the limit L along an ultrafilter, and cells and outsides together come near every point, then the limit K of the cells is
a closed side of L. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P1761
open I01 ST3 P1587

variable {K : Set ST3.Sphere} {W O : ℕ → Set ST3.Sphere} {T : ℕ → Loop}

/-- **The separating loops do not shrink.** -/
theorem barrier_big (H : Barrier K W O T) {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) (hK : ¬K.Subsingleton) :
    ¬∀ ε > 0, ∀ᶠ j in (V : Filter ℕ), (T j).diameter ≤ ε := by
  intro hsmall
  have hev : ∀ {P : ℕ → Prop}, (∀ᶠ j in atTop, P j) → ∀ᶠ j in (V : Filter ℕ), P j := fun h => h.filter_mono hV
  choose t ht using fun j => (range_nonempty (Quot.out (T j) : ParametrizedLoop) : (T j).trace.Nonempty)
  obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds (V.map t) (by simp)
  have hc' : Tendsto t V (𝓝 c) := hc
  obtain ⟨p, hpc, hp⟩ : ∃ p, p ≠ c ∧ ∀ ε > 0, ∀ᶠ j in atTop, ∃ o ∈ O j, dist o p < ε := by
    obtain ⟨p, q, hpq, h⟩ := H.two
    by_cases hp : p = c
    · exact ⟨q, fun hq => hpq (hp.trans hq.symm), fun ε hε => (h ε hε).mono fun _ h => h.2⟩
    · exact ⟨p, hp, fun ε hε => (h ε hε).mono fun _ h => h.1⟩
  obtain ⟨w, hw, hwc⟩ : ∃ w ∈ K, w ≠ c := by
    by_contra h
    push Not at h
    exact hK fun a ha b hb => (h a ha).trans (h b hb).symm
  have hU : ({p, w} : Set ST3.Sphere)ᶜ ∈ 𝓝 c :=
    (Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp [hpc.symm, hwc.symm])
  obtain ⟨N, hN1, hN2, hN3, hN4⟩ := P1436.exists_coconnected c hU
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 hN3
  have hn : ∀ q ∈ ({p, w} : Set ST3.Sphere), Nᶜ ∈ 𝓝 q := fun q hq => hN2.isOpen_compl.mem_nhds fun h => hN1 h hq
  obtain ⟨j, ⟨h1, h2, h3⟩, h4, h5⟩ := ((hev ((H.near (δ/3) (by positivity)).and ((meets (H.fill w hw) (hn w (by simp))).and
    (meets hp (hn p (by simp)))))).and ((hsmall (δ/3) (by positivity)).and
      (hc'.eventually (ball_mem_nhds c (show 0 < δ/3 by positivity))))).exists
  obtain ⟨y, hy, q, hq, hyq⟩ := h1 _ hN4 h2 h3
  have h6 : dist q (t j) ≤ (T j).diameter :=
    Metric.dist_le_diam_of_mem (isCompact_range (Quot.out (T j) : ParametrizedLoop).continuous).isBounded hq (ht j)
  refine hy (hδN ?_)
  rw [mem_ball]
  linarith [dist_triangle4 y q (t j) c]

/-- A connected open set which meets the closed set K and leaves it meets the edge of K. -/
theorem meets_edge {D K : Set ST3.Sphere} (hD : IsPreconnected D) (hK : IsClosed K) (h1 : (D ∩ K).Nonempty) (h2 : ¬D ⊆ K) :
    ∃ y ∈ D, y ∈ K ∧ y ∈ closure Kᶜ := by
  by_contra hno
  push Not at hno
  have hsub : D ⊆ interior K ∪ Kᶜ := fun y hy => by
    by_cases hyK : y ∈ K
    · left
      have := hno y hy hyK
      rwa [closure_compl, notMem_compl_iff] at this
    · exact .inr hyK
  obtain ⟨a, ha, haK⟩ := h1
  obtain ⟨b, hb, hbK⟩ := not_subset.1 h2
  obtain ⟨c, -, hc1, hc2⟩ := hD _ _ isOpen_interior hK.isOpen_compl hsub
    ⟨a, ha, (hsub ha).resolve_right fun h => h haK⟩ ⟨b, hb, hbK⟩
  exact hc2 (interior_subset hc1)

/-- **The limit of the cells is a closed side of the limit loop.** -/
theorem barrier_side (H : Barrier K W O T) {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) {L : Loop} (hs : L.IsSimple)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) (hL : Tendsto T V (𝓝 L)) (hKc : IsClosed K) (hfat : ¬K ⊆ L.trace)
    (hup : ∀ y ∉ K, ∃ ε > 0, ∀ᶠ j in atTop, ∀ w ∈ W j, ε ≤ dist w y)
    (hcov : ∀ y, ∀ ε > 0, ∀ᶠ j in atTop, ∃ o ∈ W j ∪ O j, dist o y < ε) : ∃ b, K = closure (S08.sideDomain L b) := by
  have hev : ∀ {P : ℕ → Prop}, (∀ᶠ j in atTop, P j) → ∀ᶠ j in (V : Filter ℕ), P j := fun h => h.filter_mono hV
  have hgood : ∀ᶠ j in (V : Filter ℕ), (T j).IsSimple ∧ (OnePoint.infty : ST3.Sphere) ∉ (T j).trace :=
    (hev H.simple).and (hL.eventually (P191.trace_open_plane.mem_nhds hi))
  have hLT := P495.sideDomains_twoSides hs hi
  -- the cells lie on one side
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ j in (V : Filter ℕ), W j ⊆ S08.sideDomain (T j) b := by
    have h1 : ∀ᶠ j in (V : Filter ℕ), W j ⊆ S08.sideDomain (T j) false ∨ W j ⊆ S08.sideDomain (T j) true := by
      filter_upwards [hgood, hev H.conn, hev H.off] with j ⟨g1, g2⟩ g3 g4
      have hT := P495.sideDomains_twoSides g1 g2
      exact g3.subset_or_subset hT.openA hT.openB hT.disj fun a ha => by
        rw [hT.union]; exact fun h => disjoint_left.1 g4 h ha
    rcases Ultrafilter.eventually_or.1 h1 with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hdisj : ∀ {L : Loop}, L.IsSimple → (OnePoint.infty : ST3.Sphere) ∉ L.trace → ∀ b, Disjoint (S08.sideDomain L b) (S08.sideDomain L !b) :=
    fun h1 h2 b => by
      cases b
      · exact (P495.sideDomains_twoSides h1 h2).disj
      · exact (P495.sideDomains_twoSides h1 h2).disj.symm
  have hall : ∀ y, y ∈ S08.sideDomain L b ∨ y ∈ S08.sideDomain L (!b) ∨ y ∈ L.trace := fun y => by
    by_cases hy : y ∈ L.trace
    · exact .inr (.inr hy)
    · have : y ∈ S08.sideDomain L false ∪ S08.sideDomain L true := by rw [hLT.union]; exact hy
      cases b
      · exact this.elim .inl fun h => .inr (.inl h)
      · exact this.elim (fun h => .inr (.inl h)) .inl
  have h1 : K ⊆ closure (S08.sideDomain L b) := by
    intro y hy
    rw [P495.sideDomain_closure hs hi]
    rcases hall y with h | h | h
    · exact .inl h
    · exfalso
      obtain ⟨ε, hε, h3⟩ := mark_side hs hi (hev H.simple) hL h
      obtain ⟨j, ⟨h4, h5⟩, ⟨g1, g2⟩, w, hw, hd⟩ := ((h3.and hb).and (hgood.and (hev (H.fill y hy ε hε)))).exists
      exact disjoint_left.1 (hdisj g1 g2 b) (h5 hw) (h4 w hd)
    · exact .inr h
  refine ⟨b, h1.antisymm (closure_minimal ?_ hKc)⟩
  have hDK : (S08.sideDomain L b ∩ K).Nonempty := by
    obtain ⟨y, hy, hyT⟩ := not_subset.1 hfat
    have := h1 hy
    rw [P495.sideDomain_closure hs hi] at this
    exact ⟨y, this.resolve_right hyT, hy⟩
  have hDc : IsPreconnected (S08.sideDomain L b) := by
    cases b
    · exact hLT.connA.isPreconnected
    · exact hLT.connB.isPreconnected
  by_contra hno
  obtain ⟨y, hyD, hyK, hyc⟩ := meets_edge hDc hKc hDK hno
  have hyL : y ∉ L.trace := fun h => by
    have : y ∈ S08.sideDomain L false ∪ S08.sideDomain L true := by cases b <;> [exact .inl hyD; exact .inr hyD]
    rw [hLT.union] at this
    exact this h
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((P611.trace_closed L).isOpen_compl.mem_nhds hyL)
  have h2 := hL.eventually ((P170.isOpen_miss (isCompact_closedBall y ρ)).mem_nhds
    (show Disjoint L.trace (closedBall y ρ) from disjoint_left.2 fun a ha hb' => hball hb' ha))
  obtain ⟨S, hS1, hS2, hS3⟩ := small_connected y (half_pos hρ)
  obtain ⟨y', hy', hyK'⟩ := mem_closure_iff.1 hyc _ isOpen_interior (mem_interior_iff_mem_nhds.2 hS3)
  obtain ⟨ε, hε, hfar⟩ := hup y' hyK'
  obtain ⟨ε', hε', hsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy')
  obtain ⟨j, h3, ⟨h4, o, ho, hod⟩, h5, h6⟩ := (h2.and (hev ((hfar.and (hcov y' (min ε ε') (lt_min hε hε'))).and
    ((meets (H.fill y hyK) hS3).and (H.near (ρ/2) (half_pos hρ)))))).exists
  have hoO : o ∈ O j := ho.resolve_left fun h => absurd (h4 o h) (not_le.2 (hod.trans_le (min_le_left _ _)))
  obtain ⟨u, hu, q, hq, huq⟩ := h6 S hS2 h5 ⟨o, hsub (hod.trans_le (min_le_right _ _)), hoO⟩
  have := hS1 hu
  rw [mem_ball] at this
  refine disjoint_left.1 h3 hq (mem_closedBall.2 ?_)
  linarith [dist_triangle q u y, dist_comm u q]

/-- Points outside of the limit are far from the late cells. -/
theorem far_of_upper (hK : spatialUpperLimit W ⊆ K) {y : ST3.Sphere} (hy : y ∉ K) :
    ∃ ε > 0, ∀ᶠ j in atTop, ∀ w ∈ W j, ε ≤ dist w y := by
  obtain ⟨k, hk⟩ : ∃ k, y ∉ closure (⋃ j ≥ k, W j) := by
    by_contra h
    push Not at h
    exact hy (hK (mem_iInter.2 h))
  rw [Metric.mem_closure_iff] at hk
  push Not at hk
  obtain ⟨ε, hε, hk⟩ := hk
  refine ⟨ε, hε, (eventually_ge_atTop k).mono fun j hj w hw => ?_⟩
  rw [dist_comm]
  exact hk w (mem_iUnion₂.2 ⟨j, hj, hw⟩)

/-- The late cells lie in every open set around the limit. -/
theorem inside_open (hK : spatialUpperLimit W ⊆ K) {G : Set ST3.Sphere} (hG : IsOpen G) (hKG : K ⊆ G) :
    ∀ᶠ j in atTop, W j ⊆ G := by
  choose! ε hε h using fun y (hy : y ∉ K) => far_of_upper hK hy
  obtain ⟨s, hs, hcov⟩ := hG.isClosed_compl.isCompact.elim_nhds_subcover (fun y => ball y (ε y))
    fun y hy => ball_mem_nhds y (hε y fun h' => hy (hKG h'))
  have h1 : ∀ᶠ j in atTop, ∀ y ∈ s, ∀ w ∈ W j, ε y ≤ dist w y :=
    (eventually_all_finset s).2 fun y hy => h y fun h' => hs y hy (hKG h')
  filter_upwards [h1] with j hj w hw
  by_contra hwG
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hcov hwG)
  exact absurd (hj y hy w hw) (not_le.2 hwy)

end CriticalFK.P1761
#print axioms CriticalFK.P1761.barrier_side
#print axioms CriticalFK.P1761.barrier_big
#print axioms CriticalFK.P1761.inside_open
