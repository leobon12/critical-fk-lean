import CriticalFK.P1824Exact

/-! P1824: the limit of the uncovered flags at one sample is what the late nodes outside of the block leave. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1824
open I01 S08 P1153 P1159 P1374 P1484
open P1822 (Node limitCell)
open P591 (uncovered)
open ST1 (flagInclusion representative triangleCorner)

/-- A limit along an ultrafilter lies in the upper limit. -/
theorem limit_point {A : ℕ → Set ST1.Sphere} {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {w : ℕ → ST1.Sphere}
    (hw : ∀ᶠ N in (V : Filter ℕ), w N ∈ A (J N)) : ∃ u ∈ spatialUpperLimit A, Tendsto w V (𝓝 u) := by
  obtain ⟨u, -, hu⟩ := isCompact_univ.ultrafilter_le_nhds (V.map w) (by simp)
  refine ⟨u, mem_iInter.2 fun k => ?_, hu⟩
  refine mem_closure_of_tendsto (b := (V : Filter ℕ)) hu ?_
  filter_upwards [hw, hJ.eventually_ge_atTop k] with N h1 h2
  exact mem_iUnion₂.2 ⟨J N, h2, h1⟩

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

theorem cell_point (H : P1587.Fine x.primary ω) (e : S12.Address) :
    ∀ᶠ j in atTop, (finitePrimaryCell x.primary ω j e).Nonempty := by
  filter_upwards [H.full e] with j ⟨d, hd, _⟩
  obtain ⟨y, hy⟩ := cell_nonempty d.disk
  refine ⟨x.primary.placement ω j y, ?_⟩
  unfold finitePrimaryCell
  rw [hd]
  exact mem_image_of_mem _ hy

/-- **Limits of uncovered flags are limits of late nodes outside.** -/
theorem limit_sub (S : Sample x ω) (hq : P1160.Quiet (x.primary.limit ω) m) (hR : Real x c (ω, m)) (b : Fin c.blocks)
    (hC : ∀ᶠ j in atTop, Covers c (x.primary.finite j ω) (x.primary.scale j) m)
    (hset : ∀ l, Settles fun j => OutAt c b (x.primary.scale j) l (x.primary.finite j ω, m)) (n : ℕ) :
    (spatialUpperLimit fun j => x.primary.placement ω j '' uncovered c b (x.primary.finite j ω) (x.primary.scale j) m) ⊆
      closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit ω).tree e ∧ LateOut x c b e (ω, m)}, limitCell x ω e) := by
  intro z hz
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : ∀ N : ℕ, ∃ j ≥ N, ∃ y ∈ x.primary.placement ω j '' uncovered c b (x.primary.finite j ω) (x.primary.scale j) m,
      dist z y < 1 / ((N : ℝ) + 1) := fun N => by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz N) _ (Nat.one_div_pos_of_nat (n := N))
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨j, hj, y, hy, hd⟩
  choose J hJ y hy hd using h1
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hJ' : Tendsto J V atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hV
  have h2 : ∀ᶠ N in (V : Filter ℕ), ∃ i ∈ Iio (mosaicRequests c.key.requests).length, i ∉ c.groups.getD b.val [] ∧
      ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ Solid r ∧ ∃ u ∈ x.primary.placement ω (J N) ''
        (readMosaicPiece (x.primary.finite (J N) ω) (x.primary.scale (J N)) (mosaicRequests c.key.requests) m i r).cell,
          dist (y N) u < ε / 4 := by
    filter_upwards [hJ'.eventually hC, hJ'.eventually (S.fine.flags (ε / 4) (by positivity))] with N g1 g2
    obtain ⟨q, hq', hqy⟩ := hy N
    obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.1 hq'
    obtain ⟨i, hi, r, hr, hs, k, hk⟩ := uncovered_corner g1 ht
    obtain ⟨p, rfl⟩ := hqt
    exact ⟨i, (List.getElem?_eq_some_iff.1 hr).1, hi, r, hr, hs, _, mem_image_of_mem _ hk, by rw [← hqy]; exact g2 _ _ _⟩
  obtain ⟨i, -, h3⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Iio _)).1 h2
  obtain ⟨N₀, hi, r, hr, hs, -⟩ := h3.exists
  have h4 : ∀ N, ∃ u, (∃ u ∈ x.primary.placement ω (J N) ''
        (readMosaicPiece (x.primary.finite (J N) ω) (x.primary.scale (J N)) (mosaicRequests c.key.requests) m i r).cell,
          dist (y N) u < ε / 4) → u ∈ x.primary.placement ω (J N) ''
        (readMosaicPiece (x.primary.finite (J N) ω) (x.primary.scale (J N)) (mosaicRequests c.key.requests) m i r).cell ∧
          dist (y N) u < ε / 4 := fun N => by
    by_cases h : ∃ u ∈ x.primary.placement ω (J N) ''
        (readMosaicPiece (x.primary.finite (J N) ω) (x.primary.scale (J N)) (mosaicRequests c.key.requests) m i r).cell,
          dist (y N) u < ε / 4
    · obtain ⟨u, h1, h2⟩ := h; exact ⟨u, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨z, fun h' => absurd h' h⟩
  choose u hu using h4
  have h5 : ∀ᶠ N in (V : Filter ℕ), u N ∈ x.primary.placement ω (J N) ''
        (readMosaicPiece (x.primary.finite (J N) ω) (x.primary.scale (J N)) (mosaicRequests c.key.requests) m i r).cell ∧
          dist (y N) (u N) < ε / 4 := h3.mono fun N ⟨_, r', hr', _, h⟩ => by
    cases hr.symm.trans hr'
    exact hu N h
  obtain ⟨e, e1, e2, e3, e4⟩ := near_node S hq hR hr hs hJ' (h5.mono fun N h => h.1) (show 0 < ε / 4 by positivity) n
  have hlate : LateOut x c b e (ω, m) := by
    refine (hset e).resolve_right fun h => ?_
    obtain ⟨N, g1, g2, ⟨d, g3, g4⟩, -⟩ := ((hJ'.eventually h).and ((hJ'.eventually e3).and e4)).exists
    exact g1 ⟨d, g3, g2 d g3, i, hi, g4⟩
  choose! w hw using fun N (h : (finitePrimaryCell x.primary ω (J N) e).Nonempty) => h
  have hwe : ∀ᶠ N in (V : Filter ℕ), w N ∈ finitePrimaryCell x.primary ω (J N) e := (hJ'.eventually (cell_point S.fine e)).mono hw
  obtain ⟨v, hv, hwv⟩ := limit_point (A := fun j => finitePrimaryCell x.primary ω j e) hJ' hwe
  refine ⟨v, mem_iUnion₂.2 ⟨e, ⟨e1, e2, hlate⟩, hv⟩, ?_⟩
  obtain ⟨N, g1, g2, g3, g4, g5⟩ := ((Metric.tendsto_nhds.1 hwv (ε / 4) (by positivity)).and (h5.and (e4.and (hwe.and
    (hV ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (show (0:ℝ) < ε / 4 by positivity))))))).exists
  have a1 := g3.2 _ g4
  have a2 := dist_triangle4 z (y N) (u N) (w N)
  have a3 := dist_triangle z (w N) v
  linarith [hd N, g2.2]

/-- Bridges shrink to points. -/
theorem bridge_point (H : P1587.Fine x.primary ω) (V : Ultrafilter ℕ) (hV : (V : Filter ℕ) ≤ atTop) (i : ℕ) :
    ∃ p : ST1.Sphere, ∀ r, (mosaicRequests c.key.requests)[i]? = some r → Bridge r → ∀ δ > 0, ∀ᶠ j in (V : Filter ℕ),
      ∀ y ∈ (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r).cell,
        dist (x.primary.placement ω j y) p < δ := by
  by_cases h : ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ Bridge r ∧ ∀ᶠ j in (V : Filter ℕ),
      ((readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r).cell).Nonempty
  · obtain ⟨r, hr, hb, hne⟩ := h
    obtain ⟨p₀⟩ : Nonempty ST1.Sphere := ⟨(OnePoint.infty : OnePoint ℂ)⟩
    have hn' : ∀ j, Nonempty (ST1.FlagSphere (representative (x.primary.finite j ω).2.1.1.1).1.val) :=
      fun j => ⟨(x.primary.placement ω j).symm p₀⟩
    choose! w hw using fun j (h : ((readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r).cell).Nonempty) => h
    obtain ⟨p, -, hp⟩ := limit_point (A := fun _ => univ) (hV.trans le_rfl : Tendsto id (V : Filter ℕ) atTop)
      (w := fun j => x.primary.placement ω j (w j)) (.of_forall fun _ => mem_univ _)
    refine ⟨p, fun r' hr' _ δ hδ => ?_⟩
    cases hr.symm.trans hr'
    filter_upwards [Metric.tendsto_nhds.1 hp (δ / 2) (by positivity), hne, hV (H.flags (δ / 6) (by positivity))] with j g1 g2 g3 y hy
    have := bridge_near hb g3 hy (hw j g2)
    linarith [dist_triangle (x.primary.placement ω j y) (x.primary.placement ω j (w j)) p]
  · obtain ⟨p⟩ : Nonempty ST1.Sphere := ⟨(OnePoint.infty : OnePoint ℂ)⟩
    refine ⟨p, fun r hr hb δ hδ => ?_⟩
    have h1 : ¬ ∀ᶠ j in (V : Filter ℕ), ((readMosaicPiece (x.primary.finite j ω) (x.primary.scale j)
      (mosaicRequests c.key.requests) m i r).cell).Nonempty := fun h' => h ⟨r, hr, hb, h'⟩
    filter_upwards [Ultrafilter.eventually_not.2 h1] with j hj y hy
    exact absurd ⟨y, hy⟩ hj

/-- **A late node outside of the block is a limit of uncovered flags.** -/
theorem limit_sup (S : Sample x ω) (hq : P1160.Quiet (x.primary.limit ω) m) (hR : Real x c (ω, m)) (b : Fin c.blocks)
    (hside : ∀ e, Node (x.primary.limit ω).tree e → ∃ U : Set ST1.Sphere, IsOpen U ∧ limitCell x ω e = closure U)
    {e : S12.Address} (he : Node (x.primary.limit ω).tree e) (hl : LateOut x c b e (ω, m)) : limitCell x ω e ⊆
      spatialUpperLimit fun j => x.primary.placement ω j '' uncovered c b (x.primary.finite j ω) (x.primary.scale j) m := by
  obtain ⟨U, hU, hUe⟩ := hside e he
  have hint : ∀ {e' U'}, IsOpen U' → limitCell x ω e' = closure U' → U' ⊆ interior (limitCell x ω e') :=
    fun h1 h2 => interior_maximal (h2 ▸ subset_closure) h1
  rw [hUe]
  refine closure_minimal (fun z hz => ?_) (P591.upperLimit_closed _)
  by_contra hn
  obtain ⟨k, hk⟩ := not_forall.1 fun h => hn (mem_iInter.2 h)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl z hk
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hid : Tendsto id (V : Filter ℕ) atTop := hV
  have up : ∀ {Q : ℕ → Prop}, (∀ᶠ j in atTop, Q j) → ∀ᶠ j in (V : Filter ℕ), Q j := fun h => hV h
  have hne : ∀ j, Nonempty (ST1.FlagSphere (representative (x.primary.finite j ω).2.1.1.1).1.val) :=
    fun j => ⟨(x.primary.placement ω j).symm z⟩
  -- near z every point lies in the region of the block
  have hreg : ∀ j ≥ k, ∀ y, dist (x.primary.placement ω j y) z < ε → y ∈ blockRegion c b (x.primary.finite j ω) (x.primary.scale j) m := by
    intro j hj y hy
    by_contra hy'
    obtain ⟨t, ht⟩ := P1587.flags_cover _ y
    refine hball hy (subset_closure (mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, fun h => hy' (h ht), ht⟩)⟩))
  -- a point away from the bridges
  choose p hp using bridge_point (c := c) (m := m) S.fine V hV
  obtain ⟨z', ⟨h1, h2⟩, h3⟩ : ((U ∩ Metric.ball z ε) \ (p '' Iio (mosaicRequests c.key.requests).length)).Nonempty :=
    ((infinite_of_mem_nhds z ((hU.inter Metric.isOpen_ball).mem_nhds ⟨hz, Metric.mem_ball_self hε⟩)).sdiff
      ((finite_Iio _).image p)).nonempty
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 (hU.inter Metric.isOpen_ball) z' ⟨h1, h2⟩
  obtain ⟨δ, hδ, hin⟩ := S.inner e he z' (hint hU hUe h1)
  have h4 : ∀ᶠ j in (V : Filter ℕ), ∃ i ∈ Iio (mosaicRequests c.key.requests).length, i ∈ c.groups.getD b.val [] ∧
      ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ ∀ η > 0, (∀ t q q', dist (x.primary.placement ω j (flagInclusion _ t q))
          (x.primary.placement ω j (flagInclusion _ t q')) < η) → ∃ y ∈
        (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r).cell,
          dist (x.primary.placement ω j y) z' < η := by
    filter_upwards [up (eventually_ge_atTop k)] with j hj
    obtain ⟨i, hi, r, hr, t, ⟨q0, ht⟩, q, hq⟩ := region_near (hreg j hj ((x.primary.placement ω j).symm z') (by simpa using h2))
    refine ⟨i, (List.getElem?_eq_some_iff.1 hr).1, hi, r, hr, fun η _ hη => ⟨_, hq, ?_⟩⟩
    have := hη t q q0
    rwa [ht, Homeomorph.apply_symm_apply] at this
  obtain ⟨i, hil, h5⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Iio _)).1 h4
  obtain ⟨j₀, hi, r, hr, -⟩ := h5.exists
  have h6 : ∀ η > 0, ∀ᶠ j in (V : Filter ℕ), ∃ y ∈
        (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r).cell,
          dist (x.primary.placement ω j y) z' < η := fun η hη => by
    filter_upwards [h5, up (S.fine.flags η hη)] with j ⟨_, r', hr', g⟩ g2
    cases hr.symm.trans hr'
    exact g η hη g2
  have hR' : ∀ᶠ j in (V : Filter ℕ), c.Realized (x.primary.finite j ω) (x.primary.scale j) m := up hR
  by_cases hb : Bridge r
  · refine h3 ⟨i, hil, ?_⟩
    by_contra hnp
    have hpos : 0 < dist (p i) z' := dist_pos.2 hnp
    obtain ⟨j, ⟨y, g1, g2⟩, g3⟩ := ((h6 (dist (p i) z' / 2) (by positivity)).and (hp i r hr hb (dist (p i) z' / 2) (by positivity))).exists
    have := g3 y g1
    rw [dist_comm] at this
    linarith [dist_triangle (p i) (x.primary.placement ω j y) z']
  by_cases hs : Solid r
  · -- a node of the block near z'
    choose! y hy using fun j (h : ∃ y ∈
        (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i r).cell,
          dist (x.primary.placement ω j y) z' < ρ / 4) => h
    have hy' := (h6 (ρ / 4) (by positivity)).mono hy
    obtain ⟨e', -, e2, -, e4⟩ := near_node S hq hR hr hs hid (z := fun j => x.primary.placement ω j (y j))
      (hy'.mono fun j h => mem_image_of_mem _ h.1) (show 0 < ρ / 4 by positivity) 0
    choose! w hw using fun j (h : (finitePrimaryCell x.primary ω j e').Nonempty) => h
    have hwe : ∀ᶠ j in (V : Filter ℕ), w j ∈ finitePrimaryCell x.primary ω j e' := (up (cell_point S.fine e')).mono hw
    obtain ⟨u, hu, hwu⟩ := limit_point (A := fun j => finitePrimaryCell x.primary ω j e') hid hwe
    obtain ⟨U', hU', hUe'⟩ := hside e' e2
    have hu' : u ∈ closure U' := hUe' ▸ hu
    have hur : dist u z' < ρ := by
      obtain ⟨j, g1, g2, g3, g4⟩ := ((Metric.tendsto_nhds.1 hwu (ρ / 4) (by positivity)).and (hy'.and (e4.and hwe))).exists
      have a1 := g3.2 _ g4
      have a2 := dist_triangle4 u (w j) (x.primary.placement ω j (y j)) z'
      rw [dist_comm] at g1 a1
      linarith [g2.2]
    obtain ⟨z₂, h7, h8⟩ := mem_closure_iff.1 hu' _ Metric.isOpen_ball hur
    obtain ⟨δ₁, hδ₁, hin₁⟩ := S.inner e he z₂ (hint hU hUe (hρW h7).1)
    obtain ⟨δ₂, hδ₂, hin₂⟩ := S.inner e' e2 z₂ (hint hU' hUe' h8)
    obtain ⟨j, g1, g2, g3, g4, g5⟩ := ((up hin₁).and ((up hin₂).and (e4.and (hR'.and (up hl))))).exists
    obtain ⟨d, d1, -, i₁, d2, d3⟩ := g5
    obtain ⟨d', d4, d5⟩ := g3.1
    obtain ⟨t, q, ht⟩ := P1587.flags_cover _ ((x.primary.placement ω j).symm z₂)
    have ht' : x.primary.placement ω j (flagInclusion _ t q) = z₂ := by rw [ht, Homeomorph.apply_symm_apply]
    obtain ⟨r', hr', k1⟩ := owns_cell g4 ⟨d', d4, d5⟩ d4 (g2 t q (by rw [ht', dist_self]; exact hδ₂) d' d4)
    exact owns_apart g4 ⟨d, d1, d3⟩ d1 (g1 t q (by rw [ht', dist_self]; exact hδ₁) d d1) hr' (fun h => d2 (h ▸ hi)) k1
  · obtain ⟨j, ⟨y, g1, g2⟩, g3, g4, g5⟩ := ((h6 δ hδ).and ((up hin).and (hR'.and (up hl)))).exists
    obtain ⟨d, d1, -, i₁, d2, d3⟩ := g5
    obtain ⟨t, ⟨q, rfl⟩, k1⟩ := ring_flag hs hb g1
    exact owns_apart g4 ⟨d, d1, d3⟩ d1 (g3 t q g2 d d1) hr (fun h => d2 (h ▸ hi)) k1

/-- **The limit of the uncovered flags at one sample.** -/
theorem limit_eq (S : Sample x ω) (hq : P1160.Quiet (x.primary.limit ω) m) (hR : Real x c (ω, m)) (b : Fin c.blocks)
    (hC : ∀ᶠ j in atTop, Covers c (x.primary.finite j ω) (x.primary.scale j) m)
    (hset : ∀ l, Settles fun j => OutAt c b (x.primary.scale j) l (x.primary.finite j ω, m))
    (hside : ∀ e, Node (x.primary.limit ω).tree e → ∃ U : Set ST1.Sphere, IsOpen U ∧ limitCell x ω e = closure U) :
    (spatialUpperLimit fun j => x.primary.placement ω j '' uncovered c b (x.primary.finite j ω) (x.primary.scale j) m) =
      ⋂ n, closure (⋃ e ∈ {e | n ≤ Encodable.encode e ∧ Node (x.primary.limit ω).tree e ∧ LateOut x c b e (ω, m)}, limitCell x ω e) := by
  refine (subset_iInter fun n => limit_sub S hq hR b hC hset n).antisymm ((iInter_subset _ 0).trans ?_)
  exact closure_minimal (iUnion₂_subset fun e he => limit_sup S hq hR b hside he.2.1 he.2.2) (P591.upperLimit_closed _)

end CriticalFK.P1824
#print axioms CriticalFK.P1824.limit_eq
