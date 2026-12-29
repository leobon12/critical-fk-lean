import CriticalFK.P1824Limit

/-! P2071: a sweep or a terminal which does not belong to a list of pieces stays away from every open set which the limits of these
pieces fill. No small move of a cut is needed: near each of its points the piece owns a late node, whose cell has interior points, and near
an interior point all flags belong to the node. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2071
open I01 S08 P1153 P1159 P1374 P1484 P1824
open P1822 (Node limitCell)
open ST1 (flagInclusion representative triangleCorner)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

/-- Cell number i, for a request which is there. -/
theorem cell_eq {p : PrimaryData Ω} {j h i : ℕ} {r} (hr : (mosaicRequests h)[i]? = some r) : retainedCell p j ω h m i =
    p.placement ω j '' (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell := by
  unfold retainedCell mosaicPieceAt
  rw [show (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? = _ from P1159.piece_at hr]
  rfl

theorem cell_none {p : PrimaryData Ω} {j h i : ℕ} (hr : (mosaicRequests h)[i]? = none) : retainedCell p j ω h m i = ∅ := by
  unfold retainedCell mosaicPieceAt finiteMosaicPieces
  simp [List.getElem?_zipIdx, hr]

theorem limit_empty {A : ℕ → Set ST1.Sphere} (h : ∀ j, A j = ∅) : spatialUpperLimit A = ∅ := by
  unfold spatialUpperLimit
  simp only [h, iUnion_empty, closure_empty]
  exact iInter_const ∅

/-- **Pieces outside stay outside.** -/
theorem solid_apart (S : Sample x ω) (hq : P1160.Quiet (x.primary.limit ω) m) (hR : Real x c (ω, m))
    (hside : ∀ e, Node (x.primary.limit ω).tree e → ∃ U : Set ST1.Sphere, IsOpen U ∧ limitCell x ω e = closure U)
    (hlim : ∀ i < (mosaicRequests c.key.requests).length, SpatialSetLimit (fun j => retainedCell x.primary j ω c.key.requests m i)
      (spatialUpperLimit fun j => retainedCell x.primary j ω c.key.requests m i))
    {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests c.key.requests)[i]? = some r) (hs : Solid r) {I : Set ℕ} (hI : i ∉ I)
    {O : Set ST1.Sphere} (hO : IsOpen O) (hOI : O ⊆ ⋃ i' ∈ I, spatialUpperLimit fun j => retainedCell x.primary j ω c.key.requests m i') :
    Disjoint O (spatialUpperLimit fun j => retainedCell x.primary j ω c.key.requests m i) := by
  refine disjoint_left.2 fun z hzO hz => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z hzO
  have hint : ∀ {e' U'}, IsOpen U' → limitCell x ω e' = closure U' → U' ⊆ interior (limitCell x ω e') :=
    fun h1 h2 => interior_maximal (h2 ▸ subset_closure) h1
  have h1 : ∀ N : ℕ, ∃ j ≥ N, ∃ y ∈ retainedCell x.primary j ω c.key.requests m i, dist z y < 1 / ((N : ℝ) + 1) := fun N => by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz N) _ (Nat.one_div_pos_of_nat (n := N))
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨j, hj, y, hy, hd⟩
  choose J hJ y hy hd using h1
  let W : Ultrafilter ℕ := Ultrafilter.of atTop
  have hW : (W : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hJ' : Tendsto J W atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hW
  obtain ⟨e, -, e2, -, e4⟩ := near_node S hq hR hr hs hJ' (z := y) (.of_forall fun N => by rw [← cell_eq hr]; exact hy N)
    (show 0 < ε / 4 by positivity) 0
  -- a point of the limit cell of e in O
  choose! w hw using fun N (h : (finitePrimaryCell x.primary ω (J N) e).Nonempty) => h
  have hwe : ∀ᶠ N in (W : Filter ℕ), w N ∈ finitePrimaryCell x.primary ω (J N) e := (hJ'.eventually (cell_point S.fine e)).mono hw
  obtain ⟨v, hv, hwv⟩ := limit_point (A := fun j => finitePrimaryCell x.primary ω j e) hJ' hwe
  have hvO : v ∈ O := by
    refine hball ?_
    obtain ⟨N, g1, g2, g3, g4⟩ := ((Metric.tendsto_nhds.1 hwv (ε / 4) (by positivity)).and (e4.and (hwe.and
      (hW ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (show (0:ℝ) < ε / 4 by positivity)))))).exists
    have a1 := g2.2 _ g3
    have a2 := dist_triangle4 z (y N) (w N) v
    rw [Metric.mem_ball, dist_comm]
    linarith [hd N]
  obtain ⟨U, hU, hUe⟩ := hside e e2
  have hv' : v ∈ closure U := hUe ▸ hv
  obtain ⟨z₁, k1, k2⟩ := mem_closure_iff.1 hv' O hO hvO
  -- from here on along the sizes
  let V : Ultrafilter ℕ := W.map J
  have hV : (V : Filter ℕ) ≤ atTop := hJ'
  have hid : Tendsto id (V : Filter ℕ) atTop := hV
  have up : ∀ {Q : ℕ → Prop}, (∀ᶠ j in atTop, Q j) → ∀ᶠ j in (V : Filter ℕ), Q j := fun h => hV h
  have hown : ∀ᶠ j in (V : Filter ℕ), Owns c (x.primary.finite j ω) (x.primary.scale j) m i e := by
    change ∀ᶠ j in Filter.map J W, _
    exact Filter.eventually_map.2 (e4.mono fun N h => h.1)
  choose p hp using bridge_point (c := c) (m := m) S.fine V hV
  obtain ⟨z', ⟨h1, h2⟩, h3⟩ : ((U ∩ O) \ (p '' Iio (mosaicRequests c.key.requests).length)).Nonempty :=
    ((infinite_of_mem_nhds z₁ ((hU.inter hO).mem_nhds ⟨k2, k1⟩)).sdiff ((finite_Iio _).image p)).nonempty
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 (hU.inter hO) z' ⟨h1, h2⟩
  obtain ⟨δ, hδ, hin⟩ := S.inner e e2 z' (hint hU hUe h1)
  obtain ⟨i', hi', hz'⟩ := mem_iUnion₂.1 (hOI h2)
  have hne : i ≠ i' := fun h => hI (h ▸ hi')
  cases hr' : (mosaicRequests c.key.requests)[i']? with
  | none => rw [limit_empty fun j => cell_none hr'] at hz'; exact hz'
  | some r' =>
  have hil := (List.getElem?_eq_some_iff.1 hr').1
  have h6 : ∀ η > 0, ∀ᶠ j in (V : Filter ℕ), ∃ y ∈
        (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i' r').cell,
          dist (x.primary.placement ω j y) z' < η := fun η hη => by
    filter_upwards [up (hlim i' hil η hη)] with j hj
    obtain ⟨u, hu, hd⟩ := hj.2 z' hz'
    rw [cell_eq hr'] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    exact ⟨y, hy, hd⟩
  have hR' : ∀ᶠ j in (V : Filter ℕ), c.Realized (x.primary.finite j ω) (x.primary.scale j) m := up hR
  by_cases hb : Bridge r'
  · refine h3 ⟨i', hil, ?_⟩
    by_contra hnp
    have hpos : 0 < dist (p i') z' := dist_pos.2 hnp
    obtain ⟨j, ⟨y, g1, g2⟩, g3⟩ := ((h6 (dist (p i') z' / 2) (by positivity)).and (hp i' r' hr' hb (dist (p i') z' / 2) (by positivity))).exists
    have := g3 y g1
    rw [dist_comm] at this
    linarith [dist_triangle (p i') (x.primary.placement ω j y) z']
  by_cases hs' : Solid r'
  · have hne' : ∀ j, Nonempty (ST1.FlagSphere (representative (x.primary.finite j ω).2.1.1.1).1.val) :=
      fun j => ⟨(x.primary.placement ω j).symm z'⟩
    -- a node of the other piece near z'
    choose! y hy using fun j (h : ∃ y ∈
        (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) m i' r').cell,
          dist (x.primary.placement ω j y) z' < ρ / 4) => h
    have hy' := (h6 (ρ / 4) (by positivity)).mono hy
    obtain ⟨e', -, f2, -, f4⟩ := near_node S hq hR hr' hs' hid (z := fun j => x.primary.placement ω j (y j))
      (hy'.mono fun j h => mem_image_of_mem _ h.1) (show 0 < ρ / 4 by positivity) 0
    choose! w hw using fun j (h : (finitePrimaryCell x.primary ω j e').Nonempty) => h
    have hwe : ∀ᶠ j in (V : Filter ℕ), w j ∈ finitePrimaryCell x.primary ω j e' := (up (cell_point S.fine e')).mono hw
    obtain ⟨u, hu, hwu⟩ := limit_point (A := fun j => finitePrimaryCell x.primary ω j e') hid hwe
    obtain ⟨U', hU', hUe'⟩ := hside e' f2
    have hu' : u ∈ closure U' := hUe' ▸ hu
    have hur : dist u z' < ρ := by
      obtain ⟨j, g1, g2, g3, g4⟩ := ((Metric.tendsto_nhds.1 hwu (ρ / 4) (by positivity)).and (hy'.and (f4.and hwe))).exists
      have a1 := g3.2 _ g4
      have a2 := dist_triangle4 u (w j) (x.primary.placement ω j (y j)) z'
      rw [dist_comm] at g1 a1
      linarith [g2.2]
    obtain ⟨z₂, h7, h8⟩ := mem_closure_iff.1 hu' _ Metric.isOpen_ball hur
    obtain ⟨δ₁, hδ₁, hin₁⟩ := S.inner e e2 z₂ (hint hU hUe (hρW h7).1)
    obtain ⟨δ₂, hδ₂, hin₂⟩ := S.inner e' f2 z₂ (hint hU' hUe' h8)
    obtain ⟨j, g1, g2, g3, g4, g5⟩ := ((up hin₁).and ((up hin₂).and (f4.and (hR'.and hown)))).exists
    obtain ⟨d, d1, -⟩ := id g5
    obtain ⟨d', d4, -⟩ := id g3.1
    obtain ⟨t, q, ht⟩ := P1587.flags_cover _ ((x.primary.placement ω j).symm z₂)
    have ht' : x.primary.placement ω j (flagInclusion _ t q) = z₂ := by rw [ht, Homeomorph.apply_symm_apply]
    obtain ⟨r'', hr'', l1⟩ := owns_cell g4 g3.1 d4 (g2 t q (by rw [ht', dist_self]; exact hδ₂) d' d4)
    exact owns_apart g4 g5 d1 (g1 t q (by rw [ht', dist_self]; exact hδ₁) d d1) hr'' hne l1
  · obtain ⟨j, ⟨y, g1, g2⟩, g3, g4, g5⟩ := ((h6 δ hδ).and ((up hin).and (hR'.and hown))).exists
    obtain ⟨d, d1, -⟩ := id g5
    obtain ⟨t, ⟨q, rfl⟩, l1⟩ := ring_flag hs' hb g1
    exact owns_apart g4 g5 d1 (g3 t q g2 d d1) hr' hne l1

end CriticalFK.P2071
#print axioms CriticalFK.P2071.solid_apart
