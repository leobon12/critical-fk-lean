import CriticalFK.P1847Near
import CriticalFK.P1824Sample

/-! P1847: `P1823.Gap6`. The limit of the steps between two stops, or of the disk which is left at a stop, is the window: the closure
of the loops born below the children which are cut off in this set of times. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1847
open S08 I01 P1153 P1374 P1484 P1823 P701

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- What is used of one sample. -/
structure Ready (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  fine : P1587.Fine x.primary ω
  tree : P1159.TreeGood (x.primary.limit ω).tree
  kid : ∀ a, ∃ n w, (x.primary.limit ω).tree (P873.child a n) = .inr w ∧ w.2.1 = true
  small : ∀ ε > 0, ∃ K, ∀ e : S12.Address, K ≤ Encodable.encode e → ∀ᶠ j in atTop,
    ∀ y ∈ finitePrimaryCell x.primary ω j e, ∀ y' ∈ finitePrimaryCell x.primary ω j e, dist y y' < ε

theorem ready_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, Ready x ω := by
  have hk := P1621.kind_of_surface hx
  obtain ⟨m1, m2, m3, -⟩ := P1824.mesh_ae hx
  have m5 : ExplorationMesh x.primary := (P1159.labels_ring hx).2.2
  filter_upwards [P1692.base_ae hk h1 h3, m1, m2, m3, m5, P1822.positive_kid h1 h3 hk,
    P1159.good_ae (P1159.FreeTree_of h1 h3) (P1159.UnitTree_of h1 h3) hx] with ω hb hm hc hr he hkid ht
  have H : P1587.Fine x.primary ω := ⟨hb.1, hb.2, fun ε hε => hc.2 ε hε, he.1, he.2.1, hr⟩
  exact ⟨H, ht, hkid, P1824.small_of H hm hc.1⟩

/-- The change of the chart. -/
abbrev chart (x : RawSurfaceData Ω) (ω : Ω) : ST1.Sphere ≃ₜ ST1.Sphere := gaugeMap .marks (x.sphere ω).1

theorem child_ne (a : S12.Address) (n : ℕ) (b : S12.Address) : childAddress a n ++ b ≠ [] ∧ childAddress a n ++ b ≠ [0] := by
  unfold childAddress
  split_ifs with h
  · simp
  · have := List.length_pos_iff.2 h
    refine ⟨by simp, fun h' => ?_⟩
    have := congrArg List.length h'
    simp at this
    omega

/-- A point of a loop around a node is near to the finite cells, in the first placement. -/
theorem born_near (hF : LoopsFit x ω) {e : S12.Address} (h1 : e ≠ []) (h2 : e ≠ [0]) {ζ} (hζ : ζ ∈ born (treeView x ω) e)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∃ w ∈ finitePrimaryCell x.primary ω j e, dist w ((chart x ω).symm ζ) < ε := by
  have hs : SignAt (x.primary.limit ω).tree e := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hζ
    obtain ⟨h, -⟩ := mem_iUnion.1 hi
    exact h.1
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 (chart x ω).symm.continuous.continuousAt ε hε
  filter_upwards [(hF e h1 h2 hs).2 ζ hζ δ hδ] with j ⟨c, h3, q, hq, hd⟩
  refine ⟨x.primary.placement ω j q, ?_, ?_⟩
  · unfold finitePrimaryCell; rw [h3]; exact mem_image_of_mem _ hq
  · have := hc hd
    rwa [show gaugePlacement .marks x ω j q = chart x ω (x.primary.placement ω j q) from rfl, Homeomorph.symm_apply_apply] at this

/-- **Lower bound.** The loops born below a window lie in the limit if the children cut off in it lie in the finite sets. -/
theorem lower (H : Ready x ω) (hF : LoopsFit x ω) (hv : (x.primary.limit ω).tree a = .inr v) {A : ℕ → Set ST1.Sphere} {I : Set ℝ}
    (hin : ∀ (σ : ℝ≥0) K m, (σ : ℝ) ∈ I → G (path v) σ ≠ 0 → Kid x.primary ω a v σ K m →
      ∀ᶠ j in atTop, finitePrimaryCell x.primary ω j (P873.child a m) ⊆ A j)
    {ζ} (hζ : ζ ∈ windowRaw (treeView x ω) a I) : (chart x ω).symm ζ ∈ spatialUpperLimit A := by
  obtain ⟨n, hζ⟩ := mem_iUnion.1 hζ
  obtain ⟨⟨σ, hσ, h0, hp⟩, hζ⟩ := mem_iUnion.1 hζ
  obtain ⟨b, hζ⟩ := mem_iUnion.1 hζ
  have hj : jumpAt (treeView x ω).2 a σ = G (path v) σ := by
    unfold jumpAt
    rw [show (treeView x ω).2 a = .inr v from hv]; rfl
  rw [hj] at h0 hp
  obtain ⟨K, τ, h1, h2, h3⟩ := P1483.kid_step H.fine.base H.fine.full hv n
  have hk : Kid x.primary ω a v τ K n := ⟨h2, h3⟩
  obtain rfl : σ = τ := H.tree.ties a v hv σ τ h0 (hp.trans (kid_size H.fine.base H.tree hv hk))
  obtain ⟨n1, n2⟩ := child_ne a n b
  have hb : childAddress a n ++ b = P598.below' (P873.child a n) b := by
    unfold P598.below'
    rw [ite_eq_right (show P873.child a n ≠ [] by have := (child_ne a n []).1; rwa [List.append_nil] at this)]
    rfl
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨w, hw, hd⟩, h4, h5⟩ := ((born_near hF n1 n2 hζ hε).and ((hin σ K n hσ h0 hk).and (eventually_ge_atTop k))).exists
  rw [hb] at hw
  exact ⟨w, mem_iUnion₂.2 ⟨j, h5, h4 (P1587.cell_below _ _ _ _ _ hw)⟩, by rwa [dist_comm]⟩

/-- **Below a child there is a loop near to given points of its cells.** -/
theorem loop_near (H : Ready x ω) (hF : LoopsFit x ω) (m : ℕ) {ε : ℝ} (hε : 0 < ε) {V : Ultrafilter ℕ} {J : ℕ → ℕ}
    (hJ : Tendsto J V atTop) {z : ℕ → ST1.Sphere} (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ finitePrimaryCell x.primary ω (J N) (P873.child a m)) :
    ∃ b, ∃ ζ ∈ born (treeView x ω) (childAddress a m ++ b), ∀ᶠ N in (V : Filter ℕ), dist (z N) ((chart x ω).symm ζ) < ε := by
  have hne : P873.child a m ≠ [] := by have := (child_ne a m []).1; rwa [List.append_nil] at this
  obtain ⟨K, hK⟩ := H.small (ε / 3) (by positivity)
  have hfin : {e : S12.Address | Encodable.encode e < K}.Finite := (finite_lt_nat K).preimage Encodable.encode_injective.injOn
  obtain ⟨L, hL⟩ := (hfin.image List.length).bddAbove
  obtain ⟨e, he, hw⟩ := H.fine.deep hJ (L + 1) (P873.child a m) z hz (ε / 3) (by positivity)
  have hb : P598.below' (P873.child a m) e = childAddress a m ++ e := by
    unfold P598.below'; rw [ite_eq_right hne]; rfl
  rw [hb] at hw
  set d := childAddress a m ++ e with hd
  have hlate : K ≤ Encodable.encode d := by
    by_contra h
    have := hL (mem_image_of_mem _ (show d ∈ {e : S12.Address | Encodable.encode e < K} from not_le.1 h))
    rw [hd, List.length_append] at this
    omega
  obtain ⟨n, w, hw1, hw2⟩ := H.kid d
  have hc : P873.child d n = childAddress a m ++ (e ++ [n]) := by
    unfold P873.child
    rw [ite_eq_right (child_ne a m e).1, hd, List.append_assoc]
  obtain ⟨n1, n2⟩ := child_ne a m (e ++ [n])
  rw [← hc] at n1 n2
  obtain ⟨⟨i, hi⟩, -⟩ := hF _ n1 n2 (by unfold SignAt; rw [hw1]; exact hw2)
  have hne : (ST3.occurrenceLoop i).trace.Nonempty := by
    unfold ST3.Loop.trace; exact range_nonempty _
  obtain ⟨ζ, hζ⟩ := hne
  have hζ' : ζ ∈ born (treeView x ω) (P873.child d n) := mem_iUnion₂.2 ⟨i, hi, hζ⟩
  refine ⟨e ++ [n], ζ, hc ▸ hζ', ?_⟩
  filter_upwards [hw, hJ.eventually (born_near hF n1 n2 hζ' (show 0 < ε / 3 by positivity)), hJ.eventually (hK d hlate)]
    with N ⟨w1, h1, h2⟩ ⟨w2, h3, h4⟩ h5
  have h6 : w2 ∈ finitePrimaryCell x.primary ω (J N) d := by
    have : P873.child d n = P598.below' d [n] := by
      unfold P873.child P598.below'
      rw [ite_eq_right (child_ne a m e).1]
    rw [this] at h3
    exact P1587.cell_below _ _ _ _ _ h3
  linarith [dist_triangle4 (z N) w1 w2 ((chart x ω).symm ζ), h5 w1 h1 w2 h6]

/-- **Upper bound.** -/
theorem upper (H : Ready x ω) (hF : LoopsFit x ω) (hv : (x.primary.limit ω).tree a = .inr v) {A : ℕ → Set ST1.Sphere} {I : Set ℝ}
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ (V : Ultrafilter ℕ) (J : ℕ → ℕ), Tendsto J V atTop → ∀ z : ℕ → ST1.Sphere,
      (∀ᶠ N in (V : Filter ℕ), z N ∈ A (J N)) → NearKid x.primary ω a v (fun σ => (σ : ℝ) ∈ I) ε V J z) :
    spatialUpperLimit A ⊆ closure ((chart x ω).symm '' windowRaw (treeView x ω) a I) := by
  intro z hz
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : ∀ N : ℕ, ∃ j ≥ N, ∃ y ∈ A j, dist z y < 1 / ((N : ℝ) + 1) := fun N => by
    obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz N) _ (Nat.one_div_pos_of_nat (n := N))
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨j, hj, y, hy, hd⟩
  choose J hJ y hy hd using h1
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hJ' : Tendsto J V atTop := (tendsto_atTop_mono hJ tendsto_id).mono_left hV
  obtain ⟨σ, hσ, h0, K, m, hk, hw⟩ := hnear (ε / 3) (by positivity) V J hJ' y (.of_forall hy)
  have hch : ∀ N, ∃ w, (∃ w ∈ finitePrimaryCell x.primary ω (J N) (P873.child a m), dist (y N) w < ε / 3) →
      w ∈ finitePrimaryCell x.primary ω (J N) (P873.child a m) ∧ dist (y N) w < ε / 3 := fun N => by
    by_cases h : ∃ w ∈ finitePrimaryCell x.primary ω (J N) (P873.child a m), dist (y N) w < ε / 3
    · obtain ⟨w, hw⟩ := h; exact ⟨w, fun _ => hw⟩
    · exact ⟨y N, fun h' => absurd h' h⟩
  choose w hw' using hch
  obtain ⟨b, ζ, hζ, hn⟩ := loop_near H hF m (show 0 < ε / 3 by positivity) hJ' (hw.mono fun N hN => (hw' N hN).1)
  have hcut : CutIn (treeView x ω).2 a m I := by
    have hj : jumpAt (treeView x ω).2 a σ = G (path v) σ := by
      unfold jumpAt
      rw [show (treeView x ω).2 a = .inr v from hv]; rfl
    exact ⟨σ, hσ, hj ▸ h0, hj ▸ (kid_size H.fine.base H.tree hv hk).symm⟩
  refine ⟨_, mem_image_of_mem _ (mem_iUnion.2 ⟨m, mem_iUnion₂.2 ⟨hcut, b, hζ⟩⟩), ?_⟩
  obtain ⟨N, h2, h3, h4⟩ := (hw.and (hn.and
    (hV ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (show (0:ℝ) < ε / 3 by positivity))))).exists
  linarith [dist_triangle4 z (y N) (w N) ((chart x ω).symm ζ), hd N, (hw' N h2).2]

/-- Both bounds together, in the chart `marks`. -/
theorem limit_eq (H : Ready x ω) (hF : LoopsFit x ω) (hv : (x.primary.limit ω).tree a = .inr v) (A : Parts x.primary ω) {I : Set ℝ}
    (hin : ∀ (σ : ℝ≥0) K m, (σ : ℝ) ∈ I → G (path v) σ ≠ 0 → Kid x.primary ω a v σ K m →
      ∀ᶠ j in atTop, finitePrimaryCell x.primary ω j (P873.child a m) ⊆ x.primary.placement ω j '' A j)
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ (V : Ultrafilter ℕ) (J : ℕ → ℕ), Tendsto J V atTop → ∀ z : ℕ → ST1.Sphere,
      (∀ᶠ N in (V : Filter ℕ), z N ∈ x.primary.placement ω (J N) '' A (J N)) →
        NearKid x.primary ω a v (fun σ => (σ : ℝ) ∈ I) ε V J z) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = window (treeView x ω) a I := by
  have e : spatialUpperLimit (fun j => x.primary.placement ω j '' A j) = closure ((chart x ω).symm '' windowRaw (treeView x ω) a I) := by
    refine (upper H hF hv hnear).antisymm (closure_minimal ?_ (isClosed_iInter fun k => isClosed_closure))
    rintro _ ⟨ζ, hζ, rfl⟩
    exact lower H hF hv hin hζ
  rw [P591.gaugePlacement_image, e]
  change chart x ω '' _ = _
  rw [(chart x ω).image_closure, image_image]
  simp only [Homeomorph.apply_symm_apply, image_id']
  rfl

/-- **`P1823.Gap6`.** -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1823.Gap6 := by
  intro κ Ω _ x hx
  filter_upwards [ready_ae h1 h3 hx] with ω H hF A q hq hA
  have g := H.fine.base
  have life_top : ∀ {v : S12.PrimaryNode} {σ : ℝ≥0}, (σ : ℝ) ≤ (life v).toReal → σ ≤ top v := fun {v σ} h => by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
  by_cases k1 : q.1 = 1
  · simp only [Follows, k1, ite_true] at hA
    simp only [shapeSet, k1, ite_true]
    obtain ⟨v, f, h, s, t, hv, e1, e2, hst, htl, hf, hh, hA⟩ := hA
    rw [e1, e2]
    have hG := P1160.node_good H.fine.good hv
    have hft : Tendsto (fun j => (f j : ℝ) / T x.primary j) atTop (𝓝 (s : ℝ)) := hf.1
    have hht : Tendsto (fun j => (h j : ℝ) / T x.primary j) atTop (𝓝 (t : ℝ)) := hh.1
    refine limit_eq H hF hv A (fun σ K m hσ h0 hk => ?_) (fun ε hε V J hJ z hz => ?_)
    · filter_upwards [hA, hk.2, lt_ev g tendsto_id hft (at_tendsto g hv hk.1) hσ.1, lt_ev g tendsto_id (at_tendsto g hv hk.1) hht hσ.2]
        with j r1 ⟨e, c, q1, q2, q3⟩ r2 r3
      rw [kid_cell q3, r1]
      exact image_mono fun y hy => ⟨K j, e, le_of_lt r2, r3, q1, Or.inl hy⟩
    · obtain ⟨σ, hσ, h5⟩ := window_near g H.fine.flags H.fine.sweep hv hf hh hst (life_top htl)
        (fun u τ h6 h7 => hG.jumps h6 ((NNReal.coe_le_coe.2 h7).trans htl)) hε hJ
        ((hz.and (hJ.eventually hA)).mono fun N hN => by rw [← hN.2]; exact hN.1)
      exact ⟨σ, ⟨NNReal.coe_lt_coe.2 hσ.1, NNReal.coe_lt_coe.2 hσ.2⟩, h5⟩
  · have k2 := hq.resolve_left k1
    simp only [Follows, k2, OfNat.ofNat_ne_one, ite_true, ite_false] at hA
    simp only [shapeSet, k2, OfNat.ofNat_ne_one, ite_true, ite_false]
    obtain ⟨v, f, s, hv, e1, hsl, hf, hA⟩ := hA
    rw [e1]
    have hG := P1160.node_good H.fine.good hv
    obtain ⟨n, hn⟩ := P1640.name_exists (P1160.present_all H.fine.good) H.fine.requests q.2.1
    have hft : Tendsto (fun j => (f j : ℝ) / T x.primary j) atTop (𝓝 (s : ℝ)) := hf.1
    refine limit_eq H hF hv A (fun σ K m hσ h0 hk => ?_) (fun ε hε V J hJ z hz => ?_)
    · filter_upwards [hA, hk.2, lt_ev g tendsto_id hft (at_tendsto g hv hk.1) hσ, hn] with j ⟨y, r1, r1'⟩ ⟨e, c, q1, q2, q3⟩ r2 r3
      obtain ⟨w, -, h4, h5⟩ := child_sub r3 (le_of_lt r2) r1 q1
      rw [kid_cell q3, r1']
      exact image_mono (h4.trans h5)
    · obtain ⟨σ, hσ, h5⟩ := survivor_near g H.fine.flags H.fine.sweep H.fine.stop hv hn (fun u τ h6 h7 => hG.jumps h6 h7) hf hsl hε hJ
        ((hz.and (hJ.eventually hA)).mono fun N ⟨h6, y, h7, h8⟩ => ⟨y, h7, by rw [← h8]; exact h6⟩)
      exact ⟨σ, NNReal.coe_lt_coe.2 hσ, h5⟩

end CriticalFK.P1847
#print axioms CriticalFK.P1847.Gap6_of
