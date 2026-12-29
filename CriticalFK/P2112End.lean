import CriticalFK.P2111Read
import CriticalFK.P2078Limits

/-! P2112, part 6 (one good sample): the limit of what is left of a caller at a time after its life has at most one point (`late_point`), and before the end of its life at least two (`rest_two`). So a terminal of y which shows
the limit of a terminal of x comes before the end of the life of its caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2112
open I01 S08 P1153 P1374 P1587 P1847
open P2036 (nd)
open P2111 (Ok)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- **After the life at most one point is left.** -/
theorem late_point (O : Ok x ω) {n a : S12.Address} (hf : P873.Follows x.primary ω n a) {f : ℕ → ℕ} {s : ℝ} (h : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 s))
    (hs : (life (nd (surfaceInput x ω) a)).toReal ≤ s) {A : P1823.Parts x.primary ω}
    (hA : ∀ᶠ j in atTop, ∀ y ∈ A j, ∃ w, mosaicState (x.primary.finite j ω) n (f j) = some w ∧ y ∈ w.disk.cell) :
    (spatialUpperLimit fun j => gaugePlacement .marks x ω j '' A j).Subsingleton := by
  have H := O.fit.sam.fine
  have hv := P2111.tree_at O a
  set v := nd (surfaceInput x ω) a
  rw [P591.gaugePlacement_image]
  refine Set.Subsingleton.image ?_ _
  have key : ∀ ε : ℝ, 0 < ε → ∃ z₀, ∀ z ∈ spatialUpperLimit (fun j => x.primary.placement ω j '' A j), dist z z₀ ≤ 2 * ε := by
    intro ε hε
    obtain ⟨hfin, t, ht0, ht, hend⟩ := H.stop a ε hε v hv
    have ht' : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin).1 ht
    obtain ⟨σ, ⟨h1, h2⟩, h0⟩ := (P1160.node_good H.good hv).jumps (u := t.toNNReal) (τ := (life v).toNNReal)
      (NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal _ ht0.le])) le_rfl
    have h2' : (σ : ℝ) < (life v).toReal := NNReal.coe_lt_coe.2 h2
    have h1' : t < σ := by have := NNReal.coe_lt_coe.2 h1; rwa [Real.coe_toNNReal _ ht0.le] at this
    obtain ⟨K, m, hK, hm⟩ := jump_kid H.base hv (P1848.le_top_of_life h2'.le) h0
    obtain ⟨z₀, hz₀⟩ := P2111.core_ne O.sound (P873.child a m)
    have near : ∀ᶠ j in atTop, ∀ z ∈ x.primary.placement ω j '' A j, dist z z₀ ≤ 2 * ε := by
      filter_upwards [hA, hf, hm, hend, (at_tendsto H.base hv hK).eventually_const_lt h1', (T_atTop H.base.scale).eventually_gt_atTop 0,
        lt_ev H.base tendsto_id (at_tendsto H.base hv hK) h (h2'.trans_le hs), P2078.core_near O.fit _ hz₀ hε] with j k1 k2 ⟨e, c, q1, q2, q3⟩ k3 k4 k5 k6 ⟨p, hp, hd⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hyw⟩ := k1 y hy
      rw [P873.state_same k2] at hw
      obtain ⟨z, hz⟩ : ∃ z, requestState (x.primary.finite j ω) a (K j) = some z := by
        obtain ⟨c', hc'⟩ : ∃ c', mosaicCaller (x.primary.finite j ω) n = some c' := ⟨c, k2.trans q2⟩
        rw [← P873.state_same k2]
        refine Option.isSome_iff_exists.1 (P873.state_some hc' ?_)
        rw [trace_same k2]
        exact (List.getElem?_eq_some_iff.1 q1).1.le
      obtain ⟨z', hz', h7, -⟩ := P1484.child_sub k2 le_rfl hz q1
      cases hz.symm.trans hz'
      have h8 : w.disk.cell ⊆ z.disk.cell := (P1484.state_cover k2 (le_of_lt k6) hz hw).1
      rw [kid_cell q3] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      have h9 := k3 (K j) z ((lt_div_iff₀ k5).1 k4).le hz _ (mem_image_of_mem _ (h8 hyw)) _ (mem_image_of_mem _ (h7 hp'))
      have := dist_triangle_right (x.primary.placement ω j y) z₀ (x.primary.placement ω j p')
      linarith
    refine ⟨z₀, fun z hz => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 near
    have h3 := mem_iInter.1 hz N
    have h4 : closure (⋃ j ≥ N, x.primary.placement ω j '' A j) ⊆ Metric.closedBall z₀ (2 * ε) :=
      closure_minimal (iUnion₂_subset fun j hj z hz => hN j hj z hz) Metric.isClosed_closedBall
    exact h4 h3
  intro z hz z' hz'
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨z₀, h0⟩ := key (ε / 4) (by positivity)
  have := dist_triangle_right z z' z₀
  linarith [h0 z hz, h0 z' hz']

/-- **Before the end of the life two points are left.** -/
theorem rest_two (O : Ok x ω) {n a : S12.Address} (hf : P873.Follows x.primary ω n a) {f : ℕ → ℕ} {s : ℝ} (h : Tendsto (fun j => (f j : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 s))
    (h0 : 0 ≤ s) (hs : s < (life (nd (surfaceInput x ω) a)).toReal) {A : P1823.Parts x.primary ω}
    (hA : ∀ᶠ j in atTop, ∃ w, mosaicState (x.primary.finite j ω) n (f j) = some w ∧ w.disk.cell ⊆ A j) :
    ¬ (spatialUpperLimit fun j => gaugePlacement .marks x ω j '' A j).Subsingleton := by
  intro hsub
  have F := P2066.facts_of O.fit
  have H := O.fit.sam.fine
  have hv := P2111.tree_at O a
  obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := (P1160.node_good H.good hv).jumps (u := s.toNNReal) (τ := (life (nd (surfaceInput x ω) a)).toNNReal)
    (NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal _ h0])) le_rfl
  have h2' : (σ : ℝ) < (life (nd (surfaceInput x ω) a)).toReal := NNReal.coe_lt_coe.2 h2
  have h1' : s < σ := by have := NNReal.coe_lt_coe.2 h1; rwa [Real.coe_toNNReal _ h0] at this
  obtain ⟨K, m, hK⟩ := jump_kid H.base hv (P1848.le_top_of_life h2'.le) h3
  obtain ⟨k, hb⟩ := P2078.born_of O.fit h3 hK
  have low := P2078.rest_lower O.fit h (A := A) (by
    filter_upwards [hA, hf] with j ⟨w, h4, h5⟩ h6
    exact ⟨w, by rw [← P873.state_same h6]; exact h4, h5⟩)
  have h4 : P598.core .marks (surfaceInput x ω) (P873.child a m) ⊆ spatialUpperLimit fun j => gaugePlacement .marks x ω j '' A j := fun z hz =>
    low (subset_closure (mem_iUnion₂.2 ⟨m, ⟨k, σ, hb, h1'⟩, by rw [P2066.kid_child]; exact hz⟩))
  -- the child and a child of it
  have h5 : P598.core .marks (surfaceInput x ω) (P873.child (P873.child a m) 0) ⊆ P598.core .marks (surfaceInput x ω) (P873.child a m) := by
    rw [P2111.core_marks, P2111.core_marks]
    refine image_mono ?_
    have := P2111.core_sub O.sound (P661.sideOf (P873.child a m)).1 (P661.sideOf (P873.child a m)).2 [0]
    rw [← P1479.child_address, P661.sideAddress_sideOf] at this
    exact this
  have ne : ∀ b, (P598.core .marks (surfaceInput x ω) b).Nonempty := fun b => (P2111.core_ne O.sound b).image _
  have h6 : P598.core .marks (surfaceInput x ω) (P873.child (P873.child a m) 0) = P598.core .marks (surfaceInput x ω) (P873.child a m) := by
    obtain ⟨p, hp⟩ := ne (P873.child (P873.child a m) 0)
    exact h5.antisymm fun q hq => hsub (h4 (h5 hp)) (h4 hq) ▸ hp
  have h7 := P2111.core_inj O.sound O.fit.sam.kid ((gaugeMap .marks (x.sphere ω).1).injective.image_injective h6)
  have h8 : ∀ b : S12.Address, P873.child b 0 ≠ b := fun b e => by
    have := congrArg List.length e
    unfold P873.child at this
    split_ifs at this with hb
    · subst hb; simp at this
    · simp at this
  exact h8 _ h7

end CriticalFK.P2112
#print axioms CriticalFK.P2112.late_point
#print axioms CriticalFK.P2112.rest_two
