import CriticalFK.P2137Goal
import CriticalFK.P1887
import CriticalFK.P1860

/-! P2137, part 2: **the edge of the target n of ANY fresh caller b converges to the target n of its visit**, that is to the point of the rim with the label of n (`edge_near`).
The proof is that of `P1887.target_near`, with b in place of the blue root. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2137
open I01 K13 P1153 P1374 P1848 P1860
open P560 (labelAt Present Inherits)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

/-- A toured input is a tour. -/
theorem tour_of (T : P2067.Toured (surfaceInput x ω) D V) : Tour D V (x.primary.limit ω).tree := ⟨T.tour, T.nice, fun a => by
  obtain ⟨⟨p, h1, h2⟩, -⟩ := T.nodes a
  refine ⟨p, ?_, h2⟩
  unfold nodeAt at h1
  change (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some p at h1
  split at h1
  · cases h1
  · rename_i h3; rw [h3, Option.some.inj h1]⟩

theorem edge_near (S' : P1860.Fit x ω) (TV : P2067.Toured (surfaceInput x ω) D V) {b : S12.Address} (hO : Own (x.primary.limit ω).tree b) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y ∈ P1823.listEdge (x.primary.finite j ω) b n, dist (gaugePlacement .marks x ω j y) (rimAt D V b (labelAt (x.primary.limit ω).tree b n)) < ε := by
  have S := S'.sam
  have hm := S'.mesh
  have ha := S'.apart
  have hc := S'.cells
  have T := tour_of TV
  have hT := TV.nodes
  have H := S.fine
  have hb := rooted_fresh S.typ H.full hO
  obtain ⟨d, hd⟩ := rest_exists S.labels (all_present S.typ hb n)
  have h0 : ¬ Inherits (x.primary.limit ω).tree [0] := fun h => source_ne S.typ (rooted_fresh S.typ H.full (.inr (.inl rfl))) h.2
  have hroute : P1697.Rooted x.primary ω d b := by
    obtain ⟨⟨l, rfl⟩, h1, -, -⟩ := id hd
    exact rooted_route S.typ H.full hb l h1
  obtain ⟨-, h1, h2, h3⟩ := id hd
  have hst := edge_stays S.typ hb hroute h2 h3
  obtain ⟨v, hv, hg⟩ := P964.present S.typ.conv.good d
  have hG := P1160.node_good H.good hv
  have hp : 0 < P594.perimOf ((x.primary.limit ω).tree d) := by rw [hv]; exact hg.start
  obtain ⟨gc, gg⟩ := goal_of T S.labels h0 hO hd hp (P1887.first_place S.typ hroute h2 h3)
  obtain ⟨v', hv', hsh⟩ := T.node d
  cases Sum.inr.inj (hv.symm.trans hv')
  have N : NiceRun ((V d).branch D.1) := (T.nice d).run (V d).goal
  -- the constants
  obtain ⟨δ, hδ, hgu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (frame (x.sphere ω).1).continuous) (ε / 2) (half_pos hε)
  obtain ⟨u, hu, hend'⟩ := trunk_end (T.nice d) (g := (V d).goal) (half_pos hε)
  obtain ⟨A, hA⟩ := hm (δ / 3) (by positivity)
  obtain ⟨-, t, ht, htl, hend⟩ := H.stop d (δ / 3) (by positivity) v hv
  have htl : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht.le hG.life_top).1 htl
  have hk : ∀ k, ∃ τ : ℝ≥0, G (path v) τ ≠ 0 ∧ |G (path v) τ| = P594.perimOf ((x.primary.limit ω).tree (P873.child d k)) := fun k => by
    obtain ⟨I, τ, q1, q2, q3⟩ := P1483.kid_step H.base H.full hv k
    exact ⟨τ, q1, kid_perim H hv q2 q3⟩
  choose θ θ0 θ1 using hk
  have hfin : {k | P873.child d k ∈ A}.Finite := A.finite_toSet.preimage fun k _ k' _ h => P1696.child_inj h
  have hlife : (((life v).toNNReal : ℝ≥0) : ℝ) = (life v).toReal := rfl
  have hpos : 0 < (life v).toNNReal := ENNReal.toNNReal_pos hG.life_pos.ne' hG.life_top
  have hsup : hfin.toFinset.sup θ < (life v).toNNReal := (Finset.sup_lt_iff hpos).2 fun k _ => NNReal.coe_lt_coe.1 (hG.last _ (θ0 k))
  have hstart : ((u : ℝ) - (V d).start) ⊔ (t ⊔ (hfin.toFinset.sup θ : ℝ≥0)) < ((life v).toNNReal : ℝ) := by
    refine max_lt ?_ (max_lt htl (NNReal.coe_lt_coe.2 hsup))
    have h4 := life_eq hsh
    have h5 : (u : ℝ≥0∞) < (V d).start + ((life v).toNNReal : ℝ≥0) := by
      rw [show (((life v).toNNReal : ℝ≥0) : ℝ≥0∞) = life v from ENNReal.coe_toNNReal hG.life_top, h4]
      exact hu.trans_le le_add_tsub
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add] at h5
    linarith
  obtain ⟨τ, s1, s2, s3⟩ := jump_before H hv hpos hlife.le hstart
  obtain ⟨s4, s5⟩ := max_lt_iff.1 s1
  obtain ⟨s5, s6⟩ := max_lt_iff.1 s5
  obtain ⟨K, k, hK, hkid⟩ := P1374.jump_kid H.base hv (le_top_of_life (NNReal.coe_le_coe.2 s2.le)) s3
  have hsize := kid_perim H hv hK hkid
  have hkA : P873.child d k ∉ A := fun h => by
    have h5 : θ k = τ := S.tree.ties d v hv _ _ (θ0 k) ((θ1 k).trans hsize.symm)
    have h6 := Finset.le_sup (f := θ) (hfin.mem_toFinset.2 h)
    rw [h5] at h6
    exact absurd (NNReal.coe_le_coe.2 h6) (not_le.2 s6)
  -- the late child of the tour
  obtain ⟨j₀, hcut, hchild⟩ := T.cut d k
  have hlast : ∀ τ, G (path v) τ ≠ 0 → (τ : ℝ≥0∞) < life v := fun τ h =>
    (ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 (hG.last τ h) : τ < (life v).toNNReal)).trans_eq (ENNReal.coe_toNNReal hG.life_top)
  have htime := cut_time hsh N hlast (S.tree.ties d v hv) (kids_anti H ha d) (kids_range H hv) hcut s3 hsize
  have hq := T.touches hchild
  rw [← (hT (P873.child d k)).2.2] at hq
  obtain ⟨q, hq, hqe⟩ := hq
  have hq := P1887.placed_sub x ω _ hq
  have hnear := hend' j₀.1 (by
    rw [htime, ← NNReal.coe_lt_coe, NNReal.coe_add]; linarith [s4]) hcut.1.1.2.1
  have hsmall : ∀ w ∈ (x.primary.limit ω).cell (P873.child d k), dist w q ≤ δ / 3 := fun w hw =>
    closure_minimal (fun q' hq' => (hA _ ⟨hkA, P1160.present_all H.good _⟩ w hw q' hq').le)
      (isClosed_le (continuous_const.dist continuous_id) continuous_const) hq
  filter_upwards [hst, hend, (at_tendsto H.base hv hK).eventually_const_lt s5, (T_atTop H.base.scale).eventually_gt_atTop 0, hkid,
    hc (P873.child d k) (δ / 3) (by positivity)] with j ⟨_, k1⟩ k2 k3 k4 ⟨e, c, e1, e2, e3⟩ k5
  intro y hy
  obtain ⟨z, z1, z2, z3, -⟩ := P1479.state_before e2 e1
  obtain ⟨y', hy'⟩ := cell_nonempty e.child
  have r1 : dist (x.primary.placement ω j y) (x.primary.placement ω j y') < δ / 3 :=
    k2 (K j) z ((lt_div_iff₀ k4).1 k3).le z1 _ (mem_image_of_mem _ (k1 _ z z1 hy)) _ (mem_image_of_mem _ ((event_cells z3 z2).1 hy'))
  obtain ⟨w, hw, r2⟩ := k5 (x.primary.placement ω j y') (by rw [kid_cell e3]; exact mem_image_of_mem _ hy')
  have r3 := hsmall w hw
  have r4 : dist (x.primary.placement ω j y) q < δ := by
    linarith [dist_triangle4 (x.primary.placement ω j y) (x.primary.placement ω j y') w q]
  have r5 := hgu r4
  have e4 : rimAt D V b (labelAt (x.primary.limit ω).tree b n) = (quantum D.1 (V d).caller).embed (target D.1 (V d).caller (V d).goal) := by
    rw [label_point T hO, gc, gg]
  rw [e4]
  have hqe' : frame (x.sphere ω).1 q = (quantum D.1 (V d).caller).embed ((branchOf D.1 (V d).caller (V d).goal).exploration.geometry.trunk j₀.1) := hqe
  rw [hqe'] at r5
  have e5 : gaugePlacement .marks x ω j y = frame (x.sphere ω).1 (x.primary.placement ω j y) := rfl
  rw [e5]
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end CriticalFK.P2137
#print axioms CriticalFK.P2137.edge_near
