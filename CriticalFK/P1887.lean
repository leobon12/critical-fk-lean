import CriticalFK.P1887Aim
import CriticalFK.P1860Chain
import CriticalFK.P1869Plan
import CriticalFK.P1637Seen
import CriticalFK.S44StatementsTexts

/-! P1887: **`P1869.Gap1`**, the edge of the target n of the blue root converges to the target n of the exploration.
Route (no ring, no dense labels). Follow the target n down the pieces which keep the list, to the address d where it is the goal (`P1848.rest_exists`,
`P1860.Tour.rest_goal`). FINITE: its edge lies in every disk which is left at d (`P1848.edge_stays`), and late ones are small (`EndMesh`) and contain the
cells of the late children. LIMIT: a late child has the trunk at its time on its boundary (`P1860.Tour.touches`), and the trunk ends at the target
(`P1860.trunk_end`). The cell of a late child is small (`L7_2_mesh_exact`) and near to its finite cells (`PrimaryCellComparison`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1887
open I01 K13 P1153 P1374 P1848 P1860 P1869
open P560 (labelAt Present Inherits)

/-- The placed cell is in the closure of the cell. -/
theorem placed_sub {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) :
    placed (surfaceInput x ω) a ⊆ closure ((x.primary.limit ω).cell a) := by
  intro z hz
  by_contra h
  obtain ⟨i, h1, h2⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) isClosed_closure.isOpen_compl (singleton_subset_iff.2 h)
  have h3 : decide ((x.primary.limit ω).cell a ∩ I01.ballUnion i).Nonempty = true := hz i (h1 rfl)
  obtain ⟨w, hw, hw'⟩ := of_decide_eq_true h3
  exact h2 hw' (subset_closure hw)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data}

/-- **One good sample.** -/
theorem target_near (S : Sam x ω) (hm : P1824.Mesh x ω)
    (ha : ∀ a b, a ≠ b → P594.perimOf ((x.primary.limit ω).tree a) = P594.perimOf ((x.primary.limit ω).tree b) → (a = [] ∧ b = [0]) ∨ (a = [0] ∧ b = []))
    (hc : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε)
    (R : Realizes (surfaceInput x ω) D) (F : ∀ n, Met D.1 n → NiceFan D.1 n) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y ∈ spotAt x j ω n, dist y (targetPoint D n) < ε := by
  have H := S.fine
  obtain ⟨V, hV, hT⟩ := R.tour
  have T : Tour D V (x.primary.limit ω).tree := ⟨hV, F, fun a => by
    obtain ⟨⟨p, h1, h2⟩, -⟩ := hT a
    refine ⟨p, ?_, h2⟩
    unfold nodeAt at h1
    change (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some p at h1
    split at h1
    · cases h1
    · rename_i h3; rw [h3, Option.some.inj h1]⟩
  -- the address where n is the goal
  have hb := rooted_fresh S.typ H.full (b := []) (.inl rfl)
  obtain ⟨d, hd⟩ := rest_exists S.labels (all_present S.typ hb n)
  have h0 : ¬ Inherits (x.primary.limit ω).tree [0] := fun h => source_ne S.typ (rooted_fresh S.typ H.full (.inr (.inl rfl))) h.2
  obtain ⟨-, h1, h2, h3⟩ := id hd
  have hroute : P1697.Rooted x.primary ω d [] := rooted_route S.typ H.full hb d h1
  have hst := edge_stays S.typ hb hroute h2 h3
  obtain ⟨v, hv, hg⟩ := P964.present S.typ.conv.good d
  have hG := P1160.node_good H.good hv
  have hp : 0 < P594.perimOf ((x.primary.limit ω).tree d) := by rw [hv]; exact hg.start
  obtain ⟨gc, gg⟩ := T.rest_goal S.labels h0 hd hp (first_place S.typ hroute h2 h3)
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
  -- the times of the excluded children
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
  have hq := placed_sub x ω _ hq
  have hnear := hend' j₀.1 (by rw [htime, ← NNReal.coe_lt_coe, NNReal.coe_add]; linarith) hcut.1.1.2.1
  have hsmall : ∀ w ∈ (x.primary.limit ω).cell (P873.child d k), dist w q ≤ δ / 3 := fun w hw =>
    closure_minimal (fun q' hq' => (hA _ ⟨hkA, P1160.present_all H.good _⟩ w hw q' hq').le)
      (isClosed_le (continuous_const.dist continuous_id) continuous_const) hq
  filter_upwards [hst, hend, (at_tendsto H.base hv hK).eventually_const_lt s5, (T_atTop H.base.scale).eventually_gt_atTop 0, hkid,
    hc (P873.child d k) (δ / 3) (by positivity)] with j ⟨_, k1⟩ k2 k3 k4 ⟨e, c, e1, e2, e3⟩ k5
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨z, z1, z2, z3, -⟩ := P1479.state_before e2 e1
  obtain ⟨y', hy'⟩ := cell_nonempty e.child
  have r1 : dist (x.primary.placement ω j y) (x.primary.placement ω j y') < δ / 3 :=
    k2 (K j) z ((lt_div_iff₀ k4).1 k3).le z1 _ (mem_image_of_mem _ (k1 _ z z1 hy)) _ (mem_image_of_mem _ ((event_cells z3 z2).1 hy'))
  obtain ⟨w, hw, r2⟩ := k5 (x.primary.placement ω j y') (by rw [kid_cell e3]; exact mem_image_of_mem _ hy')
  have r3 := hsmall w hw
  have r4 : dist (x.primary.placement ω j y) q < δ := by
    linarith [dist_triangle4 (x.primary.placement ω j y) (x.primary.placement ω j y') w q]
  have r5 := hgu r4
  have e4 : targetPoint D n = (quantum D.1 (V d).caller).embed (target D.1 (V d).caller (V d).goal) := by rw [gc, gg]; rfl
  rw [e4]
  have hqe' : frame (x.sphere ω).1 q = (quantum D.1 (V d).caller).embed ((branchOf D.1 (V d).caller (V d).goal).exploration.geometry.trunk j₀.1) := hqe
  rw [hqe'] at r5
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- **`P1869.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S44.P5_3)
    (h57 : CriticalFK.S44.P5_7) (hmix : CriticalFK.S44.P5_3_mixed) (hdense : CriticalFK.S44.Q13_dense) (hclock : CriticalFK.S44.Q17_clock) :
    CriticalFK.P1869.Gap1 := by
  intro κ Ω _ x hx _ _ q hq E hE he
  have := (surface_input hx).1
  have := surface_finite hx
  have := hq.markov
  obtain ⟨m1, m2, -, -⟩ := P1824.mesh_ae hx
  obtain ⟨B, -, hB, aB⟩ := P1691.Gap2_of h1 h3 Ω x.primary (P1621.kind_of_surface hx)
  have good : ∀ᵐ ω ∂x.primary.law, Sam x ω ∧ P1824.Mesh x ω ∧ (x.primary.limit ω).tree ∈ B ∧ surfaceInput x ω = E ω ∧
      ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε := by
    filter_upwards [sam_ae h1 h3 hx, m1, aB, he, m2] with ω a1 a2 a3 a4 a5 using ⟨a1, a2, a3, a4, a5.1⟩
  have e2 : (drawn x q hE).map (fun w => (E w.1,w.2)) = inputLaw x ⊗ₘ q := by
    rw [show inputLaw x = x.primary.law.map E from Measure.map_congr he]
    exact P1832.map_draw x.primary.law hE q
  have hΦ : Measurable fun w : Ω × Data => (E w.1,w.2) := (hE.comp measurable_fst).prodMk measurable_snd
  have back : ∀ {Q : Input × Data → Prop}, (∀ᵐ r ∂(inputLaw x ⊗ₘ q), Q r) → ∀ᵐ w ∂drawn x q hE, Q (E w.1,w.2) := fun h => by
    rw [← e2] at h
    exact ae_of_ae_map hΦ.aemeasurable h
  have good' : ∀ᵐ w ∂drawn x q hE, w.1 ∈ {ω | Sam x ω ∧ P1824.Mesh x ω ∧ (x.primary.limit ω).tree ∈ B ∧ surfaceInput x ω = E ω ∧
      ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε} := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    change ∀ᵐ ω ∂(drawn x q hE).fst, _
    rw [drawn, Measure.fst_compProd]
    exact good
  filter_upwards [good', back hq.shown, back (nice_ae ⟨h53, h53, h57, hmix, hdense, hclock⟩ hq)] with w ⟨a1, a2, a3, a4, a5⟩ b1 b2 n ε hε
  rw [← a4] at b1
  exact target_near a1 a2 (hB _ a3).apart a5 b1 b2 n hε

end CriticalFK.P1887
#print axioms CriticalFK.P1887.Gap1_of
#check (CriticalFK.P1887.Gap1_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S44.P5_3 → CriticalFK.S44.P5_7 →
  CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P1869.Gap1)
