import CriticalFK.P1860Chain

/-! P1860, part 8: the list edge number n of the blue root converges to the target number n of the blue root caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1860
open K13 I01 P1153 P1374
open P560 (LabelFine labelAt Present Inherits sourceOf leftOf)
open P594 (perimOf)
open P1823 (IsRest listEdge)
open P964 (limT Pick)

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The first label which is present lies where the left side ends.** From the proof of `P1697.aim_of`. -/
theorem first_spot {p : PrimaryData Ω} {ω : Ω} (T : P1697.Typ p ω) (A : S12.Address) {n : ℕ} (h1 : Present (p.limit ω).tree A n)
    (h2 : ∀ i < n, ¬ Present (p.limit ω).tree A i) : ∃ z : ℤ, labelAt (p.limit ω).tree A n * perimOf ((p.limit ω).tree A) -
      (sourceOf ((p.limit ω).tree A) * perimOf ((p.limit ω).tree A) + leftOf ((p.limit ω).tree A)) = z * perimOf ((p.limit ω).tree A) := by
  set t := (p.limit ω).tree
  obtain ⟨B, hB⟩ := P1697.rooted T A
  obtain ⟨v, hv, hg⟩ := P964.present T.conv.good A
  have hT : 0 < perimOf (t A) := by change 0 < perimOf ((p.limit ω).tree A); rw [hv]; exact hg.start
  have hper : Tendsto (fun j => (P594.diskPerimeter A (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 (perimOf (t A))) := by
    rw [← P594.perimeter_eq]
    exact P874.length_limit T.base.scale hv (T.conv.node A) (.of_forall fun j d hd => by simp [P594.diskPerimeter, hd])
  have hiff : ∀ i, (limT (p.limit ω) A).2.2.1 i ≠ .inr 1 ↔ labelAt t A i ≠ 1 := fun i => by
    rw [(P1697.keyed_label T A i).1]
    exact ⟨fun h h' => h (congrArg Sum.inr h'), fun h h' => h (Sum.inr.inj h')⟩
  have hle : ∀ i, labelAt t A i ≤ 1 := fun i => by
    refine le_of_tendsto (P1697.label_lim' T A i) ?_
    filter_upwards [P1697.data_ev T A] with j ⟨c, a1, a2, _, a3, _⟩
    obtain ⟨u, hu, -⟩ := P1697.all_targets (x := p.finite j ω) a3 i
    rw [P1697.label_fin a1 hu, div_le_one (by exact_mod_cast a2), ← P656.boundary_length]
    exact_mod_cast List.idxOf_le_length
  have hps : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (n + 1), ∀ c, finiteCaller (p.finite j ω) A = some c →
      (Pick (p.finite j ω).2.1 c i ↔ (limT (p.limit ω) A).2.2.1 i ≠ .inr 1) :=
    (Finset.eventually_all _).2 fun i _ => P964.pick_stable T.base.scale T.conv T.keyed hB i
  obtain ⟨z, hz⟩ := P1697.whole (ε := fun j => 2 / p.scale j)
    (((P1697.label_lim' T A n).mul hper).sub (((P1697.source_lim' T A).mul hper).add (P1697.left_lim' T A))) hper hT
    (tendsto_const_nhds.div_atTop T.base.scale) (by
      filter_upwards [P1697.data_ev T A, hps, T.base.scale.eventually_gt_atTop 1] with j ⟨c, a1, a2, a3, _, a5, a6⟩ h3 hP
      have hP0 : 0 < p.scale j := one_pos.trans hP
      have hl : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast a2
      have hn : Pick (p.finite j ω).2.1 c n := (h3 n (by simp) c a1).2 ((hiff n).2 (ne_of_lt h1))
      have hx : ∃ i, ∃ t, c.targetAt (p.finite j ω).2.1 i = some t ∧ t ∈ c.eligible ∧ t ≠ c.active := ⟨_, hn⟩
      have hN : Nat.find hx = n := by
        refine le_antisymm (Nat.find_min' hx hn) (not_lt.1 fun hlt => ?_)
        have h4 := (hiff _).1 ((h3 (Nat.find hx) (Finset.mem_range.2 (hlt.trans (Nat.lt_succ_self n))) c a1).1 (Nat.find_spec hx))
        exact h2 _ hlt (lt_of_le_of_ne (hle _) h4)
      obtain ⟨u, hu, -⟩ := Nat.find_spec hx
      have ht : c.target (p.finite j ω).2.1 = some u := by unfold FanCaller.target; rw [dite_eq_left hx]; exact hu
      rw [hN] at hu
      obtain ⟨m, hm⟩ := P1697.target_mod a3 a5 ht
      have hm : (c.disk.boundary.idxOf u : ℝ) = c.sourceIndex + (S48.callerSplit (p.finite j ω).2.1 c).left + 1 + m * c.disk.filling.1 := by exact_mod_cast hm
      refine ⟨m, ?_⟩
      have e1 : (P594.diskPerimeter A (p.finite j ω) : ℝ) = c.disk.filling.1 := by simp [P594.diskPerimeter, a1]
      rw [P1697.label_fin a1 hu, P1697.left_fin a1 hP, e1]
      have e2 : (c.disk.boundary.idxOf u : ℝ) / c.disk.filling.1 * (c.disk.filling.1 / p.scale j) - (sourceOf (P1697.tr p ω j A) * (c.disk.filling.1 / p.scale j) +
          ((S48.callerSplit (p.finite j ω).2.1 c).left : ℝ) / p.scale j) - m * (c.disk.filling.1 / p.scale j) =
          ((c.sourceIndex : ℝ) - sourceOf (P1697.tr p ω j A) * c.disk.filling.1 + 1) / p.scale j := by rw [hm]; field_simp; ring
      rw [e2, abs_div, abs_of_pos hP0]
      refine div_le_div_of_nonneg_right ?_ hP0.le
      rw [abs_le] at a6 ⊢
      constructor <;> linarith [a6.1, a6.2])
  exact ⟨z, hz⟩

theorem before_life {l : ℝ≥0∞} (hl : l ≠ ⊤) {τ : ℝ≥0} (h : (τ : ℝ) < l.toReal) : (τ : ℝ≥0∞) < l := by
  rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_iff_lt_toReal τ.coe_nonneg hl).2 h

/-- One good sample. -/
structure Fit (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  sam : P1848.Sam x ω
  apart : ∀ a b, a ≠ b → perimOf ((x.primary.limit ω).tree a) = perimOf ((x.primary.limit ω).tree b) → (a = [] ∧ b = [0]) ∨ (a = [0] ∧ b = [])
  mesh : P1824.Mesh x ω
  cells : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a, ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε

variable {x : RawSurfaceData Ω} {ω : Ω}

/-- Cells of late children are near to the edge which stays. -/
theorem rest_cells (S : Fit x ω) {d : S12.Address} {n : ℕ} (hd : IsRest (x.primary.limit ω).tree [] n d) {v : S12.PrimaryNode}
    (hv : (x.primary.limit ω).tree d = .inr v) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ, u < (life v).toReal ∧ ∀ σ : ℝ≥0, u < σ → (σ : ℝ) < (life v).toReal → G (path v) σ ≠ 0 → ∀ k,
      perimOf ((x.primary.limit ω).tree (P873.child d k)) = |G (path v) σ| → ∀ᶠ j in atTop, ∀ y ∈ listEdge (x.primary.finite j ω) [] n,
        ∃ w ∈ (x.primary.limit ω).cell (P873.child d k), dist (x.primary.placement ω j y) w < ε := by
  have H := S.sam.fine
  have hb := P1848.rooted_fresh S.sam.typ H.full (b := []) (.inl rfl)
  obtain ⟨⟨l, rfl⟩, h1, h2, h3⟩ := hd
  have hst := P1848.edge_stays S.sam.typ hb (P1848.rooted_route S.sam.typ H.full hb l h1) h2 h3
  have hG := P1160.node_good H.good hv
  obtain ⟨-, t, ht, htl, hend⟩ := H.stop ([] ++ l) (ε / 2) (half_pos hε) v hv
  refine ⟨t, (ENNReal.ofReal_lt_iff_lt_toReal ht.le hG.life_top).1 htl, fun σ h4 h5 h6 k hk => ?_⟩
  obtain ⟨K, m, hK, hm⟩ := jump_kid H.base hv (P1848.le_top_of_life h5.le) h6
  have hmk : m = k := (kids_anti H S.apart ([] ++ l)).injective ((P1848.kid_perim H hv hK hm).symm.trans hk.symm)
  subst hmk
  filter_upwards [hst, hend, (at_tendsto H.base hv hK).eventually_const_lt h4, (T_atTop H.base.scale).eventually_gt_atTop 0, hm,
    S.cells (P873.child ([] ++ l) m) (ε / 2) (half_pos hε)] with j ⟨_, k1⟩ k2 k3 k4 ⟨e, c, he, hc, hk'⟩ k5 y hy
  obtain ⟨z, z1, z2, z3, -⟩ := P1479.state_before hc he
  obtain ⟨y', hy'⟩ := P1374.cell_nonempty e.child
  have h7 := k2 (K j) z ((lt_div_iff₀ k4).1 k3).le z1 _ (mem_image_of_mem _ (k1 _ z z1 hy)) _ (mem_image_of_mem _ ((event_cells z3 z2).1 hy'))
  obtain ⟨w, hw, h8⟩ := k5 (x.primary.placement ω j y') (by rw [kid_cell hk']; exact mem_image_of_mem _ hy')
  exact ⟨w, hw, by linarith [dist_triangle (x.primary.placement ω j y) (x.primary.placement ω j y') w]⟩

/-- **The list edge number n converges to the target number n.** `F` is the change of the chart of the sphere. -/
theorem list_point (S : Fit x ω) {D : Data} {V : S12.Address → Visit} (T : Tour D V (x.primary.limit ω).tree) (F : ST1.Sphere ≃ₜ ST1.Sphere)
    (hF : ∀ a, closure ((quantum D.1 (V a).caller).embed '' (V a).part) ⊆ F '' closure ((x.primary.limit ω).cell a)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y ∈ listEdge (x.primary.finite j ω) [] n, dist (F (x.primary.placement ω j y))
      ((quantum D.1 (rootCaller D.1 true)).embed (target D.1 (rootCaller D.1 true) n)) < ε := by
  have H := S.sam.fine
  have hL := S.sam.labels
  have hb := P1848.rooted_fresh S.sam.typ H.full (b := []) (.inl rfl)
  obtain ⟨d, hd⟩ := P1848.rest_exists hL (P1848.all_present S.sam.typ hb n)
  have h0 : ¬ Inherits (x.primary.limit ω).tree [0] := fun h =>
    P1848.source_ne S.sam.typ (P1848.rooted_fresh S.sam.typ H.full (.inr (.inl rfl))) h.2
  obtain ⟨v, hv, hv1, hv2, -⟩ := S.sam.tree.node d
  obtain ⟨e1, e2⟩ := T.rest_goal hL h0 hd (by rw [hv]; exact hv2) (first_spot S.sam.typ d hd.2.2.1 hd.2.2.2)
  obtain ⟨v', hv', hs⟩ := T.node d
  cases Sum.inr.inj (hv.symm.trans hv')
  have N := (T.nice d).run (V d).goal
  obtain ⟨u₁, h1, h2⟩ := trunk_end (T.nice d) (g := (V d).goal) (half_pos hε)
  rw [e2] at h2
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 2) (half_pos hε)
  obtain ⟨u₂, h3, h4⟩ := rest_cells S hd hv (half_pos hδ)
  obtain ⟨A, hA⟩ := S.mesh (δ / 2) (half_pos hδ)
  have hlife := life_eq hs
  have hLpos : 0 < (life v).toReal := by
    have := P1160.node_good H.good hv
    exact ENNReal.toReal_pos this.life_pos.ne' this.life_top
  have hu₁ : (u₁ : ℝ) - (V d).start < (life v).toReal := by
    have h5 : (u₁ : ℝ≥0∞) < life v + (V d).start := by
      rw [hlife]; exact h1.trans_le le_tsub_add
    have h6 := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hv1, ENNReal.coe_ne_top⟩)).2 h5
    rw [ENNReal.toReal_add hv1 ENNReal.coe_ne_top] at h6
    simp only [ENNReal.coe_toReal] at h6
    linarith
  have hbad : ∀ a ∈ A, ∀ᶠ s : ℝ in 𝓝[<] (life v).toReal, ∀ τ : ℝ≥0, G (path v) τ ≠ 0 → perimOf ((x.primary.limit ω).tree a) = |G (path v) τ| → (τ : ℝ) ≤ s := by
    intro a _
    by_cases h : ∃ τ : ℝ≥0, G (path v) τ ≠ 0 ∧ perimOf ((x.primary.limit ω).tree a) = |G (path v) τ|
    · obtain ⟨τ, h5, h6⟩ := h
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (last_of H hv h5))] with s hs τ' h7 h8
      obtain rfl := S.sam.tree.ties d v hv τ τ' h5 (h6.symm.trans h8)
      exact le_of_lt hs
    · exact .of_forall fun s τ h5 h6 => absurd ⟨τ, h5, h6⟩ h
  have b1 : ∀ᶠ s : ℝ in 𝓝[<] (life v).toReal, (u₁ : ℝ) - (V d).start < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu₁)
  have b2 : ∀ᶠ s : ℝ in 𝓝[<] (life v).toReal, u₂ < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h3)
  have b3 : ∀ᶠ s : ℝ in 𝓝[<] (life v).toReal, s < (life v).toReal := self_mem_nhdsWithin
  obtain ⟨s, ⟨⟨s1, s2⟩, s3⟩, s4⟩ := (((b1.and b2).and ((Filter.eventually_all_finset A).2 hbad)).and b3).exists
  have hLt : 0 < (life v).toNNReal := by rw [← NNReal.coe_pos]; exact hLpos
  obtain ⟨σ, q1, q2, q3⟩ := P1848.jump_before H hv (τ := (life v).toNNReal) hLt le_rfl (u := s) s4
  have q2 : (σ : ℝ) < (life v).toReal := q2
  have hanti := kids_anti H S.apart d
  have hran := kids_range H hv
  obtain ⟨k, hk⟩ : |G (path v) σ| ∈ range fun k => perimOf ((x.primary.limit ω).tree (P873.child d k)) := hran ▸ ⟨σ, q3, rfl⟩
  have hkA : P873.child d k ∉ A := fun h => absurd (s3 _ h σ q3 hk) (not_le.2 q1)
  obtain ⟨w₀, hw₀, -⟩ := S.sam.tree.node (P873.child d k)
  have hsmall := hA (P873.child d k) ⟨hkA, w₀, hw₀⟩
  obtain ⟨j, c1, c2⟩ := T.cut d k
  have hj := cut_time hs N (fun τ hτ => by
      exact before_life hv1 (last_of H hv hτ))
    (S.sam.tree.ties d v hv) hanti hran c1 q3 hk.symm
  obtain ⟨w', hw', hw2⟩ := hF _ (T.touches c2)
  have hend : dist (F w') ((quantum D.1 (rootCaller D.1 true)).embed (target D.1 (rootCaller D.1 true) n)) < ε / 2 := by
    rw [hw2, hj]
    have h5 := h2 ((V d).start + σ) (by
        rw [← NNReal.coe_lt_coe, NNReal.coe_add]
        have : (u₁ : ℝ) - (V d).start < s := s1
        linarith) (by
        have : (σ : ℝ≥0∞) < life v := before_life hv1 q2
        rw [hlife, lt_tsub_iff_left] at this
        unfold Visit.branch at this
        rw [e2] at this
        exact_mod_cast this)
    unfold Visit.branch
    rw [← e1, e2]
    exact h5
  filter_upwards [h4 σ (lt_trans s2 q1) q2 q3 k hk] with i hi y hy
  obtain ⟨w, hw, h5⟩ := hi y hy
  have h6 : dist w w' ≤ δ / 2 := by
    refine closure_minimal (s := (x.primary.limit ω).cell (P873.child d k)) (t := {z | dist w z ≤ δ / 2}) (fun z hz => (hsmall w hw z hz).le)
      (isClosed_le (by fun_prop) continuous_const) hw'
  have h7 : dist (F (x.primary.placement ω i y)) (F w') < ε / 2 := hg (by linarith [dist_triangle (x.primary.placement ω i y) w w'])
  linarith [dist_triangle (F (x.primary.placement ω i y)) (F w') ((quantum D.1 (rootCaller D.1 true)).embed (target D.1 (rootCaller D.1 true) n))]

end CriticalFK.P1860
