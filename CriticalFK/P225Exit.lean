import CriticalFK.P225Cap
import CriticalFK.P225Mean
import CriticalFK.S11DefsProtection

/-!
# P225: the failure of compatibility

`tc_true`, `tc_art`: the two target components in the coordinates of the two half-planes. `sign_fail`: if at the time when the path reads
the line at `x` in the artificial coordinate it reads the line on the other side of the root in the true coordinate, then the two
target components differ near this point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11

/-- The chart of the target component of the true past `A`. -/
structure TrueSide (U : Window) (f ψ : SphereMap) (A : Set Sph) (R : Region) : Prop where
  ext : Extended ψ half R
  comp : IsComp (onSphere U \ A) R
  cof : ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∃ v : ℂ, M < ‖v‖ ∧ v ∈ H ∧ ψ (pt v) = f (pt ((n + 1 : ℕ) * Complex.I))

theorem comp_absorb {F U S : Set Sph} (hU : IsComp F U) (hS : IsPreconnected S) (h1 : S ⊆ F) (h2 : (S ∩ U).Nonempty) : S ⊆ U := by
  obtain ⟨z, -, h⟩ := hU
  obtain ⟨q, hq, hq'⟩ := h2
  rw [h] at hq' ⊢
  rw [connectedComponentIn_eq hq']
  exact hS.subset_connectedComponentIn hq h1

theorem inv_cont {ψ : SphereMap} {R : Region} (h : Extended ψ half R) : ContinuousOn (InverseOn ψ half) R := by
  exact MoT.Items.Sup.inv_cont h

variable {U : Window} {f ψ φ : SphereMap} {A : Set Sph} {R D : Region}

/-- At the cut the true target component is in the image of the chart. -/
theorem TrueSide.tc_sub (T : TrueSide U f ψ A R) {a : DirectedPortion} (ha : a.trace = A) : targetComponent U f a ⊆ R := by
  intro x hx
  unfold targetComponent at hx
  obtain ⟨N, hx⟩ := mem_iUnion.1 hx
  obtain ⟨n, hnN, v, -, hv, e⟩ := ((eventually_ge_atTop N).and (T.cof 0)).exists
  have h1 := mem_iInter₂.1 hx n hnN
  rw [ha] at h1
  refine comp_absorb T.comp isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    ⟨f (pt ((n + 1 : ℕ) * Complex.I)), ?_, ?_⟩ h1
  · exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, h1⟩)
  · rw [← e]; exact T.ext.1.2.2.1.mapsTo ⟨v, hv, rfl⟩

/-- After the cut. -/
theorem TrueSide.tc_true (T : TrueSide U f ψ A R) {u : Word} {Y : Stage} {s : ℝ≥0} (C : CutAt u Y s) {a : DirectedPortion}
    (ha : a.trace = A ∪ ψ '' (Y.segment s).trace) : targetComponent U f a ⊆ ψ '' C.im := by
  intro x hx
  unfold targetComponent at hx
  obtain ⟨N, hx⟩ := mem_iUnion.1 hx
  obtain ⟨M, -, hM⟩ := C.far
  obtain ⟨n, hnN, v, hvM, hv, e⟩ := ((eventually_ge_atTop N).and (T.cof M)).exists
  have h1 := mem_iInter₂.1 hx n hnN
  set S := connectedComponentIn (onSphere U \ a.trace) (f (pt ((n + 1 : ℕ) * Complex.I))) with hS
  have h2 : f (pt ((n + 1 : ℕ) * Complex.I)) ∈ S := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨x, h1⟩)
  have h3 : S ⊆ onSphere U \ a.trace := connectedComponentIn_subset _ _
  have hvR : ψ (pt v) ∈ R := T.ext.1.2.2.1.mapsTo ⟨v, hv, rfl⟩
  have h4 : S ⊆ R := comp_absorb T.comp isPreconnected_connectedComponentIn
    (h3.trans (sdiff_subset_sdiff_right (by rw [ha]; exact subset_union_left))) ⟨_, h2, e ▸ hvR⟩
  have hinv : ∀ q ∈ S, InverseOn ψ half q ∈ half ∧ ψ (InverseOn ψ half q) = q := fun q hq => MoT.Items.Sup.inv_mem T.ext (h4 hq)
  have h5 : InverseOn ψ half '' S ⊆ C.im := by
    refine C.absorb (isPreconnected_connectedComponentIn.image _ ((inv_cont T.ext).mono h4)) ?_ ⟨pt v, ⟨_, h2, ?_⟩, hM v hv hvM⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(hinv q hq).1, fun h => (h3 hq).2 ?_⟩
      rw [ha]; exact Or.inr ⟨_, h, (hinv q hq).2⟩
    · have := hinv _ h2
      exact T.ext.1.2.2.1.injOn this.1 ⟨v, hv, rfl⟩ (by rw [this.2, e])
  exact ⟨_, h5 ⟨x, h1, rfl⟩, (hinv x h1).2⟩

/-- The artificial target component. -/
theorem tc_art {Dw : Window} (hφ : Extended φ half (onSphere Dw)) {w : Word} {X : Stage} {r : ℝ≥0} (C : CutAt w X r) {a : DirectedPortion}
    (ha : a.trace = φ '' (X.segment r).trace) : φ '' C.im ⊆ targetComponent Dw φ a := by
  obtain ⟨M, hM0, hM⟩ := C.far
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have h0 : ∀ n ≥ N, pt ((n + 1 : ℕ) * Complex.I) ∈ C.im := fun n hn => by
    refine hM _ ?_ ?_
    · show 0 < (((n + 1 : ℕ) : ℂ) * Complex.I).im
      simp; positivity
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
  have h1 : IsPreconnected (φ '' C.im) := C.im_pre.image _ ((hφ.2.mono subset_closure).mono fun q hq => (C.im_sub hq).1)
  have h2 : φ '' C.im ⊆ onSphere Dw \ a.trace := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' := C.im_sub hq
    have hD := hφ.1.2.2.1.mapsTo hq'.1
    refine ⟨hD, fun h => ?_⟩
    rw [ha] at h
    obtain ⟨q', h3, h4⟩ := h
    have h5 : q' ∈ half := MoT.Items.Sup.half_of hφ (C.geo.sub h3) (h4 ▸ hD)
    exact hq'.2 (hφ.1.2.2.1.injOn h5 hq'.1 h4 ▸ h3)
  intro x hx
  refine mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => h1.subset_connectedComponentIn ⟨_, h0 n hn, rfl⟩ h2 hx⟩

/-- At the start the artificial target component is the whole domain. -/
theorem tc_start {Dw : Window} (hφ : Extended φ half (onSphere Dw)) {a : DirectedPortion} (ha : Disjoint a.trace (onSphere Dw)) :
    onSphere Dw ⊆ targetComponent Dw φ a := by
  intro x hx
  refine mem_iUnion.2 ⟨0, mem_iInter₂.2 fun n _ => ?_⟩
  have h1 : pt ((n + 1 : ℕ) * Complex.I) ∈ half := ⟨((n + 1 : ℕ) : ℂ) * Complex.I, (by show 0 < (((n + 1 : ℕ) : ℂ) * Complex.I).im; simp; positivity), rfl⟩
  have h2 : onSphere Dw ⊆ onSphere Dw \ a.trace := fun y hy => ⟨hy, fun h => disjoint_left.1 ha h hy⟩
  exact hφ.1.2.1.2.isPreconnected.subset_connectedComponentIn (hφ.1.2.2.1.mapsTo h1) h2 hx

/-- **The wrong side.** -/
theorem sign_fail {Dw : Window} {W : Set ℂ} {J : Set ℝ} (T : TrueSide U f ψ A R) (C : Chg φ ψ (onSphere Dw) R W J)
    {w u : Word} {X Y : Stage} {r s : ℝ≥0} (CX : CutAt w X r) (CY : CutAt u Y s) {a b : DirectedPortion}
    (ha : a.trace = A ∪ ψ '' (Y.segment s).trace) (hb : b.trace = φ '' (X.segment r).trace)
    {x y : ℝ} (hxJ : x ∈ J) (hx : X.η r = x) (hy : Y.η s = y) (hp : mvS φ ψ W x ≠ pole) (hxy : (mv φ ψ W x).re = y)
    {e : Side} (hxe : x ∈ e.ray) (hye : y ∈ e.opp.ray)
    (hav : ∀ t ∈ J, mvS φ ψ W t ≠ pole → realPt t ∉ (X.segment r).trace → realPt (mv φ ψ W t).re ∉ (Y.segment s).trace)
    (hc : ∃ O : Set Sph, IsOpen O ∧ φ (realPt x) ∈ O ∧ targetComponent U f a ∩ O = targetComponent Dw φ b ∩ O) : False := by
  obtain ⟨O, hO, hxO, hOe⟩ := hc
  obtain ⟨r₀, hr₀, h1, h2, h3, h4, -⟩ := C.near hxJ hp
  have hφc : Continuous fun t : ℝ => φ (realPt t) := continuousOn_univ.1
    (C.A.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun t _ => N9_8.realPt_mem_closure_half t)
  have hx0 : x ∈ Ioo (x - r₀) (x + r₀) := ⟨by linarith, by linarith⟩
  have hΦc : ContinuousAt (fun t : ℝ => (mv φ ψ W t).re) x := by
    have h6 := C.mv_cont _ ⟨Or.inr ⟨x, hxJ, rfl⟩, hp⟩
    have h7 : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 x) (𝓝[{z | z ∈ W ∪ Complex.ofReal '' J ∧ mvS φ ψ W z ≠ pole}] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto x, ?_⟩
      filter_upwards [Ioo_mem_nhds hx0.1 hx0.2] with t ht
      exact ⟨Or.inr ⟨t, h2 ht, rfl⟩, h3 t ht⟩
    exact (Complex.continuous_re.tendsto _).comp (h6.tendsto.comp h7)
  have hev : ∀ᶠ t in 𝓝 x, t ∈ Ioo (x - r₀) (x + r₀) ∧ φ (realPt t) ∈ O ∧ 0 < e.opp.sign * (mv φ ψ W t).re :=
    Filter.Eventually.and (Ioo_mem_nhds hx0.1 hx0.2) ((hφc.continuousAt.eventually (hO.mem_nhds hxO)).and
      ((continuousAt_const.mul hΦc).eventually (lt_mem_nhds (by show 0 < e.opp.sign * (mv φ ψ W x).re; rw [hxy]; exact hye))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨t, htd, htx⟩ : ∃ t, dist t x < δ ∧ e.sign * x < e.sign * t := by
    refine ⟨x + e.sign * (δ / 2), ?_, ?_⟩
    · rw [Real.dist_eq, add_sub_cancel_left, abs_mul]; 
      have h7 : |e.sign| = 1 := by cases e <;> simp [Side.sign]
      rw [h7, one_mul, abs_of_pos (by linarith)]; linarith
    · rw [mul_add, sign_mul]; linarith
  obtain ⟨ht, htO, hts⟩ := hball htd
  have hord : e.opp.sign * (mv φ ψ W t).re < e.opp.sign * y := by
    rw [← hxy]
    cases e
    · have : (mv φ ψ W t).re < (mv φ ψ W x).re := h4 ht hx0 (by simp only [Side.sign] at htx; linarith)
      simpa [Side.opp, Side.sign] using this
    · have : (mv φ ψ W x).re < (mv φ ψ W t).re := h4 hx0 ht (by simp only [Side.sign] at htx; linarith)
      simpa [Side.opp, Side.sign] using this
  have hnt := hav t (h2 ht) (h3 t ht) (CX.outer hx hxe htx)
  refine CY.hidden hy hord hts hnt ?_
  -- the points near `t`
  obtain ⟨ρ, hρ, h5⟩ := CX.outer_nhd hx hxe htx
  obtain ⟨ρ', hρ', h6, -⟩ := C.nhd t (h2 ht)
  have hlim : Tendsto (fun z => φ (pt z)) (𝓝[H] (t : ℂ)) (𝓝 (φ (realPt t))) := C.phi_lim t
  have hne : NeBot (𝓝[H] (t : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (real_closure_H t)
  have hl2 : Tendsto (fun z => pre φ ψ z) (𝓝[H] (t : ℂ)) (𝓝 (realPt (mv φ ψ W t).re)) := by
    rw [(C.mv_real (h2 ht) (h3 t ht)).1]; exact (C.lim (h2 ht)).1
  refine mem_closure_of_tendsto hl2 ?_
  filter_upwards [hlim.eventually (hO.mem_nhds htO), inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)),
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ'))] with z hz hz1 hz2
  have h7 : φ (pt z) ∈ targetComponent U f a := (hOe.symm.subset ⟨tc_art C.A CX hb ⟨_, h5 z hz1, rfl⟩, hz⟩).1
  obtain ⟨q, hq, h8⟩ := T.tc_true CY ha h7
  obtain ⟨h9, h10⟩ := C.pre_mem (h6 hz2)
  rwa [← T.ext.1.2.2.1.injOn (CY.im_sub hq).1 h9 (h8.trans h10.symm)]

end CriticalFK.P225
