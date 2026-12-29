import CriticalFK.P1437Planar

/-! P1437: short simple collars from short winding loops, with their insides, for one fixed
completed distance; and their transport under a change of coordinates. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal Classical
open LQGMetric.MetricGeometry QuantumZipper.CA.Topo
namespace CriticalFK.P1437

/-- Short simple loops with open connected inside in every neighbourhood of `z`. -/
def Collared (d : ST2.SphereDistance) (z : ST1.Sphere) : Prop :=
  ∀ V : Set ST1.Sphere, IsOpen V → z ∈ V → ∀ ε > 0,
    ∃ O : Set ST1.Sphere, ∃ γ : C(I, ST1.Sphere),
      IsOpen O ∧ IsConnected O ∧ z ∈ O ∧ closure O ⊆ V ∧ frontier O = range γ ∧
      γ 0 = γ 1 ∧ InjOn γ (Iio 1) ∧ ST2.curveLength d γ < ENNReal.ofReal ε

/-- The image of a chart curve on the sphere. -/
def lift {U : IGBlueprint.Window} (γ : C(I, U)) : C(I, ST1.Sphere) :=
  ⟨fun t => IGBlueprint.pt (γ t : ℂ),
    OnePoint.continuous_coe.comp (continuous_subtype_val.comp γ.continuous)⟩

/-- The metric step, with the chart as an abstract metric space inside the sphere. -/
theorem simple_loop_metric {S X : Type*} [MetricSpace S] [MetricSpace X] (j : X → S)
    (hj : ∀ x y, edist (j x) (j y) = edist x y) (f : C(X, ℂ)) (c : C(I, X))
    (hc : c 0 = c 1) (h0 : ∀ t, f (c t) ≠ 0) (θ : C(I, ℝ)) (hθ : θ 1 - θ 0 = 2 * Real.pi)
    (he : ∀ t, f (c t) = (‖f (c t)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I))
    (len : C(I, X) → ℝ≥0∞) (hlen : ∀ c, len c = eVariationOn (fun t => j (c t)) univ)
    {η : ℝ≥0∞} (hη : len c < η) :
    ∃ q : C(I, X), P03.EssentialLoop (range c) f q ∧ InjOn q (Iio 1) ∧ len q < η := by
  have hv (c : I → X) : eVariationOn (fun t => j (c t)) univ = eVariationOn c univ := by
    simp only [eVariationOn, hj]
  rw [hlen, hv] at hη
  obtain ⟨x, q, hq, hql, hqi⟩ := P03.exists_simple_essential_loop (isCompact_range c.continuous)
    f (by rintro _ ⟨t, rfl⟩; exact h0 t) c (essential_of_winding f c hc h0 θ hθ he)
    (hη.trans_le le_top)
  refine ⟨q.toContinuousMap, hq, hqi, ?_⟩
  rw [hlen, hv]
  rw [PositiveQMetric.pathLength_eq_variation_univ] at hql
  exact hql.trans_lt hη

theorem simple_loop {d : ST2.SphereDistance} (hd : ST2.CompletionAddsMarks d)
    {U : IGBlueprint.Window} (γ : C(I, U)) (p : ℂ) (hw : S02.WindsOne γ p) {η : ℝ≥0∞}
    (hη : ST2.curveLength d (lift γ) < η) :
    ∃ q : C(I, U), q 0 = q 1 ∧ InjOn q (Iio 1) ∧ range q ⊆ range γ ∧
      ST2.curveLength d (lift q) < η ∧
      ∃ h : ∀ t, (q t : ℂ) - p ≠ 0,
        loopDeg ⟨fun t => (q t : ℂ) - p, by fun_prop⟩ h ≠ 0 := by
  obtain ⟨m, ht, hm, _⟩ := hd
  let mS : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
  have hemb : @IsEmbedding U ST2.Sphere _ _ fun z : U => IGBlueprint.pt (z : ℂ) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  let mU : MetricSpace U := @IsEmbedding.comapMetricSpace U ST2.Sphere _ mS _ hemb
  let f : C(U, ℂ) := ⟨fun z => (z : ℂ) - p, by fun_prop⟩
  obtain ⟨h01, hne, θ, hθ, he⟩ := hw
  obtain ⟨q, hq, hqi, hql⟩ := @simple_loop_metric ST2.Sphere U mS mU
    (fun z => IGBlueprint.pt (z : ℂ)) (fun _ _ => rfl) f γ h01
    (fun t => sub_ne_zero.mpr (hne t)) θ hθ he
    (fun c => ST2.curveLength d (lift c))
    (fun c => (P525.curveLength_eq_pathLength d m ht hm (lift c)).trans
      (PositiveQMetric.pathLength_eq_variation_univ _)) η hη
  exact ⟨q, hq.2.1, hqi, hq.1, hql, hq.2.2.choose, hq.2.2.choose_spec⟩

/-- One short winding loop in each small disk of a chart gives simple collars at the centre. -/
theorem collared_of_loops {d : ST2.SphereDistance} (hd : ST2.CompletionAddsMarks d)
    {U : IGBlueprint.Window} (p : ℂ)
    (h : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ γ : C(I, U), S02.WindsOne γ p ∧
      (∀ t, ‖(γ t : ℂ) - p‖ < ε) ∧ ST2.curveLength d (lift γ) < ENNReal.ofReal η) :
    Collared d (IGBlueprint.pt p) := by
  intro V hV hz ε hε
  have hemb : IsOpenEmbedding (IGBlueprint.pt : ℂ → ST1.Sphere) := OnePoint.isOpenEmbedding_coe
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hV.preimage hemb.continuous).mem_nhds hz)
  obtain ⟨γ, hw, hγr, hγl⟩ := h r ε hr hε
  obtain ⟨q, h01, hi, hrange, hl, hne, hdeg⟩ := simple_loop hd γ p hw hγl
  let q' : C(I, ℂ) := ⟨fun t => (q t : ℂ), by fun_prop⟩
  obtain ⟨O, hO, hOc, hpO, hfr, hcl, hcomp⟩ := jordan_inside q' (congrArg Subtype.val h01)
    (fun s hs t ht h => hi hs ht (Subtype.ext h)) p _ (fun t => rfl) hne hdeg (r := r)
    (fun t => by obtain ⟨u, hu⟩ := hrange (mem_range_self t)
                 change ‖(q t : ℂ) - p‖ ≤ r
                 rw [← hu]; exact (hγr u).le)
  have hcl' : closure (IGBlueprint.pt '' O : Set ST1.Sphere) = IGBlueprint.pt '' closure O :=
    Subset.antisymm (closure_minimal (image_mono subset_closure)
      (hcomp.image hemb.continuous).isClosed) (image_closure_subset_closure_image hemb.continuous)
  have hOo : IsOpen (IGBlueprint.pt '' O : Set ST1.Sphere) := hemb.isOpenMap _ hO
  refine ⟨IGBlueprint.pt '' O, lift q, hOo, hOc.image _ hemb.continuous.continuousOn,
    mem_image_of_mem _ hpO, ?_, ?_, congrArg (fun z : U => (IGBlueprint.pt (z : ℂ) : ST1.Sphere)) h01,
    fun s hs t ht h => hi hs ht (Subtype.ext (hemb.injective h)), hl⟩
  · rw [hcl']
    rintro _ ⟨w, hw, rfl⟩
    exact hball (hcl hw)
  · rw [frontier, hOo.interior_eq, hcl', ← image_sdiff hemb.injective]
    have : closure O \ O = range q' := by rw [← hfr, frontier, hO.interior_eq]
    rw [this, ← range_comp]
    rfl

/-- Collars move with a change of coordinates. -/
theorem Collared.transport {d e : ST2.SphereDistance} (f : ST1.Sphere ≃ₜ ST1.Sphere)
    (h : ∀ x y, e (x, y) = d (f x, f y)) {z : ST1.Sphere} (hz : Collared d (f z)) :
    Collared e z := by
  intro V hV hzV ε hε
  obtain ⟨O, γ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hz (f.symm ⁻¹' V)
    (hV.preimage f.symm.continuous) (by simpa using hzV) ε hε
  refine ⟨f ⁻¹' O, ⟨fun t => f.symm (γ t), by fun_prop⟩, h1.preimage f.continuous, ?_, h3, ?_, ?_,
    congrArg f.symm h6, fun s hs t ht hst => h7 hs ht (f.symm.injective hst), ?_⟩
  · rw [← f.image_symm]
    exact h2.image _ f.symm.continuous.continuousOn
  · rw [← f.preimage_closure]
    intro w hw
    simpa using h4 hw
  · rw [← f.preimage_frontier, h5, ← f.image_symm, ← range_comp]
    rfl
  · refine lt_of_eq_of_lt ?_ h8
    unfold ST2.curveLength
    simp [h]

/-- The deterministic conclusion: small insides, and avoidance of any finite set. -/
theorem collars_of_collared {d : ST2.SphereDistance} (hd : ST2.CompletionAddsMarks d)
    (h : ∀ z, Collared d z) (E : Finset ST1.Sphere) : P525.MetricCollars d E := by
  refine ⟨hd, fun z V hV hz ε hε => ?_⟩
  have h0 : d (z, z) = 0 := by
    obtain ⟨m, _, hm, _⟩ := hd
    exact (hm z z).symm.trans (m.dist_self z)
  have hev : ∀ᶠ w in 𝓝 (z, z), |d w| < ε :=
    (d.continuous.abs.continuousAt (x := (z, z))).eventually_lt_const (by simpa [h0] using hε)
  obtain ⟨A, hA, hAz, B, hB, hBz, hAB⟩ : ∃ A : Set ST1.Sphere, IsOpen A ∧ z ∈ A ∧
      ∃ B : Set ST1.Sphere, IsOpen B ∧ z ∈ B ∧ ∀ u ∈ A, ∀ v ∈ B, |d (u, v)| < ε := by
    obtain ⟨A, B, hA, hAz, hB, hBz, hAB⟩ := mem_nhds_prod_iff'.mp hev
    exact ⟨A, hA, hAz, B, hB, hBz, fun u hu v hv => hAB (mk_mem_prod hu hv)⟩
  have hF : IsClosed ((E : Set ST1.Sphere) \ {z}) := (E.finite_toSet.sdiff).isClosed
  obtain ⟨O, γ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h z (V ∩ (A ∩ B) ∩ ((E : Set ST1.Sphere) \ {z})ᶜ)
    ((hV.inter (hA.inter hB)).inter hF.isOpen_compl) ⟨⟨hz, hAz, hBz⟩, fun hh => hh.2 rfl⟩ ε hε
  refine ⟨O, γ, h1, h2, h3, fun w hw => (h4 hw).1.1, h5, h6, h7, fun t ht => ?_, h8,
    fun u hu v hv => hAB u (h4 (subset_closure hu)).1.2.1 v (h4 (subset_closure hv)).1.2.2⟩
  have hfr : γ t ∈ frontier O := h5 ▸ mem_range_self t
  refine (h4 (frontier_subset_closure hfr)).2 ⟨ht, fun hz' => ?_⟩
  rw [mem_singleton_iff] at hz'
  rw [frontier, h1.interior_eq] at hfr
  exact hfr.2 (hz' ▸ h3)

end CriticalFK.P1437
