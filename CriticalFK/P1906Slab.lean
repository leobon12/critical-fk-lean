import CriticalFK.P1906Cont
import CriticalFK.P1906Line
import CriticalFK.P1906Tree
import CriticalFK.P1908

/-! P1906: **the free pair of area nearly one** (`SlabLimit`): the window of areas shrinks to one, and the pair gets the law `unitFans`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S48 P661 P534 H23
open P1637 (Core coreTree coreLaw)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Sign and fans of a pair. -/
def rest (Φ : FanSpace T Z) : Measure (Bool × (Bool → Z)) := fairBit.prod (Measure.pi fun _ : Bool => Φ.law)

/-- Total area of the two disks with unit boundary. -/
def bare (Φ : FanSpace T Z) (z : Bool → Z) : ℝ := (Φ.rooted (z false) []).totalArea + (Φ.rooted (z true) []).totalArea

def massInv : ℝ≥0∞ := ((volume.withDensity dens) univ)⁻¹

theorem mixed_eq : mixedLength = massInv • volume.withDensity dens := rfl

theorem dens_measurable : Measurable dens := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem massInv_ne : massInv ≠ 0 ∧ massInv ≠ ⊤ := by
  have h := P1361.mixedLength_prob.measure_univ
  rw [mixed_eq, Measure.smul_apply, smul_eq_mul] at h
  constructor
  · intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
  · intro h0
    have h1 : (volume.withDensity dens) univ = 0 := by simpa [massInv] using h0
    rw [h1, mul_zero] at h; exact zero_ne_one h

theorem mixed_lintegral (f : ℝ → ℝ≥0∞) : ∫⁻ u, f u ∂mixedLength = massInv * ∫⁻ u, dens u * f u := by
  rw [mixed_eq, lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul_non_measurable _ dens_measurable]
  · rfl
  · exact ae_of_all _ fun u => by unfold dens; split_ifs <;> simp

/-- The pair as sign and fans, and the length. -/
def join (p : (Bool × (Bool → Z)) × ℝ) : Core Z := (p.1.1, p.2, p.1.2)

theorem join_law {Φ : FanSpace T Z} (h : IsFan Φ) : MeasurePreserving (join (Z := Z)) ((rest Φ).prod mixedLength) (coreLaw Φ) := by
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have s1 := P1699.fairBit_prob
  have s2 := P1361.mixedLength_prob
  have a1 := measurePreserving_prodAssoc fairBit (Measure.pi fun _ : Bool => Φ.law) mixedLength
  have a2 := (MeasurePreserving.id fairBit).prod (Measure.measurePreserving_swap (μ := Measure.pi fun _ : Bool => Φ.law) (ν := mixedLength))
  exact a2.comp a1

/-- The value at area one, with its density. -/
def atOne (Φ : FanSpace T Z) (F : Core Z → ℝ≥0) (y : Bool × (Bool → Z)) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / √(bare Φ y.2) * Real.exp (-(1 / √(bare Φ y.2)) - 1 / (1 / √(bare Φ y.2)))) * F (y.1, 1 / √(bare Φ y.2), y.2)

theorem bare_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) : Measurable (bare Φ) := by
  have m : Measurable fun z => (Φ.rooted z []).totalArea := P494.measurable_totalArea.comp (P1699.rooted_law h h0).1
  exact (m.comp (measurable_pi_apply false)).add (m.comp (measurable_pi_apply true))

theorem slab_measurable {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) (δ : ℝ) : MeasurableSet (slab Φ δ) := by
  have m : Measurable fun q : Core Z => q.2.1 ^ 2 * bare Φ q.2.2 := (measurable_snd.fst.pow_const 2).mul ((bare_measurable h h0).comp measurable_snd.snd)
  exact (measurableSet_le measurable_const m).inter (measurableSet_le m measurable_const)

theorem bare_pos {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) : ∀ᵐ y ∂rest Φ, 0 < bare Φ y.2 := by
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have s1 := P1699.fairBit_prob
  unfold rest
  refine (Measure.quasiMeasurePreserving_snd (μ := fairBit) (ν := Measure.pi fun _ : Bool => Φ.law)).ae (p := fun z => 0 < bare Φ z) ?_
  have a1 := ae_of_ae_map (P1908.rootsAt_measurable h h0).aemeasurable ((P1908.rootsAt_law h h0).symm ▸ P1699.positive_area)
  rw [← putSide_law Φ.law false]
  refine (ae_map_iff (putSide_measurable false).aemeasurable (measurableSet_lt measurable_const (bare_measurable h h0))).2 ?_
  filter_upwards [a1] with z hz using hz

/-- The integral over the slab, divided by its width. -/
theorem slab_tendsto {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) {F : Core Z → ℝ≥0} (hm : AEMeasurable (fun q => (F q : ℝ≥0∞)) (coreLaw Φ))
    (h1 : ∀ q, F q ≤ 1) (hF : ∀ᵐ y ∂rest Φ, ContinuousAt (fun u => F (y.1, u, y.2)) (1 / √(bare Φ y.2))) :
    Tendsto (fun δ : ℝ => (ENNReal.ofReal δ)⁻¹ * ∫⁻ q in slab Φ δ, F q ∂coreLaw Φ) (𝓝[>] 0) (𝓝 (massInv * (ENNReal.ofReal (1 / 2) * ∫⁻ y, atOne Φ F y ∂rest Φ))) := by
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have s1 := P1699.fairBit_prob
  have s2 := P1361.mixedLength_prob
  have s3 : IsProbabilityMeasure (rest Φ) := by unfold rest; infer_instance
  let I : ℝ → Bool × (Bool → Z) → ℝ≥0∞ := fun δ y => ∫⁻ u, (slab Φ δ).indicator (fun q => (F q : ℝ≥0∞)) (y.1, u, y.2) ∂mixedLength
  have mi : ∀ δ, AEMeasurable (fun p : (Bool × (Bool → Z)) × ℝ => (slab Φ δ).indicator (fun q => (F q : ℝ≥0∞)) (join p)) ((rest Φ).prod mixedLength) := fun δ =>
    (hm.indicator (slab_measurable h h0 δ)).comp_quasiMeasurePreserving (join_law h).quasiMeasurePreserving
  have e1 : ∀ δ, ∫⁻ q in slab Φ δ, F q ∂coreLaw Φ = ∫⁻ y, I δ y ∂rest Φ := fun δ => by
    rw [← lintegral_indicator (slab_measurable h h0 δ), ← (join_law h).map_eq,
      lintegral_map' (by rw [(join_law h).map_eq]; exact hm.indicator (slab_measurable h h0 δ)) (join_law h).measurable.aemeasurable, lintegral_prod _ (mi δ)]
    rfl
  have mI : ∀ δ, AEMeasurable (I δ) (rest Φ) := fun δ => (mi δ).lintegral_prod_right'
  have e2 : ∀ δ y, I δ y = massInv * ∫⁻ u, dens u * (lens (bare Φ y.2) δ).indicator (fun u => (F (y.1, u, y.2) : ℝ≥0∞)) u := fun δ y => by
    simp only [I]
    rw [mixed_lintegral]; rfl
  obtain ⟨c0, ct⟩ := massInv_ne
  have goal : massInv * (ENNReal.ofReal (1 / 2) * ∫⁻ y, atOne Φ F y ∂rest Φ) = ∫⁻ y, massInv * (ENNReal.ofReal (1 / 2) * atOne Φ F y) ∂rest Φ := by
    rw [lintegral_const_mul' _ _ ct, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [goal]
  have e3 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∫⁻ y, (ENNReal.ofReal δ)⁻¹ * I δ y ∂rest Φ = (ENNReal.ofReal δ)⁻¹ * ∫⁻ q in slab Φ δ, F q ∂coreLaw Φ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [e1, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hδ).ne')]
  refine Tendsto.congr' e3 ?_
  refine tendsto_of_seq_tendsto fun d hd => ?_
  have hd0 : ∀ᶠ n in atTop, 0 < d n := hd.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd0
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hd' := hd.comp (tendsto_add_atTop_nat N)
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => massInv) (fun n => (mI _).const_mul _) (fun n => ?_) (by simp [ct]) ?_
  · have hδ := hN (n + N) (Nat.le_add_left _ _)
    filter_upwards [bare_pos h h0] with y hy
    rw [e2, mul_left_comm]
    exact mul_le_of_le_one_right zero_le (line_bound hy hδ fun u => by exact_mod_cast h1 _)
  · filter_upwards [bare_pos h h0, hF] with y hy hc
    simp only [e2, mul_left_comm _ massInv]
    exact (ENNReal.Tendsto.const_mul (line_limit hy hc) (.inr ct)).comp hd'

/-- The value at area one is the mean over `unitFans`. -/
theorem atOne_eq {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) {F : Core Z → ℝ≥0} (hm : AEMeasurable (fun q => (F q : ℝ≥0∞)) (unitFans Φ)) :
    ∫⁻ y, atOne Φ F y ∂rest Φ = P1908.raw univ * ∫⁻ q, F q ∂unitFans Φ := by
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have s1 := P1699.fairBit_prob
  have m := P1908.withLength_measurable h h0
  have hr0 := P1908.raw_mass
  have hrt := P1908.raw_finite
  have pf : IsProbabilityMeasure (S09.normalizedFinite (P1908.fans Φ)) := P1908.normalized_prob (P1908.fans_mass h h0 ▸ hr0) (P1908.fans_mass h h0 ▸ hrt)
  have ff : IsFiniteMeasure (P1908.fans Φ) := ⟨(P1908.fans_mass h h0 ▸ hrt : P1908.fans Φ univ ≠ ⊤).lt_top⟩
  -- both sides over the sign and two fans
  let ψ : Bool × (Z × Z) → Core Z := fun p => (p.1, P1908.withLength Φ p.2)
  have mψ : Measurable ψ := measurable_fst.prodMk (m.comp measurable_snd)
  have mw : Measurable fun z : Z × Z => unitWeight (rootsAt Φ z) := P1908.unitWeight_measurable.comp (P1908.rootsAt_measurable h h0)
  have mw' : Measurable fun p : Bool × (Z × Z) => unitWeight (rootsAt Φ p.2) := mw.comp measurable_snd
  have hU : unitFans Φ = (fairBit.prod (S09.normalizedFinite (P1908.fans Φ))).map ψ := by
    have := Measure.map_prod_map fairBit (S09.normalizedFinite (P1908.fans Φ)) measurable_id m
    rw [Measure.map_id] at this
    exact this
  have hN : fairBit.prod (S09.normalizedFinite (P1908.fans Φ)) = (P1908.raw univ)⁻¹ • (fairBit.prod (Φ.law.prod Φ.law)).withDensity fun p => unitWeight (rootsAt Φ p.2) := by
    rw [S09.normalizedFinite, P1908.fans_mass h h0, Measure.prod_smul_right]
    congr 1
    exact prod_withDensity_right mw
  have hR : rest Φ = (fairBit.prod (Φ.law.prod Φ.law)).map fun p => (p.1, putSide false p.2.1 p.2.2) := by
    have := Measure.map_prod_map fairBit (Φ.law.prod Φ.law) measurable_id (putSide_measurable (Z := Z) false)
    rw [Measure.map_id, putSide_law] at this
    exact this
  have mR : Measurable fun p : Bool × (Z × Z) => (p.1, putSide false p.2.1 p.2.2) := measurable_fst.prodMk ((putSide_measurable false).comp measurable_snd)
  have hz : ∀ p : Bool × (Z × Z), atOne Φ F (p.1, putSide false p.2.1 p.2.2) = unitWeight (rootsAt Φ p.2) * F (ψ p) := fun p => rfl
  -- measurability at the image
  have hq : AEMeasurable (fun p => (F (ψ p) : ℝ≥0∞)) (fairBit.prod (S09.normalizedFinite (P1908.fans Φ))) := (hU ▸ hm).comp_measurable mψ
  have hq' : AEMeasurable (fun p => (F (ψ p) : ℝ≥0∞)) ((fairBit.prod (Φ.law.prod Φ.law)).withDensity fun p => unitWeight (rootsAt Φ p.2)) := by
    rw [hN] at hq
    exact hq.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 hrt))
  have hpos : ∀ᵐ p ∂fairBit.prod (Φ.law.prod Φ.law), unitWeight (rootsAt Φ p.2) ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := fairBit) (ν := Φ.law.prod Φ.law)).ae
      (ae_of_ae_map (P1908.rootsAt_measurable h h0).aemeasurable ((P1908.rootsAt_law h h0).symm ▸ P1908.unitWeight_pos))
  have hq2 : AEMeasurable (fun p => (F (ψ p) : ℝ≥0∞)) (fairBit.prod (Φ.law.prod Φ.law)) :=
    hq'.mono_ac (withDensity_absolutelyContinuous' (mw.comp measurable_snd).aemeasurable hpos)
  have right : ∫⁻ q, F q ∂unitFans Φ = (P1908.raw univ)⁻¹ * ∫⁻ p, unitWeight (rootsAt Φ p.2) * F (ψ p) ∂fairBit.prod (Φ.law.prod Φ.law) := by
    rw [hU, lintegral_map' (hU ▸ hm) mψ.aemeasurable, hN, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ mw' (ae_of_all _ fun p => ENNReal.ofReal_lt_top)]
    rfl
  -- the map putSide is a measurable equivalence
  let e : Bool × (Z × Z) ≃ᵐ Bool × (Bool → Z) :=
    { toFun := fun p => (p.1, putSide false p.2.1 p.2.2)
      invFun := fun p => (p.1, p.2 false, p.2 true)
      left_inv := fun p => by simp [putSide]
      right_inv := fun p => by
        refine Prod.ext rfl (funext fun b => ?_)
        cases b <;> simp [putSide]
      measurable_toFun := mR
      measurable_invFun := measurable_fst.prodMk (((measurable_pi_apply false).comp measurable_snd).prodMk ((measurable_pi_apply true).comp measurable_snd)) }
  have left : ∫⁻ y, atOne Φ F y ∂rest Φ = ∫⁻ p, unitWeight (rootsAt Φ p.2) * F (ψ p) ∂fairBit.prod (Φ.law.prod Φ.law) := by
    rw [hR]
    exact lintegral_map_equiv (atOne Φ F) e
  rw [left, right, ← mul_assoc, ENNReal.mul_inv_cancel hr0 hrt, one_mul]

/-- **`SlabLimit`.** -/
theorem slab_limit : SlabLimit := by
  intro Ω Z _ _ _ _ T Φ h h0 G hG h1
  have hu := (P1908.Gap3_of Ω Z T Φ h h0).1
  have pu := hu.prob
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have s1 := P1699.fairBit_prob
  have mG : Measurable fun t => (G (eraseRoot t) : ℝ≥0∞) := (hG.comp eraseRoot_continuous).measurable.coe_nnreal_ennreal
  have reg : ∀ᵐ y ∂rest Φ, ∀ s a, S07.CornerRegular (Φ.path (y.2 s) a) := by
    unfold rest
    refine (Measure.quasiMeasurePreserving_snd (μ := fairBit) (ν := Measure.pi fun _ : Bool => Φ.law)).ae (p := fun z => ∀ s a, S07.CornerRegular (Φ.path (z s) a)) ?_
    refine ae_all_iff.2 fun s => ?_
    refine (Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (p := fun z => ∀ a, S07.CornerRegular (Φ.path z a)) ?_
    exact (side_good fanNodes h).mono fun z hz => hz.1.regular
  have t1 := slab_tendsto h h0 (F := fun q => G (eraseRoot (coreTree Φ q))) (mG.comp_aemeasurable (P1854.tree_meas h)) (fun q => h1 _) (by
    filter_upwards [reg, bare_pos h h0] with y a1 a2
    exact (hG.comp eraseRoot_continuous).continuousAt.comp (f := fun u => coreTree Φ (y.1, u, y.2)) (coreTree_continuousAt a1 y.1 (by positivity)))
  have t2 := slab_tendsto h h0 (F := fun _ => 1) aemeasurable_const (fun q => le_rfl) (ae_of_all _ fun y => continuousAt_const)
  rw [atOne_eq h h0 (mG.comp_aemeasurable (tree_unit hu h))] at t1
  rw [atOne_eq h h0 aemeasurable_const] at t2
  obtain ⟨c0, ct⟩ := massInv_ne
  have hr0 := P1908.raw_mass
  have hrt := P1908.raw_finite
  set J := ∫⁻ q, (G (eraseRoot (coreTree Φ q)) : ℝ≥0∞) ∂unitFans Φ
  have hJ : J ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun q => (by exact_mod_cast h1 _ : (G (eraseRoot (coreTree Φ q)) : ℝ≥0∞) ≤ 1)).trans ?_)
    simp
  have hh0 : ENNReal.ofReal (1 / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  set K := massInv * (ENNReal.ofReal (1 / 2) * P1908.raw univ) with hK
  have hK0 : K ≠ 0 := mul_ne_zero c0 (mul_ne_zero hh0 hr0)
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top ct (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrt)
  have k1 : massInv * (ENNReal.ofReal (1 / 2) * (P1908.raw univ * J)) = K * J := by rw [hK]; ring
  have k2 : massInv * (ENNReal.ofReal (1 / 2) * (P1908.raw univ * ∫⁻ q, ((1 : ℝ≥0) : ℝ≥0∞) ∂unitFans Φ)) = K := by simp [hK]
  rw [k1] at t1
  rw [k2] at t2
  have t3 := ENNReal.Tendsto.mul (tendsto_inv_iff.2 t2) (.inr (ENNReal.mul_ne_top hKt hJ)) t1 (.inr (ENNReal.inv_ne_top.2 hK0))
  rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul] at t3
  refine t3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have d0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have dt : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
  have e : ∫⁻ q in slab Φ δ, ((1 : ℝ≥0) : ℝ≥0∞) ∂coreLaw Φ = coreLaw Φ (slab Φ δ) := by simp
  rw [e, ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.2 dt)) (.inl (ENNReal.inv_ne_top.2 d0)), inv_inv]
  calc _ = (ENNReal.ofReal δ * (ENNReal.ofReal δ)⁻¹) * ((coreLaw Φ (slab Φ δ))⁻¹ * ∫⁻ q in slab Φ δ, G (eraseRoot (coreTree Φ q)) ∂coreLaw Φ) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel d0 dt, one_mul]

end CriticalFK.P1906
#print axioms CriticalFK.P1906.slab_limit
