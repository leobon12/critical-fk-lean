import CriticalFK.P1132Arc
import CriticalFK.P1132Local

/-! The countable test certifies an `ArcChart`, for every sample which passes it. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric
open MoT.S05M2 (rpt Disky rmap rinv)
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1132

/-- The Riemann map of a component from the half-plane. -/
def cht (V : Window) (c : ℚ × ℚ) (θ : ℚ) (z : ℂ) : ℂ := rmap V (rpt c) (mob θ z)

/-- The countable conditions on the open set `V = U ⊓ E`. -/
def Code (U V : Window) (c : ℚ × ℚ) (θ : ℚ) : Prop :=
  Disky V (rpt c) ∧ (xinf (points U) (cht V c θ) ≠ ⊥ ∧ xinf (points U) (cht V c θ) ≠ ⊤) ∧
    Touch (points U) (cht V c θ)

/-- The left end of the maximal ray. -/
def left (U V : Window) (c : ℚ × ℚ) (θ : ℚ) : ℝ := (xinf (points U) (cht V c θ)).toReal

/-- The chart with the maximal ray moved to `(0, ∞)`. -/
def sel (U V : Window) (c : ℚ × ℚ) (θ : ℚ) (z : ℂ) : ℂ := cht V c θ (z + (left U V c θ : ℂ))

theorem cht_conf {V : Window} {c : ℚ × ℚ} (h : Disky V (rpt c)) (θ : ℚ) :
    IsConformalBijection (cht V c θ) H (points (MoT.S05M2.cpt V (rpt c))) :=
  ⟨(MoT.S05M2.rmap_isNorm h).1.1.comp (mob_conf θ).1 (mob_conf θ).2.mapsTo,
    (MoT.S05M2.rmap_isNorm h).1.2.comp (mob_conf θ).2⟩

theorem shift_conf (s : ℝ) : IsConformalBijection (fun z : ℂ => z + (s : ℂ)) H H := by
  have him : ∀ (z : ℂ) (r : ℝ), z ∈ H → z + (r : ℂ) ∈ H := fun z r hz => by
    have hz : 0 < z.im := hz
    show 0 < (z + (r : ℂ)).im
    simpa using hz
  refine ⟨by fun_prop, fun z hz => him z s hz, fun z _ w _ e => add_right_cancel e, fun z hz => ?_⟩
  exact ⟨z + ((-s : ℝ) : ℂ), him z _ hz, by push_cast; ring⟩

theorem cert {U E : Window} (hb : Bornology.IsBounded (points U)) {c : ℚ × ℚ} {θ : ℚ}
    (h : Code U (U ⊓ E) c θ) :
    P1097.ArcChart U E (MoT.S05M2.cpt (U ⊓ E) (rpt c)) (sel U (U ⊓ E) c θ) := by
  set V := U ⊓ E with hV
  set W := MoT.S05M2.cpt V (rpt c) with hW
  set Φ := cht V c θ with hΦ
  set s := left U V c θ with hs
  obtain ⟨hD, ⟨hbot, htop⟩, hT⟩ := h
  have hsx : ((s : ℝ) : EReal) = xinf (points U) Φ := EReal.coe_toReal htop hbot
  have hconf := cht_conf hD θ
  have hΦc : ContinuousOn Φ H := hconf.1.continuousOn
  have hWV : points W ⊆ points V := connectedComponentIn_subset _ _
  have hne : (points U)ᶜ.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hn
    exact NormedSpace.unbounded_univ ℝ ℂ (hn ▸ hb)
  have hlim : ∀ y : ℝ, s < y → ∃ L ∈ points U, Tendsto Φ (𝓝[H] (y : ℂ)) (𝓝 L) := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := exists_ext (hsx ▸ EReal.coe_lt_coe_iff.2 hy)
    exact hx.limit hΦc (EReal.coe_lt_coe_iff.1 hxy)
  -- a boundary value is not in `E`
  have hoff : ∀ (y : ℝ) (L : ℂ), L ∈ points U → Tendsto Φ (𝓝[H] (y : ℂ)) (𝓝 L) → L ∉ points E := by
    intro y L hLU hL hLE
    have hneb : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_H y)
    have hLV : L ∈ points V := ⟨hLU, hLE⟩
    have hLW : L ∈ points W := by
      have h1 : points (MoT.S05M2.cpt V L) ∈ 𝓝 L :=
        (MoT.S05M2.cpt V L).isOpen.mem_nhds (mem_connectedComponentIn hLV)
      obtain ⟨z, hz, hzH⟩ := ((hL.eventually h1).and self_mem_nhdsWithin).exists
      have h2 : Φ z ∈ connectedComponentIn (points V) (rpt c) := hconf.2.mapsTo hzH
      have h3 : connectedComponentIn (points V) L = connectedComponentIn (points V) (Φ z) :=
        connectedComponentIn_eq hz
      show L ∈ connectedComponentIn (points V) (rpt c)
      rw [connectedComponentIn_eq h2, ← h3]
      exact mem_connectedComponentIn hLV
    obtain ⟨h1, h2, _⟩ := MoT.S05M2.rinv_spec hD
    have h3 : Tendsto (fun z => rinv V (rpt c) (Φ z)) (𝓝[H] (y : ℂ)) (𝓝 (rinv V (rpt c) L)) :=
      ((h1.1.differentiableAt (W.isOpen.mem_nhds hLW)).continuousAt.tendsto).comp hL
    have h4 : Tendsto (fun z => rinv V (rpt c) (Φ z)) (𝓝[H] (y : ℂ)) (𝓝 (mob θ y)) :=
      ((mob_tendsto θ y).mono_right nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun z hz => (h2 _ (mob_ball hz)).symm)
    have h5 := h1.2.mapsTo hLW
    rw [tendsto_nhds_unique h3 h4, mem_ball_zero_iff,
      mem_sphere_zero_iff_norm.1 (mob_sphere θ y)] at h5
    exact lt_irrefl _ h5
  have hcl : ∀ (y : ℝ) (L : ℂ), Tendsto Φ (𝓝[H] (y : ℂ)) (𝓝 L) → L ∈ closure (points E) := by
    intro y L hL
    have hneb : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_H y)
    exact mem_closure_of_tendsto hL (eventually_mem_nhdsWithin.mono fun z hz =>
      (hWV (hconf.2.mapsTo hz)).2)
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hfr : ∀ (O : Window) (L : ℂ), L ∈ closure (points O) → L ∉ points O →
      pt L ∈ frontier (onSphere O) := by
    intro O L h1 h2
    rw [(P38.sphereWindow_isOpen O).frontier_eq]
    refine ⟨image_closure_subset_closure_image hpt ⟨L, h1, rfl⟩, ?_⟩
    rintro ⟨w, hw, e⟩
    exact h2 (OnePoint.coe_injective e ▸ hw)
  choose! L hLU hL using hlim
  have hshift : ∀ x : ℝ, Tendsto (fun z : ℂ => z + (s : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] ((x + s : ℝ) : ℂ)) := by
    intro x
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => (shift_conf s).2.mapsTo hz⟩
    have : Continuous fun z : ℂ => z + (s : ℂ) := by fun_prop
    have h1 := this.tendsto (x : ℂ)
    rw [← Complex.ofReal_add] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine ⟨⟨hconf.1.comp (shift_conf s).1 (shift_conf s).2.mapsTo, hconf.2.comp (shift_conf s).2⟩,
    ⟨rpt c, hD.1, rfl⟩, fun x => pt (L (x + s)), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hx' : s < x + s := by linarith
    exact ⟨hfr E _ (hcl _ _ (hL _ hx')) (hoff _ _ (hLU _ hx') (hL _ hx')), ⟨_, hLU _ hx', rfl⟩⟩
  · exact (hpt.tendsto _).comp ((hL _ (by linarith : s < x + s)).comp (hshift x))
  · choose y hy m0 hm0 using hT
    have hys : ∀ j, s < y j := fun j => EReal.coe_lt_coe_iff.1 (hsx ▸ hy j)
    have hdist : ∀ j : ℕ, infDist (L (y j)) (points U)ᶜ ≤ 1 / ((j : ℝ) + 1) := by
      intro j
      have hseq : Tendsto (fun m : ℕ => ((y j : ℝ) : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
          atTop (𝓝[H] ((y j : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
        · have := (tendsto_const_nhds (x := ((y j : ℝ) : ℂ))).add
            (((Complex.continuous_ofReal.tendsto _).comp
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const Complex.I)
          rw [Complex.ofReal_zero, zero_mul, add_zero] at this
          exact this
        · have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          generalize 1 / ((m : ℝ) + 1) = r at h1
          show 0 < (((y j : ℝ) : ℂ) + (r : ℂ) * Complex.I).im
          simpa using h1
      exact le_of_tendsto (((continuous_infDist_pt _).tendsto _).comp ((hL _ (hys j)).comp hseq))
        (eventually_atTop.2 ⟨m0 j, fun m hm => hm0 j m hm⟩)
    obtain ⟨p, hp, φ, hφ, hlp⟩ := tendsto_subseq_of_bounded hb fun j => hLU _ (hys j)
    have hpU : p ∉ points U := by
      intro hpU
      have h0 : 0 < infDist p (points U)ᶜ :=
        (U.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).1 fun hn => hn hpU
      have h1 : infDist p (points U)ᶜ ≤ 0 :=
        le_of_tendsto_of_tendsto' (((continuous_infDist_pt _).tendsto p).comp hlp)
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
          fun j => hdist (φ j)
      linarith
    refine ⟨pt p, mem_closure_of_tendsto ((hpt.tendsto p).comp hlp) (Eventually.of_forall fun j => ?_),
      hfr U p hp hpU⟩
    refine ⟨y (φ j) - s, sub_pos.2 (hys _), ?_⟩
    simp only [sub_add_cancel, Function.comp_apply]

end CriticalFK.P1132
