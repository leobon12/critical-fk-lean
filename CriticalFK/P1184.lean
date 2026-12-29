import CriticalFK.P1081Plan
import CriticalFK.P1132Meas
import CriticalFK.P1184Geom
import CriticalFK.P1184Reveal
import CriticalFK.P1184Trace

/-! P1184: `P1081.Gap5`. In a bounded parent one component of the intersection
with the physical other side is selected, with the marked arc on the positive ray;
the field on the other components is revealed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open MoT.S05M2 (rpt)
open scoped Classical ENNReal
namespace CriticalFK.P1184
open S10 P1081 P1132

variable {D : SphereSample}

/-- The intersection of the parent with the physical other side. -/
def meet (M : SphereIntersection D) (ω : D.Ω) : Window := D.U ⊓ sideWindow (M.other ω) M.side

/-- The success event with a fixed rational code. -/
def good (M : SphereIntersection D) (c : ℚ × ℚ) (θ : ℚ) : Set D.Ω :=
  M.G ∩ meet M ⁻¹' {V | Code D.U V c θ}

theorem good_meas (M : SphereIntersection D) (c : ℚ × ℚ) (θ : ℚ) :
    MeasurableSet[M.record] (good M c θ) := by
  have h1 := M.full.success
  have h2 := M.full.om
  exact @MeasurableSet.inter _ M.record _ _ h1 (h2 (measurableSet_code D.U c θ))

/-- The excess in a random chart is measurable for the enlarged record. -/
theorem excess_meas {Ω : Type} [MeasurableSpace Ω] {U : Window} {k : Ω → Fld U}
    {chart : Ω → ℂ → ℂ} (hk : Measurable k) (hc : Measurable chart) (σ c K : ℝ) :
    Measurable fun ω z => σ * (P1134.rdJ (k ω) (chart ω z) - c) - P25.two 0 K z := by
  refine measurable_pi_iff.2 fun z => ?_
  exact (((P1134.rdJ_measurable.comp (hk.prodMk ((measurable_pi_apply z).comp hc))).sub_const
    c).const_mul σ).sub_const _

/-- One rational code has positive probability. -/
theorem exists_good (M : SphereIntersection D) (hb : S43.BoundedDisk D.U)
    (hQ : D.Q = onSphere D.U) (hM : 0 < D.P M.G) : ∃ c θ, 0 < D.P (good M c θ) := by
  by_contra hno
  push Not at hno
  have hsub : ∀ᵐ ω ∂D.P, ω ∈ M.G → ω ∈ ⋃ p : (ℚ × ℚ) × ℚ, good M p.1 p.2 := by
    filter_upwards [M.arc, M.valid] with ω h1 h2 hG
    obtain ⟨c, θ, h⟩ := exists_code_side hb (P206.points_side (M.other ω) M.side)
      (P208.side_exterior_connected (h2 hG) M.side) (hQ ▸ h1 hG)
    exact mem_iUnion.2 ⟨(c, θ), hG, h⟩
  have h0 : D.P (⋃ p : (ℚ × ℚ) × ℚ, good M p.1 p.2) = 0 :=
    measure_iUnion_null fun p => le_zero_iff.1 (hno p.1 p.2)
  exact absurd ((measure_mono_ae hsub).trans h0.le) (not_le.2 hM)

/-- Finite frontier points of the plane part are frontier points of the side. -/
theorem frontier_side {E : Window} {S : Set Sph} (hE : points E = pt ⁻¹' S) (hS : IsOpen S)
    {z : ℂ} (hz : pt z ∈ frontier (onSphere E)) : pt z ∈ frontier S := by
  rw [(P38.sphereWindow_isOpen E).frontier_eq] at hz
  rw [hS.frontier_eq]
  refine ⟨closure_mono ?_ hz.1, fun h => hz.2 ⟨z, hE.symm.subset h, rfl⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hE.subset hw

/-- The step profile below the harmonic function in the chart. -/
theorem step_part {U E W : Window} {chart : ℂ → ℂ} {v : ℂ → ℝ} {σ c e : ℝ}
    (hg : P1097.ArcChart U E W chart) (hv : Harmonic (points (U ⊓ E)) v)
    (hc : 2 * heightGap ≤ σ * (e - c))
    (hb : ∀ z ∈ points (U ⊓ E), 0 ≤ σ * (v z - c) ∧ σ * (v z - c) ≤ σ * (e - c))
    (ht : ∀ z : ℂ, pt z ∈ frontier (onSphere E) → z ∈ points U →
      Tendsto v (𝓝[points (U ⊓ E)] z) (𝓝 e)) :
    Harmonic (points hWin) (fun z => σ * (v (chart z) - c) - P25.two 0 (2 * heightGap) z) ∧
      ∀ z ∈ H, 0 ≤ σ * (v (chart z) - c) - P25.two 0 (2 * heightGap) z := by
  have hlim := P1097.chart_trace hg ht
  have hvW : Harmonic (points W) v := fun z hz => hv z (hg.sub hz)
  have hu : Harmonic H (fun z => σ * (v (chart z) - c)) := by
    have hp : Harmonic H (fun z => v (chart z)) := fun z hz =>
      Lib.N4_1.harmonicAt_comp (hvW _ (hg.1.2.mapsTo hz))
        (hg.1.1.analyticAt (hWin.isOpen.mem_nhds hz))
    exact (hp.sub (InnerProductSpace.harmonicOnNhd_const c)).const_smul
  have hle := P1097.step_le_of_positive_trace hu
    (show 0 ≤ 2 * heightGap from (mul_pos (by norm_num) P201.gap_pos).le) hc
    (fun z hz => (hb _ (hg.sub (hg.1.2.mapsTo hz))).1)
    (fun x hx => ((hlim x hx).sub_const c).const_mul σ)
  exact ⟨P1097.harmonic_excess hvW hg.1 _ _ _, fun z hz => sub_nonneg.2 (hle z hz)⟩

theorem Gap5_of : P1081.Gap5 := by
  intro D M hb hQ hM
  obtain ⟨c, θ, hpos⟩ := exists_good M hb hQ hM
  have hf := M.full
  let W : D.Ω → Window := fun ω => MoT.S05M2.cpt (meet M ω) (rpt c)
  let chart : D.Ω → ℂ → ℂ := fun ω => sel D.U (meet M ω) c θ
  have hsub : good M c θ ⊆ M.G := inter_subset_left
  have hgeo : ∀ ω ∈ good M c θ,
      P1097.ArcChart D.U (sideWindow (M.other ω) M.side) (W ω) (chart ω) :=
    fun ω hω => cert hb.2 hω.2
  have hom : Measurable[M.record] (meet M) := hf.om
  have hmW : Measurable[M.record] W := (measurable_comp c).comp hom
  have hmchart : Measurable[M.record] chart := (measurable_sel D.U c θ).comp hom
  have S : P1134.Setup M.record D.P D.U (good M c θ) D.h M.g (meet M) W :=
    { bdd := hb.2
      full := ⟨hf.le, hf.hm, hf.gm, hf.om, good_meas M c θ,
        hf.sub.mono fun ω h1 h2 => h1 (hsub h2),
        fun E hE hEG φ => hf.cond E hE (hEG.trans hsub) φ⟩
      mW := hmW
      split := ae_of_all _ fun ω h => split_component (hgeo ω h).2.1 }
  obtain ⟨ℋ, k, hle, hfull, hag⟩ := reveal S (field_int (D.asDisk hb))
  -- the new mean is represented by the old harmonic function
  have key : ∀ᵐ ω ∂D.P, ω ∈ good M c θ → W ω ≤ D.U ∧ Harmonic (points (W ω)) (M.v ω) ∧
      ∀ φ : Test D.U, tsupport φ ⊆ points (W ω) → k ω φ = ∫ z, M.v ω z * φ z := by
    filter_upwards [hag, M.mean] with ω h1 h3 hG
    have hs : W ω ≤ D.U ⊓ sideWindow (M.other ω) M.side := (hgeo ω hG).sub
    obtain ⟨h4, h5⟩ := h3 (hsub hG)
    exact ⟨hs.trans inf_le_left, fun z hz => h4 z (hs hz),
      fun φ hφ => (h1 hG φ hφ).trans (h5 φ (hφ.trans hs))⟩
  let r : D.Ω → ℂ → ℝ := fun ω z => P1134.rdJ (k ω) z
  have agr : ∀ᵐ ω ∂D.P, ω ∈ good M c θ → ∀ z ∈ points (W ω), r ω z = M.v ω z :=
    key.mono fun ω h1 hG z hz => P1134.rdJ_eq (h1 hG).1 (h1 hG).2.1 (h1 hG).2.2 hz
  let excess : D.Ω → ℂ → ℝ := fun ω z =>
    M.σ * (r ω (chart ω z) - D.c) - P25.two 0 (2 * heightGap) z
  have hmk : Measurable[ℋ] k := P801.FullRecordOn.gm (mΩ := D.mΩ) hfull
  have hmex : Measurable[ℋ] excess :=
    @excess_meas D.Ω ℋ D.U k chart hmk (hmchart.mono hle le_rfl) M.σ D.c (2 * heightGap)
  have hshift : ∀ᵐ ω ∂D.P, ω ∈ good M c θ → Harmonic (points hWin) (excess ω) ∧
      ∀ z ∈ H, 0 ≤ excess ω z ∧
        M.σ * (r ω (chart ω z) - D.c) = P25.two 0 (2 * heightGap) z + excess ω z := by
    filter_upwards [M.mean, M.bounds, M.trace, M.valid, agr] with ω h1 h2 h3 h4 h5 hG
    have hGM := hsub hG
    have hv := h4 hGM
    have hE := P206.points_side (M.other ω) M.side
    have hch := P205.sideChart_spec hv M.side
    have hbd := h2 hGM
    obtain ⟨h6, h7⟩ := step_part (hgeo ω hG) (h1 hGM).1 hbd.1 hbd.2 fun z hz hzU =>
      trace_side hE ⟨_, hch⟩ (h1 hGM).1 (h1 hGM).2 (P1097.abs_bound_of_signed_bounds M.sign hbd.2)
        (hQ ▸ h3 hGM) (frontier_side hE hch.1.1.2.1.1 hz) hzU
    have he : ∀ z ∈ H, excess ω z =
        M.σ * (M.v ω (chart ω z) - D.c) - P25.two 0 (2 * heightGap) z := fun z hz => by
      show M.σ * (r ω (chart ω z) - D.c) - _ = _
      rw [h5 hG _ ((hgeo ω hG).1.2.mapsTo hz)]
    refine ⟨fun z hz => (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h6 z hz), fun z hz =>
      ⟨(he z hz).symm ▸ h7 z hz, by show _ = _ + (_ - _); ring⟩⟩
    filter_upwards [hWin.isOpen.mem_nhds hz] with y hy using he y hy
  refine ⟨{
    record := ℋ
    G := good M c θ
    W := W
    g := k
    v := r
    chart := chart
    excess := excess
    σ := M.σ
    sign := M.sign
    full := hfull
    measurable_chart := hmchart.mono hle le_rfl
    measurable_excess := hmex
    mean := ?_
    conformal := ae_of_all _ fun ω hG => (hgeo ω hG).1
    shift := hshift
    endpoint := ae_of_all _ fun ω hG => (hgeo ω hG).endpoint }, hpos⟩
  filter_upwards [key, agr] with ω h1 h2 hG
  obtain ⟨-, h4, h5⟩ := h1 hG
  refine ⟨fun z hz => ?_, fun φ hφ => (h5 φ hφ).trans ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h4 z hz)
    filter_upwards [(W ω).isOpen.mem_nhds hz] with y hy using h2 hG y hy
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · show M.v ω z * φ z = r ω z * φ z
      rw [h2 hG z (hφ hz)]
    · show M.v ω z * φ z = r ω z * φ z
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

end CriticalFK.P1184

#print axioms CriticalFK.P1184.Gap5_of
