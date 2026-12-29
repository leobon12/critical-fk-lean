import CriticalFK.P1020Plan
import CriticalFK.P1097Interfaces
import CriticalFK.P1097Harmonic

/-! Independent remaining obligations: geometry, local trace identification,
and componentwise conditioning. The endpoint and maximum-principle steps
are already proved. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1097
open P1020 S10

/-- Select an intersection component and normalize the whole open marked
arc to the positive ray. Use P25.exists_chart and MoT.S05M2.measurable_rmap
(MoT/S05M2.lean), with MoT.S05M3.local_chart (S05M3C.lean). Keep a
positive record-measurable event and use measurable versions if necessary.
ArcChart asks only open-ray limits and closure contact, including coincident
physical endpoints. -/
def Gap1 : Prop := ∀ (D : DiskSample) (M : MarkedIntersection D),
  0 < D.P M.G → ∃ C : ChartSelection D M, 0 < D.P C.G

/-- A bounded harmonic representative has the stated local boundary value
when all compact angular sleeve tests have that limit. Localize inside U
near one point of the Jordan frontier of E; use P205.trace_iff (P205Mean)
and P206.transported_support_collar (P206SleeveLocal), localizing the
Poisson argument of P206.limit_of_trace_unbounded (P206HarmonicTrace).
This is the local trace step; P1097.step_le_of_positive_trace supplies the
maximum principle afterward. -/
def Gap2 : Prop := ∀ (U E : Window) (g : Fld U) (v : ℂ → ℝ) (e : ℝ),
  JordanDisk (onSphere E) →
  Harmonic (points (U ⊓ E)) v →
  (∀ φ : Test U, tsupport φ ⊆ points (U ⊓ E) → g φ = ∫ z, v z * φ z) →
  (∃ K : ℝ, ∀ z ∈ points (U ⊓ E), |v z| ≤ K) →
  P801.BoundaryTraceOn U g E U e →
  ∀ z : ℂ, pt z ∈ frontier (onSphere E) → z ∈ points U →
    Tendsto v (𝓝[points (U ⊓ E)] z) (𝓝 e)

/-- Reveal the residual field on every discarded component, retaining the
old record and success flag. Conditional Gaussian characters factor over
disjoint components, leaving the original harmonic mean on the selected
one. Reconstruct its jointly measurable representative from countable
interior bump tests. Use InteractingSLE.LocalSets.zeroGFFTestCov_eq_of_isClopen
(GFF/LocalSets/SubdomainCov.lean), P25.comap_fieldH, and the record methods
of P206GaussianExhaustion. -/
def Gap3 : Prop := ∀ (D : DiskSample) (M : MarkedIntersection D)
  (C : ChartSelection D M), Nonempty (RetainedComponent D M C)

/-- The bounds in the supplied intersection record exclude any problem
with integrability or unbounded representatives in the local trace step. -/
theorem abs_bound_of_signed_bounds {v : ℂ → ℝ} {O : Set ℂ} {σ c e : ℝ}
    (hs : σ = 1 ∨ σ = -1)
    (hb : ∀ z ∈ O, 0 ≤ σ * (v z - c) ∧ σ * (v z - c) ≤ σ * (e - c)) :
    ∃ K : ℝ, ∀ z ∈ O, |v z| ≤ K := by
  refine ⟨|c| + |e - c|, fun z hz => ?_⟩
  have h := hb z hz
  have hd : |v z - c| ≤ |e - c| := by
    rcases hs with rfl | rfl
    · simp only [one_mul] at h
      rw [abs_of_nonneg h.1]
      exact h.2.trans (le_abs_self _)
    · simp only [neg_one_mul] at h
      rw [abs_of_nonpos (by linarith : v z - c ≤ 0)]
      exact h.2.trans (neg_le_abs _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith [neg_le_abs c], by linarith [le_abs_self c]⟩

/-- Physical boundary limits transfer local traces into the half-plane. -/
theorem chart_trace {U E W : Window} {chart : ℂ → ℂ} {v : ℂ → ℝ} {e : ℝ}
    (hc : ArcChart U E W chart)
    (ht : ∀ z : ℂ, pt z ∈ frontier (onSphere E) → z ∈ points U →
      Tendsto v (𝓝[points (U ⊓ E)] z) (𝓝 e)) :
    ∀ x : ℝ, 0 < x → Tendsto (fun z => v (chart z))
      (𝓝[H] (x : ℂ)) (𝓝 e) := by
  obtain ⟨b, hb, hl, _⟩ := hc.2.2
  intro x hx
  obtain ⟨w, hw, he⟩ := (hb x hx).2
  have hwE : pt w ∈ frontier (onSphere E) := by
    simpa only [he] using (hb x hx).1
  have ht' := hl x hx
  rw [← he] at ht'
  have hchart : Tendsto chart (𝓝[H] (x : ℂ)) (𝓝 w) :=
    OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr ht'
  have hwithin : Tendsto chart (𝓝[H] (x : ℂ)) (𝓝[points (U ⊓ E)] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hchart,
      eventually_mem_nhdsWithin.mono fun z hz => hc.sub (hc.1.2.mapsTo hz)⟩
  exact (ht w hwE hw).comp hwithin

/-- The exact requested proposition follows from the three independent
obligations. No restriction or renormalization of the fresh GFF law occurs. -/
theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P1020.Gap2 := by
  intro D M hM
  obtain ⟨C, hC⟩ := h1 D M hM
  obtain ⟨R⟩ := h3 D M C
  let excess : D.Ω → ℂ → ℝ := fun ω z =>
    M.σ * (R.v ω (C.chart ω z) - D.c) - P25.two 0 (2 * heightGap) z
  have hmchart : Measurable[R.record] C.chart :=
    C.measurable_chart.mono R.le le_rfl
  have hmexcess : Measurable[R.record] excess := by
    letI : MeasurableSpace D.Ω := R.record
    apply measurable_pi_iff.mpr
    intro z
    exact (((R.measurable_v.comp (measurable_id.prodMk
      ((measurable_pi_apply z).comp hmchart))).sub_const D.c).const_mul M.σ).sub_const _
  have hs : ∀ᵐ ω ∂D.P, ω ∈ C.G →
      Harmonic (points hWin) (excess ω) ∧
      ∀ z ∈ H, 0 ≤ excess ω z ∧
        M.σ * (R.v ω (C.chart ω z) - D.c) =
          P25.two 0 (2 * heightGap) z + excess ω z := by
    filter_upwards [C.good, M.mean, M.bounds, M.trace, M.arc, R.mean, R.agrees]
      with ω hgeo hmean hb htrace harc hr ha hG
    have hGM := C.sub_G hG
    have hg := hgeo hG
    have hma := hmean hGM
    have hba := hb hGM
    have hlim := chart_trace hg (h2 D.U (M.E ω) (M.g ω) (M.v ω) (M.e ω)
      (by obtain ⟨f, hf, hi, _⟩ := harc hGM; exact ⟨f, hf, hi⟩)
      hma.1 hma.2 (abs_bound_of_signed_bounds M.sign hba.2) (htrace hGM))
    have hlim' : ∀ x : ℝ, 0 < x →
        Tendsto (fun z => R.v ω (C.chart ω z)) (𝓝[H] (x : ℂ)) (𝓝 (M.e ω)) := by
      intro x hx
      exact (hlim x hx).congr' (eventually_mem_nhdsWithin.mono fun z hz =>
        (ha hG _ (hg.1.2.mapsTo hz)).symm)
    have hu : Harmonic H (fun z => M.σ * (R.v ω (C.chart ω z) - D.c)) := by
      have hp : Harmonic H (fun z => R.v ω (C.chart ω z)) := fun z hz =>
        Lib.N4_1.harmonicAt_comp ((hr hG).1 _ (hg.1.2.mapsTo hz))
          (hg.1.1.analyticAt (hWin.isOpen.mem_nhds hz))
      exact (hp.sub (InnerProductSpace.harmonicOnNhd_const D.c)).const_smul
    have hnonneg : ∀ z ∈ H, 0 ≤ M.σ * (R.v ω (C.chart ω z) - D.c) := by
      intro z hz
      rw [ha hG _ (hg.1.2.mapsTo hz)]
      exact (hba.2 _ (hg.sub (hg.1.2.mapsTo hz))).1
    have hle := step_le_of_positive_trace hu
      (show 0 ≤ 2 * heightGap from (mul_pos (by norm_num) P201.gap_pos).le)
      hba.1 hnonneg (fun x hx => ((hlim' x hx).sub_const D.c).const_mul M.σ)
    refine ⟨harmonic_excess (hr hG).1 hg.1 _ _ _, fun z hz => ?_⟩
    exact ⟨sub_nonneg.mpr (hle z hz), by dsimp [excess]; ring⟩
  refine ⟨{
    record := R.record
    G := C.G
    W := C.W
    g := R.g
    v := R.v
    chart := C.chart
    excess := excess
    σ := M.σ
    sign := M.sign
    full := R.full
    measurable_chart := hmchart
    measurable_excess := hmexcess
    mean := R.mean
    conformal := C.good.mono fun ω hω hG => (hω hG).1
    shift := hs
    endpoint := C.good.mono fun ω hω hG => (hω hG).endpoint }, hC⟩

#print axioms Gap2_plan
end CriticalFK.P1097
