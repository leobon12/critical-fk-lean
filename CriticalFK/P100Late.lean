import CriticalFK.P100Cov
import CriticalFK.P106Side
import CriticalFK.P112Regular
import InteractingSLE.Foundations.Loewner.Capacity

/-! The centred Loewner maps of a cut region at late times: boundary values are real and not
zero away from the last access. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open P106 (d0 Gen dom drv)
open P112 (Cut Cht Acc rim)

/-- **Late boundary values stay near the last access.** -/
theorem late {F : ℂ → ℂ} {γ : ℝ≥0 → ℂ} {σ : ℝ≥0} (hγ : Continuous γ) (h0 : 0 < σ)
    (hF : ContinuousOn F (Metric.closedBall 0 1)) {J : Set ℂ} (hJ : IsCompact J) (hJ1 : ∀ w ∈ J, ‖w‖ = 1)
    (h : ∀ p ∈ J, F p = γ σ → ¬ Acc F γ σ p) : ∃ m < σ, ∀ w ∈ J, ∀ s ∈ Ioo m σ, F w ≠ γ s := by
  by_contra hno
  push Not at hno
  have hl : ∃ l : ℕ → ℝ≥0, (∀ n, l n < σ) ∧ Tendsto l atTop (𝓝 σ) := by
    obtain ⟨l, -, h1, h2⟩ := exists_seq_strictMono_tendsto' h0
    exact ⟨l, fun n => (h1 n).2, h2⟩
  obtain ⟨l, hl1, hl2⟩ := hl
  choose w hw s hs e using fun n => hno (l n) (hl1 n)
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hJ.tendsto_subseq hw
  have hsl : Tendsto s atTop (𝓝 σ) := tendsto_of_tendsto_of_tendsto_of_le_of_le hl2 tendsto_const_nhds
    (fun n => (hs n).1.le) fun n => (hs n).2.le
  have hsφ := hsl.comp hφ.tendsto_atTop
  have hFp : F p = γ σ := by
    have h1 : Tendsto (fun n => F (w (φ n))) atTop (𝓝 (F p)) :=
      (hF p (mem_closedBall_zero_iff.2 (hJ1 p hp).le)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim,
        Eventually.of_forall fun n => mem_closedBall_zero_iff.2 (hJ1 _ (hw _)).le⟩)
    refine tendsto_nhds_unique h1 ?_
    simp only [e]
    exact (hγ.tendsto σ).comp hsφ
  refine h p hp hFp fun m hm O hO hpO => ?_
  obtain ⟨n, h1, h2⟩ := ((hsφ.eventually (lt_mem_nhds hm)).and (hlim.eventually (hO.mem_nhds hpO))).exists
  exact ⟨s (φ n), ⟨h1, (hs _).2⟩, w (φ n), h2, hJ1 _ (hw _), e _⟩

variable {g : Geometry} {q : ℂ}

theorem marks0 : P112.Marks d0 := ⟨show ‖(-1 : ℂ)‖ = 1 by simp, show ‖(1 : ℂ)‖ = 1 by simp, show (-1 : ℂ) ≠ 1 by norm_num⟩

theorem fair (hg : Gen g) : Fair g := ⟨hg.tame, hg.full0⟩

/-- A region with its chart, cut off at time `σ`. -/
structure Reg (g : Geometry) (σ : ℝ≥0) (U : Set ℂ) (F : ℂ → ℂ) : Prop where
  gen : Gen g
  cut : Cut (parentTrace d0 g) σ U (targetComponent d0 g σ)
  chart : Cht U F
  early : ∀ u < σ, U ⊆ targetComponent d0 g u

variable {σ : ℝ≥0} {U : Set ℂ} {F : ℂ → ℂ}

theorem Reg.ne_one (r : Reg g σ U F) {w : ℂ} (hw : ‖w‖ ≤ 1) : F w ≠ 1 := by
  obtain ⟨ε, hε, hb⟩ := target_cap marks0 (fair r.gen) σ
  intro h
  have h1 : F w ∈ closure U := r.chart.img ▸ mem_image_of_mem F (mem_closedBall_zero_iff.2 hw)
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 h1 ε hε
  refine disjoint_left.1 r.cut.disj hz (hb ⟨?_, (P112.comp_sub r.cut.hU hz).1⟩)
  rw [Metric.mem_ball, dist_comm, show d0.2 = F w from h.symm]; exact hd

/-- The region seen at time `u`. -/
def seen (g : Geometry) (u : ℝ≥0) (F : ℂ → ℂ) (z : ℂ) : ℂ := fwdMap (drv g) u (S04.uncayley (F z))

theorem Reg.mem_dom (r : Reg g σ U F) {u : ℝ≥0} (hu : u < σ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    S04.uncayley (F z) ∈ dom g u := by
  have h1 := r.early u hu (r.chart.bij.mapsTo hz)
  rw [show targetComponent d0 g u = _ from P106.target_eq 0 r.gen u] at h1
  obtain ⟨x, hx, e⟩ := h1
  rw [← e, P101.uncayley_cayley (le_of_lt hx.1)]; exact hx

theorem Reg.seen_mem (r : Reg g σ U F) {u : ℝ≥0} (hu : u < σ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (seen g u F z).im :=
  QuantumZipper.FwdHolo.mapsTo_fwdMap r.gen.drv_cont u.coe_nonneg (r.mem_dom hu hz)

theorem Reg.seen_diff (r : Reg g σ U F) {u : ℝ≥0} (hu : u < σ) :
    DifferentiableOn ℂ (seen g u F) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun z => S04.uncayley (F z)) (Metric.ball 0 1) := by
    unfold S04.uncayley
    exact ((r.chart.diff.const_add 1).const_mul _).div (r.chart.diff.const_sub 1) fun z hz h =>
      r.ne_one (mem_ball_zero_iff.1 hz).le (sub_eq_zero.1 h).symm
  exact (QuantumZipper.FwdHolo.differentiableOn_fwdMap r.gen.drv_cont u.coe_nonneg).comp h1 fun z hz => r.mem_dom hu hz

/-- **Boundary values** at a point which is on the past at `u` and not at the tip. -/
theorem Reg.bdry (r : Reg g σ U F) {u : ℝ≥0} (hu : u < σ) {w : ℂ} (hw : ‖w‖ = 1)
    (h1 : F w ∈ rim (parentTrace d0 g '' Icc 0 u)) (h2 : F w ≠ parentTrace d0 g u) (𝒰 : Ultrafilter ℂ)
    (h𝒰 : ↑𝒰 ≤ 𝓝[Metric.ball 0 1] w) : ∃ x : ℝ, x ≠ 0 ∧ Tendsto (seen g u F) 𝒰 (𝓝 (x : ℂ)) := by
  have hg := r.gen
  have hin : ∀ᶠ z in (𝒰 : Filter ℂ), z ∈ Metric.ball (0 : ℂ) 1 := h𝒰 self_mem_nhdsWithin
  have hne := r.ne_one hw.le
  have hF : Tendsto F 𝒰 (𝓝 (F w)) :=
    ((r.chart.cont w (mem_closedBall_zero_iff.2 hw.le)).mono Metric.ball_subset_closedBall).tendsto.mono_left h𝒰
  have hψ : Tendsto (fun z => S04.uncayley (F z)) 𝒰 (𝓝 (S04.uncayley (F w))) := by
    unfold S04.uncayley
    exact ((hF.const_add 1).const_mul _).div (hF.const_sub 1) (sub_ne_zero.2 hne.symm)
  set ζ := S04.uncayley (F w)
  have hcay : S04.cayley ζ = F w := QuantumZipper.CA.cayley_cayleyInv hne
  obtain ⟨M, hM⟩ := QuantumZipper.CaraR.exists_abs_le hg.drv_cont u
  set C := 24 * M + 8 * Real.sqrt u
  have hbd : ∀ᶠ z in (𝒰 : Filter ℂ), seen g u F z ∈ Metric.closedBall (0 : ℂ) (‖ζ‖ + 1 + C) := by
    filter_upwards [hin, hψ.norm.eventually (gt_mem_nhds (lt_add_one ‖ζ‖))] with z hz hn
    have h3 := InteractingSLE.norm_fwdMap_sub_self_le hg.drv_cont hg.drv_zero u.coe_nonneg hM (r.mem_dom hu hz)
      ⟨u.coe_nonneg, le_rfl⟩
    rw [mem_closedBall_zero_iff]
    have h4 := norm_sub_norm_le (seen g u F z) (S04.uncayley (F z))
    unfold seen at h4 ⊢
    linarith
  obtain ⟨Z, -, hZ⟩ := (isCompact_closedBall (0 : ℂ) (‖ζ‖ + 1 + C)).ultrafilter_le_nhds' (𝒰.map (seen g u F)) hbd
  have hZ' : Tendsto (seen g u F) 𝒰 (𝓝 Z) := hZ
  have him : 0 ≤ Z.im := ge_of_tendsto ((Complex.continuous_im.tendsto Z).comp hZ')
    (hin.mono fun z hz => (r.seen_mem hu hz).le)
  have hback : ∀ᶠ z in (𝒰 : Filter ℂ), fwdMapInv (drv g) u (seen g u F z) = S04.uncayley (F z) :=
    hin.mono fun z hz => Lib.N5_4Fin.fwdMapInv_fwdMap hg.drv_cont hg.drv_zero u.coe_nonneg (r.mem_dom hu hz)
  have hZH : Tendsto (seen g u F) 𝒰 (𝓝[H] Z) :=
    tendsto_nhdsWithin_iff.2 ⟨hZ', hin.mono fun z hz => r.seen_mem hu hz⟩
  rcases him.eq_or_lt with him | him
  · refine ⟨Z.re, fun hre => ?_, by rwa [show ((Z.re : ℝ) : ℂ) = Z from Complex.ext (by simp) (by simpa using him)]⟩
    have hZ0 : Z = 0 := Complex.ext hre him.symm
    rw [hZ0] at hZH
    have h3 := hg.gen.tendsto_fwdMapInv_tip hg.cont.continuousOn hg.zero (ENNReal.coe_lt_top (r := u))
    have h4 := tendsto_nhds_unique ((h3.comp hZH).congr' hback) hψ
    refine h2 ?_
    rw [← hcay, ← h4]
    exact (P106.trace_half 0 hg.tame u).symm
  · exfalso
    have hc := (QuantumZipper.RS.differentiableOn_fwdMapInv hg.drv_cont hg.drv_zero u.coe_nonneg).continuousOn Z him
    have h4 : fwdMapInv (drv g) u Z = ζ := tendsto_nhds_unique ((hc.tendsto.comp hZH).congr' hback) hψ
    have h5 : F w ∈ targetComponent d0 g u := by
      rw [show targetComponent d0 g u = _ from P106.target_eq 0 hg u, ← hcay, ← h4]
      exact mem_image_of_mem _ (P106.inv_mem hg u him)
    exact P112.off_rim ((P112.comp_sub (P112.target_spec marks0 hg.tame u).1) h5) h1

end CriticalFK.P100
#print axioms CriticalFK.P100.Reg.bdry
