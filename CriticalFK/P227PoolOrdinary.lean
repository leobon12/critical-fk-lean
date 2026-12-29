import CriticalFK.P227PoolKernel
import CriticalFK.P227RawBranch
import CriticalFK.P223PoolsSupport
import CriticalFK.S04DefsMarks
import Mathlib.Probability.Independence.InfinitePi

/-! Source and pool sampled from a diffuse boundary measure of full support form
an ordinary list. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

theorem diagonal_null {σ τ : Measure ℂ} [SFinite σ] [SFinite τ] (h : ∀ z, τ {z} = 0) :
    ∀ᵐ p ∂σ.prod τ, p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.measure_prod_null hm]
  refine ae_of_all _ fun x => ?_
  have : Prod.mk x ⁻¹' {p : ℂ × ℂ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  simp only [this, h, Pi.zero_apply]

theorem endpoint_good {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (h : S04.CircleLength ν s) :
    ∀ᵐ e ∂endpointLaw 0 ν, GoodList e ∧
      ∀ O : Set ℂ, IsOpen O → (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e.2 n ∈ O := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpos : 0 < ν univ := by rw [h2]; exact ENNReal.ofReal_pos.2 hs
  have hfin : ν univ < ⊤ := by rw [h2]; exact ENNReal.ofReal_lt_top
  have hσ : seedLaw 0 ν = lengthSampling ν := by simp [seedLaw, hpos, hfin]
  have hz : ∀ {B : Set ℂ}, ν B = 0 → seedLaw 0 ν B = 0 := fun {B} hB => by
    rw [hσ, lengthSampling, Measure.smul_apply, hB, smul_zero]
  have hat : ∀ z, seedLaw (0 : ℂ) ν {z} = 0 := fun z => hz (h3 z)
  have hc : ∀ᵐ z ∂seedLaw 0 ν, ‖z‖ = 1 := by
    rw [ae_iff]; exact hz h1
  have hev : ∀ n : ℕ, (densePoolLaw 0 ν).map (fun y => y n) = seedLaw 0 ν := fun n =>
    Measure.infinitePi_map_eval _ n
  have : IsProbabilityMeasure (densePoolLaw 0 ν) := by unfold densePoolLaw; infer_instance
  have hpool : ∀ᵐ y ∂densePoolLaw 0 ν, ∀ n, ‖y n‖ = 1 := ae_all_iff.2 fun n =>
    ae_of_ae_map (measurable_pi_apply n).aemeasurable ((hev n).symm ▸ hc)
  have hinj : ∀ᵐ y ∂densePoolLaw 0 ν, Function.Injective y := by
    have : ∀ᵐ y ∂densePoolLaw 0 ν, ∀ i j, i ≠ j → y i ≠ y j := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      by_cases hij : i = j
      · exact ae_of_all _ fun y hh => absurd hij hh
      have hind : IndepFun (fun y : ℕ → ℂ => y i) (fun y => y j) (densePoolLaw 0 ν) :=
        (iIndepFun_infinitePi (P := fun _ : ℕ => seedLaw (0 : ℂ) ν) (X := fun _ y => y)
          (by fun_prop)).indepFun hij
      have hp := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).1 hind
      rw [hev, hev] at hp
      have h5 := diagonal_null (σ := seedLaw 0 ν) (τ := seedLaw 0 ν) hat
      rw [← hp] at h5
      filter_upwards [ae_of_ae_map
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable h5] with y hy _
      exact hy
    filter_upwards [this] with y hy i j he
    by_contra hij
    exact hy i j hij he
  have hne : ∀ᵐ e ∂endpointLaw 0 ν, ∀ n, e.2 n ≠ e.1 := by
    refine ae_all_iff.2 fun n => ?_
    have hm : (endpointLaw 0 ν).map (Prod.map id fun y : ℕ → ℂ => y n) =
        (seedLaw 0 ν).prod (seedLaw 0 ν) := by
      unfold endpointLaw
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply n), Measure.map_id, hev]
    have h5 := diagonal_null (σ := seedLaw 0 ν) (τ := seedLaw 0 ν) hat
    rw [← hm] at h5
    filter_upwards [ae_of_ae_map
      (measurable_id.prodMap (measurable_pi_apply n)).aemeasurable h5] with e he
    exact fun hh => he hh.symm
  have q1 : ∀ᵐ e ∂endpointLaw 0 ν, ‖e.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae hc
  have q2 : ∀ᵐ e ∂endpointLaw 0 ν, (∀ n, ‖e.2 n‖ = 1) ∧ Function.Injective e.2 ∧
      ∀ V : Set ℂ, IsOpen V → ν V ≠ 0 → ∃ n, e.2 n ∈ V :=
    Measure.quasiMeasurePreserving_snd.ae
      (hpool.and (hinj.and (P223.densePool_hits 0 ν hpos hfin)))
  filter_upwards [q1, q2, hne] with e a1 a2 a3
  exact ⟨⟨a1, a2.2.1, fun n => ⟨a2.1 n, a3 n⟩⟩, fun O hO hOc => a2.2.2 O hO (h4 O hO hOc).ne'⟩

theorem frontier_disc : frontier (onSphere dWin) = pt '' {z : ℂ | ‖z‖ = 1} := by
  have ho : IsOpen (disc : Set Sph) := SphereRiemann.isRegion_disc.1
  rw [S10.onSphere_dWin, ho.frontier_eq, N78Ray.closure_disc]
  ext q
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩
    exact ⟨z, le_antisymm (mem_closedBall_zero_iff.1 hz)
      (not_lt.1 fun hl => hn ((disc_iff z).2 hl)), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.2 (le_of_eq hz), rfl⟩, fun hd =>
      absurd ((disc_iff z).1 hd) (not_lt.2 (ge_of_eq hz))⟩

theorem ordinary_of_good {e : ℂ × (ℕ → ℂ)} (h : GoodList e)
    (hd : ∀ O : Set ℂ, IsOpen O → (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e.2 n ∈ O) :
    S10.OrdinaryTargets dWin (pt e.1) (fun n => pt (e.2 n)) := by
  refine ⟨?_, fun i j hij => h.2.1 (OnePoint.coe_injective hij), fun n => ⟨?_, fun he =>
    (h.2.2 n).2 (OnePoint.coe_injective he)⟩, ?_⟩
  · rw [frontier_disc]; exact ⟨_, h.1, rfl⟩
  · rw [frontier_disc]; exact ⟨_, (h.2.2 n).1, rfl⟩
  · apply Subset.antisymm
    · refine closure_minimal ?_ isClosed_frontier
      rintro _ ⟨n, rfl⟩
      rw [frontier_disc]; exact ⟨_, (h.2.2 n).1, rfl⟩
    · rw [frontier_disc]
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_closure_iff]
      intro O hO hzO
      obtain ⟨n, hn⟩ := hd (pt ⁻¹' O) (hO.preimage OnePoint.continuous_coe) ⟨z, hzO, hz⟩
      exact ⟨_, hn, n, rfl⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.endpoint_good
#print axioms CriticalFK.P227.ordinary_of_good
