import CriticalFK.P114Lines
import CriticalFK.P466Glue

/-! P466: two facts on one path with a generating trace. Its pasts determine the time, and the source of the state is a point of the circle at which
the chart of the remaining domain has the value of the path. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal
namespace CriticalFK.P466
open CriticalFK.S05
open P112 (Cht Marks)
open P106 (Gen drv dom)
open QuantumZipper (fwdMapInv fwdHull)
local notation "ℍ₀" => QuantumZipper.H

variable {d : MarkedD} {g : Geometry}

open scoped Classical in
/-- The unique set with a property. -/
def pick (P : Set ℂ → Prop) : Set ℂ := if h : ∃! U, P U then h.exists.choose else ∅

/-- The remaining domain depends only on the past as a set. -/
theorem target_congr {d d' : MarkedD} {g g' : Geometry} {s t : ℝ≥0} (hy : d.2 = d'.2)
    (h : parentTrace d g '' Icc 0 s = parentTrace d' g' '' Icc 0 t) : targetComponent d g s = targetComponent d' g' t := by
  have h1 : complementAt d g s = complementAt d' g' t := by unfold complementAt; rw [h]
  have h2 : IsTargetComponent d g s = IsTargetComponent d' g' t := by
    funext U; unfold IsTargetComponent; rw [h1, hy]
  exact congrArg pick h2

theorem pasts (hd : Marks d) (hg : Gen g) : Pasts (parentTrace d g) := by
  intro a b h
  have h1 := target_congr (d := d) (d' := d) rfl h
  rw [P114.target_ma hd hg, P114.target_ma hd hg] at h1
  have h2 : dom g a = dom g b :=
    ((P114.ma_bij hd).injOn.image_eq_image_iff (sdiff_subset : dom g a ⊆ ℍ₀) (sdiff_subset : dom g b ⊆ ℍ₀)).1 h1
  have h3 : ∀ s : ℝ≥0, fwdHull (drv g) s = ℍ₀ \ dom g s := fun s => by
    unfold P106.dom; rw [sdiff_sdiff_cancel_left (QuantumZipper.fwdHull_mono.2 _)]
  have h4 : fwdHull (drv g) (a : ℝ) = fwdHull (drv g) (b : ℝ) := by rw [h3, h3, h2]
  by_contra hne
  rcases lt_or_gt_of_ne hne with k | k
  · exact InteractingSLE.fwdHull_ne_of_lt hg.drv_cont hg.drv_zero a.coe_nonneg (NNReal.coe_lt_coe.2 k) h4
  · exact InteractingSLE.fwdHull_ne_of_lt hg.drv_cont hg.drv_zero b.coe_nonneg (NNReal.coe_lt_coe.2 k) h4.symm

/-- **The tip.** -/
theorem tip_spec (hd : Marks d) (hg : Gen g) (s : ℝ≥0) :
    let f := componentChart (targetComponent d g s)
    ‖tipPrime d g s f‖ = 1 ∧ f (tipPrime d g s f) = parentTrace d g s := by
  intro f
  obtain ⟨a, b, hA⟩ := P114.exists_aff hd hg s
  have ht : ‖P114.tgt d g s‖ = 1 := (P114.tgt_spec hd hg.tame hg.full0 s).1
  have e : tipPrime d g s f = P114.pp (P114.tgt d g s) b := P114.tip_eq (γ := 1) hd hg hA
  have hch : Cht _ f := P114.tch_cht hd hg.tame hg.full0 s
  have hn : ‖P114.pp (P114.tgt d g s) b‖ = 1 :=
    P114.pp_norm ht b
  rw [e]
  refine ⟨hn, ?_⟩
  let z : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hz : ∀ n, z n ∈ ℍ₀ := fun n => P114.iy_mem (by positivity)
  have hz0 : Tendsto z atTop (𝓝 ((0 : ℝ) : ℂ)) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
    rwa [Complex.ofReal_zero, zero_mul, ← Complex.ofReal_zero] at this
  have h1 := hA.lim hz0
  rw [mul_zero, zero_add] at h1
  have hin : ∀ n, P114.tgt d g s * S04.cayley (a * z n + b) ∈ Metric.closedBall (0 : ℂ) 1 := fun n => by
    rw [← hA.inv _ (hz n)]
    refine Metric.ball_subset_closedBall ((P114.inv_bij hch).mapsTo ?_)
    rw [P114.target_ma hd hg s]
    exact mem_image_of_mem _ ((P114.dom_bij hg s).mapsTo (hz n))
  have h2 : Tendsto (fun n => f (P114.tgt d g s * S04.cayley (a * z n + b))) atTop (𝓝 (f (P114.pp (P114.tgt d g s) b))) :=
    (hch.cont _ (mem_closedBall_zero_iff.2 hn.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall hin⟩)
  have h3 : Tendsto (fwdMapInv (drv g) s) (𝓝[ℍ₀] 0) (𝓝 (g.full s)) :=
    hg.gen.tendsto_fwdMapInv_tip hg.cont.continuousOn hg.zero ENNReal.coe_lt_top
  have h4 : Tendsto (fun n => fwdMapInv (drv g) s (z n)) atTop (𝓝 (g.full s)) := by
    refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using hz0, Eventually.of_forall hz⟩)
  have h5 := (P114.ma_diff hd (hg.tame.2 s)).continuousAt.tendsto.comp h4
  rw [P114.ma_trace hd hg.tame s]
  exact tendsto_nhds_unique h2 (h5.congr fun n => (hA.map _ (hz n)).symm)

end CriticalFK.P466
